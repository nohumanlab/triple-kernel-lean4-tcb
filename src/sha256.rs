//! Streaming FIPS 180-4 SHA-256, `O_NOFOLLOW | O_NONBLOCK` safe file I/O, and CSPRNG nonces.

use std::fs::{self, File, OpenOptions};
use std::io::Read;
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Component, Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::error::VerifierError;

pub const MAX_CANDIDATE_BYTES: u64 = 1024 * 1024;
pub const MAX_SPEC_OR_MANIFEST_BYTES: u64 = 16 * 1024 * 1024;
pub const MAX_TOOLCHAIN_BIN_BYTES: u64 = 512 * 1024 * 1024;

/// Canonical Unix safe-open flags (`O_NOFOLLOW | O_NONBLOCK`) sourced directly from `libc`.
#[cfg(unix)]
pub(crate) const UNIX_SAFE_OPEN_FLAGS: i32 = libc::O_NOFOLLOW | libc::O_NONBLOCK;

/// Streaming FIPS 180-4 SHA-256 implementation without external crypto crates.
pub struct Sha256Hasher {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Default for Sha256Hasher {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256Hasher {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    #[must_use]
    pub fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
                0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0_u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    fn compress(state: &mut [u32; 8], chunk: &[u8; 64]) {
        let mut w = [0_u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *state;
        for (i, &wi) in w.iter().enumerate() {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(Self::K[i])
                .wrapping_add(wi);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(hh);
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total_bytes = self.total_bytes.saturating_add(data.len() as u64);
        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            if data.len() < need {
                self.buf[self.buf_len..self.buf_len + data.len()].copy_from_slice(data);
                self.buf_len += data.len();
                return;
            }
            self.buf[self.buf_len..64].copy_from_slice(&data[..need]);
            Self::compress(&mut self.state, &self.buf);
            self.buf_len = 0;
            data = &data[need..];
        }
        while data.len() >= 64 {
            let mut block = [0_u8; 64];
            block.copy_from_slice(&data[..64]);
            Self::compress(&mut self.state, &block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    #[must_use]
    pub fn finalize_hex(mut self) -> Box<str> {
        let bit_len = self.total_bytes.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            Self::compress(&mut self.state, &self.buf);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        Self::compress(&mut self.state, &self.buf);

        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for word in self.state {
            for b in word.to_be_bytes() {
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0f) as usize] as char);
            }
        }
        out.into_boxed_str()
    }
}

#[must_use]
pub fn sha256_hex(data: &[u8]) -> Box<str> {
    let mut h = Sha256Hasher::new();
    h.update(data);
    h.finalize_hex()
}

/// Rejects `..` and symlinks along all components, then opens with `O_NOFOLLOW | O_NONBLOCK`.
pub fn open_regular_file_safe(path: &Path, max_bytes: u64) -> Result<File, VerifierError> {
    let mut walk = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::RootDir => walk.push("/"),
            Component::Prefix(p) => walk.push(p.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                return Err(VerifierError::UnsafeFile {
                    path: path.to_path_buf(),
                    reason: "parent-directory '..' traversal forbidden".into(),
                });
            }
            Component::Normal(seg) => {
                walk.push(seg);
                let meta = match fs::symlink_metadata(&walk) {
                    Ok(meta) => meta,
                    Err(source) => {
                        return Err(VerifierError::Io { path: walk, source });
                    }
                };
                if meta.file_type().is_symlink() {
                    return Err(VerifierError::UnsafeFile {
                        path: walk,
                        reason: "symlink forbidden in path or ancestor".into(),
                    });
                }
            }
        }
    }

    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(UNIX_SAFE_OPEN_FLAGS);
    }
    let file = opts.open(path).map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let meta = file.metadata().map_err(|source| VerifierError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    if !meta.file_type().is_file() {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: "not a regular file (FIFO/device/socket/dir rejected)".into(),
        });
    }
    if meta.len() > max_bytes {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: format!("file size {} exceeds cap {} bytes", meta.len(), max_bytes).into(),
        });
    }
    Ok(file)
}

pub fn read_utf8_safe(path: &Path, max_bytes: u64) -> Result<String, VerifierError> {
    let file = open_regular_file_safe(path, max_bytes)?;
    let mut buf = Vec::new();
    file.take(max_bytes + 1)
        .read_to_end(&mut buf)
        .map_err(|source| VerifierError::Io {
            path: path.to_path_buf(),
            source,
        })?;
    if (buf.len() as u64) > max_bytes {
        return Err(VerifierError::UnsafeFile {
            path: path.to_path_buf(),
            reason: format!("file grew past {} byte cap during read", max_bytes).into(),
        });
    }
    String::from_utf8(buf).map_err(|_| VerifierError::UnsafeFile {
        path: path.to_path_buf(),
        reason: "invalid UTF-8 encoding".into(),
    })
}

pub fn sha256_file_safe(path: &Path, max_bytes: u64) -> Result<Box<str>, VerifierError> {
    let mut file = open_regular_file_safe(path, max_bytes)?;
    let mut hasher = Sha256Hasher::new();
    let mut chunk = [0_u8; 16 * 1024];
    let mut seen: u64 = 0;
    loop {
        let n = file.read(&mut chunk).map_err(|source| VerifierError::Io {
            path: path.to_path_buf(),
            source,
        })?;
        if n == 0 {
            break;
        }
        seen = seen.saturating_add(n as u64);
        if seen > max_bytes {
            return Err(VerifierError::UnsafeFile {
                path: path.to_path_buf(),
                reason: format!("file exceeded {} byte cap while hashing", max_bytes).into(),
            });
        }
        hasher.update(&chunk[..n]);
    }
    Ok(hasher.finalize_hex())
}

/// Generates a 128-bit lowercase hex nonce from `/dev/urandom` (fallback: hashed time + pid).
#[must_use]
pub fn random_nonce_hex() -> Box<str> {
    let mut raw = [0_u8; 16];
    if let Ok(mut f) = File::open("/dev/urandom") {
        if f.read_exact(&mut raw).is_ok() {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            let mut out = String::with_capacity(32);
            for b in raw {
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0f) as usize] as char);
            }
            return out.into_boxed_str();
        }
    }
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seed = format!("{nanos}:{}", std::process::id());
    let digest = sha256_hex(seed.as_bytes());
    digest[..32].to_owned().into_boxed_str()
}
