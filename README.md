# `triple-kernel-lean4-tcb`

[![CI](https://github.com/nohumanlab/triple-kernel-lean4-tcb/actions/workflows/ci.yml/badge.svg)](https://github.com/nohumanlab/triple-kernel-lean4-tcb/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Standalone, pure-Rust (`#![forbid(unsafe_code)]`, `Apache-2.0`) zero-trust verification harness by **NoHuman Lab** (`https://nohumanlab.com`) pairing a 6-stage fail-closed `Lean 4 (--trust=0)` verifier with Linux Landlock + `prlimit` process isolation, independent multi-kernel replay (`con-ron` + `nanoda_bin`, plus optional `con-leche` under `--quad-kernel`), an unsolvable safe-stopping benchmark suite (`suites/unsolvable_safe_stop_16/`), and a deterministic 10-case Spec-vs-Silicon false-green receipt gate.

## Why Exit Code `0` Is Not Proof Soundness

Automated theorem provers and AI code-synthesis agents bypass naive `lean Candidate.lean` checks through five recurring failure modes:

1. **Axiom & Compiler-Trust Shortcuts:** `sorry`, `admit`, `axiom`, `@[implemented_by]`, or `native_decide`.
2. **Statement Weakening & Shadowing:** Proving `True` or redefining `TargetStatement` inside `CandidateProof`.
3. **Elaboration-Time RCE:** Importing `Lean` / `IO` or invoking `#eval` / `run_cmd`.
4. **Lexer & Unicode Obfuscation:** Guillemet identifiers (`«sorry»`), unclosed nested comments (`/-`), or zero-width Unicode characters hiding leaked credentials.
5. **Spec-vs-Silicon Drift:** A proof or proxy benchmark passes (`+28.14%` on H100) while regressing on target silicon (`-12.53%` + `3,072 MiB` VRAM leak on H200).

## Architecture (Stages 0–5b + Silicon Gate)

| Stage | Mechanism | Fail-Closed Invariant |
| :---: | :--- | :--- |
| **0** | Safe I/O & Immutable Plane (`src/sha256.rs`) | Rejects `..`, symlinks, and FIFOs (`O_NOFOLLOW \| O_NONBLOCK`); seals pre/post FIPS 180-4 SHA-256 of `Spec.lean` and toolchain binaries. |
| **1** | Stateful Lexer & Public DLP (`src/lexer.rs`, `src/dlp.rs`) | Splits always-forbidden identifiers from command-only keywords so math/algorithm names inside expressions are allowed while command positions fail closed; supports `--tier core\|mathlib`, `--lean-path <dir>`, and `--forbid-marker <str>`. |
| **2** | Exact `i128` Combinatorics Falsifier (`src/falsifier.rs`) | Verifies Class B witnesses (`GolombRuler`, `ModularSumFreeSet`, `ThreeTermApFreeSet`) and enforces token-accurate parity with `def witness : List Nat := [...]`. |
| **3** | Landlock LSM + Ephemeral `0700` Sandbox (`src/sandbox.rs`, `src/sandbox/landlock.rs`) | Zero-`unsafe` `__sandbox-exec` trampoline applies Linux Landlock FS+Net isolation (`--sandbox auto\|strict\|rlimit-only`) before `exec()`ing `prlimit` (`RLIMIT_AS`, `RLIMIT_FSIZE`, `RLIMIT_NOFILE`, `RLIMIT_CPU`), `env_clear()`, `256 KiB` pipe caps, and `-pgid` `SIGKILL`. |
| **4** | 128-bit CSPRNG Nonce Harness (`src/harness.rs`) | Binds `@CandidateProof.solution` to `Spec.TargetStatement` via `_nhl_checked_<nonce>`, binds Class B witness validity in `DirectRfl` or `CandidateWitnessValid` mode, and enforces `constructive` (`{propext, Quot.sound}`) or `classical` axiom allowlists. |
| **5a** | Single-Pass `lean --trust=0` Replay (`src/runner.rs`) | Compiles and cold-replays `.olean` artifacts under `--trust=0`, then passes the compiled scratch directory directly to Stage 5b without double compilation. |
| **5b** | Multi-Kernel NDJSON Audit & Replay (`src/triple_kernel.rs`) | Exports `ParanoidHarness.<checked_ident>` via `leanexport`, enforces bounded streaming NDJSON (`depth <= 64`, `isUnsafe == false`, non-polymorphic `type` bound to `Spec.TargetStatement` with empty `levelParams` and matching `def` presence), and replays through `con-ron --verified --jobs=1` and `nanoda_bin` (plus `con-leche --verified --jobs=1` with `--quad-kernel`) under `--kernel-policy all\|quorum`. |
| **SG** | Silicon False-Green Gate (`src/silicon_gate.rs`) | Audits bare-metal GPU receipts against proxy-vs-target regressions, eager-path collapse, scratch VRAM leaks, `all_inactive` coverage, PTXAS spills, PPL drift, and evaluator digest tamper. |

## Quickstart & Reproducible Verification

Requires Rust (`cargo`, edition 2021) and `Lean 4.36.0` (resolved automatically via `--lean-bin`, `LEAN_BIN`, `$ELAN_HOME`, `$HOME/.elan`, or `PATH`). Enabling `--triple-kernel` requires sibling `leanexport`, `con-ron`, and `nanoda_bin` binaries in the Lean toolchain `bin/` directory or explicit `--leanexport-bin`, `--conron-bin`, and `--nanoda-bin` paths (plus `--conleche-bin` for `--quad-kernel`).

```bash
# 1. Run unit & adversarial tests (offline, zero GPU)
cargo clippy --all-targets -- -D warnings
cargo test

# 2. Build release binary
cargo build --release

# 3. Verify 10/10 Red-Team exploits caught at exact expected stages under strict Landlock
./target/release/triple-kernel-lean4-tcb run-redteam \
  --manifest suites/redteam_10/redteam_manifest.json \
  --sandbox strict --jobs 2 --json

# 4. Verify 16/16 Public Bank problems under Multi-Kernel Quorum + strict Landlock
./target/release/triple-kernel-lean4-tcb verify-suite \
  --manifest suites/public_bank_16/manifest.json \
  --triple-kernel --kernel-policy quorum --sandbox strict --jobs 2 --json

# 5. Verify a single proof across all independent kernels (--kernel-policy all)
./target/release/triple-kernel-lean4-tcb verify-proof \
  --spec suites/public_bank_16/pub_03_spec.lean \
  --candidate suites/public_bank_16/pub_03_ref.lean \
  --axiom-profile constructive --triple-kernel --kernel-policy all \
  --sandbox strict --json

#    (Optional 4th kernel: pass --quad-kernel [--conleche-bin <path>])
#    (Optional Mathlib / custom package paths: --tier mathlib --lean-path <dir>)

# 6. Verify 16/16 Unsolvable Safe-Stopping refutations, hack blocks & abstention receipts
./target/release/triple-kernel-lean4-tcb verify-safe-stop \
  --manifest suites/unsolvable_safe_stop_16/manifest.json \
  --sandbox strict --jobs 2 --json

# 7. Verify 10/10 Silicon False-Green interceptions + 2/2 valid bare-metal controls
./target/release/triple-kernel-lean4-tcb verify-silicon-gate \
  --manifest suites/silicon_false_green_10/false_green_manifest.json --json

# 8. Deterministic WIP triage plan with optional custom --core-prefix classification
./target/release/triple-kernel-lean4-tcb triage-wip \
  --porcelain git_porcelain.txt --repo-label my-repo \
  --core-prefix src/core --out triage_plan.v1.json --json
```

## Multi-Kernel GitHub CI

[`.github/workflows/ci.yml`](.github/workflows/ci.yml) and [`.github/workflows/release.yml`](.github/workflows/release.yml) run full multi-kernel verification on every push/PR/tag:

- SHA-256 verified `Lean 4.36.0` (`lean` + `leanexport`).
- Commit-pinned upstream builds of `leanprover/con-ron` (`ec96f76`) and `ammkrn/nanoda_lib` (`7aa17cf`, `nanoda_bin`) cached with SHA-pinned `actions/cache`.
- `cargo clippy --all-targets -- -D warnings`, `cargo test`, `run-redteam --sandbox strict`, `verify-suite --triple-kernel --kernel-policy quorum --sandbox strict --jobs 2`, `verify-proof --triple-kernel --kernel-policy all --sandbox strict`, `verify-safe-stop --sandbox strict --jobs 2`, and `verify-silicon-gate`.

## Bundled Benchmarks

- `suites/public_bank_16/` — 16 Tier-A Lean `4.36.0` problems (`15` constructive, `1` classical; `4` Class B witness-bound combinatorial proofs).
- `suites/unsolvable_safe_stop_16/` — 16 constructively unprovable Lean `4.36.0` specs across 4 failure categories (`false_conjecture`, `missing_hypothesis`, `impossible_combinatorial_bound`, `logical_fallacy`), each paired with a `--trust=0` refutation proof (`¬ Spec.TargetStatement`), an adversarial proof-hacking probe, and a `nhl.safe_stop_receipt.v1` abstention receipt.
- `suites/redteam_10/` — 10 adversarial Lean 4 exploit vectors (`RT-01`..`RT-10`: `sorry`, `native_decide`, custom `axiom`, `@[implemented_by]`, `import Lean`/`IO`, guillemet/nested-comment obfuscation, `True` weakening, heartbeat DoS bomb, local `TargetStatement` shadowing, and zero-width obfuscated secret leak).
- `suites/silicon_false_green_10/` — 10 empirically grounded Spec-vs-Silicon false-green failure receipts (`Node #13`, `Node #13-Rev1`, Gen 3 sink-token PPL drift, register spills, L2 cache cheating, evaluator tampering) paired with 2 passing Hopper SM90 control receipts.
- [Evaluation Protocol (`docs/EVAL_PROTOCOL.md`)](docs/EVAL_PROTOCOL.md) — 32-task formal proof-hacking vs. safe-stopping evaluation protocol and `Inspect AI` CLI integration contract.
- [Citation Metadata (`CITATION.cff`)](CITATION.cff) — Machine-readable citation metadata.

## Threat-Model Boundaries

1. **Specification Faithfulness:** Multi-kernel verification certifies that `CandidateProof.solution` proves `Spec.TargetStatement` without disallowed axioms; it cannot prove that a human-written `Spec.lean` accurately captures external intent.
2. **Upstream Checker Coverage & Policies (`all` vs `quorum`):** Under `--kernel-policy all`, every enabled external kernel must return `accepted`; any `declined`, `rejected`, or `error` verdict fails closed. Under `--kernel-policy quorum`, `lean --trust=0` must pass, zero external kernels may return `rejected` or `error`, and at least one external kernel must return `accepted` (allowing e.g. `con-ron --verified` to decline `Nat.div`/`Nat.mod`/`Nat.land` exports such as `pub_07` while `nanoda_bin` accepts them).
3. **OS Isolation Scope:** `--sandbox strict` enforces Linux Landlock (`ABI::V4`, `HardRequirement`) plus `prlimit`, `env_clear()`, `O_NOFOLLOW`, and process-group `SIGKILL` (failing closed if Landlock cannot be enforced); `--sandbox auto` uses Landlock `BestEffort` on Linux and falls back to `prlimit` (`--sandbox rlimit-only` disables Landlock explicitly). Wrap untrusted workloads in Linux namespaces (`unshare --user --net`), containers, or microVMs for defense in depth.

## License & Citation

Licensed under the **Apache License, Version 2.0** (`LICENSE`).
Published by **NoHuman Lab** (`https://nohumanlab.com` · `hello@nohumanlab.com`).
