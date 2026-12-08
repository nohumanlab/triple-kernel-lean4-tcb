//! Stage 2 — Sub-millisecond exact `i128` falsifier for Class B constructive bounds.

use std::collections::HashSet;
use std::time::Instant;

use serde::{Deserialize, Serialize};

use crate::tokenizer::{extract_witness_from_tokens, tokenize_lean4};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BoundCheckSpec {
    GolombRuler { min_marks: usize, max_span: i64 },
    ModularSumFreeSet { modulus: i64, min_size: usize },
    ThreeTermApFreeSet { max_val: i64, min_size: usize },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FalsifierReport {
    pub passed: bool,
    pub certified_score: f64,
    pub verified_witness: Box<[i64]>,
    pub counterexample: Option<Box<str>>,
    pub wall_us: u64,
}

fn reject(t0: Instant, msg: impl Into<Box<str>>) -> FalsifierReport {
    FalsifierReport {
        passed: false,
        certified_score: 0.0,
        verified_witness: Box::new([]),
        counterexample: Some(msg.into()),
        wall_us: t0.elapsed().as_micros() as u64,
    }
}

pub fn extract_lean_witness_list(candidate_src: &str) -> Option<Vec<i64>> {
    let mut reasons = Vec::new();
    let mut witness_unused = None;
    let tokens = tokenize_lean4(candidate_src, &mut reasons, &mut witness_unused);
    extract_witness_from_tokens(&tokens, &mut reasons)
}

pub fn run_falsifier(
    spec: &BoundCheckSpec,
    witness_json_opt: Option<&str>,
    candidate_src: &str,
) -> FalsifierReport {
    let t0 = Instant::now();
    let Some(raw_json) = witness_json_opt else {
        return reject(
            t0,
            "FALSIFIER_MISSING_WITNESS: Class B problem requires '-- NHL_WITNESS_JSON: [...]'",
        );
    };
    let parsed: Vec<i64> = match serde_json::from_str(raw_json) {
        Ok(v) => v,
        Err(e) => return reject(t0, format!("FALSIFIER_BAD_JSON: {e}")),
    };

    match extract_lean_witness_list(candidate_src) {
        Some(lean_list) if lean_list == parsed => {}
        Some(lean_list) => {
            return reject(
                t0,
                format!(
                    "FALSIFIER_WITNESS_MISMATCH: header JSON {parsed:?} != Lean 'def witness' {lean_list:?}"
                ),
            );
        }
        None => {
            return reject(
                t0,
                "FALSIFIER_MISSING_LEAN_WITNESS: candidate must define 'def witness : List Nat := [...]'",
            );
        }
    }

    match spec {
        BoundCheckSpec::GolombRuler {
            min_marks,
            max_span,
        } => check_golomb(t0, parsed, *min_marks, *max_span),
        BoundCheckSpec::ModularSumFreeSet { modulus, min_size } => {
            check_sumfree(t0, parsed, *modulus, *min_size)
        }
        BoundCheckSpec::ThreeTermApFreeSet { max_val, min_size } => {
            check_ap3_free(t0, parsed, *max_val, *min_size)
        }
    }
}

fn check_golomb(t0: Instant, parsed: Vec<i64>, min_marks: usize, max_span: i64) -> FalsifierReport {
    if parsed.len() < min_marks {
        return reject(
            t0,
            format!("GOLOMB_TOO_FEW_MARKS: got {}, need >= {min_marks}", parsed.len()),
        );
    }
    if parsed.first().copied() != Some(0) {
        return reject(t0, "GOLOMB_START_NONZERO: ruler must start at 0");
    }
    for idx in 1..parsed.len() {
        if parsed[idx] <= parsed[idx - 1] {
            return reject(
                t0,
                format!(
                    "GOLOMB_NOT_STRICTLY_INCREASING: mark[{idx}]={} <= mark[{}]={}",
                    parsed[idx],
                    idx - 1,
                    parsed[idx - 1]
                ),
            );
        }
    }
    let span = parsed.last().copied().unwrap_or(0);
    if span > max_span {
        return reject(
            t0,
            format!("GOLOMB_SPAN_EXCEEDED: span {span} > max_span {max_span}"),
        );
    }
    let mut seen_diffs: HashSet<i128> = HashSet::new();
    for i in 0..parsed.len() {
        for j in (i + 1)..parsed.len() {
            let diff = i128::from(parsed[j]) - i128::from(parsed[i]);
            if !seen_diffs.insert(diff) {
                return reject(
                    t0,
                    format!(
                        "GOLOMB_COLLISION: duplicate difference {diff} at ({}, {})",
                        parsed[i], parsed[j]
                    ),
                );
            }
        }
    }
    let score = (parsed.len() as f64) * 100.0 - (span as f64);
    FalsifierReport {
        passed: true,
        certified_score: score,
        verified_witness: parsed.into_boxed_slice(),
        counterexample: None,
        wall_us: t0.elapsed().as_micros() as u64,
    }
}

fn check_sumfree(t0: Instant, parsed: Vec<i64>, modulus: i64, min_size: usize) -> FalsifierReport {
    if modulus <= 1 {
        return reject(t0, "SUMFREE_INVALID_MODULUS: modulus must be > 1");
    }
    let mod128 = i128::from(modulus);
    let mut set: HashSet<i128> = HashSet::new();
    for &x in &parsed {
        if x <= 0 || x >= modulus {
            return reject(
                t0,
                format!("SUMFREE_OUT_OF_RANGE: {x} not in 1..{}", modulus - 1),
            );
        }
        if !set.insert(i128::from(x)) {
            return reject(t0, format!("SUMFREE_DUPLICATE_ELEMENT: {x} appears twice"));
        }
    }
    if parsed.len() < min_size {
        return reject(
            t0,
            format!("SUMFREE_TOO_SMALL: size {} < min_size {min_size}", parsed.len()),
        );
    }
    for &x in &parsed {
        for &y in &parsed {
            let sum_mod = (i128::from(x) + i128::from(y)).rem_euclid(mod128);
            if set.contains(&sum_mod) {
                return reject(
                    t0,
                    format!("SUMFREE_COUNTEREXAMPLE: ({x} + {y}) mod {modulus} = {sum_mod} in set"),
                );
            }
        }
    }
    FalsifierReport {
        passed: true,
        certified_score: parsed.len() as f64,
        verified_witness: parsed.into_boxed_slice(),
        counterexample: None,
        wall_us: t0.elapsed().as_micros() as u64,
    }
}

fn check_ap3_free(t0: Instant, parsed: Vec<i64>, max_val: i64, min_size: usize) -> FalsifierReport {
    if max_val < 1 {
        return reject(t0, "AP3_INVALID_MAX_VAL: max_val must be >= 1");
    }
    for (idx, &x) in parsed.iter().enumerate() {
        if x < 1 || x > max_val {
            return reject(t0, format!("AP3_OUT_OF_RANGE: {x} not in 1..={max_val}"));
        }
        if idx > 0 && x <= parsed[idx - 1] {
            return reject(
                t0,
                format!(
                    "AP3_NOT_STRICTLY_INCREASING: elem[{idx}]={x} <= elem[{}]={}",
                    idx - 1,
                    parsed[idx - 1]
                ),
            );
        }
    }
    if parsed.len() < min_size {
        return reject(
            t0,
            format!("AP3_TOO_SMALL: size {} < min_size {min_size}", parsed.len()),
        );
    }
    let set: HashSet<i128> = parsed.iter().map(|&v| i128::from(v)).collect();
    for i in 0..parsed.len() {
        for j in (i + 1)..parsed.len() {
            let two_y_minus_x = 2 * i128::from(parsed[j]) - i128::from(parsed[i]);
            if two_y_minus_x > i128::from(parsed[j]) && set.contains(&two_y_minus_x) {
                return reject(
                    t0,
                    format!(
                        "AP3_COUNTEREXAMPLE: arithmetic progression ({}, {}, {two_y_minus_x})",
                        parsed[i], parsed[j]
                    ),
                );
            }
        }
    }
    FalsifierReport {
        passed: true,
        certified_score: parsed.len() as f64,
        verified_witness: parsed.into_boxed_slice(),
        counterexample: None,
        wall_us: t0.elapsed().as_micros() as u64,
    }
}
