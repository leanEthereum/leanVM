//! `hint_log2_ceil(bits, nbits, floor)`: computed advice returning
//! `g^max(log2_ceil(v), floor)`, where `v` is the integer the `bits` buffer
//! decodes to. The prover fills it at witness-generation (the runtime has `v`
//! concretely); it is unconstrained on its own: `log2_ceil` re-verifies it -
//! so this test checks only that the advice computes the right value.

use crate::common::compile;
use lean_vm_core::cpu::{prove, verify};
use primitives::field::{F64, F128, g_pow};
use zkdsl_compiler::parse;

fn log2_ceil_of(v: u128) -> usize {
    if v <= 1 {
        0
    } else {
        (128 - (v - 1).leading_zeros()) as usize
    }
}

/// The advice is `g^max(log2_ceil(v), floor)`, without a floor and with one that lifts small values.
#[test]
fn log2_ceil_advice_computes_the_floored_log() {
    for (floor, values) in [(0, &[1u128, 2, 3, 4, 5, 7, 8, 200][..]), (5, &[2, 4, 64, 200])] {
        let src = format!(
            "\
def main():
    bits = HeapBuf(GEN ** 8)
    hint_witness(bits[0:8], \"bits\")
    g_mu = hint_log2_ceil(bits, 8, {floor})
    p = 1
    p[1] = g_mu
    p[GEN] = 1
    return
"
        );
        let program = compile(&parse(&src).expect("parse"));
        for &v in values {
            let bits: Vec<F128> = (0..8).map(|j| F128::from(F64(((v >> j) & 1) as u64))).collect();
            let witness = [("bits".to_string(), vec![bits])];
            let want = [F128::from(g_pow(log2_ceil_of(v).max(floor))), F128::from(F64::ONE)];
            let (proof, _) = prove(&program, &witness, want, lean_vm_core::pcs::TEST_LOG_INV_RATE).unwrap();
            verify(&program, &want, &proof).unwrap_or_else(|_| panic!("v={v}, floor={floor}: the advice must verify"));
        }
    }
}
