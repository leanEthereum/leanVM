//! The recursion guest's Fiat-Shamir step, written as it is there: a sponge started by a bare permutation
//! (`keccak_cells(.., final=0)`), a scalar packed into the rate, a `keccak(.., state=)` duplex step continuing the
//! state through its token, and a challenge read off the output, against the duplex sponge of
//! `fiat_shamir_prover::FiatShamirState`.

use crate::common::compile;
use crate::common::f128_literal;
use lean_vm_core::cpu::execute;
use primitives::field::F128;
use primitives::hash::{STATE_LANES, keccak_f};
use zkdsl_compiler::parse;

const SRC: &str = r#"
from snark_lib import *

Y = 18446744073709551616

@inline
def challenge_from_state(state):
    return state[0]

@inline
def fs_pack(rate, k: Const, x, tag):
    rate[2 * k] = x
    rate[2 * k + 1] = Y * tag
    return

def main():
    seed = StackBuf(3)
    keccak_cells([SEED_0, SEED_1, 0, 0], seed, final=0)
    rate = StackBuf(2)
    fs_pack(rate, 0, X_LIT, 1)
    sp = StackBuf(3)
    keccak(rate[0:2], [0, 0], sp, state=seed)
    first = challenge_from_state(sp)
    nxt = StackBuf(3)
    keccak([0, 0], [0, 0], nxt, state=sp)
    second = challenge_from_state(nxt)
    p = GEN ** 0
    p[1] = first
    p[GEN] = second
    return
"#;

/// One overwrite-mode duplex step: lanes `0..16` are `rate` then zeros, lanes `16..25`
/// carry over. Returns the challenge, the output's first two lanes.
fn duplex(state: &mut [u64; STATE_LANES], rate: &[u64]) -> F128 {
    state[..16].fill(0);
    state[..rate.len()].copy_from_slice(rate);
    keccak_f(state);
    F128::new(state[0], state[1])
}

#[test]
fn guest_transcript_step_matches_the_native_duplex() {
    // The sponge's first permutation takes the seed's four lanes, from the zero state.
    let seed: [u64; 4] = std::array::from_fn(|i| 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(i as u64 + 1));
    let mut state = [0u64; STATE_LANES];
    state[..4].copy_from_slice(&seed);
    keccak_f(&mut state);
    // A scalar rides its four lanes as `[c0, c1, 0, tag]`.
    let src = SRC
        .replace("X_LIT", &f128_literal(F128::new(5, 6)))
        .replace("SEED_0", &f128_literal(F128::new(seed[0], seed[1])))
        .replace("SEED_1", &f128_literal(F128::new(seed[2], seed[3])));
    let first = duplex(&mut state, &[5, 6, 0, 1]);
    let second = duplex(&mut state, &[]);

    let program = compile(&parse(&src).expect("parse"));
    execute(&program, &[], [first, second]).expect("the guest's step is the native duplex");
    let wrong = second + F128::ONE;
    assert!(execute(&program, &[], [first, wrong]).is_err());
}
