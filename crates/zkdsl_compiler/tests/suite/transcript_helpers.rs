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

/// One duplex step: `rate` is added to the first lanes. Returns the challenge, the output's first two lanes.
fn duplex(state: &mut [u64; STATE_LANES], rate: &[u64]) -> F128 {
    for (lane, word) in state.iter_mut().zip(rate) {
        *lane ^= word;
    }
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

/// The duplex step into a heap run: the digest and the token are both copied back, so the challenge read off the heap
/// is the native one and no read is left unconstrained.
#[test]
fn duplex_step_into_the_heap_writes_the_digest() {
    let seed: [u64; 4] = std::array::from_fn(|i| 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(i as u64 + 1));
    let mut state = [0u64; STATE_LANES];
    state[..4].copy_from_slice(&seed);
    keccak_f(&mut state);
    let src = SRC
        .replace("    sp = StackBuf(3)\n", "    sp = HeapBuf(3)\n")
        .replace("[0, 0], sp, state=seed)", "[0, 0], sp[0:3], state=seed)")
        .replace("challenge_from_state(sp)", "sp[1]")
        .replace("state=sp)", "state=sp[0:3])")
        .replace("X_LIT", &f128_literal(F128::new(5, 6)))
        .replace("SEED_0", &f128_literal(F128::new(seed[0], seed[1])))
        .replace("SEED_1", &f128_literal(F128::new(seed[2], seed[3])));
    assert!(src.contains("HeapBuf") && src.contains("sp[1]\n"));
    let first = duplex(&mut state, &[5, 6, 0, 1]);
    let second = duplex(&mut state, &[]);

    let program = compile(&parse(&src).expect("parse"));
    let run = execute(&program, &[], [first, second]).expect("the heap step is the native duplex");
    assert!(run.unconstrained_reads.is_empty(), "{:?}", run.unconstrained_reads);
    assert!(execute(&program, &[], [first + F128::ONE, second]).is_err());
}
