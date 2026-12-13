//! The recursion guest's Fiat-Shamir step, written as it is there: a sponge started by a bare permutation
//! (`keccak_cells(.., final=0)`), a scalar packed into the rate as its three limbs and a tag, a `keccak(.., state=)`
//! overwrite duplex step, and a challenge read off the output's first two cells, against the duplex sponge of
//! `fiat_shamir_prover::FiatShamirState`.

use crate::common::compile;
use crate::common::word_literal;
use fiat_shamir_prover::FiatShamirState;
use lean_vm_core::cpu::execute;
use primitives::field::F192;
use zkdsl_compiler::parse;

const SRC: &str = r#"
from snark_lib import *

Y = 18446744073709551616
Y2 = 340282366920938463463374607431768211456

@inline
def challenge(c0, c1):
    # The output's first two cells as words: the sum of lane i times y^i for i < 4.
    return c0 + Y2 * c1

@inline
def fs_pack(rate, k: Const, x, tag):
    # Lanes 4k..4k+4: x's three limbs, then the tag.
    limbs = StackBuf(3)
    hint_limbs(limbs, x)
    assert_in_k(limbs[0], limbs[1])
    assert_in_k(limbs[2], tag)
    rate[2 * k] = limbs[0] + Y * limbs[1]
    rate[2 * k + 1] = limbs[2] + Y * tag
    assert x == rate[2 * k] + Y2 * limbs[2]
    return

def main():
    seed = StackBuf(13)
    keccak_cells([SEED_0, SEED_1, 0, 0], seed, final=0)
    rate = StackBuf(2)
    fs_pack(rate, 0, X_LIT, 1)
    sp = StackBuf(13)
    keccak(rate[0:2], [0, 0], sp, state=seed)
    first = challenge(sp[0], sp[1])
    nxt = StackBuf(13)
    keccak([0, 0], [0, 0], nxt, state=sp)
    second = challenge(nxt[0], nxt[1])
    p = GEN ** 0
    p[1] = first
    p[GEN] = second
    return
"#;

/// `SRC` with its seed and scalar filled in, and the two challenges the prover's transcript draws: seeded by the four
/// seed lanes (`FiatShamirState::new`, its public input zero), then one sample after observing the scalar `5 + 6y + 7y^2`,
/// then one with nothing waiting.
fn seeded(src: &str) -> (String, [F192; 2]) {
    let seed: [u64; 4] = std::array::from_fn(|i| 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(i as u64 + 1));
    let x = F192::new(5, 6, 7);
    let mut fs = FiatShamirState::<F192>::new(seed, [0; 4]);
    fs.observe(x);
    let challenges = [fs.sample(), fs.sample()];
    let src = src
        .replace("X_LIT", &word_literal(x))
        .replace("SEED_0", &word_literal(F192::new(seed[0], seed[1], 0)))
        .replace("SEED_1", &word_literal(F192::new(seed[2], seed[3], 0)));
    (src, challenges)
}

#[test]
fn guest_transcript_step_matches_the_prover_transcript() {
    let (src, [first, second]) = seeded(SRC);
    let program = compile(&parse(&src).expect("parse"));
    execute(&program, &[], [first, second]).expect("the guest's step is the prover's transcript");
    let wrong = second + F192::ONE;
    assert!(execute(&program, &[], [first, wrong]).is_err());
}

/// The duplex step into a heap run, continued through a heap slice and through the bare pointer: the state is copied
/// back whole, so the challenge read off the heap is the transcript's and no read is left unconstrained.
#[test]
fn duplex_step_through_the_heap() {
    for state in ["sp[0:13]", "sp"] {
        let (src, [first, second]) = seeded(
            &SRC.replace("    sp = StackBuf(13)\n", "    sp = HeapBuf(13)\n")
                .replace("[0, 0], sp, state=seed)", "[0, 0], sp[0:13], state=seed)")
                .replace("challenge(sp[0], sp[1])", "challenge(sp[1], sp[GEN])")
                .replace("state=sp)", &format!("state={state})")),
        );
        assert!(src.contains("HeapBuf") && src.contains("challenge(sp[1], sp[GEN])"));

        let program = compile(&parse(&src).expect("parse"));
        let run = execute(&program, &[], [first, second]).expect("the heap step is the prover's transcript");
        assert!(run.unconstrained_reads.is_empty(), "{:?}", run.unconstrained_reads);
        assert!(execute(&program, &[], [first + F192::ONE, second]).is_err());
    }
}
