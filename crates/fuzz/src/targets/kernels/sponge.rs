//! The Fiat-Shamir duplex: a random script of scalars, roots, challenges and grinds sent by `ProverState`, replayed by
//! a duplex written here from `fiat_shamir_prover`'s module docs and read back by `verifier::Transcript`. Every
//! challenge agrees, every grind passes and takes the smallest nonce, serial (below 10 bits) or pooled; the
//! smallest by the reference, searched from zero.

use super::all;
use crate::{Ctx, Finding, Outcome, Source};
use fiat_shamir_prover::ProverState;
use verifier::{Digest, E, Transcript};

/// The duplex as the module docs state it: scalar `i` of the four waiting overwrites lanes `4i..4i + 4` with its limbs
/// and a tag, a permutation zeroes the rate after it, a challenge is `lane_0 + lane_3, lane_1 + lane_3, lane_2`.
#[derive(Clone)]
struct Duplex {
    state: [u64; 25],
    pending: usize,
    ground: Option<[u64; 3]>,
}

const OBSERVE: u64 = 1;
const NONCE: u64 = 4;

impl Duplex {
    fn new(iv: [u64; 4], public_input: [u64; 4]) -> Self {
        let mut state = [0; 25];
        state[..4].copy_from_slice(&iv);
        state[4..8].copy_from_slice(&public_input);
        let mut d = Self {
            state,
            pending: 0,
            ground: None,
        };
        d.duplex();
        d
    }

    fn duplex(&mut self) -> [u64; 3] {
        keccak256::keccak_f(&mut self.state);
        let s = self.state;
        self.state[..16].fill(0);
        self.pending = 0;
        [s[0] ^ s[3], s[1] ^ s[3], s[2]]
    }

    fn absorb(&mut self, x: [u64; 3], tag: u64) {
        if self.pending == 4 {
            self.duplex();
        }
        let i = 4 * self.pending;
        self.state[i..i + 4].copy_from_slice(&[x[0], x[1], x[2], tag]);
        self.pending += 1;
    }

    fn sample(&mut self) -> [u64; 3] {
        self.ground.take().unwrap_or_else(|| self.duplex())
    }

    /// Whether `nonce` leaves the low `bits` bits of its permutation's fourth lane zero.
    fn passes(&self, nonce: u64, bits: u32) -> bool {
        let mut probe = self.clone();
        probe.absorb([nonce, 0, 0], NONCE);
        keccak256::keccak_f(&mut probe.state);
        probe.state[3] & ((1 << bits) - 1) == 0
    }

    fn bind(&mut self, nonce: u64) {
        self.absorb([nonce, 0, 0], NONCE);
        self.ground = Some(self.duplex());
    }
}

/// One step of the script, as the verifier reads it.
enum Step {
    Scalar,
    Root,
    Sample([u64; 3]),
    Grind(u32),
}

/// A grind's window: zero, serial, around the switch to the pool, or pooled.
fn bits(src: &mut Source) -> u32 {
    match src.below(8) {
        0 => 0,
        1 | 2 => src.range(1, 9) as u32,
        3..=5 => src.range(9, 13) as u32,
        6 => src.range(14, 17) as u32,
        _ => src.range(17, 18) as u32,
    }
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let (iv, public_input): ([u8; 32], [u8; 32]) = (src.array(), src.array());
    let (iv, public_input) = (Digest(iv), Digest(public_input));
    let mut ps = ProverState::new(iv.words(), public_input.words());
    let mut want = Duplex::new(iv.words(), public_input.words());
    let (mut script, mut nonces, mut at) = (Vec::new(), Vec::new(), 0);
    for _ in 0..src.range(1, 24) {
        match src.below(5) {
            0 | 1 => {
                let x = src.f192();
                ps.add_scalar(x);
                want.absorb(x.to_limbs(), OBSERVE);
                script.push(Step::Scalar);
                at += 24;
            }
            2 => {
                let root: [u8; 32] = src.array();
                ps.add_root(&root);
                let (lo, hi) = Digest(root).halves();
                [lo, hi].iter().for_each(|h| want.absorb([h.c0, h.c1, h.c2], OBSERVE));
                script.push(Step::Root);
                at += 32;
            }
            3 => sample(&mut ps, &mut want, &mut script)?,
            _ => {
                let bits = bits(src);
                ctx.note(format!("grind {}", if bits < 10 { "serial" } else { "pooled" }));
                ps.grind(bits)
                    .map_err(|e| Finding::high("ProverState::grind failed", format!("{e} at {bits} bits")))?;
                if bits > 0 {
                    let n = (0..).find(|&m| want.passes(m, bits)).expect("a nonce passes");
                    want.bind(n);
                    nonces.push((at, n, bits));
                    at += 24;
                }
                script.push(Step::Grind(bits));
                // A grind is followed by a challenge.
                sample(&mut ps, &mut want, &mut script)?;
            }
        }
    }
    let proof = ps.into_proof();
    for &(at, n, bits) in &nonces {
        let got = &proof[at..at + 24];
        all(
            &[("ProverState::grind's smallest nonce", got == E::new(n, 0, 0).to_bytes())],
            || format!("{got:02x?} at {bits} bits, want {n}"),
        )?;
    }
    read_back(&proof, iv, public_input, &script)
}

/// A challenge, the prover's against the reference.
fn sample(ps: &mut ProverState, want: &mut Duplex, script: &mut Vec<Step>) -> Outcome {
    let (got, w) = (ps.sample().to_limbs(), want.sample());
    script.push(Step::Sample(w));
    all(&[("ProverState::sample", got == w)], || {
        format!("challenge {} of the script", script.len())
    })
}

/// The verifier reads the script back: the same challenges, every grind passes, nothing left over.
fn read_back(proof: &[u8], iv: Digest, public_input: Digest, script: &[Step]) -> Outcome {
    let mut t = Transcript::new(proof, iv, public_input, true);
    for (i, step) in script.iter().enumerate() {
        let ok = match step {
            Step::Scalar => t.next_scalar().is_ok(),
            Step::Root => t.next_digest().is_ok(),
            Step::Sample(w) => {
                let got: E = t.sample();
                [got.c0, got.c1, got.c2] == *w
            }
            Step::Grind(bits) => t.grind_check(*bits).is_ok(),
        };
        all(&[("verifier::Transcript reading ProverState", ok)], || {
            format!("step {i} of {}", script.len())
        })?;
    }
    all(&[("verifier::Transcript::finish", t.finish().is_ok())], || {
        format!("{} bytes", proof.len())
    })
}
