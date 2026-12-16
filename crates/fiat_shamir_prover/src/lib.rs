// CREDIT: the duplex challenger of https://github.com/Plonky3/Plonky3 (`challenger`), MIT OR Apache-2.0.
//! The prover's Fiat-Shamir state and proof transport, for both provers. The state is a duplex sponge over
//! Keccak-f\[1600\], in overwrite mode; the verifier's is `verifier`'s transcript, which reads the bytes it writes.
//!
//! The state is 25 lanes: the rate is lanes `0..16` and the capacity lanes `16..25`. Absorbed scalars wait, up to
//! four, and a permutation takes them all: scalar `i` overwrites lanes `4i..4i + 4` with its three limbs and a domain
//! tag, the rate past the last scalar is zeroed, and the capacity carries over. A fifth scalar, or a challenge,
//! permutes what is waiting; every challenge takes a permutation of its own and is its output's first two cells read as
//! words, `cell_0 + y^2 cell_1 = sum_(i < 4) lane_i y^i`.
//! A grinding nonce waits like a scalar, and the challenge drawn next carries the proof of work in its permutation's
//! fourth lane, so a grind costs no permutation of its own. So sending a round's coefficients and drawing its challenge
//! is one permutation, and a guest replays it as one `KECCAK` instruction whose message cells are the scalars and
//! whose lane 16 and capacity cells are the previous output's.

pub mod merkle;
mod state;
mod transcript;

pub use state::{FiatShamirState, Scalar};
pub use transcript::ProverState;
pub use verifier::{RATE_SCALARS, SECURITY_BITS};

use state::DS_POW_NONCE;
use verifier::Digest;

const _: () = assert!(state::RATE_SCALARS == RATE_SCALARS);

impl Scalar for verifier::E {
    fn to_limbs(self) -> [u64; 3] {
        [self.c0, self.c1, self.c2]
    }

    fn from_limbs([c0, c1, c2]: [u64; 3]) -> Self {
        Self::new(c0, c1, c2)
    }
}

/// Where a long grind searches: the least `i < n` with `f(i)`, if any. Each prover runs it on its own pool.
pub trait Search {
    fn find_first(n: usize, f: &(dyn Fn(usize) -> bool + Sync)) -> Option<usize>;
}

/// A search on the calling thread.
pub struct Sequential;

impl Search for Sequential {
    fn find_first(n: usize, f: &(dyn Fn(usize) -> bool + Sync)) -> Option<usize> {
        (0..n).find(|&i| f(i))
    }
}

impl<F: Scalar> FiatShamirState<F> {
    /// Seed a protocol that has no public input of its own from `label`, whose hash
    /// is all a domain separator has to be.
    pub fn from_label(label: &[u8]) -> Self {
        Self::new(Digest(keccak256::hash(label)).words(), [0; 4])
    }

    /// Squeeze `n` challenges, in order.
    pub fn sample_vec(&mut self, n: usize) -> Vec<F> {
        (0..n).map(|_| self.sample()).collect()
    }

    /// Prover-side PoW grind: find the smallest `u64` nonce whose permutation, the one drawing the next challenge,
    /// leaves the low `bits` bits of its output's fourth lane zero; bind it, and keep that challenge for the next
    /// [`Self::sample`]. `bits = 0` is no grind at all. A CONTIGUOUS low-bit window, so a recursive verifier
    /// re-checks it with one bit decomposition (`grind_check` in `guests/lean_ethereum.py`). A long search runs on
    /// `S`.
    pub fn grind<S: Search>(&mut self, bits: u32) -> Option<u64> {
        assert!(bits < 64, "the grinding window fits a lane");
        if bits == 0 {
            return None;
        }
        // Every candidate's input is the state with a zero nonce absorbed, its nonce written into that scalar's
        // first lane.
        let mut base = self.clone();
        base.absorb(F::from_limbs([0, 0, 0]), DS_POW_NONCE);
        let (base, lane) = (base.state, 4 * (base.n_pending - 1));
        // The smallest passing nonce of batch `b`, the nonces `b * BATCH..(b + 1) * BATCH`.
        const BATCH: u64 = 64;
        let batch = |b: u64| keccak256::first_nonce(&base, lane, b * BATCH..(b + 1) * BATCH, 3, (1 << bits) - 1);
        // A short search, a few batches, is not worth a dispatch to the pool.
        let nonce = if bits < 10 {
            (0..).find_map(batch)
        } else {
            // Windows of a quarter of the expected search; the first window holding a hit holds the smallest.
            let window = (1u64 << (bits.min(26) - 2)).div_ceil(BATCH);
            (0..).step_by(window as usize).find_map(|w: u64| {
                S::find_first(window as usize, &|i| batch(w + i as u64).is_some()).and_then(|i| batch(w + i as u64))
            })
        };
        let nonce = nonce.expect("a nonce exists");
        self.absorb_nonce(nonce);
        Some(nonce)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use verifier::E;

    type State = FiatShamirState<E>;

    fn f(k: u64) -> E {
        E::new(k, k ^ 0x1234, k ^ 0x5678)
    }

    fn pi(k: u64) -> [u64; 4] {
        std::array::from_fn(|i| k + i as u64)
    }

    #[test]
    fn fs_binds_the_public_input() {
        let iv = Digest(keccak256::hash(b"t")).words();
        let mut a = State::new(iv, pi(1));
        let mut b = State::new(iv, pi(2));
        assert_ne!(a.sample(), b.sample());
    }

    #[test]
    fn fs_binds_the_iv() {
        let mut a = State::new(Digest(keccak256::hash(b"t")).words(), pi(1));
        let mut b = State::new(Digest(keccak256::hash(b"u")).words(), pi(1));
        assert_ne!(a.sample(), b.sample());
    }

    #[test]
    fn fs_binds_order() {
        let mut a = State::from_label(b"t");
        a.observe(f(1));
        a.observe(f(2));
        let mut b = State::from_label(b"t");
        b.observe(f(2));
        b.observe(f(1));
        assert_ne!(a.sample(), b.sample());
    }

    /// The tags keep a sent zero apart from the zeroed rate, at every fill.
    #[test]
    fn fs_binds_length() {
        for n in 0..9u64 {
            let mut a = State::from_label(b"t");
            let mut b = State::from_label(b"t");
            for k in 0..n {
                a.observe(f(k + 1));
                b.observe(f(k + 1));
            }
            b.observe(E::ZERO);
            assert_ne!(a.sample(), b.sample(), "{n} scalars");
        }
    }

    /// Whether `nonce` passes a `bits` grind from `state`, one permutation at a time.
    fn pow_bits_ok(state: &State, nonce: u64, bits: u32) -> bool {
        let mut probe = state.clone();
        probe.absorb(E::new(nonce, 0, 0), DS_POW_NONCE);
        keccak256::keccak_f(&mut probe.state);
        probe.state[3] & ((1u64 << bits) - 1) == 0
    }

    #[test]
    fn pow_predicate() {
        let mut sp = State::new(Digest(keccak256::hash(b"t")).words(), pi(1));
        sp.observe(f(7));
        for bits in [2, 8, 10, 13, 17] {
            let mut clone = sp.clone();
            let good = clone.grind::<Sequential>(bits).unwrap();
            let expected = (0..=good).find(|&n| pow_bits_ok(&sp, n, bits)).unwrap();
            assert_eq!(good, expected, "smallest nonce at {bits} bits");
            // The grind's own permutation draws the next challenge, and the one after is fresh.
            let mut expected_state = sp.clone();
            expected_state.absorb(E::new(good, 0, 0), DS_POW_NONCE);
            assert_eq!(clone.sample(), expected_state.sample());
            assert_eq!(clone.sample(), expected_state.sample());
        }
    }

    /// The state over a scalar's limbs, which `formal/Bridge/rustc/transcript.rs` compiles, is the state over `E`. The
    /// limbs are `E`'s fields, not `Scalar`'s: the two states are one body, so they agree under any limb order `Scalar`
    /// gives.
    #[test]
    fn the_state_over_limbs_is_the_state_over_e() {
        let limbs = |x: E| [x.c0, x.c1, x.c2];
        let (iv, public_input) = (Digest(keccak256::hash(b"t")).words(), pi(1));
        let mut a = State::new(iv, public_input);
        let mut b = FiatShamirState::<[u64; 3]>::new(iv, public_input);
        for k in 0..11 {
            a.observe(f(k));
            b.observe(limbs(f(k)));
            if k % 3 == 0 {
                assert_eq!(limbs(a.sample()), b.sample());
            }
            if k == 6 {
                a.absorb_nonce(k);
                b.absorb_nonce(k);
                assert_eq!(limbs(a.sample()), b.sample());
            }
        }
        assert_eq!(limbs(a.sample()), b.sample());
    }

    /// A grind of no bits is nothing: no nonce sent, the next challenge unchanged.
    #[test]
    fn a_zero_bit_grind_is_nothing() {
        let mut ground = ProverState::<E, Sequential>::from_label(b"t");
        let mut plain = ProverState::<E, Sequential>::from_label(b"t");
        ground.grind(0);
        assert_eq!(ground.sample(), plain.sample());
        assert!(ground.into_proof().is_empty());
    }
}
