// CREDIT: the duplex challenger of https://github.com/Plonky3/Plonky3 (`challenger`), MIT OR Apache-2.0.
//! The prover's Fiat-Shamir state and proof transport. The state is a duplex sponge over
//! Keccak-f\[1600\], in overwrite mode; the verifier's is `verifier`'s transcript, which reads the bytes it writes.
//!
//! The state is 25 lanes: the rate is lanes `0..16` and the capacity lanes `16..25`. Absorbed scalars wait, up to
//! four, and a permutation takes them all: scalar `i` overwrites lanes `4i..4i + 4` with its three limbs and a domain
//! tag, the rate past the last scalar is zeroed, and the capacity carries over. A fifth scalar, or a challenge,
//! permutes what is waiting; every challenge takes a permutation of its own and is its output's first two cells read as
//! words, `cell_0 + y^2 cell_1 = sum_(i < 4) lane_i y^i`.
//! A grinding nonce waits like a scalar, and the challenge drawn next carries the proof of work in its permutation's
//! fourth lane, so a grind costs no permutation of its own. So sending a round's coefficients and drawing its challenge
//! is one permutation, and a guest replays it as one `KECCAK` instruction whose words 0 to 7 are the scalars and
//! whose words 8 to 12 are the previous output's.

// A CPU tier's copy links the crate it copies (`crates/tiers/generate.sh`).
#[cfg(leanvm_tier)]
extern crate base as _;

pub mod merkle;
#[cfg(feature = "fuzzing")]
pub mod tamper;
mod transcript;

pub use transcript::ProverState;
pub use verifier::{RATE_SCALARS, SECURITY_BITS};

use keccak256::STATE_LANES;
use primitives::field::F192;
use verifier::Digest;

/// The rate's lanes, four per scalar.
const RATE_LANES: usize = 4 * RATE_SCALARS;

// Domain tags, the fourth lane of an absorbed scalar. Nonzero, so a scalar never reads as the zeroed rate past the last
// one, and distinct, so a grinding nonce never reads as a sent scalar.
const DS_OBSERVE: u64 = 1;
const DS_POW_NONCE: u64 = 4;

/// The nonces a grind tries: the specification's `grindTries` (`formal/Spec/Prover/Run.lean`). All of them miss a
/// window of `QUERY_GRINDING_BITS` bits, the most a grind takes (leanPCS's fold rounds grind no more), with negligible
/// probability.
pub const GRIND_TRIES: u64 = 1 << 25;

/// No nonce below [`GRIND_TRIES`] passed a grind: the specification's prover then gives no proof.
#[derive(Debug, PartialEq, Eq)]
pub struct GrindFailed;

impl std::fmt::Display for GrindFailed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "no nonce below {GRIND_TRIES} passes the proof of work")
    }
}

/// The shared Fiat-Shamir state (see the module docs). Protocol functions take
/// `&mut FiatShamirState`; all proof DATA travels on separate transport channels (the
/// callers'), so the state only ever absorbs and squeezes.
#[derive(Clone)]
pub struct FiatShamirState {
    /// The next permutation's input: the capacity the last one left, and in the rate the `n_pending` scalars absorbed
    /// since, then zeros.
    state: [u64; STATE_LANES],
    n_pending: usize,
    /// The challenge a grind's permutation drew, which the next [`Self::sample`] returns.
    ground: Option<F192>,
}

impl FiatShamirState {
    /// Seed from two 256-bit digests, as their words: `iv` names everything fixed about the proving
    /// environment (the domain, the circuit, the program), and `public_input` is the
    /// statement. The first permutation takes both, lanes `0..4` and `4..8` from the zero
    /// state, so the whole statement is bound before anything is sampled; there is no
    /// mid-protocol "observe public data" step to get wrong (or forget).
    pub fn new(iv: [u64; 4], public_input: [u64; 4]) -> Self {
        let mut fs = Self {
            state: [0; STATE_LANES],
            n_pending: 0,
            ground: None,
        };
        fs.state[..8].copy_from_slice([iv, public_input].as_flattened());
        fs.duplex();
        fs
    }

    /// Seed a protocol that has no public input of its own from `label`, whose hash
    /// is all a domain separator has to be.
    pub fn from_label(label: &[u8]) -> Self {
        Self::new(Digest(keccak256::hash(label)).words(), [0; 4])
    }

    /// Permute, taking the waiting scalars, and return the challenge the output gives, `sum_(i < 4) lane_i y^i`.
    fn duplex(&mut self) -> F192 {
        keccak256::keccak_f(&mut self.state);
        let s = &self.state;
        let out = F192::from_limbs([s[0] ^ s[3], s[1] ^ s[3], s[2]]);
        self.state[..RATE_LANES].fill(0);
        self.n_pending = 0;
        out
    }

    fn absorb(&mut self, x: F192, tag: u64) {
        assert!(self.ground.is_none(), "a grind is followed by a challenge");
        if self.n_pending == RATE_SCALARS {
            self.duplex();
        }
        let i = 4 * self.n_pending;
        let [c0, c1, c2] = x.to_limbs();
        self.state[i..i + 4].copy_from_slice(&[c0, c1, c2, tag]);
        self.n_pending += 1;
    }

    /// Absorb one scalar.
    pub fn observe(&mut self, x: F192) {
        self.absorb(x, DS_OBSERVE);
    }

    /// Squeeze a challenge: a permutation of its own, taking whatever waits, whose
    /// output gives the challenge. In Fiat-Shamir everything is
    /// public; soundness comes from each challenge being a random-oracle image of
    /// the entire prior transcript.
    pub fn sample(&mut self) -> F192 {
        self.ground.take().unwrap_or_else(|| self.duplex())
    }

    /// Squeeze `n` challenges, in order.
    pub fn sample_vec(&mut self, n: usize) -> Vec<F192> {
        (0..n).map(|_| self.sample()).collect()
    }

    /// Prover-side PoW grind: find the smallest nonce below [`GRIND_TRIES`] whose permutation, the one drawing the
    /// next challenge, leaves the low `bits` bits of its output's fourth lane zero; bind it, and keep that challenge
    /// for the next [`Self::sample`]. `bits = 0` is no grind at all (`Ok(None)`). A CONTIGUOUS low-bit window, so a
    /// recursive verifier re-checks it with one bit decomposition (`grindCheck`, in the guest's
    /// `formal/Proofs/lean_vm/LeanVM/Guest/Program/BitsLogsAndTheExponent.lean`). A long search runs on the pool.
    ///
    /// # Errors
    ///
    /// [`GrindFailed`] if no nonce below [`GRIND_TRIES`] passes, leaving the state as it was.
    pub fn grind(&mut self, bits: u32) -> Result<Option<u64>, GrindFailed> {
        assert!(bits < 64, "the grinding window fits a lane");
        if bits == 0 {
            return Ok(None);
        }
        // Every candidate's input is the state with a zero nonce absorbed, its nonce written into that scalar's
        // first lane.
        let mut base = self.clone();
        base.absorb(F192::ZERO, DS_POW_NONCE);
        let (base, lane) = (base.state, 4 * (base.n_pending - 1));
        // The smallest passing nonce of batch `b`, the nonces `b * BATCH..(b + 1) * BATCH`.
        const BATCH: u64 = 64;
        const BATCHES: u64 = GRIND_TRIES / BATCH;
        let batch = |b: u64| keccak256::first_nonce(&base, lane, b * BATCH..(b + 1) * BATCH, 3, (1 << bits) - 1);
        // A short search, a few batches, is not worth a dispatch to the pool.
        let nonce = if bits < 10 {
            (0..BATCHES).find_map(batch)
        } else {
            // Windows of a quarter of the expected search; the first window holding a hit holds the smallest.
            let window = (1u64 << (bits.min(26) - 2)).div_ceil(BATCH).min(BATCHES);
            (0..BATCHES).step_by(window as usize).find_map(|w: u64| {
                parallel::find_first(window as usize, |i| batch(w + i as u64).is_some())
                    .and_then(|i| batch(w + i as u64))
            })
        };
        let nonce = nonce.ok_or(GrindFailed)?;
        self.bind_nonce(F192::new(nonce, 0, 0));
        Ok(Some(nonce))
    }

    /// The smallest nonce from `from` on, below `end`, that passes a `bits` grind from this state.
    #[cfg(feature = "fuzzing")]
    #[doc(hidden)]
    pub fn __next_nonce(&self, bits: u32, from: u64, end: u64) -> Option<u64> {
        let mut base = self.clone();
        base.absorb(F192::ZERO, DS_POW_NONCE);
        let (base, lane) = (base.state, 4 * (base.n_pending - 1));
        keccak256::first_nonce(&base, lane, from..end, 3, (1 << bits) - 1)
    }

    /// Binds `nonce` as a grind does.
    #[cfg(feature = "fuzzing")]
    #[doc(hidden)]
    pub fn __bind(&mut self, nonce: u64) {
        self.bind_nonce(F192::new(nonce, 0, 0));
    }

    /// Binds a grinding nonce and draws the challenge it grinds, kept for the next [`Self::sample`].
    fn bind_nonce(&mut self, nonce: F192) {
        self.absorb(nonce, DS_POW_NONCE);
        self.ground = Some(self.duplex());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type State = FiatShamirState;

    fn f(k: u64) -> F192 {
        F192::new(k, k ^ 0x1234, k ^ 0x5678)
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
            b.observe(F192::ZERO);
            assert_ne!(a.sample(), b.sample(), "{n} scalars");
        }
    }

    /// Whether `nonce` passes a `bits` grind from `state`, one permutation at a time.
    fn pow_bits_ok(state: &State, nonce: u64, bits: u32) -> bool {
        let mut probe = state.clone();
        probe.absorb(F192::new(nonce, 0, 0), DS_POW_NONCE);
        keccak256::keccak_f(&mut probe.state);
        probe.state[3] & ((1u64 << bits) - 1) == 0
    }

    #[test]
    fn pow_predicate() {
        let mut sp = State::new(Digest(keccak256::hash(b"t")).words(), pi(1));
        sp.observe(f(7));
        for bits in [2, 8, 10, 13, 17] {
            let mut clone = sp.clone();
            let good = clone.grind(bits).unwrap().unwrap();
            let expected = (0..=good).find(|&n| pow_bits_ok(&sp, n, bits)).unwrap();
            assert_eq!(good, expected, "smallest nonce at {bits} bits");
            // The grind's own permutation draws the next challenge, and the one after is fresh.
            let mut expected_state = sp.clone();
            expected_state.absorb(F192::new(good, 0, 0), DS_POW_NONCE);
            assert_eq!(clone.sample(), expected_state.sample());
            assert_eq!(clone.sample(), expected_state.sample());
        }
    }

    /// The grind's bound is the specification's.
    #[test]
    fn grind_tries_is_the_specifications() {
        let spec = include_str!("../../../../formal/Spec/Prover/Run.lean");
        let bound = format!("def grindTries : Nat := 2 ^ {}\n", GRIND_TRIES.trailing_zeros());
        assert!(GRIND_TRIES.is_power_of_two() && spec.contains(&bound));
    }

    /// A window no nonce below the bound passes is an error, and leaves the state as it was.
    #[test]
    fn a_grind_no_nonce_passes_fails() {
        let mut sp = State::new(Digest(keccak256::hash(b"t")).words(), pi(1));
        sp.observe(f(7));
        let mut clone = sp.clone();
        assert_eq!(clone.grind(40), Err(GrindFailed));
        assert_eq!(clone.sample(), sp.sample());
    }

    /// A grind of no bits is nothing: no nonce sent, the next challenge unchanged.
    #[test]
    fn a_zero_bit_grind_is_nothing() {
        let mut ground = ProverState::from_label(b"t");
        let mut plain = ProverState::from_label(b"t");
        ground.grind(0).unwrap();
        assert_eq!(ground.sample(), plain.sample());
        assert!(ground.into_proof().is_empty());
    }
}
