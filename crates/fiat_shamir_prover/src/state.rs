//! The Fiat-Shamir state and its sequential steps (the crate's documentation describes the sponge): seeding, absorbing
//! a scalar, drawing a challenge, and binding a grinding nonce. Written over `core` and `keccak256` alone, so that
//! `formal/Bridge/rustc/transcript.rs` compiles this file without `std` and its machine code is the one
//! `formal/Proofs/lean_prover_asm` proves.

use keccak256::STATE_LANES;

/// A field element of the challenge field `E`, as its three `K` limbs: what each prover's field implements to run on
/// this transcript.
pub trait Scalar: Copy {
    fn to_limbs(self) -> [u64; 3];
    fn from_limbs(limbs: [u64; 3]) -> Self;
}

/// A scalar given as its limbs: what `formal/Bridge/rustc/transcript.rs` compiles the state at, `verifier::E` being
/// its three limbs.
impl Scalar for [u64; 3] {
    fn to_limbs(self) -> [u64; 3] {
        self
    }

    fn from_limbs(limbs: [u64; 3]) -> Self {
        limbs
    }
}

/// How many scalars wait at most: `verifier::RATE_SCALARS`, which this file cannot name.
pub(crate) const RATE_SCALARS: usize = 4;

/// The rate's lanes, four per scalar.
const RATE_LANES: usize = 4 * RATE_SCALARS;

// Domain tags, the fourth lane of an absorbed scalar. Nonzero, so a scalar never reads as the zeroed rate past the last
// one, and distinct, so a grinding nonce never reads as a sent scalar.
const DS_OBSERVE: u64 = 1;
pub(crate) const DS_POW_NONCE: u64 = 4;

/// The shared Fiat-Shamir state (see the module docs). Protocol functions take
/// `&mut FiatShamirState`; all proof DATA travels on separate transport channels (the
/// callers'), so the state only ever absorbs and squeezes.
#[derive(Clone)]
pub struct FiatShamirState<F> {
    /// The next permutation's input: the capacity the last one left, and in the rate the `n_pending` scalars absorbed
    /// since, then zeros.
    pub(crate) state: [u64; STATE_LANES],
    pub(crate) n_pending: usize,
    /// The challenge a grind's permutation drew, which the next [`Self::sample`] returns.
    pub(crate) ground: Option<F>,
}

impl<F: Scalar> FiatShamirState<F> {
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

    /// Permute, taking the waiting scalars, and return the challenge the output gives, `sum_(i < 4) lane_i y^i`.
    pub(crate) fn duplex(&mut self) -> F {
        keccak256::keccak_f(&mut self.state);
        let s = &self.state;
        let out = F::from_limbs([s[0] ^ s[3], s[1] ^ s[3], s[2]]);
        self.state[..RATE_LANES].fill(0);
        self.n_pending = 0;
        out
    }

    pub(crate) fn absorb(&mut self, x: F, tag: u64) {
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
    pub fn observe(&mut self, x: F) {
        self.absorb(x, DS_OBSERVE);
    }

    /// Squeeze a challenge: a permutation of its own, taking whatever waits, whose
    /// output gives the challenge. In Fiat-Shamir everything is
    /// public; soundness comes from each challenge being a random-oracle image of
    /// the entire prior transcript.
    pub fn sample(&mut self) -> F {
        self.ground.take().unwrap_or_else(|| self.duplex())
    }

    /// Bind a grinding nonce: absorb it and permute, keeping the challenge the output gives for the next
    /// [`Self::sample`].
    pub(crate) fn absorb_nonce(&mut self, nonce: u64) {
        self.absorb(F::from_limbs([nonce, 0, 0]), DS_POW_NONCE);
        self.ground = Some(self.duplex());
    }
}
