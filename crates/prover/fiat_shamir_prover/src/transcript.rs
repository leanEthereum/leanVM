//! Fiat-Shamir proof transport, prover side. `add_scalar` transmits and binds together, which is the only way anything enters the state: a transmitted value needs no separate absorb, a value derived from transmitted ones needs none either, and the statement rides the seed the state starts from. So there is no absorb-only method at all. A Merkle opening is authenticated by its tree and is not absorbed. The reading side is the `verifier` crate's transcript.

use primitives::field::F192;

use crate::merkle::{Hash, hash_to_scalars};
use crate::{FiatShamirState, GrindFailed};

/// Writes the proof's bytes, a scalar as the verifier's field element's three words, a root as its 32 bytes and a
/// Merkle opening as [`crate::merkle::open`] gives it. The verifier reads the scalars from the front and the openings
/// from the back, so the openings follow the scalars, the last one first.
pub struct ProverState {
    fs: FiatShamirState,
    proof: Vec<u8>,
    /// The openings so far, in protocol order.
    openings: Vec<Vec<u8>>,
    /// The fuzzer's edit of the sent scalars, and how many were sent.
    #[cfg(feature = "fuzzing")]
    tamper: Option<(crate::tamper::ScalarTamper, usize)>,
}

impl ProverState {
    /// `iv` and `public_input` seed the Fiat-Shamir state (see [`FiatShamirState::new`]).
    pub fn new(iv: [u64; 4], public_input: [u64; 4]) -> Self {
        #[cfg(feature = "fuzzing")]
        let (iv, public_input) = crate::tamper::take_seed().unwrap_or((iv, public_input));
        Self::from_fs(FiatShamirState::new(iv, public_input))
    }

    /// A protocol with no public input of its own, seeded from `label` alone.
    pub fn from_label(label: &[u8]) -> Self {
        Self::from_fs(FiatShamirState::from_label(label))
    }

    fn from_fs(fs: FiatShamirState) -> Self {
        Self {
            fs,
            proof: Vec::new(),
            openings: Vec::new(),
            #[cfg(feature = "fuzzing")]
            tamper: crate::tamper::take().map(|tamper| (tamper, 0)),
        }
    }

    pub fn into_proof(mut self) -> Vec<u8> {
        self.proof.extend(self.openings.iter().rev().flatten());
        self.proof
    }

    fn send(&mut self, [c0, c1, c2]: [u64; 3]) {
        self.proof.extend(verifier::E::new(c0, c1, c2).to_bytes());
    }

    pub fn sample(&mut self) -> F192 {
        self.fs.sample()
    }

    pub fn sample_vec(&mut self, n: usize) -> Vec<F192> {
        self.fs.sample_vec(n)
    }

    /// Send a Merkle opening ([`crate::merkle::open`]). Not absorbed: its binding is the tree itself.
    pub fn add_merkle_opening(&mut self, opening: Vec<u8>) {
        self.openings.push(opening);
    }

    /// Transmit a scalar into the proof AND bind it into the state (the two are
    /// inseparable: you cannot send without binding).
    #[inline]
    pub fn add_scalar(&mut self, x: F192) {
        #[cfg(feature = "fuzzing")]
        let x = match &mut self.tamper {
            Some((tamper, sent)) => {
                *sent += 1;
                tamper(*sent - 1, x)
            }
            None => x,
        };
        self.fs.observe(x);
        self.send(x.to_limbs());
    }

    pub fn add_scalars(&mut self, xs: &[F192]) {
        for &x in xs {
            self.add_scalar(x);
        }
    }

    /// Transmit a root as its 32 bytes and bind it as its two halves ([`hash_to_scalars`]), so the recursion guest
    /// replays one shape for every digest. Sending it is what binds it: no verifier absorbs a root separately.
    pub fn add_root(&mut self, root: &Hash) {
        for half in hash_to_scalars(root) {
            self.fs.observe(half);
        }
        self.proof.extend(root);
    }

    /// Send one sumcheck round polynomial, as its COEFFICIENTS, constant first.
    ///
    /// The message is every coefficient but one: the running claim fixes the
    /// remaining one, which the verifier derives, so it is neither sent nor
    /// bound. Binding it would add nothing, being a function of the claim and the
    /// coefficients already bound. `eq` says whether the round's eq weight was
    /// factored out, which is what decides WHICH coefficient the claim fixes: a
    /// plain round has `h(0) + h(1) = Σ_{i≥1} c_i = claim`, which fixes `c_1`,
    /// and a round whose `eq` weight `r` was factored out has
    /// `(1 + r)·h(0) + r·h(1) = c_0 + r·Σ_{i≥1} c_i = claim`, which fixes `c_0`.
    pub fn add_round_poly(&mut self, coeffs: &[F192], eq: bool) {
        assert!(coeffs.len() >= 2, "a round polynomial has at least two coefficients");
        let fixed = usize::from(!eq);
        for (i, &c) in coeffs.iter().enumerate() {
            if i != fixed {
                self.add_scalar(c);
            }
        }
    }

    /// Proof-of-work grind of `bits` before the next challenge, which divides that verifier message's
    /// round-by-round error by `2^bits` (the prover must redo the work to re-roll it). Binds the nonce and
    /// transmits it as raw transport (already bound, so NOT re-absorbed). A grind of zero bits
    /// is nothing: no nonce, no permutation.
    ///
    /// # Errors
    ///
    /// [`GrindFailed`] if no nonce below [`crate::GRIND_TRIES`] passes: the specification's prover gives no proof.
    pub fn grind(&mut self, bits: u32) -> Result<(), GrindFailed> {
        #[cfg(feature = "fuzzing")]
        let unground = self.fs.clone();
        if let Some(nonce) = self.fs.grind(bits)? {
            #[cfg(feature = "fuzzing")]
            let nonce = {
                let chosen = crate::tamper::choose(bits, &unground, nonce);
                if chosen != nonce {
                    self.fs = unground.clone();
                    self.fs.__bind(chosen);
                }
                chosen
            };
            let nonce = F192::new(nonce, 0, 0);
            #[cfg(feature = "fuzzing")]
            let nonce = match &mut self.tamper {
                Some((tamper, sent)) => {
                    *sent += 1;
                    let forged = tamper(*sent - 1, nonce);
                    if forged != nonce {
                        self.fs = unground;
                        self.fs.bind_nonce(forged);
                    }
                    forged
                }
                None => nonce,
            };
            self.send(nonce.to_limbs());
        }
        Ok(())
    }
}
