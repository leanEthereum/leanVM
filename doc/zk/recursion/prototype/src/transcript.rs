//! The guest's fs_pack, fs_perm and squeeze operations on symbolic words.
//! The shape, IV and public input are constants. Scalar and path advice stays
//! in the witness streams.

use crate::emit::{advice, perm, with};
use crate::field::{equal, in_k, join};
use crate::multilinear::poly_eval;
use crate::{Digest, E, Read, VerifierError};

pub struct Transcript {
    state: [E; 13],
    rate: Vec<E>,
    pending: Option<E>,
    consumed: usize,
    pub switches: Vec<(usize, usize, E)>,
    pub paths: Vec<Vec<E>>,
    pub levels: usize,
}

impl Transcript {
    pub fn new(_: &[u8], iv: Digest, pi: Digest, checked: bool) -> Self {
        assert!(checked);
        let mut init = [E::ZERO; 13];
        (init[0], init[1]) = iv.halves();
        (init[2], init[3]) = pi.halves();
        Self {
            state: perm(init),
            rate: Vec::new(),
            pending: None,
            consumed: 0,
            switches: vec![],
            paths: vec![],
            levels: 0,
        }
    }

    pub fn checked(&self) -> bool {
        true
    }
    pub fn scalars_read(&self) -> usize {
        self.consumed
    }

    fn duplex(&mut self) {
        self.rate.resize(8, E::ZERO);
        self.state[..8].copy_from_slice(&self.rate);
        self.state = perm(self.state);
        self.rate.clear();
    }

    fn challenge(&self) -> E {
        self.state[0] + self.state[1] * E::Y2
    }

    pub fn sample(&mut self) -> E {
        if let Some(x) = self.pending.take() {
            return x;
        }
        self.duplex();
        self.challenge()
    }

    pub fn samples(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.sample()).collect()
    }

    fn observe(&mut self, lo: E, hi: E) {
        assert!(self.pending.is_none());
        if self.rate.len() == 8 {
            self.duplex();
        }
        self.rate.extend([lo, hi]);
        self.consumed += 1;
    }

    pub fn announcement(&mut self) -> [verifier::E; 8] {
        with(|b| b.sizes).map(|n| {
            self.observe(E::new(n, 0, 0), E::Y);
            verifier::E::new(n, 0, 0)
        })
    }

    fn raw(&mut self) -> E {
        advice("field", 1)[0]
    }

    pub fn next_digest(&mut self) -> Result<[E; 2], VerifierError> {
        let halves = [self.raw(), self.raw()];
        for x in halves {
            self.observe(x, E::Y);
        }
        Ok(halves)
    }

    fn word(&mut self, tag: u64) -> E {
        let x = self.raw();
        let top = x.limbs()[2];
        in_k(top, top);
        self.observe(x + top * E::Y2, top + E::new(0, tag, 0));
        x
    }

    pub fn next_scalar(&mut self) -> Result<E, VerifierError> {
        Ok(self.word(1))
    }

    pub fn next_scalars(&mut self, n: usize) -> Result<Vec<E>, VerifierError> {
        Ok((0..n).map(|_| self.word(1)).collect())
    }

    pub fn grind_check(&mut self, bits: u32) -> Result<(), VerifierError> {
        assert_eq!(bits, 17);
        self.word(4);
        self.duplex();
        let [lo, hi, _] = self.state[1].limbs();
        in_k(lo, hi);
        equal(self.state[1], join(lo, hi, E::ZERO));
        for &bit in &hi.bits(64)[..17] {
            equal(bit, E::ZERO);
        }
        self.pending = Some(self.challenge());
        Ok(())
    }

    pub fn finish(self) -> Result<Read, VerifierError> {
        assert!(self.pending.is_none() && self.rate.is_empty());
        Ok(Read {
            scalars: self.consumed,
            levels: self.levels,
        })
    }
}

include!(concat!(env!("OUT_DIR"), "/sumcheck.rs"));
