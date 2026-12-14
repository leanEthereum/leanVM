//! One deterministic generator for this crate's tests, the same stream on every host.

use primitives::field::F192;
use rand::{Rng as _, RngCore, SeedableRng, rngs::StdRng};

/// A seeded [`StdRng`] plus the draws the tests need.
pub(crate) struct Rng(StdRng);

impl Rng {
    pub(crate) fn new(seed: u64) -> Self {
        Self(StdRng::seed_from_u64(seed))
    }

    pub(crate) fn next_u64(&mut self) -> u64 {
        self.0.next_u64()
    }

    pub(crate) fn next_u32(&mut self) -> u32 {
        self.0.next_u32()
    }

    pub(crate) fn ext(&mut self) -> F192 {
        self.0.random()
    }

    pub(crate) fn ext_vec(&mut self, n: usize) -> Vec<F192> {
        (0..n).map(|_| self.ext()).collect()
    }
}
