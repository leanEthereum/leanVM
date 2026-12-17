//! The proof scalars in send order, with fixed independent public challenges in place of a sponge.

use primitives::field::F192;
use primitives::multilinear::fold;

include!(concat!(env!("OUT_DIR"), "/product_sumcheck.rs"));

pub struct ProverState {
    coins: std::vec::IntoIter<F192>,
    scalars: Vec<F192>,
}

impl ProverState {
    pub fn new(coins: Vec<F192>) -> Self {
        Self {
            coins: coins.into_iter(),
            scalars: Vec::new(),
        }
    }

    pub fn finish(self) -> Vec<F192> {
        assert_eq!(self.coins.len(), 0);
        self.scalars
    }

    pub fn sample(&mut self) -> F192 {
        self.coins.next().unwrap()
    }

    pub fn sample_vec(&mut self, n: usize) -> Vec<F192> {
        (0..n).map(|_| self.sample()).collect()
    }

    pub fn add_scalar(&mut self, x: F192) {
        self.scalars.push(x);
    }

    pub fn add_scalars(&mut self, xs: &[F192]) {
        self.scalars.extend_from_slice(xs);
    }

    pub fn add_round_poly(&mut self, coefficients: &[F192], eq: bool) {
        assert!(coefficients.len() >= 2);
        for (i, &x) in coefficients.iter().enumerate() {
            if i != usize::from(!eq) {
                self.add_scalar(x);
            }
        }
    }
}
