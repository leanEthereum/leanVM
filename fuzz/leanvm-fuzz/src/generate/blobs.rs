//! Blob contents from patterns, and their matrices.

use crate::recipe::{BlobPattern, Blobs};
use lean_da::{BLOB_SYMBOLS, Blob, BlobMatrix};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};

pub fn blob(pattern: &BlobPattern) -> Blob {
    let mut blob = [0u128; BLOB_SYMBOLS];
    match pattern {
        BlobPattern::Zero => {}
        BlobPattern::Ones => blob.fill(u128::MAX),
        BlobPattern::Counter => blob.iter_mut().enumerate().for_each(|(i, s)| *s = i as u128),
        BlobPattern::Seeded(seed) => {
            let mut rng = StdRng::seed_from_u64(*seed);
            blob.iter_mut().for_each(|s| *s = rng.random());
        }
        BlobPattern::Sparse { seed, nonzero } => {
            let mut rng = StdRng::seed_from_u64(*seed);
            for _ in 0..nonzero % 64 {
                let at = rng.random_range(0..BLOB_SYMBOLS);
                blob[at] = rng.random();
            }
        }
    }
    blob
}

/// The matrix of `blobs.n()` blobs, blob `j` from pattern `j` cycled.
pub fn matrix(blobs: &Blobs) -> BlobMatrix {
    let contents: Vec<Blob> = (0..blobs.n())
        .map(|j| blob(&blobs.patterns[j % blobs.patterns.len()]))
        .collect();
    BlobMatrix::build(&contents).expect("1 to 32 blobs")
}
