//! Data-availability blobs, which an aggregation commits to and proves encoded.

use std::sync::Arc;

use lean_vm::lean_da;

use crate::aggregate::on_own_thread;
use crate::{Encoding, Error};

/// Byte length of a blob: 8192 symbols of 16 bytes, each little-endian.
pub const BLOB_LEN: usize = lean_da::BLOB_SYMBOLS * size_of::<lean_da::Symbol>();

/// The most blobs one matrix, and so one aggregation, takes.
pub const MAX_BLOBS: usize = lean_da::DA_MAX_ROWS;

/// Byte length of a DA commitment.
pub const COMMITMENT_LEN: usize = lean_da::DIGEST_BYTES;

/// A DA commitment: the root over the encoded blobs, hashed with their count.
pub type Commitment = [u8; COMMITMENT_LEN];

/// 1 to [`MAX_BLOBS`] blobs, encoded and committed to. Pass it to
/// [`aggregate`](crate::aggregate) to prove them. Cloning shares it.
#[derive(Clone)]
pub struct BlobMatrix(pub(crate) Arc<lean_da::BlobMatrix>);

impl BlobMatrix {
    /// Encodes the blobs and commits to them, on a thread of its own: the caller's stack does not
    /// matter.
    ///
    /// # Errors
    ///
    /// - Fails when there are not 1 to [`MAX_BLOBS`] blobs, or a blob is not [`BLOB_LEN`] bytes.
    /// - Fails when the thread does not start.
    pub fn build<B: AsRef<[u8]>>(blobs: &[B]) -> Result<Self, Error> {
        if !(1..=MAX_BLOBS).contains(&blobs.len()) {
            return Err(Error::BlobCount { count: blobs.len() });
        }
        let mut symbols = Vec::with_capacity(blobs.len() * lean_da::BLOB_SYMBOLS);
        for blob in blobs {
            let blob = blob.as_ref();
            if blob.len() != BLOB_LEN {
                return Err(Error::InvalidLength {
                    encoding: Encoding::Blob,
                    expected: BLOB_LEN,
                    actual: blob.len(),
                });
            }
            let chunks = blob.as_chunks::<16>().0;
            symbols.extend(chunks.iter().map(|chunk| u128::from_le_bytes(*chunk)));
        }
        on_own_thread(|| {
            let matrix = lean_da::BlobMatrix::build(symbols.as_chunks().0)
                .map_err(|error| Error::BlobCount { count: error.blobs })?;
            Ok(Self(Arc::new(matrix)))
        })
    }

    /// The commitment an aggregation of these blobs proves.
    #[must_use]
    pub fn commitment(&self) -> Commitment {
        self.0.commitment()
    }
}

impl std::fmt::Debug for BlobMatrix {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BlobMatrix")
            .field("blobs", &self.0.n_blobs())
            .finish_non_exhaustive()
    }
}
