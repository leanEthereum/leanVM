//! Keccak-256, the hash of the proof system: the shared [`keccak256`] crate, whose batched forms permute [`lanes`]
//! states at once in vector registers. The crate's SHAKE256 is the signature schemes', for their secrets, and
//! leanPCS's.

pub use keccak256::*;
