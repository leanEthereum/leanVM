//! Keccak-256, the hash of the proof system: the shared [`keccak256`] crate, whose batched forms permute [`lanes`]
//! states at once in vector registers. The crate's SHAKE256 is leanSPHINCS's, for its secrets, and leanPCS's.

pub use keccak256::*;
