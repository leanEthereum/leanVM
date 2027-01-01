#![cfg_attr(feature = "aggregation", doc = include_str!("../README.md"))]
#![cfg_attr(
    not(feature = "aggregation"),
    doc = "leanXMSS and leanSPHINCS signatures and the consensus VRF tree."
)]

// Idle memory returns to the kernel (`aggregate::KEEP`). Windows keeps the system allocator.
#[cfg(all(unix, feature = "aggregation"))]
#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

#[cfg(feature = "aggregation")]
mod aggregate;
mod cpu;
#[cfg(feature = "aggregation")]
pub mod da;
mod error;
#[cfg(feature = "aggregation")]
pub mod leanpcs;
pub mod sphincs;
pub mod vrf;
pub mod xmss;

#[cfg(feature = "aggregation")]
pub use aggregate::{
    aggregate, aggregate_only, set_low_memory, setup, warm_memory, Aggregate, MAX_CHILDREN,
    MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, PROTOCOL_VERSION,
};
pub use error::{Encoding, Error};

/// Byte length of a message both schemes sign.
///
/// Hash a longer message to fit before signing it.
pub const MESSAGE_LEN: usize = lean_xmss::MESSAGE_LEN;

// leanSPHINCS signs messages of that length too.
const _: () = assert!(MESSAGE_LEN == lean_sphincs::MESSAGE_LEN);

/// Byte length of a public key in both schemes.
///
/// Both keys are a 20-byte public parameter, then a 20-byte Merkle root: leanXMSS's `P` and
/// root, leanSPHINCS's `PK.seed` and `PK.root`, as FIPS 205 orders them.
pub const PUBLIC_KEY_LEN: usize = lean_xmss::PUB_KEY_SIZE;

/// A message both schemes sign.
pub type Message = [u8; MESSAGE_LEN];

/// A fresh 32-byte seed from the operating system's randomness.
///
/// # Panics
///
/// Panics when the operating system cannot supply randomness.
fn random_seed() -> [u8; 32] {
    let mut seed = [0; 32];
    getrandom::fill(&mut seed).expect("the operating system's randomness is unavailable");
    seed
}
