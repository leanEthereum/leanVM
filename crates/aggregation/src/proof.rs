//! The aggregate, its wire format and its native verification.

use super::deferred::{DeferredBytecodeClaim, bytecode_vars};
use super::guest::unified_guest;
use super::statement::statement_digest;
use claims::AggregateClaims;
use lean_vm_core::cpu::public_input_bytes;
use primitives::field::F128;

/// A proof of some [`AggregateClaims`], which travel separately: [`Self::verify`] checks it against
/// the claims the receiver expects.
#[derive(Clone, Debug)]
pub struct AggregateProof {
    /// The point of the deferred bytecode claim, `bytecode_vars()` long.
    pub(super) bytecode_point: Vec<F128>,
    /// The value the sender claims for the bytecode multilinear at `bytecode_point`. [`Self::verify`] checks it.
    pub(super) bytecode_value: F128,
    pub(super) proof: Vec<u8>,
}

// Wire format: the deferred point (a u64 count, then each element as two u64 limbs, all little-endian),
// its claimed value (two u64 limbs), then the VM proof, the rest of the bytes.

pub(super) fn encode(point: &[F128], value: F128, proof: &[u8]) -> Vec<u8> {
    let mut out = (point.len() as u64).to_le_bytes().to_vec();
    out.extend(
        point
            .iter()
            .chain([&value])
            .flat_map(|x| x.to_limbs())
            .flat_map(u64::to_le_bytes),
    );
    out.extend(proof);
    out
}

/// The deferred point, its claimed value and the VM proof's bytes. A forged count allocates nothing.
pub(super) fn decode(bytes: &[u8]) -> Option<(Vec<F128>, F128, &[u8])> {
    let (count, rest) = bytes.split_first_chunk::<8>()?;
    let count = usize::try_from(u64::from_le_bytes(*count)).ok()?;
    let (limbs, proof) = rest.split_at_checked(count.checked_add(1)?.checked_mul(16)?)?;
    let limb = |bytes: &[u8; 8]| u64::from_le_bytes(*bytes);
    let pairs = limbs.as_chunks::<8>().0.as_chunks::<2>().0;
    let mut elements: Vec<F128> = pairs.iter().map(|[c0, c1]| F128::new(limb(c0), limb(c1))).collect();
    let value = elements.pop()?;
    Some((elements, value, proof))
}

/// Whether each list is strictly sorted, so that no claim counts twice.
pub(super) fn is_sorted(claims: &AggregateClaims) -> bool {
    claims.lean_xmss.windows(2).all(|w| w[0] < w[1]) && claims.lean_sphincs.windows(2).all(|w| w[0] < w[1])
}

impl AggregateProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        encode(&self.bytecode_point, self.bytecode_value, &self.proof)
    }

    /// Split the bytes into the deferred point, its claimed value and the proof, `None` if they do not fit. This does
    /// not verify: call [`Self::verify`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (bytecode_point, bytecode_value, proof) = decode(bytes)?;
        if bytecode_point.len() != bytecode_vars() {
            return None;
        }
        Some(Self {
            bytecode_point,
            bytecode_value,
            proof: proof.to_vec(),
        })
    }

    /// Whether this proves `claims`: the lists are sorted, the stark proof is valid for the claimed deferred value,
    /// and that value is the bytecode multilinear at the deferred point.
    pub fn verify(&self, claims: &AggregateClaims) -> bool {
        if !is_sorted(claims) {
            return false;
        }
        // Evaluating the bytecode at a point the sender chose is a pass over its table, so it comes last: a proof
        // that does not verify is rejected before it. A value other than the true one makes the result false either
        // way, so the order does not change which aggregates verify.
        let claimed = DeferredBytecodeClaim {
            bytecode_point: self.bytecode_point.clone(),
            bytecode_value: self.bytecode_value,
        };
        let pi = statement_digest(claims, &claimed);
        let verdict = verifier::verify_execution(unified_guest().bytecode(), &public_input_bytes(&pi), &self.proof);
        if let Err(error) = &verdict {
            tracing::debug!(%error, "the proof does not verify");
            return false;
        }
        DeferredBytecodeClaim::recompute(self.bytecode_point.clone()).bytecode_value == self.bytecode_value
    }
}
