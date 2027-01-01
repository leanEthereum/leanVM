//! The targets, one module per group, each group a feature of this crate.

use crate::Target;

#[cfg(feature = "aggregation")]
pub mod aggregation;
#[cfg(feature = "concurrency")]
pub mod concurrency;
#[cfg(feature = "decoders")]
pub mod decoders;
#[cfg(feature = "deep")]
pub mod deep;
#[cfg(feature = "diff")]
pub mod diff;
#[cfg(feature = "isa")]
pub mod isa;
#[cfg(feature = "kernels")]
pub mod kernels;
#[cfg(feature = "liveness")]
pub mod liveness;
#[cfg(feature = "schemes")]
pub mod schemes;
#[cfg(feature = "soundness")]
pub mod soundness;

pub fn all() -> Vec<&'static Target> {
    #[allow(unused_mut)]
    let mut all: Vec<&'static Target> = Vec::new();
    #[cfg(feature = "isa")]
    all.extend(isa::TARGETS);
    #[cfg(feature = "soundness")]
    all.extend(soundness::TARGETS);
    #[cfg(feature = "decoders")]
    all.extend(decoders::TARGETS);
    #[cfg(feature = "aggregation")]
    all.extend(aggregation::TARGETS);
    #[cfg(feature = "kernels")]
    all.extend(kernels::TARGETS);
    #[cfg(feature = "liveness")]
    all.extend(liveness::TARGETS);
    #[cfg(feature = "deep")]
    all.extend(deep::targets());
    #[cfg(feature = "schemes")]
    all.extend(schemes::TARGETS);
    #[cfg(feature = "diff")]
    all.extend(diff::TARGETS);
    #[cfg(feature = "concurrency")]
    all.extend(concurrency::targets());
    all
}

/// Drop every hook a case armed and no prover took, so it cannot fire in the next case.
pub fn disarm_all() {
    #[cfg(feature = "soundness")]
    {
        fiat_shamir_prover::tamper::disarm();
        lean_vm_core::cpu::tamper::disarm();
        pcs::whir::__corrupt_final_level(None);
    }
    ::aggregation::fuzzing::disarm();
}
