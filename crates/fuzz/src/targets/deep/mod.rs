//! Deep liveness hunts: honest inputs aimed at one region of the prover each, where a crash, a hang, a refusal or a
//! proof that does not verify would be a bug. Each submodule exports its own `TARGETS`.

use crate::Target;

mod agg;
mod bus;
mod exec;
mod keccak;
mod leanpcs;
mod numeric;
mod parallel;
mod pcs;

pub fn targets() -> Vec<&'static Target> {
    #[allow(unused_mut)]
    let mut all: Vec<&'static Target> = Vec::new();
    all.extend(agg::TARGETS);
    all.extend(bus::TARGETS);
    all.extend(exec::TARGETS);
    all.extend(keccak::TARGETS);
    all.extend(leanpcs::TARGETS);
    all.extend(numeric::TARGETS);
    all.extend(parallel::TARGETS);
    all.extend(pcs::TARGETS);
    all
}
