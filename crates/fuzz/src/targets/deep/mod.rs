//! Deep liveness hunts: honest inputs aimed at one region of the prover each, where a crash, a hang, a refusal or a
//! proof that does not verify would be a bug. Each submodule exports its own `TARGETS`.

use crate::Target;

pub fn targets() -> Vec<&'static Target> {
    #[allow(unused_mut)]
    let mut all: Vec<&'static Target> = Vec::new();
    all
}
