//! The `isa` target: a program and its witness through `Prover::prove`.

use super::{Kind, Outcome, Recipe};
use crate::State;
use crate::codec::Codec;
use crate::generate::{bundled, program};
use crate::recipe::common::apply_witness_edits;
use crate::recipe::{Exec, IsaRecipe, ProgramSrc};
use crate::setup::with_prover;
use experimental_dispatch::ExperimentalProver;
use isa::Prover;
use stable_lean_vm_core::StableProver;

impl Recipe for IsaRecipe {
    fn exec_mut(&mut self) -> &mut Exec {
        &mut self.exec
    }

    fn execute(&self, state: &State) -> Option<Outcome> {
        let (src, mut witness, public_input) = match &self.program {
            ProgramSrc::Bundled { index } => {
                let (src, witness, public_input) = bundled::program(*index);
                (src.to_string(), witness, public_input)
            }
            ProgramSrc::Generated(generated) => program::render(generated),
        };
        let program = state.program(&src);
        apply_witness_edits(&mut witness, &self.witness_edits);
        let rate = self.exec.log_inv_rate();
        let (index, choice) = state.prover(self.exec.prover);
        let result = with_prover(
            choice,
            || StableProver::prove(&program, &witness, public_input, rate),
            || ExperimentalProver::prove(&program, &witness, public_input, rate),
        );
        let kind = match result {
            Ok((_, stats)) => Kind::Proved {
                stats,
                rate,
                prover: index,
            },
            Err(message) => Kind::ProveErr { message },
        };
        Some(Outcome {
            kind,
            generated: matches!(self.program, ProgramSrc::Generated(_)),
            agg: None,
        })
    }
}

pub fn run(state: &State, codec: Codec, data: &[u8]) {
    super::run(state, codec, data, None);
}
