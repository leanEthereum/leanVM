//! The four targets: decode a recipe, run it, report the outcome to the feedback edges and the canary.

pub mod aggregate;
pub mod child;
pub mod guest;
pub mod isa;

use crate::codec::{self, Codec};
use crate::recipe::{Clamp, Exec, Region};
use crate::{State, Target};
use aggregation::AggregateError;
use serde::Serialize;
use serde::de::DeserializeOwned;
use std::fmt::Debug;

/// What a run ended with, and the recipe facts the canaries read.
#[derive(Debug)]
pub struct Outcome {
    pub kind: Kind,
    /// The `isa` program was generated, not bundled.
    pub generated: bool,
    pub agg: Option<AggFacts>,
}

#[derive(Debug)]
pub enum Kind {
    Proved {
        stats: ::isa::Stats,
        rate: usize,
        prover: usize,
    },
    ProveErr {
        message: String,
    },
    AggErr {
        error: AggregateError,
    },
    Child {
        result: Result<(), AggregateError>,
        regions: Vec<Region>,
        resized_rows: bool,
    },
}

impl From<Kind> for Outcome {
    fn from(kind: Kind) -> Self {
        Outcome {
            kind,
            generated: false,
            agg: None,
        }
    }
}

/// An `aggregate` recipe's facts.
#[derive(Clone, Debug, Default)]
pub struct AggFacts {
    pub xmss: usize,
    pub sphincs: usize,
    pub blobs: bool,
    pub only: bool,
    pub max_child_depth: usize,
}

/// A target's recipe.
pub trait Recipe: DeserializeOwned + Serialize + Clamp + Debug + Clone {
    fn exec_mut(&mut self) -> &mut Exec;
    /// The run's outcome, `None` when the recipe builds no input (a child whose bytes no longer split).
    fn execute(&self, state: &State) -> Option<Outcome>;
}

/// Decodes `data` as `target`'s recipe, with its prover index replaced by `prover` if given, and runs it. `None` if
/// it does not decode.
pub fn run(state: &State, codec: Codec, data: &[u8], prover: Option<u8>) -> Option<Outcome> {
    match state.target {
        Target::Isa => run_as::<crate::recipe::IsaRecipe>(state, codec, data, prover),
        Target::Aggregate => run_as::<crate::recipe::AggRecipe>(state, codec, data, prover),
        Target::Child => run_as::<crate::recipe::ChildRecipe>(state, codec, data, prover),
        Target::Guest => run_as::<crate::recipe::GuestRecipe>(state, codec, data, prover),
    }
}

fn run_as<R: Recipe>(state: &State, codec: Codec, data: &[u8], prover: Option<u8>) -> Option<Outcome> {
    let mut recipe: R = codec::decode(codec, data)?;
    if let Some(prover) = prover {
        recipe.exec_mut().prover = prover;
    }
    let outcome = recipe.execute(state)?;
    crate::feedback::observe(&outcome);
    crate::canary::check(state.canary, &outcome);
    Some(outcome)
}
