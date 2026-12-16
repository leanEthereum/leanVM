//! Structure-aware mutation operators, per target, which the custom mutator (`fuzz/mutator`) applies to decoded
//! recipes. Each operator records its name, which the mutator's `describe` reports.

pub mod aggregate;
pub mod child;
pub mod common;
pub mod guest;
pub mod isa;

use crate::store::StoreEntry;
use crate::{State, Target};
use ::isa::Prover;
use rand::Rng;

/// A guest base's streams: names and entry lengths, in name order.
pub type Streams = Vec<(String, Vec<usize>)>;

/// What the custom mutator of `target` reads: the store for `child` and `guest`, and each guest base's streams.
/// Runs inside afl-fuzz, so the stable prover's work for the bases stays on this thread.
pub fn load(target: Target) -> (Vec<StoreEntry>, Vec<Streams>) {
    if !matches!(target, Target::Child | Target::Guest) {
        return (Vec::new(), Vec::new());
    }
    stable_lean_vm_core::StableProver::set_num_threads(1);
    let state = State::build(target, &crate::store::dir());
    let bases = if target == Target::Guest {
        (0..crate::targets::guest::BASES as u8)
            .map(|i| {
                let mut witness = crate::targets::guest::base_witness(&state, i).0.clone();
                witness.sort_by(|a, b| a.0.cmp(&b.0));
                witness
                    .into_iter()
                    .map(|(name, entries)| (name, entries.iter().map(Vec::len).collect()))
                    .collect()
            })
            .collect()
    } else {
        Vec::new()
    };
    (state.store, bases)
}

/// What the operators may read: the store's entries and, for the guest target, each base's streams with their
/// entries' lengths, in name order.
#[derive(Default)]
pub struct Ctx<'a> {
    pub store: &'a [StoreEntry],
    pub bases: Vec<Streams>,
}

/// The names of the operators applied, in order.
pub type Log = Vec<&'static str>;

/// A target's recipe, mutated and crossed over.
pub trait Mutate {
    fn mutate<R: Rng>(&mut self, ctx: &Ctx, rng: &mut R, log: &mut Log);
    fn crossover(&mut self, other: &Self, log: &mut Log);
}

/// Applies `1 + rng % 4` operators and, with probability 1/4 when `other` is given, the crossover.
pub fn mutate<M: Mutate, R: Rng>(recipe: &mut M, other: Option<&M>, ctx: &Ctx, rng: &mut R, log: &mut Log) {
    for _ in 0..1 + rng.random_range(0..4) {
        recipe.mutate(ctx, rng, log);
    }
    if let Some(other) = other
        && rng.random_ratio(1, 4)
    {
        recipe.crossover(other, log);
    }
}
