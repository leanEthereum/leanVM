//! Tests that need the child store (`leanvm-fuzz-seed store` first): every entry's map accounts for its bytes, and
//! 10,000 mutations of each target's seeds decode and stay below 1 MiB.

use leanvm_fuzz::codec::{Codec, decode, encode};
use leanvm_fuzz::mutate::{self, Ctx, Mutate};
use leanvm_fuzz::recipe::Clamp;
use leanvm_fuzz::seeds::{aggregate_seeds, child_seeds, guest_seeds, isa_seeds};
use leanvm_fuzz::targets::Recipe;
use leanvm_fuzz::{State, Target};
use rand::SeedableRng;
use rand::rngs::SmallRng;

fn state(target: Target) -> State {
    State::build(target, &leanvm_fuzz::store::dir())
}

#[test]
fn every_store_entry_maps_its_bytes() {
    // `ProofMap::new` asserts the scalars and openings account for the whole proof.
    let state = state(Target::Child);
    assert!(!state.store.is_empty());
    for entry in &state.store {
        assert_eq!(entry.map.total, entry.bytes.len());
    }
}

fn mutations_decode<R: Recipe + Mutate + Clamp>(seeds: Vec<R>, ctx: &Ctx) {
    let mut rng = SmallRng::seed_from_u64(7);
    for codec in [Codec::Bin, Codec::Json] {
        for i in 0..10_000 {
            let mut recipe = seeds[i % seeds.len()].clone();
            let other = seeds[(i * 7 + 3) % seeds.len()].clone();
            mutate::mutate(&mut recipe, Some(&other), ctx, &mut rng, &mut Vec::new());
            recipe.clamp();
            let bytes = encode(codec, &recipe);
            assert!(codec == Codec::Json || bytes.len() <= 1 << 20);
            assert!(decode::<R>(codec, &bytes).is_some());
        }
    }
}

#[test]
fn mutations_decode_for_every_target() {
    let (store, bases) = mutate::load(Target::Guest);
    let ctx = Ctx { store: &store, bases };
    mutations_decode(isa_seeds(), &ctx);
    mutations_decode(aggregate_seeds(), &ctx);
    mutations_decode(child_seeds(&state(Target::Child)), &ctx);
    mutations_decode(guest_seeds(&state(Target::Guest)), &ctx);
}
