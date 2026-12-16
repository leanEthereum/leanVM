//! The `guest` target: the guest's witness of one of eight fixed aggregations, edited, through `Prover::prove`.

use super::aggregate::state_inputs;
use super::{Kind, Outcome, Recipe};
use crate::State;
use crate::codec::Codec;
use crate::recipe::common::apply_witness_edits;
use crate::recipe::{AggRecipe, BlobPattern, Blobs, Exec, GuestRecipe, MsgSel, OutputSel, SphincsSel, XmssSel};
use crate::setup::with_prover;
use experimental_dispatch::ExperimentalProver;
use isa::Prover;
use stable_lean_vm_core::StableProver;
use std::sync::Arc;

pub const BASES: usize = 8;

/// leanXMSS signers `0..n`: key `k` at leaf 0 on fixed message `k`.
pub fn xmss_n(n: u8) -> Vec<XmssSel> {
    (0..n)
        .map(|k| XmssSel {
            key: k,
            leaf: 0,
            msg: MsgSel::Fixed(k),
        })
        .collect()
}

/// leanSPHINCS signers `0..n`: key `k` on fixed message `k`.
pub fn sphincs_n(n: u8) -> Vec<SphincsSel> {
    (0..n).map(|k| SphincsSel { key: k, msg: k }).collect()
}

/// `count` blobs cycling through `patterns`.
pub fn blobs(count: u8, patterns: Vec<BlobPattern>) -> Option<Blobs> {
    Some(Blobs {
        count: count - 1,
        big: false,
        patterns,
    })
}

/// A recipe of the given parts at rate `rate`, publishing every claim.
pub fn agg(
    rate: u8,
    xmss: Vec<XmssSel>,
    sphincs: Vec<SphincsSel>,
    blobs: Option<Blobs>,
    children: Vec<u16>,
) -> AggRecipe {
    AggRecipe {
        exec: Exec {
            prover: 0,
            rate: rate - 1,
        },
        xmss,
        sphincs,
        blobs,
        children,
        output: OutputSel::All,
    }
}

/// Base `i`'s aggregation.
pub fn base(i: u8) -> AggRecipe {
    match i % BASES as u8 {
        0 => agg(1, xmss_n(1), vec![], None, vec![]),
        1 => agg(2, xmss_n(2), sphincs_n(1), None, vec![]),
        2 => agg(1, vec![], vec![], blobs(1, vec![BlobPattern::Counter]), vec![]),
        3 => agg(3, vec![], sphincs_n(1), None, vec![]),
        4 => agg(1, xmss_n(1), vec![], None, vec![0]),
        5 => agg(4, vec![], vec![], None, vec![0, 1]),
        6 => AggRecipe {
            output: OutputSel::Only {
                keep_xmss: 0b101,
                keep_sphincs: 0,
                da: crate::recipe::DaSel::None,
                unsorted: false,
            },
            ..agg(1, xmss_n(3), vec![], None, vec![])
        },
        _ => agg(2, xmss_n(1), vec![], blobs(2, vec![BlobPattern::Seeded(7)]), vec![2]),
    }
}

/// Base `i`'s witness and public input, built once.
pub fn base_witness(state: &State, i: u8) -> Arc<(crate::recipe::Witness, [verifier::E; 2])> {
    let i = i % BASES as u8;
    if let Some(built) = state.guest_bases.lock().unwrap().get(&i) {
        return built.clone();
    }
    let recipe = base(i);
    let built = state_inputs(state, &recipe)
        .witness(recipe.exec.log_inv_rate())
        .unwrap_or_else(|e| panic!("guest base {i} builds its witness: {e}"));
    let built = Arc::new(built);
    state.guest_bases.lock().unwrap().insert(i, built.clone());
    built
}

impl Recipe for GuestRecipe {
    fn exec_mut(&mut self) -> &mut Exec {
        &mut self.exec
    }

    fn execute(&self, state: &State) -> Option<Outcome> {
        let built = base_witness(state, self.base);
        let (mut witness, public_input) = (built.0.clone(), built.1);
        apply_witness_edits(&mut witness, &self.edits);
        let rate = self.exec.log_inv_rate();
        let (index, choice) = state.prover(self.exec.prover);
        let guest = aggregation::unified_guest();
        let result = with_prover(
            choice,
            || StableProver::prove(guest, &witness, public_input, rate),
            || ExperimentalProver::prove(guest, &witness, public_input, rate),
        );
        Some(
            match result {
                Ok((_, stats)) => Kind::Proved {
                    stats,
                    rate,
                    prover: index,
                },
                Err(message) => Kind::ProveErr { message },
            }
            .into(),
        )
    }
}

pub fn run(state: &State, codec: Codec, data: &[u8]) {
    super::run(state, codec, data, None);
}
