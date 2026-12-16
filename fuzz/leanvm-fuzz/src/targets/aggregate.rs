//! The `aggregate` target: raw signatures, blobs and stored children through `aggregate`.

use super::{AggFacts, Kind, Outcome, Recipe};
use crate::State;
use crate::codec::Codec;
use crate::generate::signers::{Signers, SphincsSigner, XmssSigner};
use crate::recipe::{AggRecipe, DaSel, Exec, OutputSel};
use crate::setup::with_prover;
use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims};
use experimental_dispatch::ExperimentalProver;
use isa::Prover;
use lean_da::BlobMatrix;
use stable_lean_vm_core::StableProver;
use std::sync::Arc;

pub type Child = (AggregateClaims, AggregateProof);

/// What `aggregate` takes, built from a recipe.
pub struct Inputs {
    pub children: Vec<Child>,
    pub xmss: Vec<XmssSigner>,
    pub sphincs: Vec<SphincsSigner>,
    pub blobs: Option<Arc<BlobMatrix>>,
    pub only: Option<AggregateClaims>,
    pub facts: AggFacts,
}

impl Inputs {
    /// `aggregate` on `P` at `rate`.
    pub fn aggregate<P: Prover>(
        &self,
        rate: usize,
    ) -> Result<(AggregateClaims, AggregateProof, isa::Stats), AggregateError> {
        let output = self.only.as_ref().map_or(OutputClaims::All, OutputClaims::Only);
        aggregation::aggregate::<P>(
            &self.children,
            self.xmss.clone(),
            self.sphincs.clone(),
            self.blobs.as_deref(),
            output,
            rate,
        )
    }

    /// `aggregation::__witness` on the stable prover at `rate`.
    pub fn witness(&self, rate: usize) -> Result<(crate::recipe::Witness, [verifier::E; 2]), AggregateError> {
        let output = self.only.as_ref().map_or(OutputClaims::All, OutputClaims::Only);
        aggregation::__witness::<StableProver>(
            &self.children,
            self.xmss.clone(),
            self.sphincs.clone(),
            self.blobs.as_deref(),
            output,
            rate,
        )
    }
}

/// The sorted, deduplicated claims, with position `j < 64` kept when bit `j` of `keep` is set.
fn kept<T: Ord + Copy>(mut claims: Vec<T>, keep: u64) -> Vec<T> {
    claims.sort();
    claims.dedup();
    claims
        .into_iter()
        .take(64)
        .enumerate()
        .filter(|(j, _)| keep >> j & 1 == 1)
        .map(|(_, c)| c)
        .collect()
}

/// The inputs of `recipe`, its children given with their store depths and its blobs' matrix.
pub fn inputs(
    signers: &Signers,
    children: Vec<(Child, usize)>,
    blobs: Option<Arc<BlobMatrix>>,
    recipe: &AggRecipe,
) -> Inputs {
    let xmss: Vec<XmssSigner> = recipe.xmss.iter().map(|sel| signers.xmss(sel)).collect();
    let sphincs: Vec<SphincsSigner> = recipe.sphincs.iter().map(|sel| signers.sphincs(sel)).collect();
    let max_child_depth = children.iter().map(|(_, depth)| *depth).max().unwrap_or(0);
    let children: Vec<Child> = children.into_iter().map(|(child, _)| child).collect();
    let only = match &recipe.output {
        OutputSel::All => None,
        OutputSel::Only {
            keep_xmss,
            keep_sphincs,
            da,
            unsorted,
        } => {
            let xmss_claims = xmss.iter().map(|(pk, m, _)| (*pk, *m));
            let xmss_claims = xmss_claims.chain(children.iter().flat_map(|(c, _)| c.lean_xmss.iter().copied()));
            let sphincs_claims = sphincs.iter().map(|(pk, m, _)| (*pk, *m));
            let sphincs_claims =
                sphincs_claims.chain(children.iter().flat_map(|(c, _)| c.lean_sphincs.iter().copied()));
            let mut claims = AggregateClaims {
                lean_xmss: kept(xmss_claims.collect(), *keep_xmss),
                lean_sphincs: kept(sphincs_claims.collect(), *keep_sphincs),
                da_commitment: match da {
                    DaSel::None => None,
                    DaSel::Own => blobs.as_ref().map(|m| m.commitment()),
                    DaSel::Child(c) if !children.is_empty() => {
                        children[usize::from(*c) % children.len()].0.da_commitment
                    }
                    DaSel::Child(_) => None,
                    DaSel::Wrong(root) => Some(*root),
                },
            };
            if *unsorted {
                if claims.lean_xmss.len() >= 2 {
                    claims.lean_xmss.swap(0, 1);
                }
                if claims.lean_sphincs.len() >= 2 {
                    claims.lean_sphincs.swap(0, 1);
                }
            }
            Some(claims)
        }
    };
    let facts = AggFacts {
        xmss: xmss.len(),
        sphincs: sphincs.len(),
        blobs: blobs.is_some(),
        only: only.is_some(),
        max_child_depth,
    };
    Inputs {
        children,
        xmss,
        sphincs,
        blobs,
        only,
        facts,
    }
}

/// The inputs of `recipe` against the process's store.
pub fn state_inputs(state: &State, recipe: &AggRecipe) -> Inputs {
    let children = if state.store.is_empty() {
        Vec::new()
    } else {
        recipe
            .children
            .iter()
            .map(|&i| {
                let entry = &state.store[usize::from(i) % state.store.len()];
                ((entry.claims.clone(), entry.proof.clone()), entry.depth)
            })
            .collect()
    };
    let blobs = recipe.blobs.as_ref().map(|b| state.blob_matrix(b));
    inputs(state.signers(), children, blobs, recipe)
}

impl Recipe for AggRecipe {
    fn exec_mut(&mut self) -> &mut Exec {
        &mut self.exec
    }

    fn execute(&self, state: &State) -> Option<Outcome> {
        let inputs = state_inputs(state, self);
        let rate = self.exec.log_inv_rate();
        let (index, choice) = state.prover(self.exec.prover);
        let result = with_prover(
            choice,
            || inputs.aggregate::<StableProver>(rate),
            || inputs.aggregate::<ExperimentalProver>(rate),
        );
        let kind = match result {
            Ok((_, _, stats)) => Kind::Proved {
                stats,
                rate,
                prover: index,
            },
            Err(error) => Kind::AggErr { error },
        };
        Some(Outcome {
            kind,
            generated: false,
            agg: Some(inputs.facts),
        })
    }
}

pub fn run(state: &State, codec: Codec, data: &[u8]) {
    super::run(state, codec, data, None);
}
