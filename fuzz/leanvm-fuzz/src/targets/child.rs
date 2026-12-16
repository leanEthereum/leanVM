//! The `child` target: a stored child with its proof bytes and claims edited, through `aggregate`.

use super::{Kind, Outcome, Recipe};
use crate::State;
use crate::codec::Codec;
use crate::recipe::{ChildRecipe, ClaimEdit, Exec};
use crate::setup::with_prover;
use aggregation::{AggregateClaims, AggregateProof, OutputClaims};
use experimental_dispatch::ExperimentalProver;
use stable_lean_vm_core::StableProver;

/// `edits` applied in order to `claims`, every index modulo its list's length.
pub fn apply_claim_edits(claims: &mut AggregateClaims, edits: &[ClaimEdit]) {
    for edit in edits {
        let xmss = &mut claims.lean_xmss;
        let n = xmss.len();
        match edit {
            ClaimEdit::DropXmss(i) if n > 0 => {
                xmss.remove(usize::from(*i) % n);
            }
            ClaimEdit::DropSphincs(i) if !claims.lean_sphincs.is_empty() => {
                let n = claims.lean_sphincs.len();
                claims.lean_sphincs.remove(usize::from(*i) % n);
            }
            ClaimEdit::SwapXmss(a, b) if n > 0 => xmss.swap(usize::from(*a) % n, usize::from(*b) % n),
            ClaimEdit::DupXmss(i) if n > 0 => {
                let i = usize::from(*i) % n;
                xmss.insert(i, xmss[i]);
            }
            ClaimEdit::FlipMsgBit { which, bit } if n > 0 => {
                xmss[usize::from(*which) % n].1[usize::from(*bit / 8)] ^= 1 << (bit % 8);
            }
            ClaimEdit::SetDa(root) => claims.da_commitment = *root,
            _ => {}
        }
    }
}

impl Recipe for ChildRecipe {
    fn exec_mut(&mut self) -> &mut Exec {
        &mut self.exec
    }

    fn execute(&self, state: &State) -> Option<Outcome> {
        let store = &state.store;
        let base = &store[usize::from(self.base) % store.len()];
        let (bytes, applied) = crate::proofmap::apply(&base.bytes, &base.map, &self.proof_edits);
        let proof = AggregateProof::from_bytes(&bytes)?;
        let mut claims = base.claims.clone();
        apply_claim_edits(&mut claims, &self.claim_edits);
        let mut children = vec![(claims, proof)];
        children.extend(self.siblings.iter().map(|&i| {
            let entry = &store[usize::from(i) % store.len()];
            (entry.claims.clone(), entry.proof.clone())
        }));
        let xmss: Vec<_> = self.xmss.iter().map(|sel| state.signers().xmss(sel)).collect();
        let rate = self.exec.log_inv_rate();
        let (_, choice) = state.prover(self.exec.prover);
        let result = with_prover(
            choice,
            || aggregation::aggregate::<StableProver>(&children, xmss.clone(), vec![], None, OutputClaims::All, rate),
            || {
                aggregation::aggregate::<ExperimentalProver>(
                    &children,
                    xmss.clone(),
                    vec![],
                    None,
                    OutputClaims::All,
                    rate,
                )
            },
        );
        Some(
            Kind::Child {
                result: result.map(drop),
                regions: applied.regions,
                resized_rows: applied.resized_rows,
            }
            .into(),
        )
    }
}

pub fn run(state: &State, codec: Codec, data: &[u8]) {
    super::run(state, codec, data, None);
}
