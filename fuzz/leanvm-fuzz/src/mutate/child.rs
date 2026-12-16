//! Operators on `child` recipes, among them a `Resize` whose padding is searched so that the resized child still
//! walks.

use super::common::{exec, random_xmss, vec_op};
use super::{Ctx, Log, Mutate};
use crate::proofmap;
use crate::recipe::{AnnouncedField, ChildRecipe, ClaimEdit, ProofEdit, Region, ScalarVal};
use crate::store::StoreEntry;
use aggregation::AggregateProof;
use rand::Rng;
use verifier::VerifierError;

const MAX_REPLAYS: usize = 24;

fn random_scalar<R: Rng>(rng: &mut R) -> ScalarVal {
    match rng.random_range(0..7) {
        0 => ScalarVal::Zero,
        1 => ScalarVal::One,
        // Half of them small: an announced table of a few rows is where layouts change shape.
        2 => ScalarVal::Small(if rng.random() {
            rng.random_range(0..32)
        } else {
            rng.random()
        }),
        3 => ScalarVal::Pow2(rng.random_range(0..64)),
        4 => ScalarVal::Pow2Minus1(rng.random_range(0..64)),
        5 => ScalarVal::Pow2Plus1(rng.random_range(0..64)),
        _ => ScalarVal::Full(rng.random()),
    }
}

/// A region, `None` for an absolute `Raw` edit, by the weights `Openings` 30, `PostKeccak` 20, `Keccak` 15,
/// `PreKeccak` 15, `Root` 5, `Announced` 5, `Defer` 5, `Raw` 5.
fn random_region<R: Rng>(rng: &mut R) -> Option<Region> {
    let roll = rng.random_range(0..100);
    Some(match roll {
        0..30 => Region::Openings,
        30..50 => Region::PostKeccak,
        50..65 => Region::Keccak,
        65..80 => Region::PreKeccak,
        80..85 => Region::Root,
        85..90 => Region::Announced,
        90..95 => Region::Defer,
        _ => return None,
    })
}

fn random_edit<R: Rng>(rng: &mut R) -> ProofEdit {
    let Some(region) = random_region(rng) else {
        return ProofEdit::Raw {
            at: rng.random(),
            bytes: (0..rng.random_range(1..=16)).map(|_| rng.random()).collect(),
        };
    };
    match rng.random_range(0..4) {
        0 => ProofEdit::FlipBit {
            region,
            at: rng.random(),
            bit: rng.random(),
        },
        1 => ProofEdit::SetScalar {
            region,
            at: rng.random(),
            value: random_scalar(rng),
        },
        2 => ProofEdit::SwapScalars {
            region,
            a: rng.random(),
            b: rng.random(),
        },
        _ => ProofEdit::ZeroRun {
            region,
            at: rng.random(),
            len: rng.random_range(1..8),
        },
    }
}

/// The padding, in `[-n_scalars, n_scalars]`, that makes `edits` then a resize of `field` to `value` walk: binary
/// search on the replay's verdict (exhausted: more, not consumed: less), at most [`MAX_REPLAYS`] replays. `0` when
/// none walks.
pub fn search_pad(entry: &StoreEntry, edits: &[ProofEdit], field: &AnnouncedField, value: &ScalarVal) -> i32 {
    let n = entry.map.n_scalars as i32;
    let replay = |pad: i32| -> Option<Result<(), VerifierError>> {
        let mut all = edits.to_vec();
        all.push(ProofEdit::Resize {
            field: field.clone(),
            value: value.clone(),
            pad,
        });
        let (bytes, _) = proofmap::apply(&entry.bytes, &entry.map, &all);
        let proof = AggregateProof::from_bytes(&bytes)?;
        // The replay runs inside afl-fuzz: a panic there would end the campaign.
        std::panic::catch_unwind(|| proof.__replay(&entry.claims).map(drop)).ok()
    };
    let (mut lo, mut hi) = (-n, n);
    for _ in 0..MAX_REPLAYS {
        if lo > hi {
            break;
        }
        let pad = lo + (hi - lo) / 2;
        match replay(pad) {
            Some(Ok(())) => return pad,
            Some(Err(VerifierError::ProofExhausted)) => lo = pad + 1,
            Some(Err(VerifierError::ProofNotConsumed)) => hi = pad - 1,
            _ => break,
        }
    }
    0
}

fn mutate_edit<R: Rng>(edit: &mut ProofEdit, rng: &mut R, log: &mut Log) {
    match edit {
        ProofEdit::FlipBit { at, bit, .. } => {
            if rng.random() {
                *at = rng.random()
            } else {
                *bit = rng.random()
            }
        }
        ProofEdit::SetScalar { at, value, .. } => {
            if rng.random() {
                *at = rng.random()
            } else {
                *value = random_scalar(rng)
            }
        }
        ProofEdit::SwapScalars { a, b, .. } => {
            *a = rng.random();
            *b = rng.random();
        }
        ProofEdit::ZeroRun { at, len, .. } => {
            *at = rng.random();
            *len = rng.random_range(1..32);
        }
        ProofEdit::Truncate { at } | ProofEdit::Raw { at, .. } => *at = rng.random(),
        ProofEdit::Append { bytes } => bytes.push(rng.random()),
        ProofEdit::Resize { value, .. } => *value = random_scalar(rng),
    }
    log.push("child.edit_field");
}

impl Mutate for ChildRecipe {
    fn mutate<R: Rng>(&mut self, ctx: &Ctx, rng: &mut R, log: &mut Log) {
        let roll = rng.random_range(0..100);
        match roll {
            0..40 if self.proof_edits.len() < 8 => {
                self.proof_edits.push(random_edit(rng));
                log.push("child.add_edit");
            }
            40..50 if self.proof_edits.len() < 8 && !ctx.store.is_empty() => {
                let entry = &ctx.store[usize::from(self.base) % ctx.store.len()];
                let field = match rng.random_range(0..8) {
                    0 => AnnouncedField::LogMemory,
                    7 => AnnouncedField::Rate,
                    t => AnnouncedField::Rows(t - 1),
                };
                let value = random_scalar(rng);
                let pad = search_pad(entry, &self.proof_edits, &field, &value);
                self.proof_edits.push(ProofEdit::Resize { field, value, pad });
                log.push("child.resize");
            }
            50..65 if !self.proof_edits.is_empty() => {
                let i = rng.random_range(0..self.proof_edits.len());
                mutate_edit(&mut self.proof_edits[i], rng, log);
            }
            65..72 if !self.proof_edits.is_empty() => {
                self.proof_edits.remove(rng.random_range(0..self.proof_edits.len()));
                log.push("child.delete_edit");
            }
            72..80 => vec_op(&mut self.claim_edits, 4, rng, log, |rng| match rng.random_range(0..6) {
                0 => ClaimEdit::DropXmss(rng.random()),
                1 => ClaimEdit::DropSphincs(rng.random()),
                2 => ClaimEdit::SwapXmss(rng.random(), rng.random()),
                3 => ClaimEdit::DupXmss(rng.random()),
                4 => ClaimEdit::FlipMsgBit {
                    which: rng.random(),
                    bit: rng.random(),
                },
                _ => ClaimEdit::SetDa(rng.random::<bool>().then(|| rng.random())),
            }),
            80..87 => vec_op(&mut self.siblings, 3, rng, log, |rng| rng.random()),
            87..92 => vec_op(&mut self.xmss, 2, rng, log, random_xmss),
            92..96 => {
                self.base = if ctx.store.is_empty() {
                    rng.random()
                } else {
                    rng.random_range(0..ctx.store.len() as u16)
                };
                log.push("child.base");
            }
            _ => exec(&mut self.exec, rng, log),
        }
    }

    fn crossover(&mut self, other: &Self, log: &mut Log) {
        self.proof_edits.extend(other.proof_edits.iter().cloned());
        self.proof_edits.truncate(8);
        log.push("child.crossover");
    }
}
