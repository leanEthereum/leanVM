//! `aggregate-forge`: a small honest node with one edit to its hint streams (a cell, an entry's length, an entry moved,
//! dropped or repeated). The guest must refuse it, or prove exactly the honest proof, which it does when the edit
//! touches nothing it reads: another proof of the same statement means the guest took a witness the honest host would
//! not give, which the claims do not justify.

use super::{Inputs, distinct, fixtures, openings};
use crate::{Ctx, Finding, Outcome, Rng, Source};
use aggregation::fuzzing::{forge_next, take_refusal};
use primitives::field::F192;
use std::cell::RefCell;
use std::rc::Rc;

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let f = fixtures(ctx)?;
    let mut inputs = Inputs {
        rate: src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
        ..Default::default()
    };
    let n_xmss = src.size(3);
    inputs.xmss = distinct(src, f.xmss.len(), n_xmss)
        .into_iter()
        .map(|i| f.xmss[i].clone())
        .collect();
    let n_sphincs = src.size(2);
    inputs.sphincs = distinct(src, f.sphincs.len(), n_sphincs)
        .into_iter()
        .map(|i| f.sphincs[i].clone())
        .collect();
    let n_pcs = if src.chance(1, 4) { src.range(1, 2) } else { 0 };
    inputs.lean_pcs = openings(src, n_pcs);
    if src.chance(1, 4) {
        let n = src.range(1, 2);
        inputs.blobs = (0..n).map(|_| src.u64()).collect();
    }
    for _ in 0..src.size(2) {
        inputs.children.push(f.children[src.below(f.children.len())].clone());
    }
    let mut rng = src.rng();
    let edit = Rc::new(RefCell::new(None));
    let report = edit.clone();
    forge_next(move |streams| *report.borrow_mut() = forge(&mut rng, streams));
    let result = inputs.aggregate();
    let Some(edit) = edit.borrow_mut().take() else {
        ctx.note("no edit");
        return Ok(());
    };
    let stream = edit.split(':').next().unwrap_or_default().to_string();
    let (claims, proof) = match result {
        Err(e) => {
            let refusal = take_refusal().unwrap_or_else(|| format!("{e}"));
            // The function that refused, for coverage: `(in function (path:line))`.
            let at = refusal.rsplit(" (in ").next().unwrap_or_default();
            ctx.note(format!(
                "{stream}: refused in {}",
                at.split(" (").next().unwrap_or_default()
            ));
            return Ok(());
        }
        Ok(node) => node,
    };
    let honest = inputs
        .aggregate()
        .map_err(|e| Finding::high("forge: an honest node fails", format!("{e}: {}", inputs.describe())))?;
    if proof.to_bytes() == honest.1.to_bytes() {
        ctx.note(format!("{stream}: unread"));
        return Ok(());
    }
    let verifies = proof.verify(&claims);
    Err(Finding::critical(
        format!("forge: the guest accepts an edited {stream} hint"),
        format!("{edit}; the forged proof verifies: {verifies}; {}", inputs.describe()),
    ))
}

/// An edit of `streams`, `None` if it changed nothing.
fn forge(rng: &mut Rng, streams: &mut [(String, Vec<Vec<F192>>)]) -> Option<String> {
    let live: Vec<usize> = (0..streams.len()).filter(|&s| !streams[s].1.is_empty()).collect();
    if live.is_empty() {
        return None;
    }
    let (name, entries) = &mut streams[live[rng.below(live.len() as u64) as usize]];
    let below = |rng: &mut Rng, n: usize| rng.below(n as u64) as usize;
    let e = below(rng, entries.len());
    let before = entries.clone();
    let what = match rng.below(8) {
        0..=4 if !entries[e].is_empty() => {
            let c = below(rng, entries[e].len());
            let mut limbs = entries[e][c].to_limbs();
            match rng.below(5) {
                0 => limbs[below(rng, 3)] ^= 1 << rng.below(64),
                1 => limbs = [rng.next_u64(), rng.next_u64(), rng.next_u64()],
                2 => limbs = [rng.below(4), 0, 0],
                3 => limbs = [limbs[0].wrapping_add(1), limbs[1], limbs[2]],
                _ => limbs = [0; 3],
            }
            entries[e][c] = F192::from_limbs(limbs);
            format!("entry {e} of {} cell {c}", entries.len())
        }
        5 => {
            let other = below(rng, entries.len());
            entries.swap(e, other);
            format!("entries {e} and {other} swapped")
        }
        6 => {
            entries.remove(e);
            format!("entry {e} of {} dropped", before.len())
        }
        _ => {
            let again = entries[e].clone();
            entries.insert(e, again);
            format!("entry {e} repeated")
        }
    };
    (*entries != before).then(|| format!("{name}: {what}"))
}
