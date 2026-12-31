//! `aggregate-forge`: a small honest node with one edit to its hint streams (a cell, an entry moved, dropped or
//! repeated). The guest must refuse it, or prove exactly the honest proof, which it does when no memory cell changes.
//! Another proof of the same statement means the guest took a witness the honest host would not give: Critical, but for
//! the cells [`benign`] names, which the guest never reads.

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
    let (claims, proof) = match result {
        Err(e) => {
            let refusal = take_refusal().unwrap_or_else(|| format!("{e}"));
            // The function that refused, for coverage: `(in function (path:line))`.
            let at = refusal.rsplit(" (in ").next().unwrap_or_default();
            let at = at.split(" (").next().unwrap_or_default();
            ctx.note(format!("{}: refused in {at}", edit.stream));
            return Ok(());
        }
        Ok(node) => node,
    };
    let honest = inputs
        .aggregate()
        .map_err(|e| Finding::high("forge: an honest node fails", format!("{e}: {}", inputs.describe())))?;
    if proof.to_bytes() == honest.1.to_bytes() {
        ctx.note(format!("{}: unread", edit.stream));
        return Ok(());
    }
    let detail = format!(
        "{}; the forged proof verifies: {}; {}",
        edit.what,
        proof.verify(&claims),
        inputs.describe()
    );
    match benign(&edit) {
        Some(Benign::Known(why)) => {
            ctx.note(format!("{}: accepted, {why}", edit.stream));
            Ok(())
        }
        Some(Benign::Documented(why)) => Err(Finding::low(
            format!("forge: the guest accepts an edited {} hint ({why})", edit.stream),
            detail,
        )),
        None => Err(Finding::critical(
            format!("forge: the guest accepts an edited {} hint", edit.stream),
            detail,
        )),
    }
}

/// One edit of the hint streams.
struct Edit {
    stream: String,
    what: String,
    /// A single cell's edit: whether its honest value was zero, and whether it sits past the entry's last nonzero cell.
    cell: Option<(bool, bool)>,
}

enum Benign {
    /// Cells the guest never reads: the edit changes the memory the proof commits, not what the guest computes.
    Known(&'static str),
    /// Cells `aggregation` documents as unconstrained and harmless, kept as Low to triage.
    Documented(&'static str),
}

/// Whether an accepted edit touches only cells the guest does not read, or that `aggregation` documents as free.
fn benign(edit: &Edit) -> Option<Benign> {
    let (zero, past_data) = edit.cell?;
    match edit.stream.as_str() {
        // A proof's scalars, zero-padded to the guest's fixed capacity.
        "stream" | "lean_pcs_stream" if past_data => Some(Benign::Known("the stream's zero padding")),
        // Cap nodes no query reaches are hinted as zero (`merkle_hints`, `tree_hints`).
        "merkle_caps" | "lean_pcs_caps" if zero => Some(Benign::Known("an unreached cap node")),
        "merkle_caps" | "lean_pcs_caps" | "merkle_cap_active" | "lean_pcs_cap_active" => {
            Some(Benign::Documented("a cap cell no path needs"))
        }
        // The guest certifies the push and count sides' order and never reads the pull side's.
        "block_group_order" => Some(Benign::Documented("the pull side's order")),
        _ => None,
    }
}

/// An edit of `streams`, `None` if it changed nothing.
fn forge(rng: &mut Rng, streams: &mut [(String, Vec<Vec<F192>>)]) -> Option<Edit> {
    let live: Vec<usize> = (0..streams.len()).filter(|&s| !streams[s].1.is_empty()).collect();
    if live.is_empty() {
        return None;
    }
    let (name, entries) = &mut streams[live[rng.below(live.len() as u64) as usize]];
    let below = |rng: &mut Rng, n: usize| rng.below(n as u64) as usize;
    let e = below(rng, entries.len());
    let before = entries.clone();
    let mut cell = None;
    let what = match rng.below(8) {
        0..=4 if !entries[e].is_empty() => {
            let c = below(rng, entries[e].len());
            let honest = entries[e][c];
            let last = entries[e].iter().rposition(|&x| x != F192::ZERO);
            cell = Some((honest == F192::ZERO, last.is_none_or(|last| c > last)));
            let mut limbs = honest.to_limbs();
            match rng.below(5) {
                0 => limbs[below(rng, 3)] ^= 1 << rng.below(64),
                1 => limbs = [rng.next_u64(), rng.next_u64(), rng.next_u64()],
                2 => limbs = [rng.below(4), 0, 0],
                3 => limbs = [limbs[0].wrapping_add(1), limbs[1], limbs[2]],
                _ => limbs = [0; 3],
            }
            entries[e][c] = F192::from_limbs(limbs);
            format!("entry {e} of {} cell {c} of {}", entries.len(), entries[e].len())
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
    (*entries != before).then(|| Edit {
        stream: name.clone(),
        what: format!("{name}: {what}"),
        cell,
    })
}
