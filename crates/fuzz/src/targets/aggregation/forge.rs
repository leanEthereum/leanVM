//! `aggregate-forge`: a small honest node with one edit to its hint streams (a cell, an entry moved, dropped or
//! repeated), its statement the honest one. The guest must refuse it, or prove exactly the honest proof, which it does
//! when no memory cell changes: any other accepted edit is a witness the honest host would not give, Critical. Edits of
//! the cells [`free`] names are never drawn: the guest leaves them unconstrained, by design.

use super::{Inputs, distinct, fixtures, openings};
use crate::{Ctx, Finding, Outcome, Rng, Source};
use aggregation::fuzzing::{forge_next, take_refusal};
use primitives::field::{F192, g_pow};
use std::cell::RefCell;
use std::rc::Rc;

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let f = fixtures(ctx)?;
    let mut inputs = Inputs {
        rate: src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
        ..Default::default()
    };
    let n_xmss = src.size(3);
    inputs.xmss = distinct(src, &f.xmss, n_xmss);
    let n_sphincs = src.size(2);
    inputs.sphincs = distinct(src, &f.sphincs, n_sphincs);
    let n_pcs = if src.chance(1, 4) { src.range(1, 2) } else { 0 };
    inputs.lean_pcs = openings(src, n_pcs);
    if src.chance(1, 4) {
        let n = src.range(1, 2);
        inputs.blobs = (0..n).map(|_| src.u64()).collect();
    }
    for _ in 0..src.size(2) {
        inputs.children.push(f.children[src.below(f.children.len())].clone());
    }
    if !inputs.fits_memory() {
        ctx.note("past the memory limit");
        return Ok(());
    }
    let read = Read::of(&inputs);
    let mut rng = src.rng();
    let edit = Rc::new(RefCell::new(None));
    let report = edit.clone();
    forge_next(move |streams| *report.borrow_mut() = forge(&mut rng, streams, &read));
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
            let at = at.split(" (").next().unwrap_or_default();
            ctx.note(format!("{stream}: refused in {at}"));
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
    Err(Finding::critical(
        format!("forge: the guest accepts an edited {stream} hint"),
        format!(
            "{edit}; the forged proof verifies: {}; {}",
            proof.verify(&claims),
            inputs.describe()
        ),
    ))
}

/// How many scalars the guest reads of each zero-padded proof stream: each child's (`stream`), each opening proof's
/// (`lean_pcs_stream`), in the order the node hints them. `None` where the replay fails: nothing is then free.
struct Read {
    children: Vec<Option<usize>>,
    lean_pcs: Vec<Option<usize>>,
    blobs: bool,
}

impl Read {
    fn of(inputs: &Inputs) -> Self {
        // The replay under the child's own statement: its query positions, and so the paths it reads, follow from it.
        let children = (inputs.children.iter())
            .map(|(claims, proof)| {
                let mut len = None;
                proof.__verify_with(claims, |program, public_input, bytes| {
                    let summary = verifier::replay_unchecked(program.bytecode(), public_input, bytes);
                    len = summary.ok().map(|s| s.read.scalars.len());
                    true
                });
                len
            })
            .collect();
        let lean_pcs = (inputs.lean_pcs.iter())
            .map(|(claim, proof)| lean_pcs::replay(claim, proof).ok().map(|r| r.scalars.len()))
            .collect();
        Self {
            children,
            lean_pcs,
            blobs: !inputs.blobs.is_empty(),
        }
    }
}

/// Whether setting cell `c` of entry `e` of stream `name` to `new` leaves the guest's checks as they were, by design:
/// - `stream`, `lean_pcs_stream`: the zero padding past the scalars the proof's replay reads. The guest reads a proof's
///   scalars by a cursor in protocol order (`verify_sub`, `InnerProofVerification.lean`; `lean_pcs_open`), and never
///   past them.
/// - `block_group_order`: the pull side's ranks. `verify_sub` certifies the push and count sides' ranks only
///   (`InnerProofVerification.lean`, `for cert in [0:2]`), the pull side aliasing push's, whose blocks match it
///   (`placeholders.rs`, "push/pull kappa sources must match"); `groupOrder` is read nowhere else.
/// - a Merkle cap's node whose parent is not hashed (`verifyMerkleCap`, `MerklePaths.lean`; `leanPcsCap`), and node 0;
///   a cap flag no path reaches: cells 0 and 1, an unflagged cap leaf under a hashed parent; and a flagged internal
///   node's flag set to another nonzero value, since the guest reads a flag only as zero or not.
/// - `wots_chain`: the start, a word a chain, of a chain whose digit is the top one: the chain is its own end, which
///   rides the key's stream (`wotsChain`, `WotsC.lean`).
/// - `child_mono`: another value than `g` for one that is not `g`, the guest reading it only as `g` or not
///   (`childClaimListDigest`, `StatementsAndClaimLists.lean`).
/// - `da_pick`: without blobs, another slot holding the same DA digest, which the statement publishes alike: a child's
///   (`child_da`) or the node's own, which holds zeros.
fn free(streams: &[(String, Vec<Vec<F192>>)], read: &Read, name: &str, e: usize, c: usize, new: F192) -> bool {
    let entry = |stream: &str| Some(&streams.iter().find(|(n, _)| n == stream)?.1[e]);
    match name {
        "stream" => read.children.get(e).copied().flatten().is_some_and(|len| c >= len),
        "lean_pcs_stream" => read.lean_pcs.get(e).copied().flatten().is_some_and(|len| c >= len),
        "block_group_order" => entry(name)
            .and_then(|entry| pull_side(entry))
            .is_some_and(|pull| pull.contains(&c)),
        // Two cells a node, node 0 first; flags one a node.
        "merkle_caps" => entry("merkle_cap_active").is_some_and(|flags| cap_node_free(flags, c / 2)),
        "merkle_cap_active" => entry(name).is_some_and(|flags| cap_flag_free(flags, c, new)),
        // Three cells a node from node 1; flags from node 2.
        "lean_pcs_caps" => entry("lean_pcs_cap_active").is_some_and(|flags| cap_node_free(&shifted(flags), 1 + c / 3)),
        "lean_pcs_cap_active" => entry(name).is_some_and(|flags| cap_flag_free(&shifted(flags), c + 2, new)),
        "wots_chain" => top_digits(streams, e).is_some_and(|top| top.get(c) == Some(&true)),
        "child_mono" => {
            let g = F192::from(g_pow(1));
            entry(name).is_some_and(|mono| mono[c] != g && new != g)
        }
        "da_pick" if !read.blobs => {
            let digests = streams
                .iter()
                .find(|(n, _)| n == "child_da")
                .map_or(&[][..], |(_, d)| d);
            let slot = |x| {
                let k = exponent(x, digests.len() + 1)?;
                Some(digests.get(k).map_or([F192::ZERO; 2], |d| [d[0], d[1]]))
            };
            entry(name).is_some_and(|pick| slot(pick[c]).is_some() && slot(pick[c]) == slot(new))
        }
        _ => false,
    }
}

/// `n` with `count(n) = g^n` the cell `x`, below `bound`.
fn exponent(x: F192, bound: usize) -> Option<usize> {
    (0..bound).find(|&n| F192::from(g_pow(n)) == x)
}

/// Whether each chain of `wots_chain`'s entry `e` has the top digit: the raw leanXMSS signatures' entries come first,
/// their digits four a cell in base 4 (`lx_digits`), then a leanSPHINCS layer's each, a digit a cell in base 16
/// (`sp_digits`).
fn top_digits(streams: &[(String, Vec<Vec<F192>>)], e: usize) -> Option<Vec<bool>> {
    let stream = |name: &str| streams.iter().find(|(n, _)| n == name).map(|(_, entries)| entries);
    let n_xmss = stream("lx_digits").map_or(0, Vec::len);
    if e < n_xmss {
        let (base, group) = (lean_xmss::internals::CHAIN_LEN, 4);
        let mut top = Vec::new();
        for &cell in &stream("lx_digits")?[e] {
            let v = exponent(cell, base.pow(group))?;
            top.extend((0..group).map(|r| v / base.pow(group - 1 - r) % base == base - 1));
        }
        Some(top)
    } else {
        let base = lean_sphincs::internals::CHAIN_LEN;
        (stream("sp_digits")?.get(e - n_xmss)?.iter())
            .map(|&cell| exponent(cell, base).map(|d| d == base - 1))
            .collect()
    }
}

/// leanPCS's cap flags from node 2 as a flag per node from node 0, the root's set.
fn shifted(flags: &[F192]) -> Vec<F192> {
    [F192::ZERO, F192::ONE]
        .into_iter()
        .chain(flags.iter().copied())
        .collect()
}

/// Whether the guest hashes node `k` of a cap: the root always, another node when flagged.
fn hashed(flags: &[F192], k: usize) -> bool {
    k == 1 || flags[k] != F192::ZERO
}

fn cap_node_free(flags: &[F192], k: usize) -> bool {
    k == 0 || (k >= 2 && !hashed(flags, k / 2))
}

fn cap_flag_free(flags: &[F192], k: usize, new: F192) -> bool {
    let leaves = flags.len() / 2;
    k < 2
        || (k >= leaves && flags[k] == F192::ZERO && hashed(flags, k / 2))
        || (k < leaves && flags[k] != F192::ZERO && new != F192::ZERO)
}

/// The cells of the pull side's ranks in an honest `block_group_order` entry: the push side's ranks are `count` of
/// `0..P`, the first `P` cells, and the pull side's the next `P`.
fn pull_side(entry: &[F192]) -> Option<std::ops::Range<usize>> {
    let ranks: Vec<usize> = (entry.iter())
        .map(|&x| exponent(x, entry.len()))
        .collect::<Option<_>>()?;
    let p = (1..=entry.len() / 2).find(|&p| {
        let mut push = ranks[..p].to_vec();
        push.sort_unstable();
        push.iter().copied().eq(0..p)
    })?;
    let mut pull = ranks[p..2 * p].to_vec();
    pull.sort_unstable();
    pull.iter().copied().eq(p..2 * p).then_some(p..2 * p)
}

/// An edit of `streams` that changes a cell [`free`] does not name, `None` if none was drawn.
fn forge(rng: &mut Rng, streams: &mut [(String, Vec<Vec<F192>>)], read: &Read) -> Option<String> {
    let live: Vec<usize> = (0..streams.len()).filter(|&s| !streams[s].1.is_empty()).collect();
    if live.is_empty() {
        return None;
    }
    let below = |rng: &mut Rng, n: usize| rng.below(n as u64) as usize;
    let s = live[below(rng, live.len())];
    let e = below(rng, streams[s].1.len());
    let kind = rng.below(8);
    if kind <= 4 {
        // A cell, redrawn while it is free.
        for _ in 0..16 {
            let entry = &streams[s].1[e];
            if entry.is_empty() {
                return None;
            }
            let c = below(rng, entry.len());
            let mut limbs = entry[c].to_limbs();
            match rng.below(5) {
                0 => limbs[below(rng, 3)] ^= 1 << rng.below(64),
                1 => limbs = [rng.next_u64(), rng.next_u64(), rng.next_u64()],
                2 => limbs = [rng.below(4), 0, 0],
                3 => limbs[0] = limbs[0].wrapping_add(1),
                _ => limbs = [0; 3],
            }
            let new = F192::from_limbs(limbs);
            if new == entry[c] || free(streams, read, &streams[s].0, e, c, new) {
                continue;
            }
            let (len, honest) = (entry.len(), entry[c].to_limbs());
            streams[s].1[e][c] = new;
            let reads = match streams[s].0.as_str() {
                "stream" => format!(", the replay reads {:?}", read.children.get(e)),
                "lean_pcs_stream" => format!(", the replay reads {:?}", read.lean_pcs.get(e)),
                _ => String::new(),
            };
            return Some(format!(
                "{}: entry {e} cell {c} of {len}, limbs {honest:x?} to {:x?}{reads}",
                streams[s].0,
                new.to_limbs()
            ));
        }
        return None;
    }
    let (name, entries) = &mut streams[s];
    let before = entries.clone();
    let what = match kind {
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
