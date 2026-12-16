//! Where each part of a child's bytes lies (`AggregateProof::to_bytes`): the deferred claim, then the VM proof's
//! scalars (16 bytes each, front cursor, transcript order), then its Merkle openings (back cursor). And the edits a
//! `child` recipe makes to those bytes.

use crate::recipe::{ProofEdit, Region};
use aggregation::{AggregateClaims, AggregateProof};
use std::collections::BTreeSet;
use std::ops::Range;
use verifier::MerklePath;

/// The scalars every proof starts with: `log_memory`, six row counts, `log_inv_rate`, then the root's two halves.
const ANNOUNCED: usize = 8;
const FIXED_SCALARS: usize = 10;

#[derive(Clone, Debug)]
pub struct ProofMap {
    /// The deferred claim's bytes, before the VM proof.
    pub prefix: usize,
    pub n_scalars: usize,
    /// The Keccak reduction's scalars.
    pub keccak: Range<usize>,
    pub total: usize,
}

impl ProofMap {
    /// The map of a child that replays. Panics on one that does not: store entries do.
    pub fn new(claims: &AggregateClaims, proof: &AggregateProof) -> Self {
        let summary = proof.__replay(claims).expect("a store entry replays");
        let total = proof.to_bytes().len();
        let map = Self {
            prefix: total - proof.__vm_proof().len(),
            n_scalars: summary.read.scalars.len(),
            keccak: summary.keccak_scalars.clone(),
            total,
        };
        let openings = total - map.prefix - 16 * map.n_scalars;
        assert_eq!(
            opening_bytes(&summary.read.openings),
            openings,
            "the scalars and the openings account for the whole proof"
        );
        map
    }

    /// The byte range of `region` after `shift` bytes were inserted at the end of the scalars.
    pub fn bytes(&self, region: Region, shift: isize) -> Range<usize> {
        let scalars_end = (self.prefix + 16 * self.n_scalars).saturating_add_signed(shift);
        let scalar = |a: usize, b: usize| (self.prefix + 16 * a)..(self.prefix + 16 * b);
        let range = match region {
            Region::Defer => 0..self.prefix,
            Region::Announced => scalar(0, ANNOUNCED),
            Region::Root => scalar(ANNOUNCED, FIXED_SCALARS),
            Region::PreKeccak => scalar(FIXED_SCALARS, self.keccak.start.max(FIXED_SCALARS)),
            Region::Keccak => scalar(self.keccak.start, self.keccak.end),
            Region::PostKeccak => (self.prefix + 16 * self.keccak.end)..scalars_end,
            Region::Openings => scalars_end..self.total.saturating_add_signed(shift),
        };
        range.start..range.end.max(range.start)
    }

    /// The region holding byte `at` of the unshifted bytes.
    pub fn region_of(&self, at: usize) -> Region {
        Region::ALL
            .into_iter()
            .find(|&region| self.bytes(region, 0).contains(&at))
            .unwrap_or(Region::Openings)
    }
}

/// The bytes the back cursor reads for `openings`: per opening, each distinct position's row once (the leaf without
/// its zero prefix, which no row of an opening keeps), and each sibling no path of the opening gives.
pub fn opening_bytes(openings: &[Vec<MerklePath>]) -> usize {
    openings.iter().map(|paths| one_opening_bytes(paths)).sum()
}

fn one_opening_bytes(paths: &[MerklePath]) -> usize {
    let Some(first) = paths.first() else {
        return 0;
    };
    let height = first.siblings.len();
    let zeros = paths
        .iter()
        .map(|path| path.leaf.iter().take_while(|word| word.0 == 0).count())
        .min()
        .unwrap_or(0);
    let row_words = first.leaf.len() - zeros;
    let mut nodes: BTreeSet<u64> = paths.iter().map(|path| path.leaf_index).collect();
    let mut bytes = nodes.len() * 8 * row_words;
    for _ in 0..height {
        bytes += 32 * nodes.iter().filter(|&&i| !nodes.contains(&(i ^ 1))).count();
        nodes = nodes.iter().map(|i| i >> 1).collect();
    }
    bytes
}

/// What [`apply`] did beyond the bytes: the regions it touched and whether it resized a table.
#[derive(Clone, Debug, Default)]
pub struct Applied {
    pub regions: Vec<Region>,
    pub resized_rows: bool,
}

/// `edits` applied in order to a copy of `base`, each region taken from `map` shifted by the earlier resizes.
pub fn apply(base: &[u8], map: &ProofMap, edits: &[ProofEdit]) -> (Vec<u8>, Applied) {
    let mut bytes = base.to_vec();
    let mut applied = Applied::default();
    let mut shift: isize = 0;
    for edit in edits {
        let touched = apply_one(&mut bytes, map, &mut shift, &mut applied.resized_rows, edit);
        if let Some(region) = touched
            && !applied.regions.contains(&region)
        {
            applied.regions.push(region);
        }
    }
    (bytes, applied)
}

/// A region's unit: 16 bytes for scalars, 1 otherwise, and the units it holds within `len` bytes.
fn units(map: &ProofMap, region: Region, shift: isize, len: usize) -> (Range<usize>, usize) {
    let range = map.bytes(region, shift);
    let range = range.start.min(len)..range.end.min(len);
    let unit = if region.is_scalars() { 16 } else { 1 };
    let count = range.len() / unit;
    (range, count)
}

fn apply_one(
    bytes: &mut Vec<u8>,
    map: &ProofMap,
    shift: &mut isize,
    resized: &mut bool,
    edit: &ProofEdit,
) -> Option<Region> {
    let len = bytes.len();
    match edit {
        ProofEdit::FlipBit { region, at, bit } => {
            let (range, count) = units(map, *region, *shift, len);
            if count == 0 {
                return None;
            }
            let i = *at as usize % count;
            let byte = if region.is_scalars() {
                range.start + 16 * i + usize::from(bit % 128) / 8
            } else {
                range.start + i
            };
            bytes[byte] ^= 1 << (bit % 8);
            Some(*region)
        }
        ProofEdit::SetScalar { region, at, value } => {
            let (range, count) = units(map, *region, *shift, len);
            if count == 0 {
                return None;
            }
            let unit = if region.is_scalars() { 16 } else { 1 };
            let start = range.start + unit * (*at as usize % count);
            let end = (start + 16).min(range.end);
            bytes[start..end].copy_from_slice(&value.value().to_le_bytes()[..end - start]);
            Some(*region)
        }
        ProofEdit::SwapScalars { region, a, b } => {
            let (range, count) = units(map, *region, *shift, len);
            if count == 0 {
                return None;
            }
            let unit = if region.is_scalars() { 16 } else { 1 };
            let (a, b) = (*a as usize % count, *b as usize % count);
            let (lo, hi) = (a.min(b), a.max(b));
            if lo != hi {
                let (left, right) = bytes.split_at_mut(range.start + unit * hi);
                left[range.start + unit * lo..][..unit].swap_with_slice(&mut right[..unit]);
            }
            Some(*region)
        }
        ProofEdit::ZeroRun { region, at, len: run } => {
            let (range, count) = units(map, *region, *shift, len);
            if count == 0 {
                return None;
            }
            let unit = if region.is_scalars() { 16 } else { 1 };
            let start = range.start + unit * (*at as usize % count);
            let end = (start + unit * usize::from(*run)).min(range.end);
            bytes[start..end].fill(0);
            Some(*region)
        }
        ProofEdit::Truncate { at } => {
            if len == 0 {
                return None;
            }
            let at = *at as usize % len;
            bytes.truncate(at);
            Some(map.region_of(at))
        }
        ProofEdit::Append { bytes: extra } => {
            bytes.extend_from_slice(extra);
            Some(Region::Openings)
        }
        ProofEdit::Resize { field, value, pad } => {
            let at = map.prefix + 16 * field.scalar();
            if at + 16 <= len {
                bytes[at..at + 16].copy_from_slice(&value.value().to_le_bytes());
            }
            *resized |= matches!(field, crate::recipe::AnnouncedField::Rows(_));
            let n = map.n_scalars as i64;
            let pad = i64::from(*pad).clamp(-n, n);
            let end = (map.prefix + 16 * map.n_scalars)
                .saturating_add_signed(*shift)
                .min(bytes.len());
            if pad > 0 {
                let inserted = 16 * pad as usize;
                bytes.splice(end..end, std::iter::repeat_n(0, inserted));
                *shift += inserted as isize;
            } else if pad < 0 {
                let scalars = (end.saturating_sub(map.prefix)) / 16;
                let removed = (16 * pad.unsigned_abs() as usize).min(16 * scalars.saturating_sub(FIXED_SCALARS));
                bytes.drain(end - removed..end);
                *shift -= removed as isize;
            }
            Some(Region::Announced)
        }
        ProofEdit::Raw { at, bytes: patch } => {
            if len == 0 {
                return None;
            }
            let at = *at as usize % len;
            let end = (at + patch.len()).min(len);
            bytes[at..end].copy_from_slice(&patch[..end - at]);
            Some(map.region_of(at))
        }
    }
}
