//! leanVRF: pruned keys against a tree built here from `doc/lean_vrf`'s definitions, their caches rebuilt, and forged
//! proofs and tampered caches refused.

use super::reference::{shake40, shake256};
use super::{check, refuse};
use crate::{Ctx, Outcome, Source};
use lean_vrf::{VRF_TREE_DEPTH, VrfKey, VrfProof, VrfValue, verify_vrf_proof};
use std::collections::HashMap;
use std::ops::Range;

/// The tree over `slots`: secrets, leaves, nodes and surrogates as the specification defines them.
struct Tree {
    seed: [u8; 32],
    slots: Range<u64>,
    batches: HashMap<u64, Vec<u8>>,
}

impl Tree {
    fn secret(&mut self, i: u64) -> VrfValue {
        let seed = self.seed;
        let batch = self.batches.entry(i >> 10).or_insert_with(|| {
            shake256(
                &[&b"VRF_SECRET"[..], &seed, &(i >> 10).to_le_bytes()].concat(),
                1024 * 40,
            )
        });
        batch[40 * (i as usize % 1024)..][..40].try_into().unwrap()
    }

    fn node(&mut self, h: usize, j: u64) -> VrfValue {
        let below = j << h..(j + 1) << h;
        if below.end <= self.slots.start || below.start >= self.slots.end {
            return shake40(&[&b"VRF_SURROGATE"[..], &self.seed, &j.to_le_bytes(), &[h as u8]].concat());
        }
        if h == 0 {
            return shake40(&[&b"VRF_LEAF"[..], &self.secret(j), &j.to_le_bytes()].concat());
        }
        let (left, right) = (self.node(h - 1, 2 * j), self.node(h - 1, 2 * j + 1));
        shake40(&[left, right].concat())
    }

    fn proof(&mut self, slot: u64) -> VrfProof {
        let mut proof = [[0; 40]; VRF_TREE_DEPTH + 1];
        proof[0] = self.secret(slot);
        for z in 0..VRF_TREE_DEPTH {
            proof[z + 1] = self.node(z, (slot >> z) ^ 1);
        }
        proof
    }
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let len = match src.below(3) {
        0 => src.range(1, 4),
        1 => src.range(1, 64),
        _ => src.range(1, 2100),
    } as u64;
    let last_start = (1u64 << 32) - len;
    let start = match src.below(4) {
        0 => 0,
        1 => last_start,
        2 => ((src.below(1 << 22) as u64) << 10).saturating_sub(src.below(8) as u64),
        _ => u64::from(src.u32()),
    }
    .min(last_start);
    let (first, last) = (start as u32, (start + len - 1) as u32);
    ctx.note(format!("range of {} slots", len.next_power_of_two()));
    let seed = src.array::<32>();
    let mut tree = Tree {
        seed,
        slots: start..start + len,
        batches: HashMap::new(),
    };
    let root = tree.node(VRF_TREE_DEPTH, 0);
    let key = VrfKey::pruned(seed, first..=last).expect("a range that is not empty");
    check!(key.root() == root, "VrfKey::root", "slots {first}..={last}");
    #[allow(clippy::reversed_empty_ranges)]
    let empty = VrfKey::pruned(seed, 1..=0).is_none();
    check!(empty, "VrfKey::pruned of no slot", "");

    let inside = first + src.below(len as usize) as u32;
    let slot = *src.pick(&[first, last, inside]);
    let proof = key.proof(slot);
    check!(
        proof == Some(tree.proof(slot.into())),
        "VrfKey::proof",
        "slot {slot} of {first}..={last}"
    );
    let proof = proof.unwrap();
    check!(
        verify_vrf_proof(&root, slot.into(), &proof),
        "verify_vrf_proof of an honest proof",
        "slot {slot}"
    );
    let outside = [first.checked_sub(1), last.checked_add(1)].into_iter().flatten();
    check!(
        outside.clone().all(|s| key.proof(s).is_none()),
        "VrfKey::proof outside the range",
        "{first}..={last}"
    );

    // A forged proof: another slot, a wider slot, a changed value or root.
    let (mut root2, mut slot2, mut proof2) = (root, u64::from(slot), proof);
    match src.below(4) {
        0 => root2[src.below(40)] ^= 1 << src.below(8),
        1 => slot2 ^= 1 << src.below(64),
        2 => slot2 = u64::from(*src.pick(&[first, last])),
        _ => proof2[src.below(VRF_TREE_DEPTH + 1)][src.below(40)] ^= 1 << src.below(8),
    }
    let changed = (root2, slot2, proof2) != (root, slot.into(), proof);
    refuse!(
        changed && verify_vrf_proof(&root2, slot2, &proof2),
        "leanVRF proof forgery",
        "slot {slot}->{slot2}"
    );

    // The cache: it rebuilds the key, and a tampered one gives no key that opens a slot it should not.
    let bytes = key.cache_to_bytes();
    let rebuilt = VrfKey::from_cache_bytes(seed, &root, &bytes);
    let same = rebuilt
        .as_ref()
        .is_some_and(|k| k.root() == root && k.proof(slot) == Some(proof));
    check!(same, "VrfKey::from_cache_bytes", "slots {first}..={last}");
    let mut bad = bytes.clone();
    match src.below(3) {
        0 => {
            let at = src.below(bad.len());
            bad[at] ^= 1 << src.below(8);
        }
        1 => bad.truncate(src.below(bad.len())),
        _ => bad.push(src.u8()),
    }
    if let Some(forged) = VrfKey::from_cache_bytes(seed, &root, &bad) {
        ctx.note("a tampered cache accepted");
        let range =
            u32::from_le_bytes(bad[..4].try_into().unwrap())..=u32::from_le_bytes(bad[4..8].try_into().unwrap());
        for s in [*range.start(), *range.end()] {
            let opens = forged.proof(s).is_some_and(|p| verify_vrf_proof(&root, s.into(), &p));
            refuse!(
                opens && !(first..=last).contains(&s),
                "leanVRF tampered cache opening a slot",
                "slot {s}"
            );
            check!(
                opens,
                "VrfKey::from_cache_bytes accepting a cache that does not open",
                "slot {s}"
            );
        }
    }
    Ok(())
}
