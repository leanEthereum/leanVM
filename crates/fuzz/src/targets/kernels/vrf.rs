//! `kernel-vrf`: `lean_vrf`'s pruned keys against a tree built here from the module's specification over `sha3`
//! (secrets, leaves, surrogates, nodes), every proof of the range verifying and none outside it, forged proofs and
//! other slots refused, and the cache's round trip, a tampered cache refused or still opening every slot it keeps.

use super::check;
use super::reference as r;
use crate::{Ctx, Finding, Outcome, Source};
use lean_vrf::{VRF_TREE_DEPTH, VrfKey, VrfProof, verify_vrf_proof};
use std::collections::HashMap;
use std::ops::Range;

type Hash = [u8; 32];

/// The tree over `slots`, its nodes memoized, written from the module's documentation alone.
struct Reference {
    seed: [u8; 32],
    slots: Range<u64>,
    memo: HashMap<(usize, u64), Hash>,
}

impl Reference {
    fn secret(&self, i: u64) -> Hash {
        r::keccak256(&[&b"VRF_SECRET"[..], &self.seed, &i.to_le_bytes()].concat())
    }

    fn node(&mut self, height: usize, j: u64) -> Hash {
        if let Some(&h) = self.memo.get(&(height, j)) {
            return h;
        }
        let below = j << height..(j + 1) << height;
        let h = if below.end <= self.slots.start || below.start >= self.slots.end {
            r::keccak256(&[&b"VRF_SURROGATE"[..], &self.seed, &j.to_le_bytes(), &[height as u8]].concat())
        } else if height == 0 {
            r::keccak256(&[&b"VRF_LEAF"[..], &self.secret(j), &j.to_le_bytes()].concat())
        } else {
            let (left, right) = (self.node(height - 1, 2 * j), self.node(height - 1, 2 * j + 1));
            r::hash_pair(&left, &right)
        };
        self.memo.insert((height, j), h);
        h
    }

    fn proof(&mut self, slot: u64) -> VrfProof {
        std::array::from_fn(|i| match i {
            0 => self.secret(slot),
            _ => self.node(i - 1, (slot >> (i - 1)) ^ 1),
        })
    }
}

/// A range of slots: mostly small, often at the tree's edges or straddling a power of two, sometimes empty or past
/// the end.
fn range(src: &mut Source) -> Range<u32> {
    const END: u64 = 1 << VRF_TREE_DEPTH;
    let len = match src.below(6) {
        0 => 1,
        1 => src.range(2, 16) as u64,
        2 => 1 << src.below(11),
        3 => (1 << src.below(11)) + 1,
        4 => src.below(2) as u64,
        _ => src.range(1, 4096) as u64,
    };
    let start = match src.below(6) {
        0 => 0,
        1 => END.saturating_sub(len),
        2 => END - src.below(3) as u64,
        3 => {
            let p = 1u64 << src.below(VRF_TREE_DEPTH + 1);
            p.saturating_sub(src.below(len as usize + 1) as u64)
        }
        _ => src.u64() % END,
    };
    start.min(u32::MAX as u64) as u32..(start + len).min(u32::MAX as u64) as u32
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let seed: [u8; 32] = src.bulk(32).try_into().unwrap();
    let slots = range(src);
    let valid = !slots.is_empty() && slots.end <= 1 << VRF_TREE_DEPTH;
    let Some(key) = VrfKey::pruned(seed, slots.clone()) else {
        check!(!valid, "VrfKey::pruned", "refused the valid range {slots:?}");
        ctx.note("vrf invalid range refused");
        return Ok(());
    };
    check!(valid, "VrfKey::pruned", "accepted the invalid range {slots:?}");
    ctx.note(format!("vrf range len 2^{}", slots.len().ilog2()));
    let mut reference = Reference {
        seed,
        slots: slots.start.into()..slots.end.into(),
        memo: HashMap::new(),
    };
    let root = key.root();
    check!(
        root == reference.node(VRF_TREE_DEPTH, 0),
        "VrfKey::root",
        "range {slots:?}"
    );

    let mut picks = vec![slots.start, slots.end - 1];
    for _ in 0..src.below(4) {
        picks.push(slots.start + src.below(slots.len()) as u32);
    }
    for &slot in &picks {
        let Some(proof) = key.proof(slot) else {
            return Err(Finding::high(
                "VrfKey::proof",
                format!("no proof of {slot} in {slots:?}"),
            ));
        };
        check!(
            proof == reference.proof(slot.into()),
            "VrfKey::proof",
            "slot {slot} of {slots:?}"
        );
        check!(
            verify_vrf_proof(&root, slot.into(), &proof),
            "verify_vrf_proof",
            "honest slot {slot} refused"
        );
        // Any other slot, a bit of the proof flipped, or another root: refused.
        let other = match src.below(3) {
            0 => u64::from(slot) ^ (1 << src.below(VRF_TREE_DEPTH)),
            1 => u64::from(slot) + (src.range(1, 1 << 20) as u64) * (1 << VRF_TREE_DEPTH),
            _ => src.u64(),
        };
        if other != u64::from(slot) && verify_vrf_proof(&root, other, &proof) {
            return Err(Finding::critical(
                "verify_vrf_proof accepts a proof for another slot",
                format!("slot {slot}'s proof opens {other} under the root of {slots:?}"),
            ));
        }
        let mut forged = proof;
        let (i, byte) = (src.below(VRF_TREE_DEPTH + 1), src.below(32));
        forged[i][byte] ^= 1 << src.below(8);
        if verify_vrf_proof(&root, slot.into(), &forged) {
            return Err(Finding::critical(
                "verify_vrf_proof accepts a forged proof",
                format!("slot {slot}, element {i} byte {byte} flipped"),
            ));
        }
    }
    for outside in [slots.start.checked_sub(1), Some(slots.end)].into_iter().flatten() {
        check!(
            key.proof(outside).is_none(),
            "VrfKey::proof",
            "a proof of {outside}, outside {slots:?}"
        );
    }

    // The cache: its round trip, then tampered.
    let bytes = key.cache_to_bytes();
    let Some(again) = VrfKey::from_cache_bytes(seed, &root, &bytes) else {
        return Err(Finding::high(
            "VrfKey::from_cache_bytes",
            format!("refused its own cache of {slots:?}"),
        ));
    };
    for &slot in &picks {
        check!(
            again.proof(slot) == key.proof(slot),
            "VrfKey::from_cache_bytes",
            "slot {slot} of {slots:?}"
        );
    }
    let mut tampered = bytes.clone();
    match src.below(4) {
        0 => {
            let i = src.below(tampered.len());
            tampered[i] ^= 1 << src.below(8);
        }
        1 => tampered.truncate(src.below(tampered.len())),
        2 => {
            let extra = src.range(1, 64);
            tampered.extend(src.bulk(extra));
        }
        _ => {
            // Another range over the same nodes.
            let end = u32::from_le_bytes(tampered[4..8].try_into().unwrap());
            let shift = src.range(1, 4) as u32;
            tampered[4..8].copy_from_slice(&end.wrapping_sub(shift).to_le_bytes());
        }
    }
    let other_seed = [seed[0] ^ 1; 32];
    if VrfKey::from_cache_bytes(other_seed, &root, &bytes).is_some() && other_seed != seed {
        return Err(Finding::high(
            "VrfKey::from_cache_bytes",
            "accepted a cache under another seed",
        ));
    }
    if tampered != bytes
        && let Some(rebuilt) = VrfKey::from_cache_bytes(seed, &root, &tampered)
    {
        ctx.note("vrf tampered cache accepted");
        // An accepted cache must still open every slot it claims, under the registered root.
        let kept = u32::from_le_bytes(tampered[0..4].try_into().unwrap())
            ..u32::from_le_bytes(tampered[4..8].try_into().unwrap());
        for slot in [kept.start, kept.end - 1, kept.start + src.below(kept.len()) as u32] {
            let ok = rebuilt
                .proof(slot)
                .is_some_and(|p| verify_vrf_proof(&root, slot.into(), &p));
            check!(
                ok,
                "VrfKey::from_cache_bytes",
                "accepted a tampered cache whose slot {slot} does not open"
            );
        }
    }
    Ok(())
}
