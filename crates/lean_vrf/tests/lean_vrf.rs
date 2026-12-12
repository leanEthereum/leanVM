use std::cell::RefCell;
use std::ops::{Range, RangeInclusive};

use lean_vrf::*;

fn seed() -> [u8; 32] {
    keccak256::hash(b"leanxmss vrf test")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

const HIGH: u32 = u32::MAX - 2999;

/// Ranges that do and do not start at zero or end before a power of two, low and high in the tree,
/// one across `2^31` and one that ends at the last slot.
const RANGES: [RangeInclusive<u32>; 9] = [
    0..=0,
    0..=1023,
    5..=5,
    3..=999,
    700..=1700,
    1023..=1024,
    (1 << 31) - 3..=(1 << 31) + 2,
    HIGH..=HIGH + 1999,
    u32::MAX - 4..=u32::MAX,
];
/// The ranges' roots, which `vrf_ranges` also checks against [`Spec`].
const ROOTS: [&str; 9] = [
    "ce50bc8603cdb9b2adc2b97f03ea43621442b7e601f7f37d2d9c5e99817ac010e817e5d5",
    "4702f03482b732e9bafd911495627b599f889ffe8743b99ccd55d71e89a81458a3661b29",
    "8f423f3cd1a55004366c6f779a64544927eb3f4ce51918d26d4daca10ddae296552b4948",
    "276177e3a03e26088bf002952f1591676ef0255bbff375e90a0e70c75e4f2fd0a3063c60",
    "c56f456d2e72d44af6816243221c7e6f04066a35a0ff7f39beeb145c219c81ad168a7cae",
    "5a35bb798cd875f1998c5e4db1d876cdb58aba8f04f9e74d301e0b5812416236846b7673",
    "7573d43d4a057d8db26edfe5ea75e196a2404b99bbbf7621d6af24f4e7d8a755cbd98c16",
    "c571a312726e1e183b5b99b27e3aa502e8693cbd07e90ea109212738b790c3ce13a23de3",
    "1100a667be8e5f77327d14c1e2ce880bf7c7c38be90d8f5b4b67e17791b2677f26e16cda",
];

/// A range of many 512-slot cached nodes and secret batches, partial at both ends: its root, and proofs
/// at its ends and either side of the boundaries between a partial and a whole node and between two
/// whole ones.
#[test]
fn vrf_many_cached_nodes() {
    let slots = 12_345..=162_344;
    let key = VrfKey::pruned(seed(), slots.clone()).unwrap();
    let root = key.root();
    assert_eq!(root, Spec::new(seed(), slots.clone()).node(VRF_TREE_DEPTH, 0));
    assert_eq!(
        hex(&root),
        "b9bcad376ec31504350513b2b194c47c40a4e37f120ecb0ab4209642136daf352098a035"
    );
    for slot in [*slots.start(), 12_799, 12_800, 51_199, 51_200, *slots.end()] {
        assert!(
            verify_vrf_proof(&root, slot.into(), &key.proof(slot).unwrap()),
            "slot {slot}"
        );
    }
}

/// The tree as the module doc defines it, one hash at a time, keeping the last secret batch.
struct Spec {
    seed: [u8; 32],
    slots: Range<u64>,
    batch: RefCell<(u64, Vec<u8>)>,
}

impl Spec {
    fn new(seed: [u8; 32], slots: RangeInclusive<u32>) -> Self {
        let slots = u64::from(*slots.start())..u64::from(*slots.end()) + 1;
        Self {
            seed,
            slots,
            batch: RefCell::new((u64::MAX, Vec::new())),
        }
    }

    fn shake36(parts: &[&[u8]]) -> VrfValue {
        let mut out = [0; 36];
        keccak256::shake256(parts, &mut out);
        out
    }

    fn secret(&self, slot: u64) -> VrfValue {
        let mut batch = self.batch.borrow_mut();
        if batch.0 != slot / 1024 {
            let mut bytes = vec![0; 1024 * 36];
            keccak256::shake256(&[b"VRF_SECRET", &self.seed, &(slot / 1024).to_le_bytes()], &mut bytes);
            *batch = (slot / 1024, bytes);
        }
        batch.1[36 * (slot % 1024) as usize..][..36].try_into().unwrap()
    }

    fn node(&self, height: usize, index: u64) -> VrfValue {
        let below = index << height..(index + 1) << height;
        if below.end <= self.slots.start || below.start >= self.slots.end {
            return Self::shake36(&[b"VRF_SURROGATE", &self.seed, &index.to_le_bytes(), &[height as u8]]);
        }
        if height == 0 {
            return Self::shake36(&[b"VRF_LEAF", &self.secret(index), &index.to_le_bytes()]);
        }
        Self::shake36(&[&self.node(height - 1, 2 * index), &self.node(height - 1, 2 * index + 1)])
    }
}

/// Every slot of each range opens under the root, which is the module doc's, and no slot outside it
/// has a proof.
#[test]
fn vrf_ranges() {
    for (slots, expected) in RANGES.into_iter().zip(ROOTS) {
        let key = VrfKey::pruned(seed(), slots.clone()).unwrap();
        let root = key.root();
        let spec = Spec::new(seed(), slots.clone());
        assert_eq!(root, spec.node(VRF_TREE_DEPTH, 0), "{slots:?}");
        assert_eq!(hex(&root), expected, "{slots:?}");
        for slot in slots.clone() {
            let proof = key.proof(slot).unwrap();
            assert_eq!(proof[0], spec.secret(slot.into()), "{slots:?}, slot {slot}");
            assert!(verify_vrf_proof(&root, slot.into(), &proof), "{slots:?}, slot {slot}");
        }
        let (before, after) = (slots.start().wrapping_sub(1), slots.end().wrapping_add(1));
        assert!(key.proof(before).is_none() && key.proof(after).is_none());
    }
}

#[test]
fn vrf_bounds() {
    #[allow(clippy::reversed_empty_ranges)]
    let empty = 5..=4;
    assert!(VrfKey::pruned(seed(), empty).is_none());
    let key = VrfKey::pruned(seed(), 0..=15).unwrap();
    let proof = key.proof(9).unwrap();
    assert!(verify_vrf_proof(&key.root(), 9, &proof));
    assert!(!verify_vrf_proof(&key.root(), 10, &proof));
    // The leaf commits to the whole slot, not only to the 32 bits that choose its path.
    assert!(!verify_vrf_proof(&key.root(), 9 + (1 << 32), &proof));
}

/// A key rebuilt from its cache has the same root, cache and proofs; a malformed cache, a wrong
/// root and a wrong seed are refused, and no cache holds a secret.
#[test]
fn vrf_cache_bytes() {
    for (slots, expected) in RANGES.into_iter().zip(ROOTS) {
        let built = VrfKey::pruned(seed(), slots.clone()).unwrap();
        let (cache, root) = (built.cache_to_bytes(), built.root());
        let secret = built.proof(*slots.start()).unwrap()[0];
        assert!(
            !cache.windows(36).any(|window| window == secret),
            "{slots:?}: the cache holds a secret"
        );

        let key = VrfKey::from_cache_bytes(seed(), &root, &cache).unwrap();
        assert_eq!(hex(&key.root()), expected, "{slots:?}");
        assert_eq!(key.cache_to_bytes(), cache);
        assert_eq!(key.proof(*slots.start()), built.proof(*slots.start()));

        assert!(VrfKey::from_cache_bytes(seed(), &[0; 36], &cache).is_none());
        assert!(VrfKey::from_cache_bytes([0; 32], &root, &cache).is_none());
        assert!(VrfKey::from_cache_bytes(seed(), &root, &cache[..cache.len() - 1]).is_none());
        assert!(VrfKey::from_cache_bytes(seed(), &root, &[&cache[..], &[0; 36]].concat()).is_none());
        // Ranges with as many cached nodes, which the root alone does not tell apart.
        let (first, last) = (*slots.start(), *slots.end());
        for (first, last) in [
            (first.wrapping_sub(1), last),
            (first.wrapping_add(1), last),
            (first, last.wrapping_sub(1)),
            (first, last.wrapping_add(1)),
        ] {
            let wrong_range = [&first.to_le_bytes(), &last.to_le_bytes(), &cache[8..]].concat();
            assert!(
                VrfKey::from_cache_bytes(seed(), &root, &wrong_range).is_none(),
                "{slots:?} loaded as {first}..={last}"
            );
        }
    }
}

/// `VrfKey::new`'s root is the full tree's, as [`Spec`] computes it. Slow: it hashes every slot of the
/// tree, twice.
#[test]
#[ignore]
fn vrf_new_is_the_full_tree() {
    let spec = Spec::new(seed(), 0..=u32::MAX);
    assert_eq!(VrfKey::new(seed()).root(), spec.node(VRF_TREE_DEPTH, 0));
}
