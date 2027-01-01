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
    "b21394cc8ae2c395cfbb6a4e95b0797eff67b7f9bf9cfb400690aae48cbd52c1584aae4ae3b0e691",
    "c1ca81441b463b03d6f9ab54e692637c18279265b9bc3ce03f40a63e4c63d347c1db9b425108149f",
    "ac5340712811b71e34e47adf17e4a65706451bccfd2a52efd5a6d91933b773b68ae3e9dbdc39cf54",
    "609a86e82fa32c4359b418c3d510a9c514e56efe3c0ec4b4c633985d838e5851f6f71f9f26202b38",
    "a15bca7202a459294a7bd73941849ff98b6535bcd60c9432a396ecb760ce13babea6b0c0f38a1eef",
    "2ee5c79df70d71f385d5d79a3736420c02d2dcb26b8f2724806d3837ddc4df028726d0db25c03f4b",
    "6405e59729dec5164b0e05beff7045899cf075a9b11331203621f67cb19f77964edea0bd16dc9d75",
    "b7b1e30a1687181181e8439646d1c5abcfd85d1e9cb0e34c7eff9238d1bc859bcc8c4abcc8b4c60f",
    "295413220c0280a4d38e9e5ce22a6ca0ab81bb3c3d4aea5350194657fdadd68b3ee5a7c405698b1a",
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
        "9903f6b6ccc6a0bde4c068f56648f1c5e390f3593248315f64c3e06a6204db800382b1d0a950d3d6"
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

    fn shake40(parts: &[&[u8]]) -> VrfValue {
        let mut out = [0; 40];
        keccak256::shake256(parts, &mut out);
        out
    }

    fn secret(&self, slot: u64) -> VrfValue {
        let mut batch = self.batch.borrow_mut();
        if batch.0 != slot / 1024 {
            let mut bytes = vec![0; 1024 * 40];
            keccak256::shake256(&[b"VRF_SECRET", &self.seed, &(slot / 1024).to_le_bytes()], &mut bytes);
            *batch = (slot / 1024, bytes);
        }
        batch.1[40 * (slot % 1024) as usize..][..40].try_into().unwrap()
    }

    fn node(&self, height: usize, index: u64) -> VrfValue {
        let below = index << height..(index + 1) << height;
        if below.end <= self.slots.start || below.start >= self.slots.end {
            return Self::shake40(&[b"VRF_SURROGATE", &self.seed, &index.to_le_bytes(), &[height as u8]]);
        }
        if height == 0 {
            return Self::shake40(&[b"VRF_LEAF", &self.secret(index), &index.to_le_bytes()]);
        }
        Self::shake40(&[&self.node(height - 1, 2 * index), &self.node(height - 1, 2 * index + 1)])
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
            !cache.windows(40).any(|window| window == secret),
            "{slots:?}: the cache holds a secret"
        );

        let key = VrfKey::from_cache_bytes(seed(), &root, &cache).unwrap();
        assert_eq!(hex(&key.root()), expected, "{slots:?}");
        assert_eq!(key.cache_to_bytes(), cache);
        assert_eq!(key.proof(*slots.start()), built.proof(*slots.start()));

        assert!(VrfKey::from_cache_bytes(seed(), &[0; 40], &cache).is_none());
        assert!(VrfKey::from_cache_bytes([0; 32], &root, &cache).is_none());
        assert!(VrfKey::from_cache_bytes(seed(), &root, &cache[..cache.len() - 1]).is_none());
        assert!(VrfKey::from_cache_bytes(seed(), &root, &[&cache[..], &[0; 40]].concat()).is_none());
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

/// A key built from `internals` has the cache and the root of `VrfKey::pruned`.
#[test]
fn internals_build_the_cache_and_root() {
    for slots in RANGES {
        let key = VrfKey::pruned(seed(), slots.clone()).unwrap();
        let range = u64::from(*slots.start())..u64::from(*slots.end()) + 1;
        let (level, mut first, last) = internals::layer(&range);
        let mut nodes: Vec<VrfValue> = (first..=last)
            .map(|j| internals::subtrees(&seed(), &range, j << level..(j + 1) << level, level).1[level][0])
            .collect();
        let bytes = [
            &slots.start().to_le_bytes()[..],
            &slots.end().to_le_bytes(),
            nodes.as_flattened(),
        ]
        .concat();
        assert_eq!(bytes, key.cache_to_bytes(), "{slots:?}");
        for z in level..VRF_TREE_DEPTH {
            let child = |j: u64| match nodes.get(j.wrapping_sub(first) as usize) {
                Some(node) => *node,
                None => internals::surrogate(&seed(), z, j),
            };
            let up = (first / 2..=(first + nodes.len() as u64 - 1) / 2)
                .map(|j| Spec::shake40(&[&child(2 * j), &child(2 * j + 1)]));
            (nodes, first) = (up.collect(), first / 2);
        }
        assert_eq!(nodes, [key.root()], "{slots:?}");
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
