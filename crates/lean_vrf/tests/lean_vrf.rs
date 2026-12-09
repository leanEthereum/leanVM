use std::cell::RefCell;
use std::ops::Range;

use lean_vrf::*;

fn seed() -> [u8; 32] {
    keccak256::hash(b"leanxmss vrf test")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

const HIGH: u32 = (1 << 31) - 3000;

/// Ranges that do and do not start at zero or end at a power of two, low and high in the tree, and one
/// that ends at `2^31`.
const RANGES: [Range<u32>; 8] = [
    0..1,
    0..1024,
    5..6,
    3..1000,
    700..1701,
    1023..1025,
    HIGH..HIGH + 2000,
    (1 << 31) - 5..1 << 31,
];
/// The ranges' roots, which `vrf_ranges` also checks against [`Spec`].
const ROOTS: [&str; 8] = [
    "bbc43d50499aab63de85007c3933602f5f0412daf48ff9a8606515b9d271aabc58913f2c",
    "a57f00c587d565406cbc980ba5061a072fdb3985e0bd26fea71d7fcb8d87859df5859118",
    "cd2424cc76a9fcc6836835bbd1c895db1c3a999d030a2e10c6e51b675f75f320e1be2c28",
    "6c95f90a8b77736694c695a69b35e392ac7d62c485acb4f210062c5dd82fc7c33ccc49ab",
    "f0b58345e7b448c6b1f738ad91b2f7fd603968ed44200b12bef47d1255ebabe9c4a52aa1",
    "626fef0f360368f232803704d13b4eed724b87706c4bf1ea7d8d92586489bb53845c3524",
    "89f620575d437c2d069f1e3048b8791b96f1d57141094de45d23ceafdbb8879f8a313ef6",
    "e4b5d3223c9eeb186a733cf72fb9af67ae77740203e7fdbd510e725bcc5c8245d133267d",
];

/// A range of many 512-slot cached nodes and secret batches, partial at both ends: its root, and proofs
/// at its ends and either side of the boundaries between a partial and a whole node and between two
/// whole ones.
#[test]
fn vrf_many_cached_nodes() {
    let slots = 12_345..162_345;
    let key = VrfKey::pruned(seed(), slots.clone()).unwrap();
    let root = key.root();
    assert_eq!(root, Spec::new(seed(), slots.clone()).node(VRF_TREE_DEPTH, 0));
    assert_eq!(
        hex(&root),
        "4d37597b99803f0696c3559e8515d80a90fa39aa1777af1168fe6f3860cf855de805657f"
    );
    for slot in [slots.start, 12_799, 12_800, 51_199, 51_200, slots.end - 1] {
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
    fn new(seed: [u8; 32], slots: Range<u32>) -> Self {
        let slots = u64::from(slots.start)..u64::from(slots.end);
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
        assert!(key.proof(slots.start.wrapping_sub(1)).is_none() && key.proof(slots.end).is_none());
    }
}

#[test]
fn vrf_bounds() {
    assert!(VrfKey::pruned(seed(), 0..(1 << 31) + 1).is_none());
    assert!(VrfKey::pruned(seed(), 5..5).is_none());
    let key = VrfKey::pruned(seed(), 0..16).unwrap();
    let proof = key.proof(9).unwrap();
    assert!(verify_vrf_proof(&key.root(), 9, &proof));
    assert!(!verify_vrf_proof(&key.root(), 10, &proof));
    // The leaf commits to the whole slot, not only to the 31 bits that choose its path.
    assert!(!verify_vrf_proof(&key.root(), 9 + (1 << 31), &proof));
}

/// A key rebuilt from its cache has the same root, cache and proofs; a malformed cache, a wrong
/// root and a wrong seed are refused, and no cache holds a secret.
#[test]
fn vrf_cache_bytes() {
    for (slots, expected) in RANGES.into_iter().zip(ROOTS) {
        let built = VrfKey::pruned(seed(), slots.clone()).unwrap();
        let (cache, root) = (built.cache_to_bytes(), built.root());
        let secret = built.proof(slots.start).unwrap()[0];
        assert!(
            !cache.windows(36).any(|window| window == secret),
            "{slots:?}: the cache holds a secret"
        );

        let key = VrfKey::from_cache_bytes(seed(), &root, &cache).unwrap();
        assert_eq!(hex(&key.root()), expected, "{slots:?}");
        assert_eq!(key.cache_to_bytes(), cache);
        assert_eq!(key.proof(slots.start), built.proof(slots.start));

        assert!(VrfKey::from_cache_bytes(seed(), &[0; 36], &cache).is_none());
        assert!(VrfKey::from_cache_bytes([0; 32], &root, &cache).is_none());
        assert!(VrfKey::from_cache_bytes(seed(), &root, &cache[..cache.len() - 1]).is_none());
        assert!(VrfKey::from_cache_bytes(seed(), &root, &[&cache[..], &[0; 36]].concat()).is_none());
        // Ranges with as many cached nodes, which the root alone does not tell apart.
        for (start, end) in [
            (slots.start.wrapping_sub(1), slots.end),
            (slots.start + 1, slots.end),
            (slots.start, slots.end - 1),
            (slots.start, slots.end + 1),
        ] {
            let wrong_range = [&start.to_le_bytes(), &end.to_le_bytes(), &cache[8..]].concat();
            assert!(
                VrfKey::from_cache_bytes(seed(), &root, &wrong_range).is_none(),
                "{slots:?} loaded as {start}..{end}"
            );
        }
    }
}

/// `VrfKey::new`'s root is the full tree's, as [`Spec`] computes it. Slow: it hashes every slot of the
/// tree, twice.
#[test]
#[ignore]
fn vrf_new_is_the_full_tree() {
    let spec = Spec::new(seed(), 0..1 << VRF_TREE_DEPTH);
    assert_eq!(VrfKey::new(seed()).root(), spec.node(VRF_TREE_DEPTH, 0));
}
