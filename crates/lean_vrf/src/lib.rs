//! leanVRF, a Merkle tree of depth 32 over SHAKE256 with one leaf per slot, specified in
//! `doc/lean_vrf/main.tex`.
//!
//! [`VrfKey::new`] builds the full tree, every one of its `2^32` slots: its root is fixed by the seed
//! alone. [`VrfKey::pruned`] builds it over a range of slots only, for testnets: each subtree with no
//! slot of the range is a surrogate, so the root depends on the range too and is not the full tree's.
//!
//! Every value is a [`VrfValue`] of 40 bytes, and `SHAKE256_40` is the first 40 bytes of SHAKE256
//! (`i`, `b` and `j` as 8 little-endian bytes, `h` as 1 byte):
//!
//! ```text
//!     secret batch b   SHAKE256("VRF_SECRET" | seed | b) read to 1024 * 40 bytes, for each batch
//!                      b holding a slot of the range
//!     secret i         the 40 bytes at 40 (i mod 1024) of secret batch floor(i / 1024)
//!     leaf i           SHAKE256_40("VRF_LEAF" | secret i | i)
//!     node             SHAKE256_40(left | right)
//!     surrogate        SHAKE256_40("VRF_SURROGATE" | seed | j | h), for a subtree at height h,
//!                      index j, with no slot of the range; nobody can open it
//! ```
//!
//! A secret batch covers one aligned subtree of height 10, so batches are independent. The inputs of
//! a secret batch, a surrogate, a leaf and a node are 50, 54, 56 and 80 bytes long: no two kinds
//! share an input length, which separates their domains.
//!
//! A proof of slot `i` reveals secret `i`; its branch holds only leaves and nodes, which reveal no
//! other secret.
//!
//! A [`VrfKey`] caches one layer of about `sqrt(R)` nodes for a range of `R` slots, and keeps the
//! levels above it: building it hashes the range once. A proof then costs about `2 sqrt(R)`
//! permutations, rebuilding the slot's cached subtree, plus at most 302 for each secret batch of
//! that subtree.

use std::ops::{Range, RangeInclusive};

use keccak256::{RATE, wipe, wiping_stack};

/// Depth of the tree: `2^32` slots, every `u32`.
pub const VRF_TREE_DEPTH: usize = 32;

/// Byte length of a [`VrfValue`].
pub const VRF_VALUE_LEN: usize = 40;

/// A secret, a leaf, a node or a surrogate of the tree.
pub type VrfValue = [u8; VRF_VALUE_LEN];

/// A slot's secret, then its leaf's 32 siblings.
pub type VrfProof = [VrfValue; VRF_TREE_DEPTH + 1];

const VRF_SECRET_DOMAIN: &[u8] = b"VRF_SECRET";
const VRF_LEAF_DOMAIN: &[u8] = b"VRF_LEAF";
const VRF_SURROGATE_DOMAIN: &[u8] = b"VRF_SURROGATE";
const SECRET_INPUT_LEN: usize = VRF_SECRET_DOMAIN.len() + 32 + 8;
const LEAF_INPUT_LEN: usize = VRF_LEAF_DOMAIN.len() + VRF_VALUE_LEN + 8;
const NODE_INPUT_LEN: usize = 2 * VRF_VALUE_LEN;
const SURROGATE_INPUT_LEN: usize = VRF_SURROGATE_DOMAIN.len() + 32 + 8 + 1;

// The module doc's input lengths: pairwise distinct, and each fits in one SHAKE256 block.
const _: () =
    assert!(SECRET_INPUT_LEN == 50 && SURROGATE_INPUT_LEN == 54 && LEAF_INPUT_LEN == 56 && NODE_INPUT_LEN == 80);
const _: () = assert!(SURROGATE_INPUT_LEN < RATE && NODE_INPUT_LEN < RATE);

/// Height of the subtree one secret batch covers: `2^SECRET_BATCH_LOG` secrets.
const SECRET_BATCH_LOG: usize = 10;

/// `2^CHUNK_LOG` is the least number of slots hashed together: enough secret batches and leaves for
/// every lane of the batched permutation, and few enough to keep their states small.
const CHUNK_LOG: usize = 16;

/// A seed, its range of slots (every slot unless [`pruned`](Self::pruned)), and its tree from one cached layer up.
/// Dropping it wipes the seed (best effort).
#[derive(Clone)]
pub struct VrfKey {
    /// Boxed: moving the key copies the pointer, and leaves no copy of the seed behind.
    seed: Box<[u8; 32]>,
    /// The range, its end exclusive.
    slots: Range<u64>,
    /// Height of the cached layer.
    level: usize,
    /// The levels from the cached layer up to the root, each its nodes that hold a slot of the range, left to right.
    upper: Vec<Vec<VrfValue>>,
}

impl Drop for VrfKey {
    fn drop(&mut self) {
        wipe(&mut *self.seed);
    }
}

/// Prints the range only: the seed is secret.
impl std::fmt::Debug for VrfKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("VrfKey")
            .field("slots", &(self.slots.start..=self.slots.end - 1))
            .finish_non_exhaustive()
    }
}

impl VrfKey {
    /// The key over the full tree. Building it hashes all `2^32` slots, which is slow: keep its
    /// cache ([`Self::cache_to_bytes`]) to rebuild it with [`Self::from_cache_bytes`].
    pub fn new(seed: [u8; 32]) -> Self {
        Self::pruned(seed, 0..=u32::MAX).expect("the whole tree is a valid range")
    }

    /// A key over `slots` only, both ends included, for testnets: its root is not the full tree's.
    /// Building it hashes every slot of the range once. `None` if the range is empty.
    pub fn pruned(mut seed: [u8; 32], slots: RangeInclusive<u32>) -> Option<Self> {
        let key = wiping_stack(|| Self::build(&seed, &slots));
        wipe(&mut seed);
        key
    }

    /// [`Self::pruned`], which wipes the stack after it.
    fn build(seed: &[u8; 32], slots: &RangeInclusive<u32>) -> Option<Self> {
        let slots = span(slots)?;
        let (level, first, last) = layer(&slots);
        let end = last + 1;
        // A chunk of cached nodes at a time, so that every batched hash fills the permutation's lanes.
        let chunk = (1 << CHUNK_LOG >> level).max(1);
        let cache = (first..end)
            .step_by(chunk)
            .flat_map(|j| {
                let below = j << level..(j + chunk as u64).min(end) << level;
                let (mut secrets, mut levels) = subtrees(seed, &slots, below, level);
                wipe(secrets.as_flattened_mut());
                levels.pop().expect("a subtree has a top level")
            })
            .collect();
        Some(Self::cached(seed, slots, level, cache))
    }

    /// Rebuilds a key from its seed, its root and a cache from [`Self::cache_to_bytes`], without
    /// hashing the range. `None` if the cache is malformed or does not lead to `root`.
    pub fn from_cache_bytes(mut seed: [u8; 32], root: &VrfValue, bytes: &[u8]) -> Option<Self> {
        let key = wiping_stack(|| Self::load(&seed, root, bytes));
        wipe(&mut seed);
        key
    }

    /// [`Self::from_cache_bytes`], which wipes the stack after it.
    fn load(seed: &[u8; 32], root: &VrfValue, bytes: &[u8]) -> Option<Self> {
        let (first, rest) = bytes.split_first_chunk::<4>()?;
        let (last, nodes) = rest.split_first_chunk::<4>()?;
        let (first_slot, last_slot) = (u32::from_le_bytes(*first), u32::from_le_bytes(*last));
        let slots = span(&(first_slot..=last_slot))?;
        let (level, first, last) = layer(&slots);
        let (nodes, []) = nodes.as_chunks::<VRF_VALUE_LEN>() else {
            return None;
        };
        if nodes.len() != (last - first + 1) as usize {
            return None;
        }
        let key = Self::cached(seed, slots, level, nodes.to_vec());
        // The root pins the cached nodes, not where the range ends inside the first and last: any
        // other range treats a subtree beside one of its end slots wrongly, so that slot fails.
        let opens = |slot: u32| {
            key.prove(slot)
                .is_some_and(|proof| verify_vrf_proof(root, slot.into(), &proof))
        };
        (key.root() == *root && opens(first_slot) && opens(last_slot)).then_some(key)
    }

    /// Encodes the cache: the range's first and last slot (4 little-endian bytes each), then the
    /// cached layer. It holds no secret.
    pub fn cache_to_bytes(&self) -> Vec<u8> {
        [
            &(self.slots.start as u32).to_le_bytes(),
            &((self.slots.end - 1) as u32).to_le_bytes(),
            self.upper[0].as_flattened(),
        ]
        .concat()
    }

    /// The root of the key's tree.
    pub fn root(&self) -> VrfValue {
        self.upper[VRF_TREE_DEPTH - self.level][0]
    }

    /// The proof of `slot`. `None` outside the range.
    pub fn proof(&self, slot: u32) -> Option<VrfProof> {
        wiping_stack(|| self.prove(slot))
    }

    /// [`Self::proof`], which wipes the stack after it.
    fn prove(&self, slot: u32) -> Option<VrfProof> {
        if !self.slots.contains(&u64::from(slot)) {
            return None;
        }
        let (slot, level) = (u64::from(slot), self.level);
        // The slot's cached subtree, rebuilt once, holds its secret and its siblings below the layer.
        let below = (slot >> level) << level..((slot >> level) + 1) << level;
        let (mut secrets, levels) = subtrees(&self.seed, &self.slots, below.clone(), level);
        let mut proof = [[0; VRF_VALUE_LEN]; VRF_TREE_DEPTH + 1];
        proof[0] = secrets[(slot - below.start) as usize];
        wipe(secrets.as_flattened_mut());
        for z in 0..VRF_TREE_DEPTH {
            let sibling = (slot >> z) ^ 1;
            proof[z + 1] = if z < level {
                levels[z][(sibling - (below.start >> z)) as usize]
            } else {
                self.node(z, sibling)
            };
        }
        Some(proof)
    }

    /// The key with `cache`, the nodes at height `level` that hold a slot of `slots`, and the levels above it, each
    /// hashed in one batch.
    fn cached(seed: &[u8; 32], slots: Range<u64>, level: usize, cache: Vec<VrfValue>) -> Self {
        let mut key = Self {
            seed: Box::new(*seed),
            slots,
            level,
            upper: vec![cache],
        };
        for z in level + 1..=VRF_TREE_DEPTH {
            let pairs = (key.slots.start >> z..=(key.slots.end - 1) >> z)
                .map(|j| concat::<NODE_INPUT_LEN>(&[&key.node(z - 1, 2 * j), &key.node(z - 1, 2 * j + 1)]))
                .collect::<Vec<_>>();
            key.upper.push(shake40_each(&pairs));
        }
        key
    }

    /// The node at height `level`, at or above the cached layer, and index `index`.
    fn node(&self, level: usize, index: u64) -> VrfValue {
        if outside(&self.slots, level, index) {
            return surrogate(&self.seed, level, index);
        }
        self.upper[level - self.level][(index - (self.slots.start >> level)) as usize]
    }
}

/// The secrets of the slots `below` and the levels of the subtrees of height `height` over them, from
/// the leaves up, each level hashed in one batch. A node above no slot of `range` is its surrogate. The caller wipes
/// the secrets.
fn subtrees(
    seed: &[u8; 32],
    range: &Range<u64>,
    below: Range<u64>,
    height: usize,
) -> (Vec<VrfValue>, Vec<Vec<VrfValue>>) {
    let secrets = secrets(seed, below.clone());
    let mut leaves: Vec<_> = below
        .clone()
        .zip(&secrets)
        .map(|(i, secret)| concat::<LEAF_INPUT_LEN>(&[VRF_LEAF_DOMAIN, secret, &i.to_le_bytes()]))
        .collect();
    let mut levels = vec![shake40_each(&leaves)];
    wipe(leaves.as_flattened_mut());
    for z in 0..=height {
        if z > 0 {
            levels.push(shake40_each(
                levels[z - 1].as_flattened().as_chunks::<NODE_INPUT_LEN>().0,
            ));
        }
        for (j, value) in (below.start >> z..).zip(&mut levels[z]) {
            if outside(range, z, j) {
                *value = surrogate(seed, z, j);
            }
        }
    }
    (secrets, levels)
}

/// Whether the subtree at height `level` and index `index` holds no slot of `range`.
fn outside(range: &Range<u64>, level: usize, index: u64) -> bool {
    let below = index << level..(index + 1) << level;
    below.end <= range.start || below.start >= range.end
}

fn surrogate(seed: &[u8; 32], level: usize, index: u64) -> VrfValue {
    shake40(&[VRF_SURROGATE_DOMAIN, seed, &index.to_le_bytes(), &[level as u8]])
}

/// The secrets of `slots`, which is not empty: each secret batch holding one, squeezed in lockstep,
/// one state per batch, as far as the last secret any of them needs. The caller wipes them.
fn secrets(seed: &[u8; 32], slots: Range<u64>) -> Vec<VrfValue> {
    let batches = slots.start >> SECRET_BATCH_LOG..((slots.end - 1) >> SECRET_BATCH_LOG) + 1;
    // With several batches, each is read in full. A single one stops at the range's end.
    let per_batch = if batches.end - batches.start > 1 {
        1 << SECRET_BATCH_LOG
    } else {
        (slots.end - (batches.start << SECRET_BATCH_LOG)) as usize
    };
    let len = VRF_VALUE_LEN * per_batch;
    // An iterator of known length: a vector that grows leaves copies behind.
    let mut inputs: Vec<_> = batches
        .clone()
        .map(|b| concat::<SECRET_INPUT_LEN>(&[VRF_SECRET_DOMAIN, seed, &b.to_le_bytes()]))
        .collect();
    let mut stream = vec![0u8; (batches.end - batches.start) as usize * len];
    keccak256::shake256_many(inputs.as_flattened(), SECRET_INPUT_LEN, &mut stream, len);
    wipe(inputs.as_flattened_mut());
    let values = stream.as_chunks::<VRF_VALUE_LEN>().0;
    let secrets = slots
        .map(|s| {
            let batch = (s >> SECRET_BATCH_LOG) - batches.start;
            values[batch as usize * per_batch + (s % (1 << SECRET_BATCH_LOG)) as usize]
        })
        .collect();
    wipe(&mut stream);
    secrets
}

/// `SHAKE256_40` of each input, batched.
fn shake40_each<const N: usize>(inputs: &[[u8; N]]) -> Vec<VrfValue> {
    let mut out = vec![[0; VRF_VALUE_LEN]; inputs.len()];
    keccak256::shake256_many(inputs.as_flattened(), N, out.as_flattened_mut(), VRF_VALUE_LEN);
    out
}

/// `SHAKE256_40` of `parts` concatenated.
fn shake40(parts: &[&[u8]]) -> VrfValue {
    let mut out = [0; VRF_VALUE_LEN];
    keccak256::shake256(parts, &mut out);
    out
}

fn concat<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
    let mut out = [0; N];
    let mut at = 0;
    for part in parts {
        out[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    assert_eq!(at, N);
    out
}

/// `slots` with its end exclusive. `None` if it is empty.
fn span(slots: &RangeInclusive<u32>) -> Option<Range<u64>> {
    (!slots.is_empty()).then(|| u64::from(*slots.start())..u64::from(*slots.end()) + 1)
}

/// The cached layer's height and its first and last node index, for a range that is not empty.
///
/// The height is half that of the range's subtree.
fn layer(slots: &Range<u64>) -> (usize, u64, u64) {
    let level = (slots.end - slots.start).next_power_of_two().ilog2().div_ceil(2) as usize;
    (level, slots.start >> level, (slots.end - 1) >> level)
}

/// Whether `proof` reveals the secret of `slot` under `root`: the leaf commits to all of `slot`, and
/// its 32 low bits choose the path.
pub fn verify_vrf_proof(root: &VrfValue, slot: u64, proof: &VrfProof) -> bool {
    let leaf = shake40(&[VRF_LEAF_DOMAIN, &proof[0], &slot.to_le_bytes()]);
    keccak256::path_fold(leaf, slot as usize, &proof[1..], |_, _, [left, right]| {
        shake40(&[left, right])
    }) == *root
}
