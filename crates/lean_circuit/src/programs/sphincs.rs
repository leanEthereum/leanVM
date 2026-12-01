//! leanSPHINCS aggregation as a circuit: `n` signatures verified against `n` claims, the claims' list hashed into the
//! statement.
//!
//! A signature is a FORS opening and three WOTS+C one-time signatures on a hypertree of heights 8, 8 and 10.
//! Its tables, per signature:
//! - `sig`, one row: the claim, the randomizer, `H_msg`'s two calls and their output's bits, from which every index
//!   of the signature is read: the 24 FORS leaves, the hypertree index, and each layer's tree and leaf.
//!   It hands each FORS tree and each layer its key's lanes and its path's bits, as FIPS 205's big-endian address
//!   words are linear in those bits.
//! - `fors`, one row per FORS tree: its leaf, from the opened secret, and its path to its root.
//! - the FORS key's sponge, two rows a signature (the sponge gadget), over the 24 roots.
//! - `layer 0`, `layer 1`, `layer 2`, one row each: the encoding hash of the message the layer signs, its chains'
//!   wire, its one-time key's sponge's digest, and its path to its tree's root, which the next layer signs.
//! - the chains, a group of 64 rows a layer, and the one-time keys' sponge, four rows a layer.

use lean_sphincs::internals::{
    Adrs, CHAIN_LEN, FORS_HEIGHT, FORS_TREES, H, LAYER_HEIGHTS, LAYERS, OtsKey, TARGET_SUM, V, digest_fields,
    fors_recover, h_msg, pk_root, pk_seed, sig_fors, sig_layers, sig_path, sig_randomizer, tree_fold, wots_leaf,
};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature, Message};
use verifier::K;
use verifier::circuit::{
    CallOutput, Channels, Circuit, Expr, TableBuilder, gpow, keccak_call, keccak_component, keccak_outputs,
};

use super::common::{
    CLAIM_LANES, ClaimList, PAD_LAST, Part, Requests, SharedChannels, Statement, claim_lanes, empty_list_digest, lanes,
    one_block_expr, one_block_lanes, row_ids,
};
use super::fill::{Fragment, assemble};
use super::gadgets::{ChainScheme, Chains, GROUP, HeaderLane, Lane, Sponge, SpongeShape};
use crate::witness::CircuitWitness;

/// The calls one signature makes.
pub const CALLS_PER_SIGNATURE: usize = 515;

const _: () = assert!(V == GROUP && CHAIN_LEN == 4 && LAYERS == 3 && H == 26 && FORS_TREES == 24 && FORS_HEIGHT == 10);

// FIPS 205's address types.
const WOTS_HASH: u64 = 0;
const WOTS_PK: u64 = 1;
const TREE: u64 = 2;
const FORS_TREE: u64 = 3;
const FORS_ROOTS: u64 = 4;
const WOTS_ENC: u64 = 7;

/// Lane 2 of an address: its type, then its key pair word, both big endian.
fn type_lane(t: u64) -> u64 {
    t << 24
}

/// The lane bit a bit of a 32-bit big-endian word in bytes `[4 at, 4 at + 4)` of a lane lands on: bit `t` of the
/// value is bit `t % 8` of byte `3 - t / 8` of the word.
fn be32_bit(t: usize, at: usize) -> u32 {
    (32 * at + 8 * (3 - t / 8) + t % 8) as u32
}

/// The lane bit bit `t` of a 64-bit big-endian word lands on.
fn be64_bit(t: usize) -> u32 {
    (8 * (7 - t / 8) + t % 8) as u32
}

/// `sum_t bits[t] x^(position(t))`: a value's bits laid out in a lane.
fn spread(bits: &[Expr], position: impl Fn(usize) -> u32) -> Expr {
    bits.iter()
        .enumerate()
        .fold(Expr::zero(), |acc, (t, b)| acc + b * K(1 << position(t)))
}

/// The same on a value.
fn spread_value(value: u64, n: usize, position: impl Fn(usize) -> u32) -> u64 {
    (0..n).fold(0, |acc, t| acc | ((value >> t) & 1) << position(t))
}

/// The lanes of an address.
fn adrs_lanes(adrs: &Adrs) -> [u64; 4] {
    lanes(adrs.as_bytes())
}

/// leanSPHINCS's chains: the encoding's digits are read most significant first, two bits each, so digit `i` sits at
/// bits `2 (i ^ 3)` of the encoding's little-endian bytes and row `k` of a group is chain `k ^ 60`.
/// A step hashes `PK.seed`, the key's address with the chain index and the position it leaves, then the value.
struct SphincsChains;

impl ChainScheme for SphincsChains {
    const KEY_LANES: usize = 5;
    const TARGET_SUM: u64 = TARGET_SUM as u64;

    fn chain_of_row(k: usize) -> Option<usize> {
        Some(k ^ 60)
    }

    fn tag(chain: usize) -> u64 {
        (chain as u64) << 24
    }

    fn message<L: Lane>(key: &[L], tag: &L, step: usize, value: &[L; 2]) -> Vec<L> {
        let words = tag.plus(&L::constant((step as u64) << 56));
        let mut lanes = key.to_vec();
        lanes.extend([words, value[0].clone(), value[1].clone()]);
        lanes
    }
}

/// The columns of the signature table.
#[derive(Clone, Debug)]
struct SigColumns {
    claim: [Expr; CLAIM_LANES],
    randomizer: [Expr; 2],
    bits: Vec<Expr>,
    high_bits: Vec<Expr>,
    junk: Vec<Expr>,
    tail: Expr,
}

/// The columns of the FORS table.
#[derive(Clone, Debug)]
struct ForsColumns {
    tree_bits: [Expr; 5],
    leaf_bits: [Expr; FORS_HEIGHT],
    seed: [Expr; 2],
    a1: Expr,
    a2: Expr,
    secret: [Expr; 2],
    leaf: [Expr; 2],
    siblings: Vec<[Expr; 2]>,
    parents: Vec<[Expr; 2]>,
}

/// The columns of a layer table.
#[derive(Clone, Debug)]
struct LayerColumns {
    seed: [Expr; 2],
    a1: Expr,
    key_pair: Expr,
    bits: Vec<Expr>,
    message: [Expr; 2],
    counter: Vec<Expr>,
    encoding: [Expr; 2],
    leaf: [Expr; 2],
    siblings: Vec<[Expr; 2]>,
    parents: Vec<[Expr; 2]>,
}

/// The leanSPHINCS circuit for `n` signatures, and what its witness needs to fill it.
#[derive(Clone, Debug)]
pub struct SphincsCircuit {
    /// The circuit.
    pub circuit: Circuit,
    /// The number of signatures it verifies.
    pub signatures: usize,
    slots: [usize; 8],
    sig: SigColumns,
    fors: ForsColumns,
    layers: [LayerColumns; LAYERS],
    hmsg_requests: u64,
    fors_requests: u64,
    encoding_requests: [u64; LAYERS],
    path_requests: [u64; LAYERS],
    chains: Chains,
    leaves: Sponge,
    fors_key: Sponge,
    claims: ClaimList,
    statement: Statement,
}

/// The digest bit `p`, read most significant first in each byte, as the signature table's column.
fn digest_bit(sig: &SigColumns, p: usize) -> Expr {
    if p < 256 {
        sig.bits[8 * (p / 8) + 7 - p % 8].clone()
    } else {
        sig.high_bits[8 * (p / 8 - 32) + 7 - p % 8].clone()
    }
}

/// Bit `t` of the hypertree index: the leaf byte (digest byte 33), then the tree index, digest bytes 30 to 32 big
/// endian, its low 18 bits.
fn index_bit(sig: &SigColumns, t: usize) -> Expr {
    match t {
        0..8 => sig.high_bits[8 + t].clone(),
        8..16 => sig.high_bits[t - 8].clone(),
        16..24 => sig.bits[3 * 64 + 56 + t - 16].clone(),
        _ => sig.bits[3 * 64 + 48 + t - 24].clone(),
    }
}

/// Layer `layer`'s tree bits and leaf bits within the hypertree index.
fn layer_ranges(layer: usize) -> (std::ops::Range<usize>, std::ops::Range<usize>) {
    let low: usize = LAYER_HEIGHTS[..layer].iter().sum();
    let mid = low + LAYER_HEIGHTS[layer];
    (mid..H, low..mid)
}

impl SphincsCircuit {
    /// The circuit of `n` signatures.
    ///
    /// # Panics
    ///
    /// If `n` is zero.
    pub fn new(n: usize) -> Self {
        assert!(n > 0, "at least one signature");
        let mut channels = Channels::default();
        let shared = SharedChannels::new(&mut channels);
        let [claim_ch, fors_key_ch, fors_bits_ch, root_ch, final_ch] = std::array::from_fn(|_| channels.fresh());
        let key_ch: [K; LAYERS] = std::array::from_fn(|_| channels.fresh());
        let message_ch: [K; LAYERS] = std::array::from_fn(|_| channels.fresh());
        let mut requests = Requests::default();
        let n64 = n as u64;
        let req = [
            requests.take(2 * n64),
            requests.take((1 + FORS_HEIGHT as u64) * FORS_TREES as u64 * n64),
            requests.take(n64),
            requests.take(n64),
            requests.take(n64),
        ];
        let path_req: [u64; LAYERS] = std::array::from_fn(|l| requests.take(LAYER_HEIGHTS[l] as u64 * n64));
        let mut tables = Vec::new();
        let k = &shared.keccak;
        let c = |v: u64| Expr::constant(K(v));
        let layers3 = LAYERS as u64 * n64;

        let chains = Chains::build::<SphincsChains>(
            "sphincs chains",
            &mut tables,
            &shared,
            &mut channels,
            &mut requests,
            layers3,
        );
        let leaves = Sponge::build(
            &mut tables,
            &shared,
            &mut channels,
            &mut requests,
            &SpongeShape {
                name: "sphincs leaf",
                groups: layers3,
                header: &[
                    HeaderLane::Pulled,
                    HeaderLane::Pulled,
                    HeaderLane::Pulled,
                    HeaderLane::Pulled,
                    HeaderLane::Pulled,
                    HeaderLane::Constant(0),
                ],
                items: V,
                item_channel: chains.tip,
                item_stride: GROUP as u64,
                item_offset: &|i| Chains::tip_exponent::<SphincsChains>(0, i),
                free: 0,
                wide_digest: false,
                extend: None,
            },
        );
        let fors_key = Sponge::build(
            &mut tables,
            &shared,
            &mut channels,
            &mut requests,
            &SpongeShape {
                name: "sphincs fors key",
                groups: n64,
                header: &[
                    HeaderLane::Pulled,
                    HeaderLane::Pulled,
                    HeaderLane::Constant(0),
                    HeaderLane::Pulled,
                    HeaderLane::Pulled,
                    HeaderLane::Constant(0),
                ],
                items: FORS_TREES,
                item_channel: root_ch,
                item_stride: FORS_TREES as u64,
                item_offset: &|c| c as u64,
                free: 0,
                wide_digest: false,
                extend: None,
            },
        );

        // The signature: one row each.
        let sig_slot = tables.len();
        let mut t = TableBuilder::new("sphincs sig", n64);
        let bits_n = t.log_height();
        let claim: [Expr; CLAIM_LANES] = t.committed_array("claim");
        let randomizer: [Expr; 2] = t.committed_array("r");
        let bits: Vec<Expr> = (0..256).map(|b| t.boolean(format!("digest bit {b}"))).collect();
        // The second call's whole first lane, bit by bit: its low 16 bits are the index's, and a lane written as its
        // low bits plus a free high part would let that part's reduction change them.
        let high_bits: Vec<Expr> = (0..64).map(|b| t.boolean(format!("tail bit {b}"))).collect();
        let junk: Vec<Expr> = (0..12).map(|l| t.committed(format!("digest lane {}", 4 + l))).collect();
        let tail = t.committed("tail");
        let sig = SigColumns {
            claim: claim.clone(),
            randomizer: randomizer.clone(),
            bits,
            high_bits,
            junk,
            tail,
        };
        let (seed, root) = (
            [claim[0].clone(), claim[1].clone()],
            [claim[2].clone(), claim[3].clone()],
        );
        let id = t.structure("id", row_ids(0, 1, bits_n));
        t.pull(
            "sphincs sig: claim",
            [vec![Expr::constant(claim_ch), id.clone()], claim.to_vec()].concat(),
        );
        // H_msg: two calls on R | PK.seed | PK.root | M | BE_32(i), 84 bytes.
        let digest_lanes: Vec<Expr> = (0..4)
            .map(|l| spread(&sig.bits[64 * l..64 * (l + 1)], |b| b as u32))
            .collect();
        for i in 0..2u64 {
            let mut input: [Expr; 25] = std::array::from_fn(|_| Expr::zero());
            let message = [&randomizer[..], &seed[..], &root[..], &claim[4..8]].concat();
            input[..10].clone_from_slice(&message);
            input[10] = c(i << 24 | 1 << 32);
            input[16] = c(PAD_LAST);
            let req_i = t.structure(format!("h_msg req {i}"), row_ids(req[0] + i, 2, bits_n));
            let output = if i == 0 {
                let lanes: [Expr; 16] = std::array::from_fn(|l| match l {
                    0..4 => digest_lanes[l].clone(),
                    _ => sig.junk[l - 4].clone(),
                });
                CallOutput::Wide(Box::new(lanes))
            } else {
                CallOutput::Digest16([spread(&sig.high_bits, |b| b as u32), sig.tail.clone()])
            };
            keccak_call(&mut t, k, &format!("sphincs h_msg {i}"), &req_i, &input, &output, None);
        }
        // The indices, and the lanes of the addresses that carry them.
        let index: Vec<Expr> = (0..H).map(|b| index_bit(&sig, b)).collect();
        let tree_lane = |layer: usize| {
            let (tree, _) = layer_ranges(layer);
            spread(&index[tree], be64_bit)
        };
        let key_pair_lane = |layer: usize| {
            let (_, leaf) = layer_ranges(layer);
            spread(&index[leaf], |b| be32_bit(b, 1))
        };
        let fors_a1 = tree_lane(0);
        let fors_kp = key_pair_lane(0);
        for tree in 0..FORS_TREES {
            let id = t.structure(
                format!("fors id {tree}"),
                row_ids(tree as u64, FORS_TREES as u64, bits_n),
            );
            let words = vec![
                Expr::constant(fors_key_ch),
                id.clone(),
                seed[0].clone(),
                seed[1].clone(),
                fors_a1.clone(),
                fors_kp.clone() + K(type_lane(FORS_TREE)),
                c(tree as u64),
            ];
            t.push(format!("sphincs sig: fors key {tree}"), words);
            let leaf_bits = (0..FORS_HEIGHT).map(|z| digest_bit(&sig, FORS_HEIGHT * tree + FORS_HEIGHT - 1 - z));
            t.push(
                format!("sphincs sig: fors bits {tree}"),
                [vec![Expr::constant(fors_bits_ch), id]]
                    .into_iter()
                    .flatten()
                    .chain(leaf_bits)
                    .collect(),
            );
        }
        let header = vec![
            Expr::constant(fors_key.header_channel),
            id.clone(),
            seed[0].clone(),
            seed[1].clone(),
            fors_a1.clone(),
            fors_kp.clone() + K(type_lane(FORS_ROOTS)),
        ];
        t.push("sphincs sig: fors key header", header);
        for layer in 0..LAYERS {
            let (_, leaf) = layer_ranges(layer);
            let mut tuple = vec![
                Expr::constant(key_ch[layer]),
                id.clone(),
                seed[0].clone(),
                seed[1].clone(),
                tree_lane(layer),
                key_pair_lane(layer),
            ];
            tuple.extend(index[leaf].iter().cloned());
            t.push(format!("sphincs sig: layer key {layer}"), tuple);
        }
        t.pull(
            "sphincs sig: root",
            vec![Expr::constant(final_ch), id, root[0].clone(), root[1].clone()],
        );
        tables.push(t.build());

        // FORS: one row per tree, exactly packed.
        let fors_slot = tables.len();
        let mut t = TableBuilder::new("sphincs fors", FORS_TREES as u64 * n64);
        let bits_f = t.log_height();
        let tree_bits: [Expr; 5] = std::array::from_fn(|b| t.boolean(format!("tree bit {b}")));
        let leaf_bits: [Expr; FORS_HEIGHT] = std::array::from_fn(|b| t.boolean(format!("leaf bit {b}")));
        let fseed: [Expr; 2] = t.committed_array("seed");
        let a1 = t.committed("a1");
        let a2 = t.committed("a2");
        let secret: [Expr; 2] = t.committed_array("secret");
        let fleaf: [Expr; 2] = t.committed_array("leaf");
        let siblings: Vec<[Expr; 2]> = (0..FORS_HEIGHT)
            .map(|z| t.committed_array(&format!("sibling {z}")))
            .collect();
        let parents: Vec<[Expr; 2]> = (0..FORS_HEIGHT)
            .map(|z| t.committed_array(&format!("parent {}", z + 1)))
            .collect();
        let id = t.structure("id", row_ids(0, 1, bits_f));
        let tree_lane_value = spread(&tree_bits, |b| b as u32);
        let key_tuple = vec![
            Expr::constant(fors_key_ch),
            id.clone(),
            fseed[0].clone(),
            fseed[1].clone(),
            a1.clone(),
            a2.clone(),
            tree_lane_value,
        ];
        t.pull("sphincs fors: key", key_tuple);
        t.pull(
            "sphincs fors: bits",
            [vec![Expr::constant(fors_bits_ch), id.clone()], leaf_bits.to_vec()].concat(),
        );
        // Node z's tree index is (tree << (10 - z)) + (leaf >> z), in the address's last word.
        let node_word = |z: usize| -> Expr {
            let index: Vec<Expr> = leaf_bits[z..].iter().chain(&tree_bits).cloned().collect();
            spread(&index, |b| be32_bit(b, 1)) + K((z as u64) << 24)
        };
        let fors_req = t.structure("leaf req", row_ids(req[1], 1 + FORS_HEIGHT as u64, bits_f));
        let input = one_block_expr(&[
            fseed[0].clone(),
            fseed[1].clone(),
            c(0),
            a1.clone(),
            a2.clone(),
            node_word(0),
            secret[0].clone(),
            secret[1].clone(),
        ]);
        keccak_call(
            &mut t,
            k,
            "sphincs fors: leaf",
            &fors_req,
            &input,
            &CallOutput::Digest16(fleaf.clone()),
            None,
        );
        let mut current = fleaf.clone();
        for z in 0..FORS_HEIGHT {
            let b = &leaf_bits[z];
            let flip = |l: usize| b * &(&current[l] + &siblings[z][l]);
            let left: [Expr; 2] = std::array::from_fn(|l| &current[l] + &flip(l));
            let right: [Expr; 2] = std::array::from_fn(|l| &siblings[z][l] + &flip(l));
            let input = one_block_expr(&[
                fseed[0].clone(),
                fseed[1].clone(),
                c(0),
                a1.clone(),
                a2.clone(),
                node_word(z + 1),
                left[0].clone(),
                left[1].clone(),
                right[0].clone(),
                right[1].clone(),
            ]);
            let req_z = t.structure(
                format!("node req {z}"),
                row_ids(req[1] + 1 + z as u64, 1 + FORS_HEIGHT as u64, bits_f),
            );
            let output = CallOutput::Digest16(parents[z].clone());
            keccak_call(
                &mut t,
                k,
                &format!("sphincs fors: node {}", z + 1),
                &req_z,
                &input,
                &output,
                None,
            );
            current = parents[z].clone();
        }
        t.push(
            "sphincs fors: root",
            vec![Expr::constant(root_ch), id, current[0].clone(), current[1].clone()],
        );
        let fors = ForsColumns {
            tree_bits,
            leaf_bits,
            seed: fseed,
            a1,
            a2,
            secret,
            leaf: fleaf,
            siblings,
            parents,
        };
        tables.push(t.build());

        // The three layers: one row each per signature.
        let mut layer_slots = [0; LAYERS];
        let layer_columns: [LayerColumns; LAYERS] = std::array::from_fn(|layer| {
            layer_slots[layer] = tables.len();
            let height = LAYER_HEIGHTS[layer];
            let mut t = TableBuilder::new(format!("sphincs layer {layer}"), n64);
            let bits_l = t.log_height();
            let lseed: [Expr; 2] = t.committed_array("seed");
            let a1 = t.committed("a1");
            let key_pair = t.committed("key pair");
            let bits: Vec<Expr> = (0..height).map(|b| t.boolean(format!("leaf bit {b}"))).collect();
            let message: [Expr; 2] = t.committed_array("message");
            let counter: Vec<Expr> = (0..32).map(|b| t.boolean(format!("counter bit {b}"))).collect();
            let encoding: [Expr; 2] = t.committed_array("encoding");
            let leaf: [Expr; 2] = t.committed_array("leaf");
            let siblings: Vec<[Expr; 2]> = (0..height)
                .map(|z| t.committed_array(&format!("sibling {z}")))
                .collect();
            let parents: Vec<[Expr; 2]> = (0..height)
                .map(|z| t.committed_array(&format!("parent {}", z + 1)))
                .collect();
            let id = t.structure("id", row_ids(0, 1, bits_l));
            let a0 = c((layer as u64) << 24);
            let key_tuple = [
                vec![
                    Expr::constant(key_ch[layer]),
                    id.clone(),
                    lseed[0].clone(),
                    lseed[1].clone(),
                ],
                vec![a1.clone(), key_pair.clone()],
                bits.clone(),
            ];
            t.pull(format!("sphincs layer {layer}: key"), key_tuple.concat());
            if layer == 0 {
                let (base, stride) = fors_key.digest_requests();
                let fk = t.structure("fors key req", row_ids(base, stride, bits_l));
                keccak_outputs(
                    &mut t,
                    k,
                    "sphincs layer 0: fors key",
                    &fk,
                    &CallOutput::Digest16(message.clone()),
                    None,
                );
            } else {
                let tuple = vec![
                    Expr::constant(message_ch[layer]),
                    id.clone(),
                    message[0].clone(),
                    message[1].clone(),
                ];
                t.pull(format!("sphincs layer {layer}: message"), tuple);
            }
            // The encoding: PK.seed | ADRS_enc | M | BE_32(c), 68 bytes, the counter any four bytes.
            let mut input: [Expr; 25] = std::array::from_fn(|_| Expr::zero());
            input[0] = lseed[0].clone();
            input[1] = lseed[1].clone();
            input[2] = a0.clone();
            input[3] = a1.clone();
            input[4] = key_pair.clone() + K(type_lane(WOTS_ENC));
            input[6] = message[0].clone();
            input[7] = message[1].clone();
            input[8] = spread(&counter, |b| b as u32) + K(1 << 32);
            input[16] = c(PAD_LAST);
            let enc_req = t.structure("enc req", row_ids(req[2 + layer], 1, bits_l));
            let output = CallOutput::Digest16(encoding.clone());
            keccak_call(
                &mut t,
                k,
                &format!("sphincs layer {layer}: encoding"),
                &enc_req,
                &input,
                &output,
                None,
            );
            // The chains and the one-time key's sponge, group 3 j + layer.
            let key = [
                lseed[0].clone(),
                lseed[1].clone(),
                a0.clone(),
                a1.clone(),
                key_pair.clone() + K(type_lane(WOTS_HASH)),
            ];
            let (start, end) = Chains::wire_exponents(layer as u64);
            let start = t.structure("chain start", row_ids(start, 195, bits_l));
            let end = t.structure("chain end", row_ids(end, 195, bits_l));
            t.push(format!("sphincs layer {layer}: chain start"), chains.start(start, &key));
            t.pull(
                format!("sphincs layer {layer}: chain end"),
                chains.end(end, &encoding, &key),
            );
            let group = t.structure("group id", row_ids(layer as u64, 3, bits_l));
            let header = vec![
                Expr::constant(leaves.header_channel),
                group,
                lseed[0].clone(),
                lseed[1].clone(),
                a0.clone(),
                a1.clone(),
                key_pair.clone() + K(type_lane(WOTS_PK)),
            ];
            t.push(format!("sphincs layer {layer}: leaf header"), header);
            let (base, stride) = leaves.digest_requests();
            let leaf_req = t.structure("leaf req", row_ids(base + stride * layer as u64, 3 * stride, bits_l));
            keccak_outputs(
                &mut t,
                k,
                &format!("sphincs layer {layer}: leaf"),
                &leaf_req,
                &CallOutput::Digest16(leaf.clone()),
                None,
            );
            // The path: node z + 1's index is the leaf's bits from z + 1 up.
            let mut current = leaf.clone();
            for z in 0..height {
                let b = &bits[z];
                let flip = |l: usize| b * &(&current[l] + &siblings[z][l]);
                let left: [Expr; 2] = std::array::from_fn(|l| &current[l] + &flip(l));
                let right: [Expr; 2] = std::array::from_fn(|l| &siblings[z][l] + &flip(l));
                let word = spread(&bits[z + 1..], |b| be32_bit(b, 1)) + K(((z + 1) as u64) << 24);
                let input = one_block_expr(&[
                    lseed[0].clone(),
                    lseed[1].clone(),
                    a0.clone(),
                    a1.clone(),
                    c(type_lane(TREE)),
                    word,
                    left[0].clone(),
                    left[1].clone(),
                    right[0].clone(),
                    right[1].clone(),
                ]);
                let req_z = t.structure(
                    format!("node req {z}"),
                    row_ids(path_req[layer] + z as u64, height as u64, bits_l),
                );
                let output = CallOutput::Digest16(parents[z].clone());
                keccak_call(
                    &mut t,
                    k,
                    &format!("sphincs layer {layer}: node {}", z + 1),
                    &req_z,
                    &input,
                    &output,
                    None,
                );
                current = parents[z].clone();
            }
            let next = if layer + 1 < LAYERS {
                message_ch[layer + 1]
            } else {
                final_ch
            };
            t.push(
                format!("sphincs layer {layer}: root"),
                vec![Expr::constant(next), id, current[0].clone(), current[1].clone()],
            );
            tables.push(t.build());
            LayerColumns {
                seed: lseed,
                a1,
                key_pair,
                bits,
                message,
                counter,
                encoding,
                leaf,
                siblings,
                parents,
            }
        });

        // The claim list, the statement, and the Keccak component.
        let claims = ClaimList::build(&mut tables, &shared, &mut channels, claim_ch, &mut requests, n64);
        let parts = [
            Part::Constant(empty_list_digest()),
            Part::List(claims.final_request()),
            Part::Constant([0; 4]),
        ];
        let statement = Statement::build(&mut tables, &shared, &mut requests, parts);
        let calls = CALLS_PER_SIGNATURE as u64 * n64 + claims.blocks + 1;
        let circuit = if n == 4 {
            // Production 4-signature leaf circuit comes directly from Lean 4 Clean (`sphincs_4.lcir`).
            crate::clean::sphincs_4_circuit().clone()
        } else {
            let keccak = tables.len();
            tables.push(keccak_component(k, calls));
            Circuit {
                name: format!("leanSPHINCS aggregation, {n} signatures"),
                tables,
                keccak: verifier::circuit::KeccakSpec {
                    table: keccak,
                    channels: shared.keccak,
                },
                public_channel: shared.public,
            }
        };
        Self {
            circuit,
            signatures: n,
            slots: [
                sig_slot,
                fors_slot,
                layer_slots[0],
                layer_slots[1],
                layer_slots[2],
                chains.table,
                leaves.table,
                fors_key.table,
            ],
            sig,
            fors,
            layers: layer_columns,
            hmsg_requests: req[0],
            fors_requests: req[1],
            encoding_requests: [req[2], req[3], req[4]],
            path_requests: path_req,
            chains,
            leaves,
            fors_key,
            claims,
            statement,
        }
    }

    /// The witness of the claims `(pk, message)` and their signatures, and the public input.
    ///
    /// # Panics
    ///
    /// If a signature does not verify, or the counts are not the circuit's.
    pub fn witness(
        &self,
        signed: &[(LeanSphincsPublicKey, Message, LeanSphincsSignature)],
    ) -> (CircuitWitness, [u8; 32]) {
        assert_eq!(signed.len(), self.signatures, "one signature per row");
        let widths = self.slots.map(|t| self.circuit.tables[t].width());
        let fragments = crate::stage!("Signatures", || {
            parallel::map_collect(signed.len(), |j| {
                let mut fragment = Fragment::new(&widths);
                self.signature(&mut fragment, j, &signed[j]);
                fragment
            })
        });
        let mut w = CircuitWitness::zeros(&self.circuit);
        crate::stage!("Fill", || assemble(&mut w, &self.circuit, &self.slots, &fragments));
        let claims: Vec<[u64; CLAIM_LANES]> = signed.iter().map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m)).collect();
        let list = self.claims.fill(&mut w, &claims);
        let public = self.statement.fill(&mut w, [empty_list_digest(), list, [0; 4]]);
        w.finish_keccak(&self.circuit);
        (w, public)
    }

    /// Signature `j`'s rows of the eight tables and its calls.
    fn signature(
        &self,
        f: &mut Fragment,
        j: usize,
        (pk, message, signature): &(LeanSphincsPublicKey, Message, LeanSphincsSignature),
    ) {
        let (sig, fors, chains, leaves, fors_key) = (0, 1, 5, 6, 7);
        let j64 = j as u64;
        let seed_bytes = pk_seed(pk);
        let seed: [u64; 2] = lanes(seed_bytes);
        let claim = claim_lanes(&pk.to_bytes(), message);
        let randomizer: [u64; 2] = lanes(sig_randomizer(signature));
        let row = f.row(sig);
        f.set_all(sig, row, &self.sig.claim, &claim);
        f.set_all(sig, row, &self.sig.randomizer, &randomizer);

        // H_msg, its bits, and the indices they spell.
        let mut outputs = [[0u64; 25]; 2];
        for (i, out) in outputs.iter_mut().enumerate() {
            let mut input = [0u64; 25];
            input[..2].copy_from_slice(&randomizer);
            input[2..4].copy_from_slice(&seed);
            input[4..10].copy_from_slice(&claim[2..8]);
            input[10] = (i as u64) << 24 | 1 << 32;
            input[16] = PAD_LAST;
            *out = f.call(gpow(self.hmsg_requests + 2 * j64 + i as u64).0, input, i == 0, false);
        }
        let native = h_msg(sig_randomizer(signature), seed_bytes, pk_root(pk), message);
        assert_eq!(
            lanes::<4>(&native),
            outputs[0][..4],
            "H_msg's first call is leanSPHINCS's"
        );
        assert_eq!(
            lanes::<1>(&native[32..])[0],
            outputs[1][0],
            "H_msg's second call is leanSPHINCS's"
        );
        for l in 0..4 {
            for b in 0..64 {
                f.set(sig, row, &self.sig.bits[64 * l + b], (outputs[0][l] >> b) & 1);
            }
        }
        for b in 0..64 {
            f.set(sig, row, &self.sig.high_bits[b], (outputs[1][0] >> b) & 1);
        }
        f.set_all(sig, row, &self.sig.junk, &outputs[0][4..16]);
        f.set(sig, row, &self.sig.tail, outputs[1][1]);
        let (index, fors_leaves) = digest_fields(&native);

        // FORS: each tree's leaf and path, the siblings read off the native recovery's visits.
        let mut visits = Vec::with_capacity(FORS_TREES * FORS_HEIGHT);
        let fors_pk = fors_recover(seed_bytes, index, &fors_leaves, sig_fors(signature), |pair| {
            visits.push(*pair)
        });
        let key0 = OtsKey::of_index(0, index);
        let fors_a1 = adrs_lanes(&key0.tree_adrs())[1];
        let fors_kp = spread_value(u64::from(key0.leaf), LAYER_HEIGHTS[0], |b| be32_bit(b, 1));
        let mut roots = Vec::with_capacity(2 * FORS_TREES);
        for (c, opening) in sig_fors(signature).iter().enumerate() {
            let r = f.row(fors);
            let z_row = FORS_TREES as u64 * j64 + c as u64;
            let s = fors_leaves[c] as u64;
            let a2 = type_lane(FORS_TREE) | fors_kp;
            let word =
                |z: usize| (z as u64) << 24 | spread_value((c as u64) << (10 - z) | s >> z, 15, |b| be32_bit(b, 1));
            let leaf_adrs = key0
                .adrs(3)
                .with_tree_height(0)
                .with_tree_index(((c << 10) + fors_leaves[c]) as u32);
            assert_eq!(
                adrs_lanes(&leaf_adrs),
                [0, fors_a1, a2, word(0)],
                "a FORS address is leanSPHINCS's"
            );
            let secret: [u64; 2] = lanes(opening.secret());
            for b in 0..5 {
                f.set(fors, r, &self.fors.tree_bits[b], (c as u64 >> b) & 1);
            }
            for b in 0..FORS_HEIGHT {
                f.set(fors, r, &self.fors.leaf_bits[b], (s >> b) & 1);
            }
            f.set_all(fors, r, &self.fors.seed, &seed);
            f.set(fors, r, &self.fors.a1, fors_a1);
            f.set(fors, r, &self.fors.a2, a2);
            f.set_all(fors, r, &self.fors.secret, &secret);
            let req = self.fors_requests + (1 + FORS_HEIGHT as u64) * z_row;
            let input = [seed[0], seed[1], 0, fors_a1, a2, word(0), secret[0], secret[1]];
            let out = f.call(gpow(req).0, one_block_lanes(&input), false, false);
            let mut current = [out[0], out[1]];
            f.set_all(fors, r, &self.fors.leaf, &current);
            for z in 0..FORS_HEIGHT {
                let pair = visits[FORS_HEIGHT * c + z];
                let bit = (s >> z) & 1;
                let sibling: [u64; 2] = lanes(&pair[1 - bit as usize]);
                let (left, right) = if bit == 0 {
                    (current, sibling)
                } else {
                    (sibling, current)
                };
                assert_eq!(
                    [lanes::<2>(&pair[0]), lanes::<2>(&pair[1])],
                    [left, right],
                    "the opening's children"
                );
                let input = [
                    seed[0],
                    seed[1],
                    0,
                    fors_a1,
                    a2,
                    word(z + 1),
                    left[0],
                    left[1],
                    right[0],
                    right[1],
                ];
                let out = f.call(gpow(req + 1 + z as u64).0, one_block_lanes(&input), false, false);
                f.set_all(fors, r, &self.fors.siblings[z], &sibling);
                current = [out[0], out[1]];
                f.set_all(fors, r, &self.fors.parents[z], &current);
            }
            roots.extend(current);
        }
        // The FORS key.
        let mut stream = vec![seed[0], seed[1], 0, fors_a1, type_lane(FORS_ROOTS) | fors_kp, 0];
        stream.extend(&roots);
        let ([k0, k1, ..], _) = self.fors_key.fill(f, fors_key, j64, &stream);
        let fk = [k0, k1];
        assert_eq!(lanes::<2>(&fors_pk), fk, "the FORS key is leanSPHINCS's");

        // The three layers.
        let mut signed = fk;
        for (layer, layer_sig) in sig_layers(signature).iter().enumerate() {
            let slot = 2 + layer;
            let columns = &self.layers[layer];
            let key = OtsKey::of_index(layer, index);
            let height = LAYER_HEIGHTS[layer];
            let a0 = (layer as u64) << 24;
            let a1 = adrs_lanes(&key.tree_adrs())[1];
            let kp = spread_value(u64::from(key.leaf), height, |b| be32_bit(b, 1));
            assert_eq!(
                adrs_lanes(&key.adrs(7))[..3],
                [a0, a1, type_lane(WOTS_ENC) | kp],
                "a layer's address"
            );
            let counter = u64::from(layer_sig.counter().swap_bytes());
            let r = f.row(slot);
            f.set_all(slot, r, &columns.seed, &seed);
            f.set(slot, r, &columns.a1, a1);
            f.set(slot, r, &columns.key_pair, kp);
            for b in 0..height {
                f.set(slot, r, &columns.bits[b], (u64::from(key.leaf) >> b) & 1);
            }
            f.set_all(slot, r, &columns.message, &signed);
            for b in 0..32 {
                f.set(slot, r, &columns.counter[b], (counter >> b) & 1);
            }
            let mut input = [0u64; 25];
            input[..8].copy_from_slice(&[
                seed[0],
                seed[1],
                a0,
                a1,
                type_lane(WOTS_ENC) | kp,
                0,
                signed[0],
                signed[1],
            ]);
            input[8] = counter | 1 << 32;
            input[16] = PAD_LAST;
            let out = f.call(gpow(self.encoding_requests[layer] + j64).0, input, false, false);
            let encoding = [out[0], out[1]];
            f.set_all(slot, r, &columns.encoding, &encoding);
            let message_bytes: Vec<u8> = signed.iter().flat_map(|l| l.to_le_bytes()).collect();
            let (digits, native_leaf) = wots_leaf(
                seed_bytes,
                &key,
                message_bytes.as_slice().try_into().expect("16 bytes"),
                layer_sig.counter(),
                layer_sig.wots(),
            )
            .expect("a valid signature's counter encodes");
            let group = LAYERS as u64 * j64 + layer as u64;
            let chain_key = [seed[0], seed[1], a0, a1, type_lane(WOTS_HASH) | kp];
            let starts: Vec<[u64; 2]> = layer_sig.wots().iter().map(|v| lanes(v)).collect();
            let tips = self
                .chains
                .fill::<SphincsChains>(f, chains, group, &chain_key, &digits, &starts);
            let mut stream = vec![seed[0], seed[1], a0, a1, type_lane(WOTS_PK) | kp, 0];
            stream.extend(tips.iter().flatten());
            let ([l0, l1, ..], _) = self.leaves.fill(f, leaves, group, &stream);
            let leaf = [l0, l1];
            assert_eq!(lanes::<2>(&native_leaf), leaf, "a one-time key's leaf is leanSPHINCS's");
            f.set_all(slot, r, &columns.leaf, &leaf);
            let path = sig_path(signature, layer);
            let mut current = leaf;
            for z in 0..height {
                let bit = (u64::from(key.leaf) >> z) & 1;
                let sibling: [u64; 2] = lanes(&path[z]);
                let (left, right) = if bit == 0 {
                    (current, sibling)
                } else {
                    (sibling, current)
                };
                let word =
                    ((z + 1) as u64) << 24 | spread_value(u64::from(key.leaf) >> (z + 1), height, |b| be32_bit(b, 1));
                let input = [
                    seed[0],
                    seed[1],
                    a0,
                    a1,
                    type_lane(TREE),
                    word,
                    left[0],
                    left[1],
                    right[0],
                    right[1],
                ];
                let req = self.path_requests[layer] + height as u64 * j64 + z as u64;
                let out = f.call(gpow(req).0, one_block_lanes(&input), false, false);
                f.set_all(slot, r, &columns.siblings[z], &sibling);
                current = [out[0], out[1]];
                f.set_all(slot, r, &columns.parents[z], &current);
            }
            let native_root = tree_fold(seed_bytes, &key, native_leaf, path, |_| ());
            assert_eq!(lanes::<2>(&native_root), current, "a layer's root is leanSPHINCS's");
            signed = current;
        }
        assert_eq!([claim[2], claim[3]], signed, "the top root is the public key's");
    }
}
