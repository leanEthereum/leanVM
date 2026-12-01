//! leanXMSS aggregation as a circuit: `n` signatures verified against `n` claims, the claims' list hashed into the
//! statement.
//!
//! A signature has two layers, each a WOTS+C one-time signature authenticated by a Merkle path of height 16.
//! Its tables, per signature:
//! - `sig`, one row: the claim, the leaf index `e0` and `e1 = e0 >> 16`, both layers' message digests, and the
//!   bottom root, which the top layer signs.
//!   It starts and ends every walk below.
//! - the chains, a group of 64 rows a layer (the chains gadget): 58 chains, then the six zero digits.
//! - the one-time key's sponge, four rows a layer (the sponge gadget), which pulls each chain's end.
//! - `path`, sixteen rows a layer, one per level: the node's index bit and its sibling, wired level to level.
//!
//! Every per-layer value the hashes read (the public parameter, the leaf index, the layer) rides the wires from the
//! signature's row, so no row can hash under another key.
//! The leaf index's bits are pinned by the path's start (`e0`, or `e1` on top) and end (`e1`, or 0 on top), which
//! also bound `e0` below `2^32`.

use lean_xmss::internals::{
    LAYER_HEIGHT, TARGET_SUM, TOP, TWEAK_CHAIN, TWEAK_LEAF, TWEAK_MSG, TWEAK_NODE, V, codeword, layer_hi as xmss_hi,
    message_digest, pk_public_param, sig_bottom, sig_top, th, tweak,
};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature, Message};
use verifier::K;
use verifier::circuit::{
    CallOutput, Channels, Circuit, Direction, Expr, Structure, TableBuilder, gpow, keccak_call, keccak_component,
    keccak_outputs,
};

use super::common::{
    CLAIM_LANES, ClaimList, Part, Requests, SharedChannels, Statement, claim_lanes, empty_list_digest, lanes,
    one_block_expr, one_block_lanes, row_ids,
};
use super::fill::{Fragment, assemble};
use super::gadgets::{ChainScheme, Chains, GROUP, HeaderLane, Lane, Sponge, SpongeShape, high_steps};
use crate::witness::CircuitWitness;

/// Levels of a layer's path.
const LEVELS: usize = LAYER_HEIGHT;
/// The calls one signature makes.
pub const CALLS_PER_SIGNATURE: usize = 186;

const _: () = assert!(V == 58 && LEVELS == 16);

/// An address lane: `lo | hi << 32 | (t + 32 step) << 56`.
fn address(t: u8, step: u64, hi: u64, lo: u64) -> u64 {
    lo | hi << 32 | (u64::from(t) | step << 5) << 56
}

/// `hi` of layer `theta`'s addresses, before a node's level.
fn layer_hi(theta: usize) -> u64 {
    theta as u64 * u64::from(TOP)
}

/// leanXMSS's chains: chain `i` holds digit `i` of the digest, little endian, so row `k` of a group is chain
/// `63 - k`, and the six rows of the zero digits have none.
/// A step hashes the public parameter, the chain address with the position it leaves, the value, then the chain's
/// index as a 16-byte integer.
struct XmssChains;

impl ChainScheme for XmssChains {
    const KEY_LANES: usize = 3;
    const TARGET_SUM: u64 = TARGET_SUM as u64;

    fn chain_of_row(k: usize) -> Option<usize> {
        (GROUP - 1 - k < V).then_some(GROUP - 1 - k)
    }

    fn tag(chain: usize) -> u64 {
        chain as u64
    }

    fn message<L: Lane>(key: &[L], tag: &L, step: usize, value: &[L; 2]) -> Vec<L> {
        let step_address = key[2].plus(&L::constant((step as u64) << 61));
        vec![
            key[0].clone(),
            key[1].clone(),
            step_address,
            L::constant(0),
            value[0].clone(),
            value[1].clone(),
            tag.clone(),
            L::constant(0),
        ]
    }
}

/// The columns of the signature table.
#[derive(Clone, Debug)]
struct SigColumns {
    claim: [Expr; CLAIM_LANES],
    e: [Expr; 2],
    randomizer: [[Expr; 2]; 2],
    digest: [[Expr; 2]; 2],
    bottom_root: [Expr; 2],
}

/// The columns of the path table.
#[derive(Clone, Debug)]
struct PathColumns {
    bit: Expr,
    next_index: Expr,
    current: [Expr; 2],
    sibling: [Expr; 2],
    parent: [Expr; 2],
    pp: [Expr; 2],
}

/// The leanXMSS circuit for `n` signatures, and what its witness needs to fill it.
#[derive(Clone, Debug)]
pub struct XmssCircuit {
    /// The circuit.
    pub circuit: Circuit,
    /// The number of signatures it verifies.
    pub signatures: usize,
    sig_table: usize,
    path_table: usize,
    sig: SigColumns,
    path: PathColumns,
    msg_requests: u64,
    path_requests: u64,
    chains: Chains,
    sponge: Sponge,
    claims: ClaimList,
    statement: Statement,
}

impl XmssCircuit {
    /// The circuit of `n` signatures.
    ///
    /// # Panics
    ///
    /// If `n` is zero.
    pub fn new(n: usize) -> Self {
        assert!(n > 0, "at least one signature");
        let mut channels = Channels::default();
        let shared = SharedChannels::new(&mut channels);
        let [claim_ch, path_start, path_wire] = std::array::from_fn(|_| channels.fresh());
        let mut requests = Requests::default();
        let layers = 2 * n as u64;
        let msg_requests = requests.take(layers);
        let path_requests = requests.take(LEVELS as u64 * layers);
        let mut tables = Vec::new();
        let k = &shared.keccak;
        let c = |v: u64| Expr::constant(K(v));

        let chains = Chains::build::<XmssChains>(
            "xmss chains",
            &mut tables,
            &shared,
            &mut channels,
            &mut requests,
            layers,
        );
        let sponge = Sponge::build(
            &mut tables,
            &shared,
            &mut channels,
            &mut requests,
            &SpongeShape {
                name: "xmss leaf",
                groups: layers,
                header: &[
                    HeaderLane::Pulled,
                    HeaderLane::Pulled,
                    HeaderLane::Pulled,
                    HeaderLane::Constant(0),
                ],
                items: V,
                item_channel: chains.tip,
                item_stride: GROUP as u64,
                item_offset: &|i| Chains::tip_exponent::<XmssChains>(0, i),
                free: 0,
                wide_digest: false,
                extend: None,
            },
        );

        // The signature: one row each.
        let sig_table = tables.len();
        let mut t = TableBuilder::new("xmss sig", n as u64);
        let bits = t.log_height();
        let claim: [Expr; CLAIM_LANES] = t.committed_array("claim");
        let e: [Expr; 2] = t.committed_array("e");
        let randomizer = [t.committed_array("r0"), t.committed_array("r1")];
        let digest = [t.committed_array("d0"), t.committed_array("d1")];
        let bottom_root: [Expr; 2] = t.committed_array("bottom root");
        let (root, pp) = (
            [claim[0].clone(), claim[1].clone()],
            [claim[2].clone(), claim[3].clone()],
        );
        let claim_id = t.structure("claim id", row_ids(0, 1, bits));
        t.pull(
            "xmss sig: claim",
            [vec![Expr::constant(claim_ch), claim_id], claim.to_vec()].concat(),
        );
        for theta in 0..2 {
            let hi = layer_hi(theta);
            let e_theta = e[theta].clone();
            let req = t.structure(
                format!("msg req {theta}"),
                row_ids(msg_requests + theta as u64, 2, bits),
            );
            let message: Vec<Expr> = if theta == 0 {
                claim[4..8].to_vec()
            } else {
                bottom_root.to_vec()
            };
            let mut lanes = vec![
                pp[0].clone(),
                pp[1].clone(),
                e_theta.clone() + K(address(TWEAK_MSG, 0, hi, 0)),
                c(0),
            ];
            lanes.extend(message);
            lanes.extend(randomizer[theta].iter().cloned());
            let output = CallOutput::Digest16(digest[theta].clone());
            keccak_call(
                &mut t,
                k,
                &format!("xmss msg {theta}"),
                &req,
                &one_block_expr(&lanes),
                &output,
                None,
            );

            // The layer's chains, its leaf's sponge, and its path.
            let key = [
                pp[0].clone(),
                pp[1].clone(),
                e_theta.clone() + K(address(TWEAK_CHAIN, 0, hi, 0)),
            ];
            let (start, end) = Chains::wire_exponents(theta as u64);
            let start = t.structure(format!("chain start {theta}"), row_ids(start, 130, bits));
            let end = t.structure(format!("chain end {theta}"), row_ids(end, 130, bits));
            t.push(format!("xmss sig: chain start {theta}"), chains.start(start, &key));
            t.pull(
                format!("xmss sig: chain end {theta}"),
                chains.end(end, &digest[theta], &key),
            );
            let layer_id = t.structure(format!("layer id {theta}"), row_ids(theta as u64, 2, bits));
            let leaf_address = e_theta.clone() + K(address(TWEAK_LEAF, 0, hi, 0));
            let header = vec![
                Expr::constant(sponge.header_channel),
                layer_id.clone(),
                pp[0].clone(),
                pp[1].clone(),
                leaf_address,
            ];
            t.push(format!("xmss sig: leaf header {theta}"), header);
            let start = vec![
                Expr::constant(path_start),
                layer_id,
                e_theta,
                pp[0].clone(),
                pp[1].clone(),
            ];
            t.push(format!("xmss sig: path start {theta}"), start);
            let path_end = t.structure(format!("path end {theta}"), row_ids(16 * theta as u64 + 16, 32, bits));
            let (index, root) = if theta == 0 {
                (e[1].clone(), bottom_root.clone())
            } else {
                (c(0), root.clone())
            };
            let end = vec![
                Expr::constant(path_wire),
                path_end,
                index,
                root[0].clone(),
                root[1].clone(),
                pp[0].clone(),
                pp[1].clone(),
            ];
            t.pull(format!("xmss sig: path end {theta}"), end);
        }
        let sig = SigColumns {
            claim,
            e,
            randomizer,
            digest,
            bottom_root,
        };
        tables.push(t.build());

        // The path: sixteen rows per layer, one per level.
        let path_table = tables.len();
        let mut t = TableBuilder::new("xmss path", LEVELS as u64 * layers);
        let bits = t.log_height();
        let bit = t.boolean("bit");
        let next_index = t.committed("next index");
        let current: [Expr; 2] = t.committed_array("current");
        let sibling: [Expr; 2] = t.committed_array("sibling");
        let parent: [Expr; 2] = t.committed_array("parent");
        let path_pp: [Expr; 2] = t.committed_array("pp");
        // The parent's address: its index, then its level and layer in `hi`, by the row's level and layer.
        let classes: Vec<K> = (0..32u64)
            .map(|class| {
                let (level, theta) = (class % 16 + 1, (class / 16) as usize);
                K(address(TWEAK_NODE, 0, level | layer_hi(theta), 0))
            })
            .collect();
        let tweak_lane = t.structure("node tweak", Structure::by_low_bits(&classes));
        let leaf_level = t.structure("leaf level", Structure::pattern(0, 4));
        let upper_level = t.structure("upper level", Structure::constant(K(1)) + Structure::pattern(0, 4));
        let index = &next_index * K(2) + bit.clone();
        let flip = |a: &Expr, b: &Expr| &bit * &(a + b);
        let left: [Expr; 2] = std::array::from_fn(|l| &current[l] + &flip(&current[l], &sibling[l]));
        let right: [Expr; 2] = std::array::from_fn(|l| &sibling[l] + &flip(&current[l], &sibling[l]));
        let req = t.structure("req", row_ids(path_requests, 1, bits));
        let lanes = [
            path_pp[0].clone(),
            path_pp[1].clone(),
            next_index.clone() + tweak_lane,
            c(0),
            left[0].clone(),
            left[1].clone(),
            right[0].clone(),
            right[1].clone(),
        ];
        let output = CallOutput::Digest16(parent.clone());
        keccak_call(
            &mut t,
            k,
            "xmss path: node",
            &req,
            &one_block_expr(&lanes),
            &output,
            None,
        );
        let start_id = t.structure("layer id", Structure::gpow_affine(0, &high_steps(4, 1, bits)));
        let start = vec![
            Expr::constant(path_start),
            start_id,
            index.clone(),
            path_pp[0].clone(),
            path_pp[1].clone(),
        ];
        t.flush(Direction::Pull, "xmss path: start".into(), start, Some(&leaf_level));
        let (leaf_base, leaf_stride) = sponge.digest_requests();
        let leaf_req = t.structure(
            "leaf req",
            Structure::gpow_affine(leaf_base, &high_steps(4, leaf_stride, bits)),
        );
        let leaf_digest = CallOutput::Digest16(current.clone());
        keccak_outputs(&mut t, k, "xmss path: leaf", &leaf_req, &leaf_digest, Some(&leaf_level));
        let id = t.structure("id", row_ids(0, 1, bits));
        let next_id = t.structure("next id", row_ids(1, 1, bits));
        let carried = [path_pp[0].clone(), path_pp[1].clone()];
        let wire_in = [
            vec![Expr::constant(path_wire), id, index],
            current.to_vec(),
            carried.to_vec(),
        ]
        .concat();
        t.flush(
            Direction::Pull,
            "xmss path: wire in".into(),
            wire_in,
            Some(&upper_level),
        );
        let wire_out = [
            vec![Expr::constant(path_wire), next_id, next_index.clone()],
            parent.to_vec(),
            carried.to_vec(),
        ];
        t.push("xmss path: wire out", wire_out.concat());
        let path = PathColumns {
            bit,
            next_index,
            current,
            sibling,
            parent,
            pp: path_pp,
        };
        tables.push(t.build());

        // The claim list, the statement, and the Keccak component.
        let claims = ClaimList::build(&mut tables, &shared, &mut channels, claim_ch, &mut requests, n as u64);
        let parts = [
            Part::List(claims.final_request()),
            Part::Constant(empty_list_digest()),
            Part::Constant([0; 4]),
        ];
        let statement = Statement::build(&mut tables, &shared, &mut requests, parts);
        let calls = CALLS_PER_SIGNATURE as u64 * n as u64 + claims.blocks + 1;
        let circuit = if n == 16 {
            // Production 16-signature leaf circuit comes directly from Lean 4 Clean (`xmss_16.lcir`).
            crate::clean::xmss_16_circuit().clone()
        } else {
            let keccak = tables.len();
            tables.push(keccak_component(k, calls));
            Circuit {
                name: format!("leanXMSS aggregation, {n} signatures"),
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
            sig_table,
            path_table,
            sig,
            path,
            msg_requests,
            path_requests,
            chains,
            sponge,
            claims,
            statement,
        }
    }

    /// The witness of the claims `(pk, message)` and their signatures, and the public input.
    ///
    /// # Panics
    ///
    /// If a signature does not verify, or the counts are not the circuit's.
    pub fn witness(&self, signed: &[(LeanXmssPublicKey, Message, LeanXmssSignature)]) -> (CircuitWitness, [u8; 32]) {
        assert_eq!(signed.len(), self.signatures, "one signature per row");
        let slots = [self.sig_table, self.chains.table, self.sponge.table, self.path_table];
        let widths = slots.map(|t| self.circuit.tables[t].width());
        let fragments = crate::stage!("Signatures", || {
            parallel::map_collect(signed.len(), |j| {
                let mut fragment = Fragment::new(&widths);
                self.signature(&mut fragment, j, &signed[j]);
                fragment
            })
        });
        let mut w = CircuitWitness::zeros(&self.circuit);
        crate::stage!("Fill", || assemble(&mut w, &self.circuit, &slots, &fragments));
        let claims: Vec<[u64; CLAIM_LANES]> = signed.iter().map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m)).collect();
        let list = self.claims.fill(&mut w, &claims);
        let public = self.statement.fill(&mut w, [list, empty_list_digest(), [0; 4]]);
        w.finish_keccak(&self.circuit);
        (w, public)
    }

    /// Signature `j`'s rows of the four tables and its calls.
    fn signature(
        &self,
        f: &mut Fragment,
        j: usize,
        (pk, message, signature): &(LeanXmssPublicKey, Message, LeanXmssSignature),
    ) {
        let (sig, chains, sponge, path) = (0, 1, 2, 3);
        let pp_bytes = pk_public_param(pk);
        let pp: [u64; 2] = lanes(pp_bytes);
        let claim = claim_lanes(&pk.to_bytes(), message);
        let e0 = u64::from(signature.leaf_index());
        let e = [e0, e0 >> 16];
        let row = f.row(sig);
        f.set_all(sig, row, &self.sig.claim, &claim);
        f.set_all(sig, row, &self.sig.e, &e);
        let mut signed: Vec<u8> = message.to_vec();
        for (theta, layer) in [sig_bottom(signature), sig_top(signature)].into_iter().enumerate() {
            let w = (2 * j + theta) as u64;
            let hi = layer_hi(theta);
            let randomizer: [u64; 2] = lanes(layer.randomizer());
            f.set_all(sig, row, &self.sig.randomizer[theta], &randomizer);

            // The message digest, and its digits.
            let mut message_lanes = vec![pp[0], pp[1], e[theta] | address(TWEAK_MSG, 0, hi, 0), 0];
            message_lanes.extend(lanes::<4>(&signed).iter().take(signed.len() / 8));
            message_lanes.extend(randomizer);
            let out = f.call(
                gpow(self.msg_requests + w).0,
                one_block_lanes(&message_lanes),
                false,
                false,
            );
            let digest = [out[0], out[1]];
            let native = message_digest(pp_bytes, theta, e[theta] as u32, layer.randomizer(), &signed);
            assert_eq!(lanes::<2>(&native), digest, "the message digest is leanXMSS's");
            f.set_all(sig, row, &self.sig.digest[theta], &digest);
            let digits = codeword(&native).expect("a valid signature's digest is a codeword");

            // The chains, the leaf's sponge over their ends, and the path.
            let key = [pp[0], pp[1], e[theta] | address(TWEAK_CHAIN, 0, hi, 0)];
            let starts: Vec<[u64; 2]> = layer.chain_values().iter().map(|v| lanes(v)).collect();
            let tips = self.chains.fill::<XmssChains>(f, chains, w, &key, &digits, &starts);
            let mut stream = vec![pp[0], pp[1], e[theta] | address(TWEAK_LEAF, 0, hi, 0), 0];
            stream.extend(tips.iter().flatten());
            let ([l0, l1, ..], _) = self.sponge.fill(f, sponge, w, &stream);
            let leaf = [l0, l1];

            let mut current = leaf;
            for (level, sibling) in layer.path().iter().enumerate() {
                let z = LEVELS as u64 * w + level as u64;
                let bit = (e[theta] >> level) & 1;
                let next_index = e[theta] >> (level + 1);
                let sibling: [u64; 2] = lanes(sibling);
                let (left, right) = if bit == 0 {
                    (current, sibling)
                } else {
                    (sibling, current)
                };
                let node_address = address(TWEAK_NODE, 0, (level as u64 + 1) | hi, next_index);
                let lanes8 = [pp[0], pp[1], node_address, 0, left[0], left[1], right[0], right[1]];
                let out = f.call(gpow(self.path_requests + z).0, one_block_lanes(&lanes8), false, false);
                let parent = [out[0], out[1]];
                let children: Vec<u8> = [left, right].iter().flatten().flat_map(|l| l.to_le_bytes()).collect();
                let node_tweak = tweak(TWEAK_NODE, xmss_hi(theta, level as u32 + 1), next_index as u32);
                assert_eq!(
                    lanes::<2>(&th(pp_bytes, &node_tweak, &children)),
                    parent,
                    "a node is leanXMSS's"
                );
                let r = f.row(path);
                f.set(path, r, &self.path.bit, bit);
                f.set(path, r, &self.path.next_index, next_index);
                f.set_all(path, r, &self.path.current, &current);
                f.set_all(path, r, &self.path.sibling, &sibling);
                f.set_all(path, r, &self.path.parent, &parent);
                f.set_all(path, r, &self.path.pp, &pp);
                current = parent;
            }
            if theta == 0 {
                f.set_all(sig, row, &self.sig.bottom_root, &current);
                signed = current.iter().flat_map(|l| l.to_le_bytes()).collect();
            } else {
                assert_eq!([claim[0], claim[1]], current, "the top root is the public key's");
            }
        }
    }
}
