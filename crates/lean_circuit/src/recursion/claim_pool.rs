//! Fixed-capacity dynamic-length Keccak-256 claim hashing and bus-backed claim pool (`ClaimBlock` / `ClaimPool`).
//!
//! A fixed-key recursion circuit cannot bake per-child claim counts into its table heights.
//! `ClaimBlock` is a single power-of-two table of `cap_blocks` rows that hashes an arbitrary number of claim streams
//! (each of `0..` 64-byte claims = 8 `K` lanes) into their exact Keccak-256 digests (`empty_list_digest()` when empty),
//! while routing claims through a shared `claim_pool` bus channel:
//! - active child streams (`can_emit = 1`) push each hashed claim with a committed boolean `emit` (`0` to drop or
//!   deduplicate, `1` to back one parent output claim);
//! - inactive child streams (`can_emit = 0`) are constrained to `emit = 0` on every claim;
//! - parent streams (`is_parent = 1`) unconditionally pull every hashed output claim from `claim_pool`.
//!
//! Bus balance guarantees that every claim published by the parent appears in at least one active child stream of the
//! same scheme (`0 = leanXMSS`, `1 = leanSPHINCS`), supporting arbitrary merging, deduplication, canonical sorting,
//! and `OutputClaims::Only` narrowing under one fixed circuit key.

use std::collections::HashMap;

use keccak256::STATE_LANES;
use verifier::K;
use verifier::circuit::{Channels, Expr, KeccakChannels, Table, TableBuilder, gpow};

use crate::clean::{ChannelTag, recursion_blueprints};
use crate::programs::common::{CLAIM_LANES, PAD_FIRST, PAD_LAST, RATE_LANES, Requests, empty_list_digest, row_ids};
use crate::witness::{KeccakCall, TableWitness};

/// Number of carried lanes between adjacent 17-lane Keccak blocks for 8-lane claims.
const REM_LANES: usize = CLAIM_LANES - 1;

/// Bus channels connecting `ClaimBlock` to `NodeHead` and the shared claim pool.
#[derive(Clone, Copy, Debug)]
pub struct ClaimPoolChannels {
    /// `(stream_id, scheme, is_parent, can_emit)` — pushed once per stream by `NodeHead`.
    pub start: K,
    /// `(stream_id, step_id, scheme, is_parent, can_emit, prev_req, ph_code, rem[0..7])`.
    pub carry: K,
    /// `(stream_id, digest[0..4])` — pulled once per stream by `NodeHead`.
    pub done: K,
    /// `(scheme, claim[0..8])` — pushed by child streams (gated by `emit`), pulled by parent streams.
    pub pool: K,
}

impl ClaimPoolChannels {
    /// Allocate four fresh channels for `ClaimBlock`.
    pub fn new(channels: &mut Channels) -> Self {
        Self {
            start: channels.fresh(),
            carry: channels.fresh(),
            done: channels.fresh(),
            pool: channels.fresh(),
        }
    }
}

/// One claim stream fed into [`ClaimBlock::fill`].
#[derive(Clone, Debug)]
pub struct ClaimStreamSpec<'a> {
    /// Unique non-zero stream identifier (`K`).
    pub stream_id: K,
    /// `0` for leanXMSS, `1` for leanSPHINCS.
    pub scheme: u8,
    /// `true` for a parent output stream (pulls from `claim_pool`), `false` for a child stream (pushes).
    pub is_parent: bool,
    /// For child streams: whether the backing child is active and allowed to emit claims onto `claim_pool`.
    pub can_emit: bool,
    /// The claims in the stream's hashed order (may be empty -> hashes to `empty_list_digest()`).
    pub claims: &'a [[u64; CLAIM_LANES]],
    /// For child streams: per-claim emit bit (`claims.len()` entries; ignored for parent streams).
    pub emit: &'a [bool],
}

/// Number of Keccak-256 blocks required to hash `n_claims` 64-byte claims (`1` when `n_claims == 0`).
pub fn blocks_for_claims(n_claims: usize) -> usize {
    (n_claims * CLAIM_LANES) / RATE_LANES + 1
}

/// Plan per-claim `emit` bits for child streams so every claim in `parent_claims` (of matching `scheme`) is emitted
/// exactly once across active child streams, and dropped/duplicated claims have `emit = false`.
///
/// Returns `None` if any claim in `parent_claims` is not covered by an active child stream.
pub fn plan_emissions(
    child_streams: &[(bool, &[[u64; CLAIM_LANES]])],
    parent_claims: &[[u64; CLAIM_LANES]],
) -> Option<Vec<Vec<bool>>> {
    let mut needed: HashMap<[u64; CLAIM_LANES], usize> = HashMap::new();
    for &c in parent_claims {
        *needed.entry(c).or_insert(0) += 1;
    }
    let mut out = Vec::with_capacity(child_streams.len());
    for &(active, claims) in child_streams {
        let mut emits = vec![false; claims.len()];
        if active {
            for (i, &c) in claims.iter().enumerate() {
                if let Some(rem) = needed.get_mut(&c)
                    && *rem > 0
                {
                    *rem -= 1;
                    emits[i] = true;
                }
            }
        }
        out.push(emits);
    }
    if needed.values().all(|&rem| rem == 0) {
        Some(out)
    } else {
        None
    }
}

/// The fixed-capacity `ClaimBlock` table and column handles for filling witnesses.
#[derive(Clone, Debug)]
pub struct ClaimBlock {
    /// Fixed table height (a power of two).
    pub cap_blocks: usize,
    /// First Keccak request exponent reserved for this table (`cap_blocks` consecutive exponents).
    pub req_base: u64,
    /// The channels used by this table.
    pub channels: ClaimPoolChannels,
    active: Expr,
    is_first: Expr,
    is_last: Expr,
    cont_in: Expr,
    cont_out: Expr,
    pull_part0_self: Expr,
    scheme: Expr,
    is_parent: Expr,
    can_emit: Expr,
    stream_id: Expr,
    step_id: Expr,
    prev_req: Expr,
    b0: Expr,
    b1: Expr,
    b2: Expr,
    b01: Expr,
    b02: Expr,
    b12: Expr,
    b012: Expr,
    end0: Expr,
    end1: Expr,
    end2: Expr,
    start_pad: Vec<Expr>,
    in_lanes: [Expr; RATE_LANES],
    state: [Expr; STATE_LANES],
    out: [Expr; 16],
    rem: [Expr; REM_LANES],
    rem_next: [Expr; REM_LANES],
    claim_a: [Expr; CLAIM_LANES],
    claim_b: [Expr; CLAIM_LANES],
    has_c: Expr,
    pull_a: Expr,
    pull_b: Expr,
    pull_c: Expr,
    emit_a: Expr,
    emit_b: Expr,
    emit_c: Expr,
    step_inv: Expr,
}

impl ClaimBlock {
    /// Build a fixed power-of-two `ClaimBlock` table of `cap_blocks` rows from its Clean-compiled blueprint.
    ///
    /// # Panics
    ///
    /// If `cap_blocks` is not a power of two.
    pub fn build(
        cap_blocks: usize,
        channels: ClaimPoolChannels,
        keccak: &KeccakChannels,
        requests: &mut Requests,
    ) -> (Table, Self) {
        assert!(cap_blocks.is_power_of_two(), "ClaimBlock capacity is a power of two");
        let log_height = cap_blocks.trailing_zeros() as usize;
        let req_base = requests.take(cap_blocks as u64);

        let mut t = TableBuilder::with_height("claim block", cap_blocks as u64, log_height);
        let _req = t.structure("req", row_ids(req_base, 1, log_height));

        // Allocate the 133 committed columns in the exact layout compiled by Clean (`RecursionTables.claimBlockBody`).
        let active = t.committed("active");
        let is_first = t.committed("is_first");
        let is_last = t.committed("is_last");
        let cont_in = t.committed("cont_in");
        let cont_out = t.committed("cont_out");
        let pull_part0_self = t.committed("pull_part0_self");
        let scheme = t.committed("scheme");
        let is_parent = t.committed("is_parent");
        let can_emit = t.committed("can_emit");
        let stream_id = t.committed("stream_id");
        let step_id = t.committed("step_id");
        let prev_req = t.committed("prev_req");
        let b0 = t.committed("b0");
        let b1 = t.committed("b1");
        let b2 = t.committed("b2");
        let b01 = t.committed("b01");
        let b02 = t.committed("b02");
        let b12 = t.committed("b12");
        let b012 = t.committed("b012");
        let end0 = t.committed("end0");
        let end1 = t.committed("end1");
        let end2 = t.committed("end2");
        let mut start_pad = Vec::with_capacity(RATE_LANES);
        start_pad.push(end0.clone());
        for l in 1..RATE_LANES {
            start_pad.push(t.committed(format!("start_pad {l}")));
        }
        let in_lanes: [Expr; RATE_LANES] = t.committed_array("in");
        let state: [Expr; STATE_LANES] = t.committed_array("state");
        let out: [Expr; 16] = t.committed_array("out");
        let rem: [Expr; REM_LANES] = t.committed_array("rem");
        let rem_next: [Expr; REM_LANES] = t.committed_array("rem_next");
        let claim_a: [Expr; CLAIM_LANES] = t.committed_array("claim_a");
        let claim_b: [Expr; CLAIM_LANES] = t.committed_array("claim_b");
        let has_c = t.committed("has_c");
        let pull_a = t.committed("pull_a");
        let pull_b = t.committed("pull_b");
        let pull_c = t.committed("pull_c");
        let emit_a = t.committed("emit_a");
        let emit_b = t.committed("emit_b");
        let emit_c = t.committed("emit_c");
        let step_inv = t.committed("step_inv");

        let bp = recursion_blueprints()
            .get("claim block")
            .expect("missing Clean blueprint for claim block");
        bp.apply_to_builder(&mut t, |tag| match tag {
            ChannelTag::KeccakIn0 => keccak.inputs[0],
            ChannelTag::KeccakIn1 => keccak.inputs[1],
            ChannelTag::KeccakOut0 => keccak.outputs[0],
            ChannelTag::KeccakOut1 => keccak.outputs[1],
            ChannelTag::KeccakOut2 => keccak.outputs[2],
            ChannelTag::ClaimStart => channels.start,
            ChannelTag::ClaimCarry => channels.carry,
            ChannelTag::ClaimDone => channels.done,
            ChannelTag::ClaimPool => channels.pool,
            other => panic!("unexpected channel tag {other:?} in claim block"),
        });

        let table = t.build();
        let cb = Self {
            cap_blocks,
            req_base,
            channels,
            active,
            is_first,
            is_last,
            cont_in,
            cont_out,
            pull_part0_self,
            scheme,
            is_parent,
            can_emit,
            stream_id,
            step_id,
            prev_req,
            b0,
            b1,
            b2,
            b01,
            b02,
            b12,
            b012,
            end0,
            end1,
            end2,
            start_pad,
            in_lanes,
            state,
            out,
            rem,
            rem_next,
            claim_a,
            claim_b,
            has_c,
            pull_a,
            pull_b,
            pull_c,
            emit_a,
            emit_b,
            emit_c,
            step_inv,
        };
        (table, cb)
    }

    /// Fill `ClaimBlock`'s witness and Keccak calls for `streams`, returning each stream's 4-lane Keccak-256 digest.
    ///
    /// # Panics
    ///
    /// If the total blocks across `streams` exceed `self.cap_blocks`.
    pub fn fill(&self, table: &Table, streams: &[ClaimStreamSpec]) -> (TableWitness, Vec<KeccakCall>, Vec<[u64; 4]>) {
        let mut w = TableWitness::zeros(table);
        let mut calls = Vec::with_capacity(self.cap_blocks);
        let mut digests = Vec::with_capacity(streams.len());
        let mut row = 0usize;

        for stream in streams {
            let n_claims = stream.claims.len();
            if !stream.is_parent {
                assert_eq!(stream.emit.len(), n_claims, "emit mask matches child claims");
            }
            let total_lanes = n_claims * CLAIM_LANES;
            let n_blocks = blocks_for_claims(n_claims);
            assert!(
                row + n_blocks <= self.cap_blocks,
                "claim blocks {} exceed capacity {}",
                row + n_blocks,
                self.cap_blocks
            );

            // Flatten claims into lanes.
            let mut all_lanes = Vec::with_capacity(total_lanes);
            for c in stream.claims {
                all_lanes.extend_from_slice(c);
            }

            let mut state = [0u64; STATE_LANES];
            let mut prev_req = 0u64;
            let mut rem = [0u64; REM_LANES];
            let mut phase = 0usize;
            let mut claim_cursor = 0usize;
            let mut stream_digest = empty_list_digest();

            for b_idx in 0..n_blocks {
                let is_first = b_idx == 0;
                let is_last = b_idx + 1 == n_blocks;
                let cont_in = !is_first;
                let cont_out = !is_last;

                let lane_start = b_idx * RATE_LANES;
                let data_lanes = (total_lanes - lane_start).min(RATE_LANES);
                let mut block = [0u64; RATE_LANES];
                block[..data_lanes].copy_from_slice(&all_lanes[lane_start..lane_start + data_lanes]);
                if is_last {
                    block[data_lanes] ^= PAD_FIRST;
                    block[RATE_LANES - 1] ^= PAD_LAST;
                }

                // Keccak call for this block.
                let mut k_in = state;
                for l in 0..RATE_LANES {
                    k_in[l] ^= block[l];
                }
                let mut k_out = k_in;
                keccak256::keccak_f(&mut k_out);
                let req = gpow(self.req_base + row as u64).0;
                calls.push(KeccakCall {
                    req,
                    input: k_in,
                    wide: true,
                    full: cont_out,
                    output: k_out,
                });

                // Compute end0/end1/end2 and claims A, B, C.
                let total_avail = phase + data_lanes;
                let block_claims = total_avail / CLAIM_LANES;
                if is_last {
                    assert_eq!(total_avail % CLAIM_LANES, 0);
                }
                let end0 = is_last && block_claims == 0;
                let end1 = is_last && block_claims == 1;
                let end2 = is_last && block_claims == 2;

                let has_a = cont_out || end1 || end2;
                let has_b = cont_out || end2;
                let has_c = cont_out && phase == 7;

                let mut claim_a = [0u64; CLAIM_LANES];
                let mut claim_b = [0u64; CLAIM_LANES];
                for k in 0..CLAIM_LANES {
                    claim_a[k] = if k < phase { rem[k] } else { block[k - phase] };
                    claim_b[k] = block[8 - phase + k];
                }
                let mut rem_next = [0u64; REM_LANES];
                if phase < 7 {
                    for k in 0..=phase {
                        rem_next[k] = block[16 - phase + k];
                    }
                }

                // Determine emit bits for child streams.
                let mut emit_flags = [false; 3];
                for (slot, &present) in [has_a, has_b, has_c].iter().enumerate() {
                    if present {
                        if !stream.is_parent && stream.can_emit {
                            emit_flags[slot] = stream.emit[claim_cursor];
                        }
                        claim_cursor += 1;
                    }
                }

                // Write all committed columns.
                w.set(row, &self.active, 1);
                w.set(row, &self.is_first, u64::from(is_first));
                w.set(row, &self.is_last, u64::from(is_last));
                w.set(row, &self.cont_in, u64::from(cont_in));
                w.set(row, &self.cont_out, u64::from(cont_out));
                w.set(row, &self.pull_part0_self, u64::from(!cont_out));
                w.set(row, &self.scheme, u64::from(stream.scheme));
                w.set(row, &self.is_parent, u64::from(stream.is_parent));
                w.set(row, &self.can_emit, u64::from(!stream.is_parent && stream.can_emit));
                w.set(row, &self.stream_id, stream.stream_id.0);
                w.set(row, &self.step_id, gpow(b_idx as u64).0);
                w.set(row, &self.step_inv, gpow(u64::MAX - (b_idx as u64 % u64::MAX)).0);
                w.set(row, &self.prev_req, prev_req);

                let (b0, b1, b2) = ((phase & 1) as u64, ((phase >> 1) & 1) as u64, ((phase >> 2) & 1) as u64);
                w.set(row, &self.b0, b0);
                w.set(row, &self.b1, b1);
                w.set(row, &self.b2, b2);
                w.set(row, &self.b01, b0 & b1);
                w.set(row, &self.b02, b0 & b2);
                w.set(row, &self.b12, b1 & b2);
                w.set(row, &self.b012, b0 & b1 & b2);

                w.set(row, &self.end0, u64::from(end0));
                w.set(row, &self.end1, u64::from(end1));
                w.set(row, &self.end2, u64::from(end2));
                if is_last && data_lanes > 0 {
                    w.set(row, &self.start_pad[data_lanes], 1);
                }

                for l in 0..RATE_LANES {
                    w.set(row, &self.in_lanes[l], block[l]);
                }
                for l in 0..STATE_LANES {
                    w.set(row, &self.state[l], state[l]);
                }
                if is_last {
                    for l in 0..16 {
                        w.set(row, &self.out[l], k_out[l]);
                    }
                    stream_digest = [k_out[0], k_out[1], k_out[2], k_out[3]];
                }
                for k in 0..REM_LANES {
                    w.set(row, &self.rem[k], rem[k]);
                    w.set(row, &self.rem_next[k], rem_next[k]);
                }
                for k in 0..CLAIM_LANES {
                    w.set(row, &self.claim_a[k], claim_a[k]);
                    w.set(row, &self.claim_b[k], claim_b[k]);
                }
                w.set(row, &self.has_c, u64::from(has_c));
                w.set(row, &self.pull_a, u64::from(stream.is_parent && has_a));
                w.set(row, &self.pull_b, u64::from(stream.is_parent && has_b));
                w.set(row, &self.pull_c, u64::from(stream.is_parent && has_c));
                w.set(row, &self.emit_a, u64::from(emit_flags[0]));
                w.set(row, &self.emit_b, u64::from(emit_flags[1]));
                w.set(row, &self.emit_c, u64::from(emit_flags[2]));

                state = k_out;
                prev_req = req;
                rem = rem_next;
                phase = (phase + 1) % 8;
                row += 1;
            }
            assert_eq!(claim_cursor, n_claims, "all stream claims consumed");
            digests.push(stream_digest);
        }

        // Fill inactive padding rows: Keccak runs on `[0; 25]` with `wide = false, full = false`.
        let mut zero_out = [0u64; STATE_LANES];
        keccak256::keccak_f(&mut zero_out);
        while row < self.cap_blocks {
            let req = gpow(self.req_base + row as u64).0;
            w.set(row, &self.pull_part0_self, 1);
            w.set(row, &self.out[0], zero_out[0]);
            w.set(row, &self.out[1], zero_out[1]);
            calls.push(KeccakCall {
                req,
                input: [0u64; STATE_LANES],
                wide: false,
                full: false,
                output: zero_out,
            });
            row += 1;
        }

        (w, calls, digests)
    }
}

#[cfg(test)]
mod tests {
    use verifier::circuit::{Circuit, KeccakSpec, keccak_component, verify_circuit};

    use super::*;
    use crate::programs::common::list_digest;
    use crate::witness::CircuitWitness;
    use crate::{check, prove};

    fn make_claim(seed: u64) -> [u64; CLAIM_LANES] {
        std::array::from_fn(|i| seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (i as u64 + 1))
    }

    #[test]
    fn claim_block_merges_dedups_narrows_and_rejects_unbacked() {
        let mut channels = Channels::default();
        let pub_c = channels.fresh();
        let kc = KeccakChannels::new(&mut channels);
        let cp = ClaimPoolChannels::new(&mut channels);
        let mut reqs = Requests::default();

        // 16 blocks covers streams spanning all phases 0..7 + empty stream.
        let (cb_table, cb) = ClaimBlock::build(32, cp, &kc, &mut reqs);

        // Minimal head table anchoring 4 streams:
        // 0 = child0 XMSS (active), 1 = child1 XMSS (active), 2 = child2 XMSS (inactive!), 3 = parent XMSS.
        let stream_ids = [gpow(10), gpow(11), gpow(12), gpow(13)];
        let mut head = TableBuilder::with_height("head", 1, 0);
        let d_cols: Vec<[Expr; 4]> = (0..4).map(|i| head.committed_array(&format!("d{i}"))).collect();
        for (i, &sid) in stream_ids.iter().enumerate() {
            let is_parent = u64::from(i == 3);
            let can_emit = u64::from(i < 2);
            head.push(
                format!("start {i}"),
                vec![
                    Expr::constant(cp.start),
                    Expr::constant(sid),
                    Expr::zero(),
                    Expr::constant(K(is_parent)),
                    Expr::constant(K(can_emit)),
                ],
            );
            head.pull(
                format!("done {i}"),
                vec![
                    Expr::constant(cp.done),
                    Expr::constant(sid),
                    d_cols[i][0].clone(),
                    d_cols[i][1].clone(),
                    d_cols[i][2].clone(),
                    d_cols[i][3].clone(),
                ],
            );
        }
        head.pull(
            "public",
            vec![
                Expr::constant(pub_c),
                d_cols[3][0].clone(),
                d_cols[3][1].clone(),
                d_cols[3][2].clone(),
                d_cols[3][3].clone(),
            ],
        );
        let head_table = head.build();
        let keccak_table = keccak_component(&kc, 32);
        let circuit = Circuit {
            name: "claim_block_test".into(),
            tables: vec![cb_table, head_table, keccak_table],
            keccak: KeccakSpec { table: 2, channels: kc },
            public_channel: pub_c,
        };
        circuit.validate().expect("circuit valid");

        // Child 0 has 10 claims (crosses phase 7 -> triggers `has_c`!), Child 1 has overlapping + extra claims,
        // Child 2 is inactive with 1 forged claim, Parent keeps a reordered subset (narrowing + dedup).
        let c0: Vec<_> = (0..10).map(make_claim).collect();
        let c1: Vec<_> = (5..12).map(make_claim).collect();
        let c2 = vec![make_claim(999)];
        let parent = vec![c1[6], c0[0], c0[7], c0[3], c1[5]]; // subset & reordered

        let emits = plan_emissions(&[(true, &c0), (true, &c1), (false, &c2)], &parent).expect("covered");
        assert!(emits[2].iter().all(|&e| !e));

        // Negative: claiming c2[0] (from inactive child) is rejected by plan_emissions.
        assert!(plan_emissions(&[(true, &c0), (true, &c1), (false, &c2)], &[c2[0]]).is_none());

        let streams = [
            ClaimStreamSpec {
                stream_id: stream_ids[0],
                scheme: 0,
                is_parent: false,
                can_emit: true,
                claims: &c0,
                emit: &emits[0],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[1],
                scheme: 0,
                is_parent: false,
                can_emit: true,
                claims: &c1,
                emit: &emits[1],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[2],
                scheme: 0,
                is_parent: false,
                can_emit: false,
                claims: &c2,
                emit: &emits[2],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[3],
                scheme: 0,
                is_parent: true,
                can_emit: false,
                claims: &parent,
                emit: &[],
            },
        ];

        let (cb_w, k_calls, digests) = cb.fill(&circuit.tables[0], &streams);
        assert_eq!(digests[0], list_digest(&c0));
        assert_eq!(digests[1], list_digest(&c1));
        assert_eq!(digests[2], list_digest(&c2));
        assert_eq!(digests[3], list_digest(&parent));

        let mut head_w = TableWitness::zeros(&circuit.tables[1]);
        for (i, d) in digests.iter().enumerate() {
            for l in 0..4 {
                head_w.set(0, &d_cols[i][l], d[l]);
            }
        }
        let mut witness = CircuitWitness {
            tables: vec![cb_w, head_w, TableWitness::zeros(&circuit.tables[2])],
            keccak: k_calls,
        };
        witness.finish_keccak(&circuit);
        let mut pi = [0u8; 32];
        for l in 0..4 {
            pi[l * 8..(l + 1) * 8].copy_from_slice(&digests[3][l].to_le_bytes());
        }

        check(&circuit, &witness, &pi).expect("claim_block witness checks");
        let (proof, _) = prove(&circuit, &witness, &pi, 1).expect("proves");
        verify_circuit(&circuit, &pi, &proof).expect("verifies");

        // Also test empty parent list -> empty_list_digest().
        let empty_emits = plan_emissions(&[(true, &[]), (true, &[]), (false, &[])], &[]).unwrap();
        let empty_streams = [
            ClaimStreamSpec {
                stream_id: stream_ids[0],
                scheme: 0,
                is_parent: false,
                can_emit: true,
                claims: &[],
                emit: &empty_emits[0],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[1],
                scheme: 0,
                is_parent: false,
                can_emit: true,
                claims: &[],
                emit: &empty_emits[1],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[2],
                scheme: 0,
                is_parent: false,
                can_emit: false,
                claims: &[],
                emit: &empty_emits[2],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[3],
                scheme: 0,
                is_parent: true,
                can_emit: false,
                claims: &[],
                emit: &[],
            },
        ];
        let (cb_w, k_calls, digests) = cb.fill(&circuit.tables[0], &empty_streams);
        assert_eq!(digests[3], empty_list_digest());
        let mut head_w = TableWitness::zeros(&circuit.tables[1]);
        for (i, d) in digests.iter().enumerate() {
            for l in 0..4 {
                head_w.set(0, &d_cols[i][l], d[l]);
            }
        }
        let mut witness = CircuitWitness {
            tables: vec![cb_w, head_w, TableWitness::zeros(&circuit.tables[2])],
            keccak: k_calls,
        };
        witness.finish_keccak(&circuit);
        let mut pi = [0u8; 32];
        for l in 0..4 {
            pi[l * 8..(l + 1) * 8].copy_from_slice(&digests[3][l].to_le_bytes());
        }
        check(&circuit, &witness, &pi).expect("empty claim_block witness checks");
    }

    #[test]
    fn claim_block_exhaustive_phases_and_step_nonzero() {
        let mut ch = Channels::default();
        let pub_c = ch.fresh();
        let kc = KeccakChannels::new(&mut ch);
        let cp = ClaimPoolChannels::new(&mut ch);
        let mut reqs = Requests::default();
        let (cb_table, cb) = ClaimBlock::build(32, cp, &kc, &mut reqs);

        let stream_ids = [gpow(1), gpow(2)];
        let mut head = TableBuilder::with_height("head", 1, 0);
        let d_cols: [[Expr; 4]; 2] = std::array::from_fn(|i| head.committed_array(&format!("d{i}")));
        head.push(
            "start 0",
            vec![
                Expr::constant(cp.start),
                Expr::constant(stream_ids[0]),
                Expr::zero(),
                Expr::zero(),
                Expr::one(),
            ],
        );
        head.pull(
            "done 0",
            vec![
                Expr::constant(cp.done),
                Expr::constant(stream_ids[0]),
                d_cols[0][0].clone(),
                d_cols[0][1].clone(),
                d_cols[0][2].clone(),
                d_cols[0][3].clone(),
            ],
        );
        head.push(
            "start 1",
            vec![
                Expr::constant(cp.start),
                Expr::constant(stream_ids[1]),
                Expr::zero(),
                Expr::one(),
                Expr::zero(),
            ],
        );
        head.pull(
            "done 1",
            vec![
                Expr::constant(cp.done),
                Expr::constant(stream_ids[1]),
                d_cols[1][0].clone(),
                d_cols[1][1].clone(),
                d_cols[1][2].clone(),
                d_cols[1][3].clone(),
            ],
        );
        head.pull(
            "public",
            vec![
                Expr::constant(pub_c),
                d_cols[1][0].clone(),
                d_cols[1][1].clone(),
                d_cols[1][2].clone(),
                d_cols[1][3].clone(),
            ],
        );
        let head_table = head.build();
        let keccak_table = keccak_component(&kc, 32);
        let circuit = Circuit {
            name: "claim_block_phase_sweep".into(),
            tables: vec![cb_table, head_table, keccak_table],
            keccak: KeccakSpec { table: 2, channels: kc },
            public_channel: pub_c,
        };
        circuit.validate().expect("circuit valid");

        // Sweep every claim count 0..=20 (covers every phase 0..=7, end0/end1/end2, has_c at phase 7, and 17-claim wrap).
        for n in 0..=20usize {
            let claims: Vec<_> = (0..n).map(|i| make_claim(i as u64 + 1)).collect();
            let emits = vec![true; n];
            let streams = [
                ClaimStreamSpec {
                    stream_id: stream_ids[0],
                    scheme: 0,
                    is_parent: false,
                    can_emit: true,
                    claims: &claims,
                    emit: &emits,
                },
                ClaimStreamSpec {
                    stream_id: stream_ids[1],
                    scheme: 0,
                    is_parent: true,
                    can_emit: false,
                    claims: &claims,
                    emit: &[],
                },
            ];
            let (cb_w, k_calls, digests) = cb.fill(&circuit.tables[0], &streams);
            let expected = if n == 0 {
                empty_list_digest()
            } else {
                list_digest(&claims)
            };
            assert_eq!(digests[0], expected, "digest mismatch for n={n}");
            assert_eq!(digests[1], expected, "parent digest mismatch for n={n}");

            let mut head_w = TableWitness::zeros(&circuit.tables[1]);
            for (i, d) in digests.iter().enumerate() {
                for l in 0..4 {
                    head_w.set(0, &d_cols[i][l], d[l]);
                }
            }
            let mut witness = CircuitWitness {
                tables: vec![cb_w, head_w, TableWitness::zeros(&circuit.tables[2])],
                keccak: k_calls,
            };
            witness.finish_keccak(&circuit);
            let mut pi = [0u8; 32];
            for l in 0..4 {
                pi[l * 8..(l + 1) * 8].copy_from_slice(&digests[1][l].to_le_bytes());
            }
            check(&circuit, &witness, &pi).unwrap_or_else(|e| panic!("phase sweep failed at n={n}: {e:?}"));

            // Adversarial check at n = 5: zeroing `step_id` on an active row must fail `step_id * step_inv + active = 0`.
            if n == 5 {
                let mut bad = witness.clone();
                bad.tables[0].set(1, &cb.step_id, 0);
                assert!(check(&circuit, &bad, &pi).is_err(), "step_id = 0 must be rejected");
            }
        }
    }
}
