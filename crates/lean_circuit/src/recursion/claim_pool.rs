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
use verifier::circuit::{
    Channels, Direction, Expr, G, KeccakChannels, Table, TableBuilder, gpow, keccak_inputs, keccak_output_part,
};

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
}

fn not(x: &Expr) -> Expr {
    x.clone() + K(1)
}

impl ClaimBlock {
    /// Build a fixed power-of-two `ClaimBlock` table of `cap_blocks` rows.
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
        let req = t.structure("req", row_ids(req_base, 1, log_height));

        let active = t.boolean("active");
        let is_first = t.boolean("is_first");
        let is_last = t.boolean("is_last");
        let cont_in = t.boolean("cont_in");
        let cont_out = t.boolean("cont_out");
        let pull_part0_self = t.boolean("pull_part0_self");

        // Control relations.
        t.constrain(&(&not(&active) * &is_first));
        t.constrain(&(&not(&active) * &is_last));
        t.assert_eq(&cont_in, &(&active + &is_first));
        t.assert_eq(&cont_out, &(&active + &is_last));
        t.assert_eq(&pull_part0_self, &not(&cont_out));

        let scheme = t.boolean("scheme");
        let is_parent = t.boolean("is_parent");
        let can_emit = t.boolean("can_emit");
        t.constrain(&(&is_parent * &can_emit));

        let stream_id = t.committed("stream_id");
        let step_id = t.committed("step_id");
        let prev_req = t.committed("prev_req");

        // Phase `p in 0..8` from 3 booleans `(b0, b1, b2)` gated by `active`, yielding exact 1-hot `ph[0..8]`.
        let b0 = t.boolean("b0");
        let b1 = t.boolean("b1");
        let b2 = t.boolean("b2");
        t.constrain(&(&not(&active) * &b0));
        t.constrain(&(&not(&active) * &b1));
        t.constrain(&(&not(&active) * &b2));
        let b01 = t.boolean("b01");
        let b02 = t.boolean("b02");
        let b12 = t.boolean("b12");
        let b012 = t.boolean("b012");
        t.assert_eq(&b01, &(&b0 * &b1));
        t.assert_eq(&b02, &(&b0 * &b2));
        t.assert_eq(&b12, &(&b1 * &b2));
        t.assert_eq(&b012, &(&b01 * &b2));

        // Inclusion-exclusion linear expressions for 1-hot `ph[p]` when `active == 1` (and 0 when `active == 0`).
        let ph: [Expr; 8] = [
            // 000: active * (1+b0)(1+b1)(1+b2) = active + b0 + b1 + b2 + b01 + b02 + b12 + b012 (since b_i <= active).
            &(&(&(&(&(&(&active + &b0) + &b1) + &b2) + &b01) + &b02) + &b12) + &b012,
            // 001: b0 * (1+b1)(1+b2) = b0 + b01 + b02 + b012
            &(&(&b0 + &b01) + &b02) + &b012,
            // 010: b1 * (1+b0)(1+b2) = b1 + b01 + b12 + b012
            &(&(&b1 + &b01) + &b12) + &b012,
            // 011: b01 * (1+b2) = b01 + b012
            &b01 + &b012,
            // 100: b2 * (1+b0)(1+b1) = b2 + b02 + b12 + b012
            &(&(&b2 + &b02) + &b12) + &b012,
            // 101: b02 * (1+b1) = b02 + b012
            &b02 + &b012,
            // 110: b12 * (1+b0) = b12 + b012
            &b12 + &b012,
            // 111: b012
            b012.clone(),
        ];

        // First block of a stream must start at step_id = 1 and phase 0 (`b0 = b1 = b2 = 0`).
        t.constrain(&(&is_first * &(step_id.clone() + K(1))));
        t.constrain(&(&is_first * &b0));
        t.constrain(&(&is_first * &b1));
        t.constrain(&(&is_first * &b2));

        // Last-block claim count selector: 0, 1, or 2 complete claims in the final block.
        let end0 = t.boolean("end0");
        let end1 = t.boolean("end1");
        let end2 = t.boolean("end2");
        t.assert_eq(&(&(&end0 + &end1) + &end2), &is_last);
        t.constrain(&(&end0 * &end1));
        t.constrain(&(&end0 * &end2));
        t.constrain(&(&end1 * &end2));
        // An empty final block (0 claims) must have phase 0.
        t.constrain(&(&end0 * &b0));
        t.constrain(&(&end0 * &b1));
        t.constrain(&(&end0 * &b2));

        // Padding position indicators: `start_pad[l] == 1` iff `is_last == 1 && l == data_lanes`.
        let mut start_pad = Vec::with_capacity(RATE_LANES);
        start_pad.push(end0.clone());
        for l in 1..=8 {
            let sp = t.boolean(format!("start_pad {l}"));
            t.assert_eq(&sp, &(&end1 * &ph[8 - l]));
            start_pad.push(sp);
        }
        for l in 9..RATE_LANES {
            let sp = t.boolean(format!("start_pad {l}"));
            t.assert_eq(&sp, &(&end2 * &ph[16 - l]));
            start_pad.push(sp);
        }

        // `ge_pad[l] == sum_{k <= l} start_pad[k] == 1` iff `is_last == 1 && l >= data_lanes`.
        let mut ge_pad = Vec::with_capacity(RATE_LANES);
        let mut running = Expr::zero();
        for sp in &start_pad {
            running += sp.clone();
            ge_pad.push(running.clone());
        }

        let in_lanes: [Expr; RATE_LANES] = t.committed_array("in");
        let state: [Expr; STATE_LANES] = t.committed_array("state");
        let out: [Expr; 16] = t.committed_array("out");

        // Inactive rows hold zero message lanes so Keccak runs on `[0; 25]`.
        for lane in &in_lanes {
            t.constrain(&(&not(&active) * lane));
        }
        // Keccak-256 domain padding on `is_last == 1` (all degree 2).
        for l in 0..16 {
            t.constrain(&(&(&ge_pad[l] * &in_lanes[l]) + &(start_pad[l].clone() * K(PAD_FIRST))));
        }
        t.constrain(
            &(&(&(&ge_pad[16] * &in_lanes[16]) + &(start_pad[16].clone() * K(PAD_FIRST)))
                + &(is_last.clone() * K(PAD_LAST))),
        );

        // Carried Keccak state vanishes when `cont_in == 0`.
        for lane in &state {
            t.constrain(&(&not(&cont_in) * lane));
        }
        let keccak_in: [Expr; STATE_LANES] = std::array::from_fn(|l| {
            if l < RATE_LANES {
                &state[l] + &in_lanes[l]
            } else {
                state[l].clone()
            }
        });
        keccak_inputs(&mut t, keccak, "claim block: in", &req, &keccak_in, None);
        keccak_output_part(
            &mut t,
            keccak,
            "claim block: out 0",
            &req,
            0,
            &out[..2],
            Some(&pull_part0_self),
        );
        keccak_output_part(&mut t, keccak, "claim block: out 1", &req, 1, &out[2..], Some(&is_last));
        keccak_output_part(
            &mut t,
            keccak,
            "claim block: prev 0",
            &prev_req,
            0,
            &state[..2],
            Some(&cont_in),
        );
        keccak_output_part(
            &mut t,
            keccak,
            "claim block: prev 1",
            &prev_req,
            1,
            &state[2..16],
            Some(&cont_in),
        );
        keccak_output_part(
            &mut t,
            keccak,
            "claim block: prev 2",
            &prev_req,
            2,
            &state[16..],
            Some(&cont_in),
        );

        // Carry buffer `rem[0..7]` and `rem_next[0..7]`.
        let rem: [Expr; REM_LANES] = t.committed_array("rem");
        let rem_next: [Expr; REM_LANES] = t.committed_array("rem_next");
        for r in &rem {
            t.constrain(&(&not(&cont_in) * r));
        }
        for (k, rn) in rem_next.iter().enumerate() {
            let mut sum = Expr::zero();
            for p in k..7 {
                sum += &ph[p] * &in_lanes[16 - p + k];
            }
            t.assert_eq(rn, &sum);
        }

        // Extracted 8-lane claims A, B, C.
        let claim_a: [Expr; CLAIM_LANES] = t.committed_array("claim_a");
        let claim_b: [Expr; CLAIM_LANES] = t.committed_array("claim_b");
        for (k, ca) in claim_a.iter().enumerate() {
            let mut sum = Expr::zero();
            for p in 0..8 {
                let src = if k < p { &rem[k] } else { &in_lanes[k - p] };
                sum += &ph[p] * src;
            }
            t.assert_eq(ca, &sum);
        }
        for (k, cb) in claim_b.iter().enumerate() {
            let mut sum = Expr::zero();
            for p in 0..8 {
                sum += &ph[p] * &in_lanes[8 - p + k];
            }
            t.assert_eq(cb, &sum);
        }
        let claim_c: [Expr; CLAIM_LANES] = std::array::from_fn(|k| in_lanes[9 + k].clone());

        // Claim presence indicators and pool gates.
        let has_a = &(&cont_out + &end1) + &end2;
        let has_b = &cont_out + &end2;
        let has_c = t.boolean("has_c");
        t.assert_eq(&has_c, &(&cont_out * &ph[7]));

        let pull_a = t.boolean("pull_a");
        let pull_b = t.boolean("pull_b");
        let pull_c = t.boolean("pull_c");
        t.assert_eq(&pull_a, &(&is_parent * &has_a));
        t.assert_eq(&pull_b, &(&is_parent * &has_b));
        t.assert_eq(&pull_c, &(&is_parent * &has_c));

        let emit_a = t.boolean("emit_a");
        let emit_b = t.boolean("emit_b");
        let emit_c = t.boolean("emit_c");
        for (emit, has) in [(&emit_a, &has_a), (&emit_b, &has_b), (&emit_c, &has_c)] {
            t.constrain(&(emit * &not(&can_emit)));
            t.constrain(&(emit * &not(has)));
        }

        // Pool flushes: child streams push (gated by `emit`), parent streams pull (gated by `pull`).
        for (idx, (claim, pull_g, emit_g)) in [
            (&claim_a, &pull_a, &emit_a),
            (&claim_b, &pull_b, &emit_b),
            (&claim_c, &pull_c, &emit_c),
        ]
        .into_iter()
        .enumerate()
        {
            let mut coords = Vec::with_capacity(2 + CLAIM_LANES);
            coords.push(Expr::constant(channels.pool));
            coords.push(scheme.clone());
            coords.extend(claim.iter().cloned());
            t.flush(
                Direction::Pull,
                format!("claim pool: pull {idx}"),
                coords.clone(),
                Some(pull_g),
            );
            t.flush(Direction::Push, format!("claim pool: push {idx}"), coords, Some(emit_g));
        }

        // Stream start, carry chain, and final digest flushes.
        let ph_code = (0..8).fold(Expr::zero(), |acc, p| acc + ph[p].clone() * gpow(p as u64));
        let ph_next_code = (0..8).fold(Expr::zero(), |acc, p| acc + ph[p].clone() * gpow(((p + 1) % 8) as u64));

        t.flush(
            Direction::Pull,
            "claim stream: start".into(),
            vec![
                Expr::constant(channels.start),
                stream_id.clone(),
                scheme.clone(),
                is_parent.clone(),
                can_emit.clone(),
            ],
            Some(&is_first),
        );

        let mut carry_in = vec![
            Expr::constant(channels.carry),
            stream_id.clone(),
            step_id.clone(),
            scheme.clone(),
            is_parent.clone(),
            can_emit.clone(),
            prev_req.clone(),
            ph_code,
        ];
        carry_in.extend(rem.iter().cloned());
        t.flush(
            Direction::Pull,
            "claim stream: carry in".into(),
            carry_in,
            Some(&cont_in),
        );

        let mut carry_out = vec![
            Expr::constant(channels.carry),
            stream_id.clone(),
            step_id.clone() * G,
            scheme.clone(),
            is_parent.clone(),
            can_emit.clone(),
            req,
            ph_next_code,
        ];
        carry_out.extend(rem_next.iter().cloned());
        t.flush(
            Direction::Push,
            "claim stream: carry out".into(),
            carry_out,
            Some(&cont_out),
        );

        t.flush(
            Direction::Push,
            "claim stream: done".into(),
            vec![
                Expr::constant(channels.done),
                stream_id.clone(),
                out[0].clone(),
                out[1].clone(),
                out[2].clone(),
                out[3].clone(),
            ],
            Some(&is_last),
        );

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
}
