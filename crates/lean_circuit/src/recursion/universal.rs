//! Universal fixed-key recursion circuit `R`.
//!
//! `R` is a single fixed [`Circuit`] (one Fiat-Shamir IV and one [`RegisteredStack`] `W`) solved to a fixed point,
//! capable of verifying in one proof any subset of:
//! - up to two recursive child proofs of `R` itself (at any PCS rate `1..=4`, with deferred wiring evaluation batched
//!   over `W` into a single claim `(w_point, W(w_point))` discharged natively at the root);
//! - one fixed-key leanXMSS leaf proof (`XmssCircuit::build(xmss_cap)`);
//! - one fixed-key leanSPHINCS leaf proof (`SphincsCircuit::build(sphincs_cap)`);
//! - one fixed-key LeanDA leaf proof (`FixedDaCircuit`, supporting `1..=32` blobs).
//!
//! All XMSS and SPHINCS claims across active children flow through the fixed-capacity [`ClaimBlock`] / `ClaimPool`
//! table, supporting arbitrary merging, deduplication, canonical sorting, and `OutputClaims::Only` narrowing.
//! Child `R` proofs receive `R`'s own Fiat-Shamir IV as a wire from `R`'s statement (breaking the self-referential IV
//! cycle), and the root verifier pins `iv == R.fiat_shamir_iv()` and recomputes `W(w_point)`.

use std::sync::OnceLock;

use verifier::circuit::{
    Channels, Circuit, CircuitLayout, Column, Expr, KeccakSpec, RegisteredStack, Structure, Table, TableBuilder, gpow,
    keccak_component, keccak_output_part, verify_circuit_with_iv,
};
use verifier::{Digest, E, K, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, Proof};

use super::builder::{Builder, Call, ONE, Var, ZERO};
use super::claim_pool::{ClaimBlock, ClaimPoolChannels, ClaimStreamSpec, blocks_for_claims, plan_emissions};
use super::deferred::{
    CarriedWiringInput, CarriedWiringVars, DeferredWiringClaim, FreshWiringInput, FreshWiringVars, digest_to_scalars,
    evaluate_w_parallel, prove_deferred_batch_with_w, verify_deferred_batch,
};
use super::tables::{
    Kind, SB_DIGEST, SB_DONE_CH, SB_EMIT, SB_EMIT_ID, SB_IS_PARENT, SB_PUSH, SB_SCHEME, SB_START_CH, SB_STREAM,
};
use super::transcript::{ProofSource, ShapeSource, Source, StreamSource, Transcript, digest_of_call, hash_leaf};
use super::verify::{FreshRegistered, verify_child_any_rate, verify_child_fixed_rate, verify_child_with_tx};
use crate::clean::{CleanError, decode_circuit, universal_r_meta};
use crate::programs::common::{CLAIM_LANES, empty_list_digest, statement_seed};
use crate::programs::da::FixedDaCircuit;
use crate::programs::sphincs::SphincsCircuit;
use crate::programs::xmss::XmssCircuit;
use crate::witness::{CircuitWitness, TableWitness};

/// `y`, the extension field generator over `K`.
const Y: E = E::new(0, 1);

/// Number of `ClaimBlock` streams in `R`:
/// `0 = rec0.xmss`, `1 = rec0.sphincs`, `2 = rec1.xmss`, `3 = rec1.sphincs`,
/// `4 = xmss_leaf`, `5 = sphincs_leaf`, `6 = parent.xmss`, `7 = parent.sphincs`.
const NUM_STREAMS: usize = 8;

/// Parameters of a universal fixed-key recursion circuit family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniversalProfile {
    /// Fixed signature capacity of the leanXMSS leaf circuit verified by `R`.
    pub xmss_cap: usize,
    /// Fixed signature capacity of the leanSPHINCS leaf circuit verified by `R`.
    pub sphincs_cap: usize,
    /// Fixed Keccak-block capacity of `ClaimBlock` (power of two).
    pub claim_cap_blocks: usize,
    /// PCS `log_inv_rate` used for internal leaf proofs (`xmss_leaf`, `sphincs_leaf`, `da_leaf`).
    pub leaf_rate: usize,
    /// Fixed PCS `log_inv_rate` verified by `R`'s second recursive child slot (`rec1`).
    ///
    /// `rec0` verifies any rate in `MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE`, while `rec1` verifies this single fixed rate.
    pub rec1_rate: usize,
}

impl Default for UniversalProfile {
    fn default() -> Self {
        Self {
            xmss_cap: 16,
            sphincs_cap: 4,
            claim_cap_blocks: 256,
            leaf_rate: 3,
            rec1_rate: 2,
        }
    }
}

/// The three fixed-key leaf circuits embedded in a [`UniversalKey`].
pub struct UniversalLeaves {
    /// Fixed-key leanXMSS leaf circuit (`xmss_cap` signatures).
    pub xmss: XmssCircuit,
    /// Fixed-key leanSPHINCS leaf circuit (`sphincs_cap` signatures).
    pub sphincs: SphincsCircuit,
    /// Fixed-key LeanDA leaf circuit (`1..=32` blobs).
    pub da: FixedDaCircuit,
    /// Cached Fiat-Shamir IV of `xmss`.
    pub xmss_iv: Digest,
    /// Cached Fiat-Shamir IV of `sphincs`.
    pub sphincs_iv: Digest,
    /// Cached Fiat-Shamir IV of `da`.
    pub da_iv: Digest,
}

impl UniversalLeaves {
    fn build(profile: UniversalProfile) -> Self {
        let xmss = XmssCircuit::new(profile.xmss_cap);
        let sphincs = SphincsCircuit::new(profile.sphincs_cap);
        let da = FixedDaCircuit::new();
        let xmss_iv = xmss.circuit.fiat_shamir_iv();
        let sphincs_iv = sphincs.circuit.fiat_shamir_iv();
        let da_iv = da.circuit.fiat_shamir_iv();
        Self {
            xmss,
            sphincs,
            da,
            xmss_iv,
            sphincs_iv,
            da_iv,
        }
    }
}

/// A converged universal fixed-key recursion circuit `R` and its leaf circuits.
pub struct UniversalKey {
    /// Profile used to build this key.
    pub profile: UniversalProfile,
    /// The three fixed-key leaf circuits verified by `R`.
    pub leaves: UniversalLeaves,
    /// The fixed universal recursion circuit `R`.
    pub circuit: Circuit,
    /// Cached Fiat-Shamir IV of `R`.
    pub iv: Digest,
    /// Stacked registered structure layout of `R` (`W`).
    pub reg_stack: RegisteredStack,
    /// Materialized base-field evaluation table of `W` (`2^reg_stack.vars` entries), cached across proofs.
    w_base: Vec<K>,
    /// Cached `ClaimBlock` column handles for witness-only runs.
    claim_block: ClaimBlock,
    /// Index of `ClaimBlock` in `circuit.tables`.
    cb_table_idx: usize,
    /// Index of `PublicPull` in `circuit.tables`.
    pub_table_idx: usize,
    /// Converged per-`Kind` row targets guaranteeing identical skeleton across every run.
    targets: Vec<(Kind, usize)>,
}

/// Return the process-wide default [`UniversalKey`] (computed once to a fixed point).
pub fn default_universal_key() -> &'static UniversalKey {
    static KEY: OnceLock<UniversalKey> = OnceLock::new();
    KEY.get_or_init(|| UniversalKey::build(UniversalProfile::default()))
}

/// Compute the 32-byte statement public input of a universal `R` proof.
///
/// Preimage (little-endian `u64` lanes):
/// `iv (4) || xmss_digest (4) || sphincs_digest (4) || da_digest (4) || defer.point (2 * k_reg) || defer.value (2)`.
pub fn universal_statement_digest(
    iv: Digest,
    xmss_digest: [u64; 4],
    sphincs_digest: [u64; 4],
    da_digest: [u64; 4],
    defer: &DeferredWiringClaim,
) -> [u8; 32] {
    let mut bytes = Vec::with_capacity((16 + 2 * (defer.point.len() + 1)) * 8);
    for w in iv
        .words()
        .into_iter()
        .chain(xmss_digest)
        .chain(sphincs_digest)
        .chain(da_digest)
    {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    for &p in &defer.point {
        bytes.extend_from_slice(&p.c0.to_le_bytes());
        bytes.extend_from_slice(&p.c1.to_le_bytes());
    }
    bytes.extend_from_slice(&defer.value.c0.to_le_bytes());
    bytes.extend_from_slice(&defer.value.c1.to_le_bytes());
    keccak256::hash(&bytes)
}

/// One recursive child `R` input fed into [`UniversalKey::build_witness`].
pub struct RecChildInput<'a> {
    /// The child's proof (at any rate in `MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE`).
    pub proof: &'a Proof,
    /// The child's PCS rate (`proof.stream[0].c0`).
    pub log_inv_rate: usize,
    /// The child's XMSS claims (in hashed order).
    pub xmss_claims: &'a [[u64; CLAIM_LANES]],
    /// The child's SPHINCS claims (in hashed order).
    pub sphincs_claims: &'a [[u64; CLAIM_LANES]],
    /// The child's 32-byte DA digest (`lanes::<4>(&verifier::da::digest(...))`).
    pub da_digest: [u64; 4],
    /// The child's carried deferred wiring claim on `R`'s `RegisteredStack`.
    pub carried_defer: DeferredWiringClaim,
}

/// One fixed-key leaf child proof fed into [`UniversalKey::build_witness`].
pub struct LeafChildInput<'a> {
    /// The leaf proof (proved at `key.profile.leaf_rate`).
    pub proof: &'a Proof,
    /// For XMSS/SPHINCS leaves: the leaf's claims (length `xmss_cap` / `sphincs_cap`); empty for DA leaves.
    pub claims: &'a [[u64; CLAIM_LANES]],
    /// For DA leaves: the 32-byte DA digest; `[0; 4]` for XMSS/SPHINCS leaves.
    pub da_digest: [u64; 4],
}

/// Which source supplies the parent's DA digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DaPick {
    /// Publish no DA commitment (`[0; 4]`).
    None,
    /// Inherit `rec_0`'s DA digest.
    Rec0,
    /// Inherit `rec_1`'s DA digest.
    Rec1,
    /// Publish `da_leaf`'s DA digest.
    DaLeaf,
}

/// Full witness inputs for one universal `R` step.
pub struct UniversalNodeInput<'a> {
    /// Optional first recursive `R` child.
    pub rec0: Option<RecChildInput<'a>>,
    /// Optional second recursive `R` child.
    pub rec1: Option<RecChildInput<'a>>,
    /// Optional fixed-key XMSS leaf child.
    pub xmss_leaf: Option<LeafChildInput<'a>>,
    /// Optional fixed-key SPHINCS leaf child.
    pub sphincs_leaf: Option<LeafChildInput<'a>>,
    /// Optional fixed-key DA leaf child.
    pub da_leaf: Option<LeafChildInput<'a>>,
    /// Parent's published XMSS claims (in canonical order).
    pub parent_xmss: &'a [[u64; CLAIM_LANES]],
    /// Parent's published SPHINCS claims (in canonical order).
    pub parent_sphincs: &'a [[u64; CLAIM_LANES]],
    /// Which source supplies the parent's DA digest.
    pub da_pick: DaPick,
}

/// Output of [`UniversalKey::build_witness`].
pub struct UniversalNodeWitness {
    /// Witness for `key.circuit`.
    pub witness: CircuitWitness,
    /// 32-byte public input of `key.circuit`.
    pub public_input: [u8; 32],
    /// The single reduced deferred wiring claim bound into `public_input`.
    pub deferred: DeferredWiringClaim,
    /// Any failed in-circuit assertion diagnostics (empty on honest valid inputs).
    pub failures: Vec<String>,
}

/// Compare two circuits' skeletons: everything except the concrete values inside `Structure::registered`.
fn skeleton_eq(a: &Circuit, b: &Circuit) -> bool {
    if a.tables.len() != b.tables.len() || a.keccak != b.keccak || a.public_channel != b.public_channel {
        return false;
    }
    for (ta, tb) in a.tables.iter().zip(&b.tables) {
        if ta.name != tb.name
            || ta.rows != tb.rows
            || ta.log_height != tb.log_height
            || ta.columns.len() != tb.columns.len()
            || ta.padding != tb.padding
            || ta.constraints != tb.constraints
            || ta.flushes != tb.flushes
        {
            return false;
        }
        for (ca, cb) in ta.columns.iter().zip(&tb.columns) {
            match (ca, cb) {
                (Column::Structure(sa), Column::Structure(sb)) => {
                    if sa.registered.is_some() != sb.registered.is_some() {
                        return false;
                    }
                    if sa.registered.is_none() && sa.terms != sb.terms {
                        return false;
                    }
                }
                _ => {
                    if ca != cb {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Build a tiny bootstrap circuit with one registered column of `log_height` to seed iteration 0 of the fixed-point
/// solver.
fn bootstrap_skeleton() -> Circuit {
    let mut ch = Channels::default();
    let pub_c = ch.fresh();
    let kc = verifier::circuit::KeccakChannels::new(&mut ch);
    let mut t = TableBuilder::with_height("bootstrap", 1 << 16, 16);
    let c = t.committed("c");
    let _r = t.structure("r", Structure::registered(vec![0; 1 << 16]));
    t.push("p", vec![Expr::constant(pub_c), c]);
    let kt = keccak_component(&kc, 1 << 14);
    Circuit {
        name: "universal_bootstrap".into(),
        tables: vec![t.build(), kt],
        keccak: KeccakSpec { table: 1, channels: kc },
        public_channel: pub_c,
    }
}

/// Round `n` up to a multiple of `step` (for monotonic fixed-point row stabilization).
fn round_up(n: usize, step: usize) -> usize {
    if n == 0 { 0 } else { n.div_ceil(step) * step }
}

/// Emit a `STREAM_BRIDGE` row linking a `ClaimBlock` stream to `Builder` wires, returning its 4 digest lanes.
fn emit_stream_bridge(
    b: &mut Builder,
    cp: &ClaimPoolChannels,
    stream_id: K,
    scheme: u8,
    is_parent: bool,
    can_emit: &Var,
    digest: [u64; 4],
) -> [Var; 4] {
    let k = b.kind(Kind::StreamBridge);
    let row = b.row(k);
    b.set(k, row, SB_EMIT, can_emit.value().c0);
    for l in 0..4 {
        b.set(k, row, SB_DIGEST + l, digest[l]);
    }
    b.set_reg(k, row, SB_START_CH, cp.start.0);
    b.set_reg(k, row, SB_DONE_CH, cp.done.0);
    b.set_reg(k, row, SB_STREAM, stream_id.0);
    b.set_reg(k, row, SB_SCHEME, u64::from(scheme));
    b.set_reg(k, row, SB_IS_PARENT, u64::from(is_parent));
    let w = b.wire_of(can_emit);
    b.read(w, k, row, SB_EMIT_ID);
    std::array::from_fn(|l| b.produce(k, row, l as u64, E::new(digest[l], 0), Some(SB_PUSH + l)))
}

/// Hash `k_lanes` (each constrained to `K`) followed by `e_scalars` (each split into 2 `K` lanes) with Keccak-256 via
/// `Kind::Leaf`, returning the final Keccak `Call`.
fn hash_statement_call(b: &mut Builder, k_lanes: &[Var], e_scalars: &[Var]) -> Call {
    let mut words = Vec::with_capacity(k_lanes.len() + 2 * e_scalars.len());
    for v in k_lanes {
        words.push(K(v.value().c0));
    }
    for v in e_scalars {
        let val = v.value();
        words.push(K(val.c0));
        words.push(K(val.c1));
    }
    let (leaf_vars, call) = hash_leaf(b, &words);
    for (i, kv) in k_lanes.iter().enumerate() {
        b.assert_eq(&leaf_vars[i], kv, "statement K lane");
    }
    let base = k_lanes.len();
    for (j, ev) in e_scalars.iter().enumerate() {
        let lo = &leaf_vars[base + 2 * j];
        let hi = &leaf_vars[base + 2 * j + 1];
        let packed = lo.clone() + hi.scale(Y);
        b.assert_eq(&packed, ev, "statement E scalar");
    }
    call
}

/// Build the 1-row `PublicPull` table binding `parent_call`'s digest to the circuit's public tuple.
fn build_public_pull(
    shared: &crate::programs::common::SharedChannels,
    parent_call: &Call,
) -> (Table, TableWitness, [u8; 32]) {
    let mut t = TableBuilder::with_height("public pull", 1, 0);
    let out: [Expr; 16] = t.committed_array("out");
    let req = Expr::constant(super::builder::id(parent_call.exponent));
    keccak_output_part(&mut t, &shared.keccak, "public pull: out 0", &req, 0, &out[..2], None);
    keccak_output_part(&mut t, &shared.keccak, "public pull: out 1", &req, 1, &out[2..], None);
    t.pull(
        "public tuple",
        vec![
            Expr::constant(shared.public),
            out[0].clone(),
            out[1].clone(),
            out[2].clone(),
            out[3].clone(),
        ],
    );
    let table = t.build();
    let mut w = TableWitness::zeros(&table);
    for l in 0..16 {
        w.set(0, &out[l], parent_call.output[l]);
    }
    let mut pi = [0u8; 32];
    for l in 0..4 {
        pi[l * 8..(l + 1) * 8].copy_from_slice(&parent_call.output[l].to_le_bytes());
    }
    (table, w, pi)
}

/// Cached metadata from a converged [`UniversalKey`] used to skip rebuilding `Circuit` / `Table` / `W` on witness runs.
struct KeyCache<'a> {
    reg_stack: &'a RegisteredStack,
    w_base: &'a [K],
    claim_block: &'a ClaimBlock,
    cb_table_idx: usize,
    pub_table_idx: usize,
}

/// Output of one build pass of `R`.
struct BuiltR {
    circuit: Option<Circuit>,
    claim_block: Option<ClaimBlock>,
    witness: CircuitWitness,
    public_input: [u8; 32],
    deferred: DeferredWiringClaim,
    counts: Vec<(Kind, usize)>,
    failures: Vec<String>,
}

/// Core builder for both fixed-point key generation (`input == None`, `key_cache == None`) and fast witness generation
/// (`input == Some`, `key_cache == Some`).
fn build_r_instance(
    profile: UniversalProfile,
    leaves: &UniversalLeaves,
    r_skeleton: &Circuit,
    targets: &[(Kind, usize)],
    iv_words: [u64; 4],
    input: Option<&UniversalNodeInput>,
    key_cache: Option<&KeyCache<'_>>,
) -> BuiltR {
    let owned_reg_stack;
    let reg_stack: &RegisteredStack = if let Some(cache) = key_cache {
        cache.reg_stack
    } else {
        owned_reg_stack = RegisteredStack::of_circuit(r_skeleton);
        &owned_reg_stack
    };
    let k_reg = reg_stack.vars;
    let mut b = Builder::new();
    let cp = ClaimPoolChannels::new(&mut b.channels);
    let stream_ids: [K; NUM_STREAMS] = std::array::from_fn(|i| gpow(100 + i as u64));

    // 1] Allocate (key build) or reuse (witness build) the fixed-capacity `ClaimBlock` table.
    let (cb_table_opt, cb_owned_opt) = if let Some(cache) = key_cache {
        let req_base = b.requests.take(profile.claim_cap_blocks as u64);
        debug_assert_eq!(req_base, cache.claim_block.req_base);
        debug_assert_eq!(cp.start, cache.claim_block.channels.start);
        debug_assert_eq!(cp.carry, cache.claim_block.channels.carry);
        debug_assert_eq!(cp.done, cache.claim_block.channels.done);
        debug_assert_eq!(cp.pool, cache.claim_block.channels.pool);
        (None, None)
    } else {
        let (cb_table, cb) = ClaimBlock::build(profile.claim_cap_blocks, cp, &b.shared.keccak, &mut b.requests);
        (Some(cb_table), Some(cb))
    };
    let cb_ref: &ClaimBlock = key_cache
        .map(|c| c.claim_block)
        .unwrap_or_else(|| cb_owned_opt.as_ref().expect("key build creates ClaimBlock"));
    let cb_table_ref: &Table = key_cache
        .map(|c| &r_skeleton.tables[c.cb_table_idx])
        .unwrap_or_else(|| cb_table_opt.as_ref().expect("key build creates ClaimBlock table"));

    let empty_claims: &[[u64; CLAIM_LANES]] = &[];
    let (cb_w, cb_calls, stream_digests) = if let Some(inp) = input {
        let r0_active = inp.rec0.is_some();
        let r1_active = inp.rec1.is_some();
        let x_active = inp.xmss_leaf.is_some();
        let s_active = inp.sphincs_leaf.is_some();

        let r0_x = inp.rec0.as_ref().map_or(empty_claims, |c| c.xmss_claims);
        let r0_s = inp.rec0.as_ref().map_or(empty_claims, |c| c.sphincs_claims);
        let r1_x = inp.rec1.as_ref().map_or(empty_claims, |c| c.xmss_claims);
        let r1_s = inp.rec1.as_ref().map_or(empty_claims, |c| c.sphincs_claims);
        let lx = inp.xmss_leaf.as_ref().map_or(empty_claims, |c| c.claims);
        let ls = inp.sphincs_leaf.as_ref().map_or(empty_claims, |c| c.claims);

        let x_emits = plan_emissions(&[(r0_active, r0_x), (r1_active, r1_x), (x_active, lx)], inp.parent_xmss)
            .expect("parent XMSS claims covered by active inputs");
        let s_emits = plan_emissions(
            &[(r0_active, r0_s), (r1_active, r1_s), (s_active, ls)],
            inp.parent_sphincs,
        )
        .expect("parent SPHINCS claims covered by active inputs");

        let streams = [
            ClaimStreamSpec {
                stream_id: stream_ids[0],
                scheme: 0,
                is_parent: false,
                can_emit: r0_active,
                claims: r0_x,
                emit: &x_emits[0],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[1],
                scheme: 1,
                is_parent: false,
                can_emit: r0_active,
                claims: r0_s,
                emit: &s_emits[0],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[2],
                scheme: 0,
                is_parent: false,
                can_emit: r1_active,
                claims: r1_x,
                emit: &x_emits[1],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[3],
                scheme: 1,
                is_parent: false,
                can_emit: r1_active,
                claims: r1_s,
                emit: &s_emits[1],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[4],
                scheme: 0,
                is_parent: false,
                can_emit: x_active,
                claims: lx,
                emit: &x_emits[2],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[5],
                scheme: 1,
                is_parent: false,
                can_emit: s_active,
                claims: ls,
                emit: &s_emits[2],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[6],
                scheme: 0,
                is_parent: true,
                can_emit: false,
                claims: inp.parent_xmss,
                emit: &[],
            },
            ClaimStreamSpec {
                stream_id: stream_ids[7],
                scheme: 1,
                is_parent: true,
                can_emit: false,
                claims: inp.parent_sphincs,
                emit: &[],
            },
        ];
        cb_ref.fill(cb_table_ref, &streams)
    } else {
        let streams: Vec<ClaimStreamSpec> = (0..NUM_STREAMS)
            .map(|i| ClaimStreamSpec {
                stream_id: stream_ids[i],
                scheme: (i & 1) as u8,
                is_parent: i >= 6,
                can_emit: false,
                claims: empty_claims,
                emit: &[],
            })
            .collect();
        cb_ref.fill(cb_table_ref, &streams)
    };

    // 2] Witness slot active flags and parent's own IV wire.
    let hint_bool = |b: &mut Builder, val: bool, what: &str| {
        let v = b.hint(E::new(u64::from(val), 0));
        b.assert_bool(&v, what);
        v
    };
    let act_r0 = hint_bool(&mut b, input.is_some_and(|i| i.rec0.is_some()), "act_r0");
    let act_r1 = hint_bool(&mut b, input.is_some_and(|i| i.rec1.is_some()), "act_r1");
    let act_x = hint_bool(&mut b, input.is_some_and(|i| i.xmss_leaf.is_some()), "act_x");
    let act_s = hint_bool(&mut b, input.is_some_and(|i| i.sphincs_leaf.is_some()), "act_s");
    let act_d = hint_bool(&mut b, input.is_some_and(|i| i.da_leaf.is_some()), "act_d");

    let parent_iv_lanes: [Var; 4] = std::array::from_fn(|l| b.hint(E::new(iv_words[l], 0)));
    let parent_iv_e: [Var; 2] = [
        parent_iv_lanes[0].clone() + parent_iv_lanes[1].scale(Y),
        parent_iv_lanes[2].clone() + parent_iv_lanes[3].scale(Y),
    ];

    // 3] Bridge all 8 claim stream digests into builder wires.
    let zero_var = Var::zero();
    let r0_xmss = emit_stream_bridge(&mut b, &cp, stream_ids[0], 0, false, &act_r0, stream_digests[0]);
    let r0_sphincs = emit_stream_bridge(&mut b, &cp, stream_ids[1], 1, false, &act_r0, stream_digests[1]);
    let r1_xmss = emit_stream_bridge(&mut b, &cp, stream_ids[2], 0, false, &act_r1, stream_digests[2]);
    let r1_sphincs = emit_stream_bridge(&mut b, &cp, stream_ids[3], 1, false, &act_r1, stream_digests[3]);
    let leaf_xmss = emit_stream_bridge(&mut b, &cp, stream_ids[4], 0, false, &act_x, stream_digests[4]);
    let leaf_sphincs = emit_stream_bridge(&mut b, &cp, stream_ids[5], 1, false, &act_s, stream_digests[5]);
    let parent_xmss = emit_stream_bridge(&mut b, &cp, stream_ids[6], 0, true, &zero_var, stream_digests[6]);
    let parent_sphincs = emit_stream_bridge(&mut b, &cp, stream_ids[7], 1, true, &zero_var, stream_digests[7]);

    // 4] Witness DA digests and select parent DA digest.
    let r0_da_vals = input.and_then(|i| i.rec0.as_ref()).map_or([0; 4], |c| c.da_digest);
    let r1_da_vals = input.and_then(|i| i.rec1.as_ref()).map_or([0; 4], |c| c.da_digest);
    let leaf_da_vals = input.and_then(|i| i.da_leaf.as_ref()).map_or([0; 4], |c| c.da_digest);
    let r0_da: [Var; 4] = std::array::from_fn(|l| b.hint(E::new(r0_da_vals[l], 0)));
    let r1_da: [Var; 4] = std::array::from_fn(|l| b.hint(E::new(r1_da_vals[l], 0)));
    let leaf_da: [Var; 4] = std::array::from_fn(|l| b.hint(E::new(leaf_da_vals[l], 0)));

    let da_pick = input.map_or(DaPick::None, |i| i.da_pick);
    let pick_r0 = hint_bool(&mut b, da_pick == DaPick::Rec0, "pick_r0");
    let pick_r1 = hint_bool(&mut b, da_pick == DaPick::Rec1, "pick_r1");
    let pick_da = hint_bool(&mut b, da_pick == DaPick::DaLeaf, "pick_da");
    // Each pick requires its source to be active and picks are mutually exclusive.
    b.assert_mul_add_zero(
        &pick_r0,
        &(act_r0.clone() + ONE),
        &Var::zero(),
        "pick_r0 requires act_r0",
    );
    b.assert_mul_add_zero(
        &pick_r1,
        &(act_r1.clone() + ONE),
        &Var::zero(),
        "pick_r1 requires act_r1",
    );
    b.assert_mul_add_zero(&pick_da, &(act_d.clone() + ONE), &Var::zero(), "pick_da requires act_d");
    b.assert_mul_add_zero(&pick_r0, &pick_r1, &Var::zero(), "da picks exclusive");
    b.assert_mul_add_zero(&pick_r0, &pick_da, &Var::zero(), "da picks exclusive");
    b.assert_mul_add_zero(&pick_r1, &pick_da, &Var::zero(), "da picks exclusive");
    let parent_da: [Var; 4] = std::array::from_fn(|l| {
        let t0 = b.mul(&pick_r0, &r0_da[l]);
        let t1 = b.mul_add(&pick_r1, &r1_da[l], &t0);
        b.mul_add(&pick_da, &leaf_da[l], &t1)
    });

    // 5] Verify the two recursive `R` children: `rec0` accepts any rate `1..=4`, `rec1` verifies `profile.rec1_rate`.
    let mut fresh_vars = Vec::with_capacity(2);
    let mut carried_vars = Vec::with_capacity(2);
    let mut fresh_inputs = Vec::with_capacity(2);
    let mut carried_inputs = Vec::with_capacity(2);
    let mut framing_failures: Vec<String> = Vec::new();

    let rec_specs = [
        (
            "rec0",
            true,
            input.and_then(|i| i.rec0.as_ref()),
            &act_r0,
            &r0_xmss,
            &r0_sphincs,
            &r0_da,
        ),
        (
            "rec1",
            false,
            input.and_then(|i| i.rec1.as_ref()),
            &act_r1,
            &r1_xmss,
            &r1_sphincs,
            &r1_da,
        ),
    ];
    for (slot_name, any_rate, rec_opt, act, cx, cs, cda) in rec_specs {
        let carried_point: Vec<Var> = (0..k_reg)
            .map(|j| {
                let v = rec_opt.map_or(ZERO, |c| c.carried_defer.point[j]);
                b.hint(v)
            })
            .collect();
        let carried_val = b.hint(rec_opt.map_or(ZERO, |c| c.carried_defer.value));

        let mut k_lanes = Vec::with_capacity(16);
        k_lanes.extend_from_slice(&parent_iv_lanes);
        k_lanes.extend_from_slice(cx);
        k_lanes.extend_from_slice(cs);
        k_lanes.extend_from_slice(cda);
        let mut e_scalars = carried_point.clone();
        e_scalars.push(carried_val.clone());
        let stmt_call = hash_statement_call(&mut b, &k_lanes, &e_scalars);
        let child_pi_lanes = digest_of_call(&mut b, &stmt_call);
        let child_pi_e = [
            child_pi_lanes[0].clone() + child_pi_lanes[1].scale(Y),
            child_pi_lanes[2].clone() + child_pi_lanes[3].scale(Y),
        ];

        let fresh: FreshRegistered = match (any_rate, rec_opt) {
            (true, Some(c)) => {
                let mut proof_source = ProofSource::new(c.proof);
                let fresh = verify_child_any_rate(
                    &mut b,
                    r_skeleton,
                    parent_iv_e.clone(),
                    child_pi_e,
                    child_pi_lanes,
                    act.clone(),
                    Some(c.log_inv_rate),
                    &mut proof_source,
                );
                if !proof_source.framed() {
                    framing_failures.push(format!("{slot_name} proof framing mismatch"));
                }
                fresh
            }
            (true, None) => {
                let mut shape_source = ShapeSource;
                verify_child_any_rate(
                    &mut b,
                    r_skeleton,
                    parent_iv_e.clone(),
                    child_pi_e,
                    child_pi_lanes,
                    act.clone(),
                    None,
                    &mut shape_source,
                )
            }
            (false, Some(c)) => {
                assert_eq!(
                    c.log_inv_rate, profile.rec1_rate,
                    "rec1 child rate {} must match profile.rec1_rate {}",
                    c.log_inv_rate, profile.rec1_rate
                );
                let mut proof_source = ProofSource::new(c.proof);
                let fresh = verify_child_fixed_rate(
                    &mut b,
                    r_skeleton,
                    parent_iv_e.clone(),
                    child_pi_e,
                    child_pi_lanes,
                    act.clone(),
                    profile.rec1_rate,
                    &mut proof_source,
                );
                if !proof_source.framed() {
                    framing_failures.push(format!("{slot_name} proof framing mismatch"));
                }
                fresh
            }
            (false, None) => {
                let mut shape_source = ShapeSource;
                verify_child_fixed_rate(
                    &mut b,
                    r_skeleton,
                    parent_iv_e.clone(),
                    child_pi_e,
                    child_pi_lanes,
                    act.clone(),
                    profile.rec1_rate,
                    &mut shape_source,
                )
            }
        };

        fresh_inputs.push(FreshWiringInput {
            active: Some(act.value()),
            table_point: fresh.table_point.iter().map(|v| v.value()).collect(),
            evals: fresh.evals.iter().map(|v| v.value()).collect(),
        });
        carried_inputs.push(CarriedWiringInput {
            active: Some(act.value()),
            claim: DeferredWiringClaim {
                point: carried_point.iter().map(|v| v.value()).collect(),
                value: carried_val.value(),
            },
        });
        fresh_vars.push(FreshWiringVars {
            active: Some(act.clone()),
            fresh,
        });
        carried_vars.push(CarriedWiringVars {
            active: Some(act.clone()),
            point: carried_point,
            value: carried_val,
        });
    }

    // 6] Verify the three fixed-key leaf slots (`xmss_leaf`, `sphincs_leaf`, `da_leaf`) at `profile.leaf_rate`.
    let seed_vars: [Var; 4] = statement_seed().map(|w| Var::constant(E::new(w, 0)));
    let empty_vars: [Var; 4] = empty_list_digest().map(|w| Var::constant(E::new(w, 0)));
    let zero_lanes: [Var; 4] = std::array::from_fn(|_| Var::zero());

    let mut verify_leaf_slot = |b: &mut Builder,
                                slot_name: &str,
                                leaf_circuit: &Circuit,
                                leaf_iv: Digest,
                                parts: [&[Var; 4]; 3],
                                act: &Var,
                                leaf_opt: Option<&LeafChildInput>| {
        let mut k_lanes = Vec::with_capacity(16);
        k_lanes.extend_from_slice(&seed_vars);
        k_lanes.extend_from_slice(parts[0]);
        k_lanes.extend_from_slice(parts[1]);
        k_lanes.extend_from_slice(parts[2]);
        let stmt_call = hash_statement_call(b, &k_lanes, &[]);
        let pi_lanes = digest_of_call(b, &stmt_call);
        let pi_e = [
            pi_lanes[0].clone() + pi_lanes[1].scale(Y),
            pi_lanes[2].clone() + pi_lanes[3].scale(Y),
        ];
        let iv_e = digest_to_scalars(leaf_iv).map(Var::constant);
        match leaf_opt {
            Some(c) => {
                let mut proof_source = ProofSource::new(c.proof);
                let mut tx = Transcript::from_wires(b, &mut proof_source, iv_e, pi_e);
                tx.set_active(act.clone());
                let fresh = verify_child_with_tx(b, leaf_circuit, profile.leaf_rate, &mut tx, pi_lanes);
                debug_assert!(fresh.evals.is_empty(), "leaf circuits have no registered columns");
                if !proof_source.framed() {
                    framing_failures.push(format!("{slot_name} proof framing mismatch"));
                }
            }
            None => {
                let mut shape_source = ShapeSource;
                let mut tx = Transcript::from_wires(b, &mut shape_source, iv_e, pi_e);
                tx.set_active(act.clone());
                let fresh = verify_child_with_tx(b, leaf_circuit, profile.leaf_rate, &mut tx, pi_lanes);
                debug_assert!(fresh.evals.is_empty(), "leaf circuits have no registered columns");
            }
        }
    };

    verify_leaf_slot(
        &mut b,
        "xmss_leaf",
        &leaves.xmss.circuit,
        leaves.xmss_iv,
        [&leaf_xmss, &empty_vars, &zero_lanes],
        &act_x,
        input.and_then(|i| i.xmss_leaf.as_ref()),
    );
    verify_leaf_slot(
        &mut b,
        "sphincs_leaf",
        &leaves.sphincs.circuit,
        leaves.sphincs_iv,
        [&empty_vars, &leaf_sphincs, &zero_lanes],
        &act_s,
        input.and_then(|i| i.sphincs_leaf.as_ref()),
    );
    verify_leaf_slot(
        &mut b,
        "da_leaf",
        &leaves.da.circuit,
        leaves.da_iv,
        [&empty_vars, &empty_vars, &leaf_da],
        &act_d,
        input.and_then(|i| i.da_leaf.as_ref()),
    );

    // 7] Batch all recursive deferred wiring claims over `W = RegisteredStack(r_skeleton)`.
    let (batch_point, batch_val, reduced_defer) = if input.is_some() {
        let (stream, reduced) = if let Some(cache) = key_cache {
            prove_deferred_batch_with_w(reg_stack, cache.w_base, &fresh_inputs, &carried_inputs)
        } else {
            let w_base = reg_stack.materialize(r_skeleton);
            prove_deferred_batch_with_w(reg_stack, &w_base, &fresh_inputs, &carried_inputs)
        };
        let mut d_source = StreamSource::new(&stream);
        let (pts, w_star) = verify_deferred_batch(&mut b, reg_stack, &fresh_vars, &carried_vars, &mut d_source);
        (pts, w_star, reduced)
    } else {
        let mut d_shape = ShapeSource;
        let (pts, w_star) = verify_deferred_batch(&mut b, reg_stack, &fresh_vars, &carried_vars, &mut d_shape);
        (
            pts,
            w_star,
            DeferredWiringClaim {
                point: vec![ZERO; k_reg],
                value: ZERO,
            },
        )
    };

    // 8] Hash parent's own statement and bind it to the public tuple via `PublicPull`.
    let mut parent_k_lanes = Vec::with_capacity(16);
    parent_k_lanes.extend_from_slice(&parent_iv_lanes);
    parent_k_lanes.extend_from_slice(&parent_xmss);
    parent_k_lanes.extend_from_slice(&parent_sphincs);
    parent_k_lanes.extend_from_slice(&parent_da);
    let mut parent_e_scalars = batch_point;
    parent_e_scalars.push(batch_val);
    let parent_call = hash_statement_call(&mut b, &parent_k_lanes, &parent_e_scalars);
    b.read_wide(&parent_call);

    // 9] Append `ClaimBlock`'s Keccak calls and finish with fixed row padding.
    let mut failures = b.failures().to_vec();
    failures.extend(framing_failures);
    for call in cb_calls {
        b.record_call(call);
    }

    if let Some(cache) = key_cache {
        let pub_table = &r_skeleton.tables[cache.pub_table_idx];
        let mut pub_w = TableWitness::zeros(pub_table);
        for l in 0..16 {
            pub_w.columns[l][0] = parent_call.output[l];
        }
        let mut public_input = [0u8; 32];
        for l in 0..4 {
            public_input[l * 8..(l + 1) * 8].copy_from_slice(&parent_call.output[l].to_le_bytes());
        }
        let witness = b.finish_padded_witness_only(vec![cb_w, pub_w], targets, r_skeleton);
        BuiltR {
            circuit: None,
            claim_block: None,
            witness,
            public_input,
            deferred: reduced_defer,
            counts: Vec::new(),
            failures,
        }
    } else {
        let (pub_table, pub_w, public_input) = build_public_pull(&b.shared, &parent_call);
        let shared = b.shared;
        let cb_table = cb_table_opt.expect("key build creates ClaimBlock table");
        let extra = vec![(cb_table, cb_w), (pub_table, pub_w)];
        let (tables, keccak, witness, _profile, counts) = b.finish_padded(extra, targets);
        let circuit = Circuit {
            name: format!(
                "universal recursion (xmss={}, sphincs={}, claims={})",
                profile.xmss_cap, profile.sphincs_cap, profile.claim_cap_blocks
            ),
            tables,
            keccak: KeccakSpec {
                table: keccak,
                channels: shared.keccak,
            },
            public_channel: shared.public,
        };
        BuiltR {
            circuit: Some(circuit),
            claim_block: cb_owned_opt,
            witness,
            public_input,
            deferred: reduced_defer,
            counts,
            failures,
        }
    }
}

fn pad_kind_from_tag(tag: u8) -> Kind {
    match tag {
        0 => Kind::Mul,
        1 => Kind::Sqr,
        2 => Kind::MulZ,
        3 => Kind::Lin,
        4 => Kind::LinZ,
        5 => Kind::Hint,
        6 => Kind::Dup,
        other => panic!("unexpected Clean universal_r.lurm pad kind tag {other}"),
    }
}

impl UniversalKey {
    /// Construct a [`UniversalKey`] directly from a Clean-compiled `Circuit` (e.g. decoded from `clean_circuit
    /// export-universal`) without running the Rust fixed-point solver.
    pub fn from_clean_circuit(profile: UniversalProfile, circuit: Circuit, targets: Vec<(Kind, usize)>) -> Self {
        assert!(
            (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&profile.leaf_rate),
            "invalid leaf rate"
        );
        assert!(
            (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&profile.rec1_rate),
            "invalid rec1 rate"
        );
        circuit.validate().expect("Clean universal R is valid");
        let _ = CircuitLayout::new(&circuit).expect("Clean universal R fits commitment");
        let leaves = UniversalLeaves::build(profile);
        let iv = circuit.fiat_shamir_iv();
        let reg_stack = RegisteredStack::of_circuit(&circuit);
        let w_base = reg_stack.materialize(&circuit);
        let n_tables = circuit.tables.len();
        let cb_table_idx = n_tables - 3;
        let pub_table_idx = n_tables - 2;
        assert_eq!(circuit.tables[cb_table_idx].name, "claim block");
        assert_eq!(circuit.tables[pub_table_idx].name, "public pull");
        let mut b = Builder::new();
        let cp = ClaimPoolChannels::new(&mut b.channels);
        let (_, claim_block) = ClaimBlock::build(profile.claim_cap_blocks, cp, &b.shared.keccak, &mut b.requests);
        Self {
            profile,
            leaves,
            circuit,
            iv,
            reg_stack,
            w_base,
            claim_block,
            cb_table_idx,
            pub_table_idx,
            targets,
        }
    }

    /// Decode a Clean-compiled `universal_r.lcir` byte stream (from `clean_circuit export-universal`) into a
    /// [`UniversalKey`].
    ///
    /// # Errors
    ///
    /// Returns [`CleanError`] if `bytes` is not a valid `LCIR1` circuit stream.
    pub fn from_clean_lcir(
        bytes: &[u8],
        profile: UniversalProfile,
        targets: Vec<(Kind, usize)>,
    ) -> Result<Self, CleanError> {
        let circuit = decode_circuit(bytes)?;
        Ok(Self::from_clean_circuit(profile, circuit, targets))
    }

    /// Decode a Clean-compiled `universal_r.lcir` for [`UniversalProfile::default`], verifying its `fiat_shamir_iv()`
    /// against `universal_r.lurm`.
    ///
    /// # Errors
    ///
    /// Returns [`CleanError`] if `bytes` is not a valid `LCIR1` circuit stream.
    pub fn from_clean_lcir_default(bytes: &[u8]) -> Result<Self, CleanError> {
        let meta = universal_r_meta();
        let targets: Vec<(Kind, usize)> = meta.targets.iter().map(|&(t, n)| (pad_kind_from_tag(t), n)).collect();
        let key = Self::from_clean_lcir(bytes, UniversalProfile::default(), targets)?;
        assert_eq!(
            key.iv, meta.iv,
            "Clean universal_r.lcir IV does not match universal_r.lurm"
        );
        Ok(key)
    }

    /// Solve the fixed-point universal recursion circuit `R` for `profile`.
    ///
    /// For [`UniversalProfile::default`], if `LEAN_CIRCUIT_UNIVERSAL_LCIR` points to a Clean-exported `.lcir` file it
    /// is loaded directly; otherwise the circuit is constructed and cryptographically verified against the Lean 4
    /// Clean-compiled `fiat_shamir_iv()` committed in `universal_r.lurm`.
    pub fn build(profile: UniversalProfile) -> Self {
        assert!(
            (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&profile.leaf_rate),
            "invalid leaf rate"
        );
        assert!(
            (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&profile.rec1_rate),
            "invalid rec1 rate"
        );
        let default_meta = (profile == UniversalProfile::default()).then(universal_r_meta);
        if let Some(meta) = default_meta
            && let Some(path) = std::env::var_os("LEAN_CIRCUIT_UNIVERSAL_LCIR")
        {
            let bytes = std::fs::read(&path).expect("read LEAN_CIRCUIT_UNIVERSAL_LCIR");
            let targets: Vec<(Kind, usize)> = meta.targets.iter().map(|&(t, n)| (pad_kind_from_tag(t), n)).collect();
            let key = Self::from_clean_lcir(&bytes, profile, targets).expect("decode LEAN_CIRCUIT_UNIVERSAL_LCIR");
            assert_eq!(
                key.iv, meta.iv,
                "LEAN_CIRCUIT_UNIVERSAL_LCIR IV does not match Clean universal_r.lurm"
            );
            return key;
        }
        let leaves = UniversalLeaves::build(profile);
        let mut skeleton = bootstrap_skeleton();
        let mut targets: Vec<(Kind, usize)> = Vec::new();
        let pad_kinds = [
            Kind::Mul,
            Kind::Sqr,
            Kind::MulZ,
            Kind::Lin,
            Kind::LinZ,
            Kind::Hint,
            Kind::Dup,
        ];

        for iter in 0..8 {
            let built = build_r_instance(profile, &leaves, &skeleton, &targets, [0; 4], None, None);
            let circuit = built.circuit.expect("key build returns Circuit");
            let mut next_targets: Vec<(Kind, usize)> = Vec::new();
            let mut grew = false;
            for &kind in &pad_kinds {
                let used = built.counts.iter().find(|&&(k, _)| k == kind).map_or(0, |&(_, n)| n);
                let prev = targets.iter().find(|&&(k, _)| k == kind).map_or(0, |&(_, n)| n);
                // Only bump when `used` exceeded the previous target; otherwise keep `prev` fixed.
                let want = if used > prev {
                    grew = true;
                    round_up(used + 64, 512)
                } else {
                    prev
                };
                next_targets.push((kind, want));
            }
            if !grew && iter > 0 && skeleton_eq(&circuit, &skeleton) {
                circuit.validate().expect("converged universal R is valid");
                let _ = CircuitLayout::new(&circuit).expect("converged universal R fits commitment");
                let iv = circuit.fiat_shamir_iv();
                if let Some(meta) = default_meta {
                    assert_eq!(
                        iv, meta.iv,
                        "converged universal R IV must match Lean 4 Clean-compiled universal_r.lurm"
                    );
                }
                let reg_stack = RegisteredStack::of_circuit(&circuit);
                let w_base = reg_stack.materialize(&circuit);
                let n_tables = circuit.tables.len();
                let cb_table_idx = n_tables - 3;
                let pub_table_idx = n_tables - 2;
                assert_eq!(circuit.tables[cb_table_idx].name, "claim block");
                assert_eq!(circuit.tables[pub_table_idx].name, "public pull");
                let claim_block = built.claim_block.expect("key build returns ClaimBlock");
                return Self {
                    profile,
                    leaves,
                    circuit,
                    iv,
                    reg_stack,
                    w_base,
                    claim_block,
                    cb_table_idx,
                    pub_table_idx,
                    targets,
                };
            }
            targets = next_targets;
            skeleton = circuit;
        }
        panic!("universal recursion fixed point did not converge within 8 iterations");
    }

    /// Recompute `W(point)` against the cached materialized `RegisteredStack` in parallel.
    pub fn recompute_defer(&self, point: Vec<E>) -> DeferredWiringClaim {
        let value = evaluate_w_parallel(&self.w_base, &point);
        DeferredWiringClaim { point, value }
    }

    /// Build a witness for `self.circuit` from concrete child/leaf proofs and parent output claims.
    pub fn build_witness(&self, input: &UniversalNodeInput) -> UniversalNodeWitness {
        // Check that all streams fit in `claim_cap_blocks`.
        let r0_x = input.rec0.as_ref().map_or(0, |c| c.xmss_claims.len());
        let r0_s = input.rec0.as_ref().map_or(0, |c| c.sphincs_claims.len());
        let r1_x = input.rec1.as_ref().map_or(0, |c| c.xmss_claims.len());
        let r1_s = input.rec1.as_ref().map_or(0, |c| c.sphincs_claims.len());
        let lx = input.xmss_leaf.as_ref().map_or(0, |c| c.claims.len());
        let ls = input.sphincs_leaf.as_ref().map_or(0, |c| c.claims.len());
        let total_blocks = blocks_for_claims(r0_x)
            + blocks_for_claims(r0_s)
            + blocks_for_claims(r1_x)
            + blocks_for_claims(r1_s)
            + blocks_for_claims(lx)
            + blocks_for_claims(ls)
            + blocks_for_claims(input.parent_xmss.len())
            + blocks_for_claims(input.parent_sphincs.len());
        assert!(
            total_blocks <= self.profile.claim_cap_blocks,
            "node needs {total_blocks} claim blocks, exceeding capacity {}",
            self.profile.claim_cap_blocks
        );

        let cache = KeyCache {
            reg_stack: &self.reg_stack,
            w_base: &self.w_base,
            claim_block: &self.claim_block,
            cb_table_idx: self.cb_table_idx,
            pub_table_idx: self.pub_table_idx,
        };
        let built = build_r_instance(
            self.profile,
            &self.leaves,
            &self.circuit,
            &self.targets,
            self.iv.words(),
            Some(input),
            Some(&cache),
        );
        UniversalNodeWitness {
            witness: built.witness,
            public_input: built.public_input,
            deferred: built.deferred,
            failures: built.failures,
        }
    }

    /// Verify a root universal `R` proof against `(xmss_digest, sphincs_digest, da_digest)` and `w_point`,
    /// recomputing `W(w_point)` natively to discharge the deferred wiring claim.
    pub fn verify_root(
        &self,
        xmss_digest: [u64; 4],
        sphincs_digest: [u64; 4],
        da_digest: [u64; 4],
        w_point: Vec<E>,
        proof: &Proof,
    ) -> bool {
        if w_point.len() != self.reg_stack.vars {
            return false;
        }
        let defer = self.recompute_defer(w_point);
        let pi = universal_statement_digest(self.iv, xmss_digest, sphincs_digest, da_digest, &defer);
        verify_circuit_with_iv(&self.circuit, self.iv, &pi, proof).is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::programs::common::{claim_lanes, list_digest};
    use crate::{check, prove_with_iv};

    #[test]
    fn universal_fixed_point_and_depth_three_recursion() {
        let key = default_universal_key();
        let layout = CircuitLayout::new(&key.circuit).unwrap();
        eprintln!(
            "Universal R converged: tables={}, stack_log={}, k_reg={}, reg_slots={}, keccak_rows={}",
            key.circuit.tables.len(),
            layout.stack_log,
            key.reg_stack.vars,
            key.reg_stack.slots.len(),
            key.circuit.tables[key.circuit.keccak.table].rows
        );

        // 1] Build one fixed-key XMSS leaf (16 padded copies of 2 distinct signatures).
        let keys: Vec<_> = (0..2u8)
            .map(|k| lean_xmss::key_gen(&[k; lean_xmss::SECRET_KEY_LEN]))
            .collect();
        let msg = [7u8; lean_xmss::MESSAGE_LEN];
        let mut sigs = Vec::with_capacity(key.profile.xmss_cap);
        for i in 0..key.profile.xmss_cap {
            let (sk, pk) = &keys[i % 2];
            let sig = lean_xmss::sign(sk, &msg, i as u32);
            sigs.push((*pk, msg, sig));
        }
        let leaf_claims: Vec<[u64; CLAIM_LANES]> =
            sigs.iter().map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m)).collect();
        let (leaf_w, leaf_pi) = key.leaves.xmss.witness(&sigs);
        let (leaf_proof, _) = prove_with_iv(
            &key.leaves.xmss.circuit,
            key.leaves.xmss_iv,
            &leaf_w,
            &leaf_pi,
            key.profile.leaf_rate,
        )
        .expect("xmss leaf proves");
        verify_circuit_with_iv(&key.leaves.xmss.circuit, key.leaves.xmss_iv, &leaf_pi, &leaf_proof)
            .expect("xmss leaf verifies");

        // 2] Depth 1: wrap the XMSS leaf into universal R at rate 2, deduplicating 16 -> 2 claims.
        let mut dedup_claims = vec![leaf_claims[0], leaf_claims[1]];
        dedup_claims.sort_unstable();
        let n1 = key.build_witness(&UniversalNodeInput {
            rec0: None,
            rec1: None,
            xmss_leaf: Some(LeafChildInput {
                proof: &leaf_proof,
                claims: &leaf_claims,
                da_digest: [0; 4],
            }),
            sphincs_leaf: None,
            da_leaf: None,
            parent_xmss: &dedup_claims,
            parent_sphincs: &[],
            da_pick: DaPick::None,
        });
        assert!(n1.failures.is_empty(), "depth-1 failures: {:?}", n1.failures);
        check(&key.circuit, &n1.witness, &n1.public_input).expect("depth-1 checks");
        let (p1, _) = prove_with_iv(&key.circuit, key.iv, &n1.witness, &n1.public_input, 2).expect("depth-1 proves");
        assert!(key.verify_root(
            list_digest(&dedup_claims),
            empty_list_digest(),
            [0; 4],
            n1.deferred.point.clone(),
            &p1
        ));

        // 3] Depth 2: R verifying R (at rate 2 -> proved at rate 1!), narrowing to 1 claim.
        let narrowed = vec![dedup_claims[0]];
        let n2 = key.build_witness(&UniversalNodeInput {
            rec0: Some(RecChildInput {
                proof: &p1,
                log_inv_rate: 2,
                xmss_claims: &dedup_claims,
                sphincs_claims: &[],
                da_digest: [0; 4],
                carried_defer: n1.deferred.clone(),
            }),
            rec1: None,
            xmss_leaf: None,
            sphincs_leaf: None,
            da_leaf: None,
            parent_xmss: &narrowed,
            parent_sphincs: &[],
            da_pick: DaPick::None,
        });
        assert!(n2.failures.is_empty(), "depth-2 failures: {:?}", n2.failures);
        check(&key.circuit, &n2.witness, &n2.public_input).expect("depth-2 checks");
        let (p2, _) = prove_with_iv(&key.circuit, key.iv, &n2.witness, &n2.public_input, 1).expect("depth-2 proves");
        assert!(key.verify_root(
            list_digest(&narrowed),
            empty_list_digest(),
            [0; 4],
            n2.deferred.point.clone(),
            &p2
        ));
        // Wrong claim list fails verification!
        assert!(!key.verify_root(
            list_digest(&dedup_claims),
            empty_list_digest(),
            [0; 4],
            n2.deferred.point.clone(),
            &p2
        ));

        // 4] Depth 3: R verifying TWO R children at different rates (rate 1 in rec0 + rate 2 in rec1 -> rate 3).
        let n3 = key.build_witness(&UniversalNodeInput {
            rec0: Some(RecChildInput {
                proof: &p2,
                log_inv_rate: 1,
                xmss_claims: &narrowed,
                sphincs_claims: &[],
                da_digest: [0; 4],
                carried_defer: n2.deferred,
            }),
            rec1: Some(RecChildInput {
                proof: &p1,
                log_inv_rate: key.profile.rec1_rate,
                xmss_claims: &dedup_claims,
                sphincs_claims: &[],
                da_digest: [0; 4],
                carried_defer: n1.deferred,
            }),
            xmss_leaf: None,
            sphincs_leaf: None,
            da_leaf: None,
            parent_xmss: &dedup_claims,
            parent_sphincs: &[],
            da_pick: DaPick::None,
        });
        assert!(n3.failures.is_empty(), "depth-3 failures: {:?}", n3.failures);
        check(&key.circuit, &n3.witness, &n3.public_input).expect("depth-3 checks");
        let (p3, _) = prove_with_iv(&key.circuit, key.iv, &n3.witness, &n3.public_input, 3).expect("depth-3 proves");
        assert!(key.verify_root(
            list_digest(&dedup_claims),
            empty_list_digest(),
            [0; 4],
            n3.deferred.point,
            &p3
        ));
    }
}
