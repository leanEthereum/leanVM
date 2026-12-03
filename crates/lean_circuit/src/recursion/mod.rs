//! The recursion circuit `R`: a node of the aggregation tree, as a circuit.
//!
//! A node takes child proofs, each with its circuit and the claims it publishes, verifies every child inside the
//! circuit, and publishes the merged claim list.
//! For each child it recomputes the claim list's digest from the claims, hashes the child's statement from it, starts
//! the child's transcript from that statement, and walks the child's verifier (`verify`): the transcript, the bus's
//! GKR, the table sumcheck with the child's constraints and structure columns, the Keccak reduction, the ring switch
//! and WHIR with its Merkle paths.
//! The merged list, the children's lists end to end, is hashed into the node's own statement, its public input.
//!
//! `R` is made of fixed-function tables (`tables`) wired through the bus by registered identifiers (`builder`), the
//! circuit counterpart of leanVM's bytecode: the wiring depends on the children's shapes alone, and the same code
//! builds it with or without a witness.

mod arith;
mod builder;
pub mod claim_pool;
pub mod deferred;
pub mod embed;
mod tables;
mod transcript;
pub mod universal;
mod verify;

use verifier::circuit::{Circuit, KeccakSpec, RegisteredStack};
use verifier::{K, Proof};

use crate::programs::common::{
    CLAIM_LANES, ClaimList, Part, Statement, empty_list_digest, one_block_lanes, statement_seed,
};
use crate::witness::{CircuitWitness, TableWitness};
use builder::{Builder, Call};
use deferred::{DeferredWiringClaim, FreshWiringInput, FreshWiringVars, prove_deferred_batch, verify_deferred_batch};
use tables::{CC_CHAN, CC_ID, CC_MCHAN, CC_MID, Kind, ST_LIST, ST_PARTS, ST_REQ};
use transcript::{ProofSource, ShapeSource, Source, StreamSource};

/// A child of a node: a leanXMSS leaf, its circuit, its rate, and the claims it publishes.
#[derive(Clone, Copy, Debug)]
pub struct Child<'a> {
    /// The child's circuit.
    pub circuit: &'a Circuit,
    /// The child proof's rate, `2^-log_inv_rate`.
    pub log_inv_rate: usize,
    /// The leanXMSS claims the child publishes, in its list's order.
    pub claims: &'a [[u64; CLAIM_LANES]],
    /// The child's proof; none to build the circuit alone.
    pub proof: Option<&'a Proof>,
}

/// A node's circuit, its witness if the children carry proofs, and its public input.
#[derive(Debug)]
pub struct Node {
    /// Rows per phase and kind, the copies of a phase's wires charged to it.
    pub profile: Vec<(String, String, u64)>,
    /// The circuit.
    pub circuit: Circuit,
    /// The witness.
    pub witness: CircuitWitness,
    /// The node's statement: the merged leanXMSS list's digest, no leanSPHINCS claim, no DA commitment.
    pub public: [u8; 32],
    /// The checks a child's proof failed, on the values: empty exactly when every child proof is one the native
    /// verifier accepts. A failed check either fails a constraint or concerns bytes the circuit never reads (a
    /// leftover scalar, an opening's stated position), so an invalid proof's witness fails the circuit, or the bytes
    /// it read form a valid proof.
    pub failures: Vec<String>,
    /// Deferred registered-structure claims raised by child circuits that contain `Structure::registered` columns.
    pub deferred: Vec<DeferredWiringClaim>,
}

/// The node over `children`.
///
/// # Panics
///
/// If there is no child, a child has no claim, or a child's circuit or rate is not one the native verifier accepts
/// proofs of; `failures` reports a child proof that does not verify, an invalid one or one of the wrong shape.
#[tracing::instrument(name = "Recursion node", skip_all, fields(children = children.len()))]
pub fn node(children: &[Child]) -> Node {
    assert!(!children.is_empty(), "a node has children");
    let mut b = Builder::new();
    let mut extra_tables = Vec::new();
    let empty = empty_list_digest();

    // The claim lists: one per child, on a channel of its own, and the merged one.
    let channels: Vec<K> = children.iter().map(|_| b.channels.fresh()).collect();
    let lists: Vec<ClaimList> = children
        .iter()
        .zip(&channels)
        .map(|(child, &channel)| {
            ClaimList::build(
                &mut extra_tables,
                &b.shared,
                &mut b.channels,
                channel,
                &mut b.requests,
                child.claims.len() as u64,
            )
        })
        .collect();
    let merged_channel = b.channels.fresh();
    let all: Vec<[u64; CLAIM_LANES]> = children.iter().flat_map(|c| c.claims.iter().copied()).collect();
    let merged = ClaimList::build(
        &mut extra_tables,
        &b.shared,
        &mut b.channels,
        merged_channel,
        &mut b.requests,
        all.len() as u64,
    );
    let statement = Statement::build(
        &mut extra_tables,
        &b.shared,
        &mut b.requests,
        [
            Part::List(merged.final_request()),
            Part::Constant(empty),
            Part::Constant([0; 4]),
        ],
    );
    let mut scratch = CircuitWitness {
        tables: extra_tables.iter().map(TableWitness::zeros).collect(),
        keccak: Vec::new(),
    };
    let digests: Vec<[u64; 4]> = lists
        .iter()
        .zip(children)
        .map(|(l, c)| l.fill(&mut scratch, c.claims))
        .collect();
    let merged_digest = merged.fill(&mut scratch, &all);
    let public = statement.fill(&mut scratch, [merged_digest, empty, [0; 4]]);

    // Each merged claim is the same claim of its child's list.
    b.scope("claims");
    let k = b.kind(Kind::Claims);
    let mut j = 0u64;
    for (c, child) in children.iter().enumerate() {
        for (i, claim) in child.claims.iter().enumerate() {
            let row = b.row(k);
            for (l, &lane) in claim.iter().enumerate() {
                b.set(k, row, l, lane);
            }
            b.set_reg(k, row, CC_CHAN, channels[c].0);
            b.set_reg(k, row, CC_ID, builder::id(i as u64).0);
            b.set_reg(k, row, CC_MID, builder::id(j).0);
            b.set_reg(k, row, CC_MCHAN, merged_channel.0);
            j += 1;
        }
    }

    // Each child: its statement from its list's digest, then its verifier.
    let mut deferred_claims = Vec::new();
    for ((child, list), digest) in children.iter().zip(&lists).zip(&digests) {
        let last = scratch
            .keccak
            .iter()
            .find(|call| call.req == builder::id(list.final_request()).0)
            .expect("the list's last call")
            .output;
        let k = b.kind(Kind::Stmt);
        let row = b.row(k);
        for (l, &lane) in last[..16].iter().enumerate() {
            b.set(k, row, l, lane);
        }
        let mut message = statement_seed().to_vec();
        message.extend(digest);
        message.extend(empty);
        message.extend([0; 4]);
        let call: Call = b.keccak(one_block_lanes(&message));
        b.set_reg(k, row, ST_REQ, builder::id(call.exponent).0);
        b.set_reg(k, row, ST_LIST, builder::id(list.final_request()).0);
        for (i, &w) in empty.iter().chain(&[0; 4]).enumerate() {
            b.set_reg(k, row, ST_PARTS + i, w);
        }
        let mut proof_source;
        let mut shape_source = ShapeSource;
        let source: &mut dyn Source = match child.proof {
            Some(proof) => {
                proof_source = ProofSource::new(proof);
                &mut proof_source
            }
            None => &mut shape_source,
        };
        let _span = tracing::info_span!("Verify child").entered();
        let fresh = verify::verify_child(&mut b, child.circuit, child.log_inv_rate, &call, source);
        let reg_stack = RegisteredStack::of_circuit(child.circuit);
        if !reg_stack.is_empty() {
            let mut stream_source;
            let mut deferred_shape = ShapeSource;
            let (d_source, reduced): (&mut dyn Source, DeferredWiringClaim) = if child.proof.is_some() {
                let input = FreshWiringInput {
                    active: None,
                    table_point: fresh.table_point.iter().map(|v| v.value()).collect(),
                    evals: fresh.evals.iter().map(|v| v.value()).collect(),
                };
                let (stream, reduced) = prove_deferred_batch(&reg_stack, child.circuit, &[input], &[]);
                stream_source = StreamSource::new(&stream);
                // Keep `stream` alive via local binding below.
                let (pts, w_star) = verify_deferred_batch(
                    &mut b,
                    &reg_stack,
                    &[FreshWiringVars { active: None, fresh }],
                    &[],
                    &mut stream_source,
                );
                let _ = (pts, w_star);
                deferred_claims.push(reduced);
                continue;
            } else {
                (
                    &mut deferred_shape,
                    DeferredWiringClaim::leaf(&reg_stack, child.circuit),
                )
            };
            let _ = verify_deferred_batch(
                &mut b,
                &reg_stack,
                &[FreshWiringVars { active: None, fresh }],
                &[],
                d_source,
            );
            deferred_claims.push(reduced);
        }
    }

    let failures = b.failures().to_vec();
    for call in &scratch.keccak {
        b.record_call(*call);
    }
    let extra = extra_tables.into_iter().zip(scratch.tables).collect();
    let shared = b.shared;
    let (tables, keccak, witness, profile) = b.finish(extra);
    let circuit = Circuit {
        name: format!("recursion over {} children", children.len()),
        tables,
        keccak: KeccakSpec {
            table: keccak,
            channels: shared.keccak,
        },
        public_channel: shared.public,
    };
    Node {
        profile,
        circuit,
        witness,
        public,
        failures,
        deferred: deferred_claims,
    }
}
