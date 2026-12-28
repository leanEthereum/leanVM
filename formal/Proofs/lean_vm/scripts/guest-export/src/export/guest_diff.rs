//! Real aggregations for the Lean differential check of the guest (`Proofs/lean_vm/cli/GuestDiff.lean`): per case,
//! the node's statement, its IV and witness (`LeanVM.Node.NodeWitness`: every child's statement, fresh claim and
//! raw proof, the raw signatures with their claims, the raw leanPCS statement's claims with their opening proofs, the
//! batching's hints), the streams `aggregate` installed, the public input and the run's memory size, as
//! whitespace-separated tokens. A deferred and a fresh claim are a point and a value. The installed streams are read
//! through `aggregation/hints.rs`'s test-only `FORGE` hook (compiled into this crate's overlay, `build.rs`), which
//! hands this module the node's `Hints` before they are installed. `LEANVM_GUEST_DIFF=<dir> guest-export --guest-diff`
//! writes `<dir>/<case>.txt` ([`run`]).
//!
//! The tokens: a field element is its three limbs in hex, a `K` word one hex token, a byte string one hex token, a
//! list its length then its items; a section starts with its name, which the reader checks.

use super::*;
use crate::aggregation::signers_cache::{get_lean_sphincs_signers, get_signers};
use lean_da::BLOB_SYMBOLS;
use dispatch::TieredProver;
use lean_pcs::{ClaimHash, LeanPcsClaim};
use lean_vm_core::cpu::{from_scalar, public_input_bytes, to_scalar};
use primitives::field::F192;
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use std::fmt::Write as _;

/// The raw leanPCS statement as `aggregate` takes it: its claims in order, each with its opening proof, none without
/// one.
type OpeningProofs = Vec<(LeanPcsClaim, Vec<u8>)>;

/// The claim hashes of the two statements a node merges, if it merges any.
type Merge<'a> = Option<(&'a [ClaimHash], &'a [ClaimHash])>;

/// A claim of a polynomial of `2^n` words and its opening proof, distinct for each `seed`.
fn opening_proof(n: u64, seed: u64) -> (LeanPcsClaim, Vec<u8>) {
    let words = (0..1u64 << n).map(|i| i ^ seed).collect();
    let point: Vec<verifier::E> = (0..n).map(|i| verifier::E::new(i + seed, 1, 2)).collect();
    lean_pcs::open(lean_pcs::commit(words), &point)
}

/// The statement of the claims of `opening_proofs`.
fn statement_of(opening_proofs: &OpeningProofs) -> LeanPcsStatement {
    lean_pcs::statement(opening_proofs.iter().map(|(claim, _)| claim)).expect("1 to 16 claims")
}

thread_local! {
    /// The streams of the last node this thread aggregated, as the `FORGE` hook saw them.
    static INSTALLED: std::cell::RefCell<Vec<(String, Vec<Vec<F192>>)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Have the next node this thread aggregates record its streams in `INSTALLED`, unchanged.
fn capture_next() {
    FORGE.with(|forge| {
        *forge.borrow_mut() = Some(Box::new(|hints: &mut Hints| {
            INSTALLED.with(|i| *i.borrow_mut() = hints.0.clone());
        }));
    });
}

struct Out(String);

impl Out {
    fn tag(&mut self, tag: &str) {
        write!(self.0, "\n{tag} ").unwrap();
    }

    fn n(&mut self, n: usize) {
        write!(self.0, "{n} ").unwrap();
    }

    fn e(&mut self, x: F192) {
        write!(self.0, "{:x} {:x} {:x} ", x.c0, x.c1, x.c2).unwrap();
    }

    fn es(&mut self, xs: &[F192]) {
        self.n(xs.len());
        for &x in xs {
            self.e(x);
        }
    }

    fn bytes(&mut self, bytes: &[u8]) {
        for b in bytes {
            write!(self.0, "{b:02x}").unwrap();
        }
        self.0.push(' ');
    }

    fn digests<const N: usize>(&mut self, digests: &[[u8; N]]) {
        self.n(digests.len());
        for d in digests {
            self.bytes(d);
        }
    }

    /// The claims of the raw statement in order, each as its bytes (`LeanPcsClaim::encode`) then its opening proof.
    fn opening_proofs(&mut self, opening_proofs: &[(LeanPcsClaim, Vec<u8>)]) {
        self.n(opening_proofs.len());
        for (claim, proof) in opening_proofs {
            self.bytes(&claim.encode());
            self.bytes(proof);
        }
    }

    /// A merge's two lists of claim hashes (`some`, then each list), or `none`.
    fn merge(&mut self, merge: Merge) {
        match merge {
            Some((first, second)) => {
                self.0.push_str("some ");
                self.digests(first);
                self.digests(second);
            }
            None => self.0.push_str("none "),
        }
    }

    fn deferred(&mut self, c: &DeferredBytecodeClaim) {
        self.tag("defer");
        self.es(&c.bytecode_point);
        self.e(c.bytecode_value);
    }

    /// `NodeStatement`: the claims, the DA digest (`verifier::da::digest`), and the deferred claim.
    fn statement(&mut self, claims: &AggregateClaims, defer: &DeferredBytecodeClaim) {
        self.tag("xmss");
        self.n(claims.lean_xmss.len());
        for (pk, m) in &claims.lean_xmss {
            self.bytes(&pk.to_bytes());
            self.bytes(m);
        }
        self.tag("sphincs");
        self.n(claims.lean_sphincs.len());
        for (pk, m) in &claims.lean_sphincs {
            self.bytes(&pk.to_bytes());
            self.bytes(m);
        }
        self.tag("lean_pcs");
        self.digests(&claims.lean_pcs);
        self.tag("da");
        self.bytes(&verifier::da::digest(claims.da_commitment));
        self.deferred(defer);
    }

    /// The leaf index, then the randomizer, the chain values and the path: read off the signature's bytes
    /// (`to_bytes`, in that order, the leaf index first, 4 bytes big-endian), the crate keeping its fields private.
    fn xmss_signature(&mut self, sig: &LeanXmssSignature) {
        use lean_xmss::internals::{N, RANDOMIZER_LEN, V};
        use lean_xmss::LOG_LIFETIME;
        let bytes = sig.to_bytes();
        let mut at = Cursor(&bytes[..]);
        self.n(u32::from_be_bytes(at.take(4).try_into().unwrap()) as usize);
        self.bytes(at.take(RANDOMIZER_LEN));
        self.digests(at.take(V * N).as_chunks::<N>().0);
        self.digests(at.take(LOG_LIFETIME * N).as_chunks::<N>().0);
        assert!(at.0.is_empty(), "a leanXMSS signature is read whole");
    }

    /// The randomizer, each FORS tree's secret and path, then each layer, bottom first, its counter (big endian in
    /// the bytes), chain values and path: read off the signature's bytes (`to_bytes`, in that order).
    fn sphincs_signature(&mut self, sig: &LeanSphincsSignature) {
        use lean_sphincs::internals::{COUNTER_LEN, FORS_HEIGHT, FORS_TREES, LAYER_HEIGHTS, N, V};
        let bytes = sig.to_bytes();
        let mut at = Cursor(&bytes[..]);
        self.bytes(at.take(N));
        for _ in 0..FORS_TREES {
            self.bytes(at.take(N));
            self.digests(at.take(FORS_HEIGHT * N).as_chunks::<N>().0);
        }
        for (layer, height) in LAYER_HEIGHTS.into_iter().enumerate() {
            let counter = u32::from_be_bytes(at.take(COUNTER_LEN).try_into().unwrap());
            assert_eq!(counter, lean_sphincs::internals::sig_layers(sig)[layer].counter());
            self.n(counter as usize);
            self.digests(at.take(V * N).as_chunks::<N>().0);
            self.digests(at.take(height * N).as_chunks::<N>().0);
        }
        assert!(at.0.is_empty(), "a leanSPHINCS signature is read whole");
    }
}

/// A signature's bytes, read front to back.
struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn take(&mut self, len: usize) -> &'a [u8] {
        let (head, rest) = self.0.split_at(len);
        self.0 = rest;
        head
    }
}

/// Aggregate, and write the case: the statement, the witness, the installed streams; and, if `forge`, the proofs
/// `verify` must reject (`forgeries`) in the API's case.
fn export(
    name: &str,
    children: Vec<(AggregateClaims, AggregateProof)>,
    raw_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    raw_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    raw_lean_pcs: OpeningProofs,
    merge: Merge,
    blobs: &[lean_da::Blob],
    only: Option<&AggregateClaims>,
    forge: bool,
) -> (AggregateClaims, AggregateProof) {
    let direct =
        (!blobs.is_empty()).then(|| lean_da::BlobMatrix::build(blobs).expect("1 to DA_MAX_ROWS blobs"));
    capture_next();
    let (claims, node, _) = aggregate(
        &children,
        raw_xmss.clone(),
        raw_sphincs.clone(),
        raw_lean_pcs.clone(),
        merge,
        direct.as_ref(),
        only.map_or(OutputClaims::All, OutputClaims::Only),
        LOG_INV_RATE,
    )
    .expect("node aggregates");
    assert!(node.verify(&claims), "node verifies");
    let streams = INSTALLED.with(|i| i.take());
    let rejected = if forge {
        forgeries(&claims, &node, &streams)
    } else {
        vec![]
    };
    api_case(
        name,
        &Call {
            raw_lean_pcs: &raw_lean_pcs,
            merge,
            ..call(&children, &raw_xmss, &raw_sphincs, direct.as_ref(), only)
        },
        Ok((&claims, &node)),
        &rejected,
    );
    let stream = |name: &str| streams.iter().find(|(n, _)| n == name).map(|(_, e)| e.as_slice());

    let mut out = Out(format!("leanvm-guest-diff 8\ncase {name}"));
    out.tag("iv");
    let iv = fiat_shamir_iv_scalars();
    out.bytes(&cell_bytes(iv));
    out.tag("log_memory");
    out.n(u64::from_le_bytes(node.proof[..8].try_into().unwrap()) as usize);
    out.tag("public_input");
    out.es(&statement_digest(&claims, &node.defer));
    out.tag("statement");
    out.statement(&claims, &node.defer);

    out.tag("children");
    out.n(children.len());
    let bytecode = unified_guest().bytecode();
    for (child_claims, child) in &children {
        out.tag("child");
        out.statement(child_claims, &child.defer);
        let pi = statement_digest(child_claims, &child.defer);
        let summary =
            verifier::replay_unchecked(bytecode, &public_input_bytes(&pi), &child.proof).expect("the child replays");
        // The fresh claim's value, which the caller evaluates (`aggregate` off its batch's sums).
        let fresh_value = from_scalar(unified_guest().bytecode().evaluate(&summary.bytecode_point).unwrap());
        gen_verify(kbc(), &summary).expect("the child fits");
        out.tag("fresh");
        let point: Vec<F192> = summary.bytecode_point.iter().copied().map(from_scalar).collect();
        out.es(&point);
        out.e(fresh_value);
        out.tag("proof");
        out.bytes(&child.proof);
    }

    // The raw signatures with their claims, as `aggregate` uses them: sorted on the claim,
    // deduplicated (`aggregation/node.rs`).
    let mut raw_xmss = raw_xmss;
    raw_xmss.sort_by_key(|(pk, message, _)| (*pk, *message));
    raw_xmss.dedup_by(|(a, am, _), (b, bm, _)| (a, am) == (b, bm));
    out.tag("raw_xmss");
    out.n(raw_xmss.len());
    for (pk, m, sig) in &raw_xmss {
        out.bytes(&pk.to_bytes());
        out.bytes(m);
        out.xmss_signature(sig);
    }
    let mut raw_sphincs = raw_sphincs;
    raw_sphincs.sort_by_key(|(pk, message, _)| (*pk, *message));
    raw_sphincs.dedup_by(|(a, am, _), (b, bm, _)| (a, am) == (b, bm));
    out.tag("raw_sphincs");
    out.n(raw_sphincs.len());
    for (pk, m, sig) in &raw_sphincs {
        out.bytes(&pk.to_bytes());
        out.bytes(m);
        out.sphincs_signature(sig);
    }
    out.tag("raw_lean_pcs");
    out.opening_proofs(&raw_lean_pcs);
    out.tag("lean_pcs_merge");
    out.merge(merge);
    // The directly held matrix: its root, its membership challenge and its rows.
    out.tag("da_witness");
    match &direct {
        Some(matrix) => {
            let root = &matrix.commitment();
            out.0.push_str("direct ");
            out.bytes(root);
            out.e(from_scalar(verifier::da::membership_challenge(root)));
            out.n(matrix.n_blobs());
            for row in (0..matrix.n_blobs()).filter_map(|i| matrix.row(i)) {
                out.n(row.len());
                for &w in row {
                    out.e(F192::new(w as u64, (w >> 64) as u64, 0));
                }
            }
        }
        None => out.0.push_str("none "),
    }
    out.tag("batch");
    let rounds = |name: &str| stream(name).map_or(vec![], |e| e[0].clone());
    out.es(&rounds("bc_sumcheck_msgs"));
    out.es(&stream("bc_star_hint").map_or(vec![F192::ZERO], |e| e[0].clone()));

    out.tag("streams");
    out.n(streams.len());
    for (name, entries) in &streams {
        out.tag(&format!("stream {name}"));
        out.n(entries.len());
        for entry in entries {
            out.es(entry);
        }
    }
    out.tag("end\n");

    let dir = std::env::var_os("LEANVM_GUEST_DIFF").expect("LEANVM_GUEST_DIFF names the output directory");
    let dir = std::path::Path::new(&dir);
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(dir.join(format!("{name}.txt")), out.0).unwrap();
    if let Some(exec_dir) = std::env::var_os("LEANVM_GUEST_EXEC") {
        let public_input = statement_digest(&claims, &node.defer);
        export_execution(&std::path::Path::new(&exec_dir).join(name), &streams, public_input, &node.proof);
    }
    (claims, node)
}

type Streams = Vec<(String, Vec<Vec<F192>>)>;

/// Stream `name` of `streams`.
fn stream_mut<'a>(streams: &'a mut Streams, name: &str) -> &'a mut Vec<Vec<F192>> {
    &mut streams.iter_mut().find(|(n, _)| n == name).expect("a hinted stream").1
}

/// The leaf `claims` under `defer`, proved from `streams`, a proof that `verify` must reject while its VM proof
/// verifies: the case `name` of `forgeries`.
fn forged(
    name: &'static str,
    claims: AggregateClaims,
    defer: DeferredBytecodeClaim,
    streams: Streams,
) -> (&'static str, AggregateClaims, AggregateProof) {
    let public_input = statement_digest(&claims, &defer);
    let scalars = public_input.map(|x| to_scalar(&x));
    let (proof, _) = TieredProver::prove(unified_guest(), &Hints(streams).witness(), scalars, LOG_INV_RATE)
        .expect("the forged leaf proves");
    let pi = public_input_bytes(&public_input);
    let verifies = verifier::verify_execution(unified_guest().bytecode(), &pi, &proof).is_ok();
    assert!(verifies, "{name}: the VM proof verifies");
    let proof = AggregateProof { defer, proof };
    assert!(!proof.verify(&claims), "{name}: verify rejects it");
    (name, claims, proof)
}

/// Proofs that `verify` must reject, of the leaf `claims` (at least two leanXMSS claims, each covered by a raw
/// signature) whose node is `node` and whose streams are `streams`. Each VM proof verifies on its statement, so that
/// one check of `verify` alone rejects it: `forged_value`, the deferred value changed (the guest does not check a
/// leaf's, `a_forged_deferred_value_is_rejected`), and `unsorted`, the first two leanXMSS claims swapped in the
/// statement and in the hints (the guest does not check their order).
fn forgeries(
    claims: &AggregateClaims,
    node: &AggregateProof,
    streams: &Streams,
) -> Vec<(&'static str, AggregateClaims, AggregateProof)> {
    let mut value = streams.clone();
    let defer = DeferredBytecodeClaim {
        bytecode_value: node.defer.bytecode_value + F192::ONE,
        ..node.defer.clone()
    };
    stream_mut(&mut value, "leaf_defer")[0] = vec![defer.bytecode_value];
    let mut order = streams.clone();
    stream_mut(&mut order, "claims").swap(0, 1);
    stream_mut(&mut order, "raw_index").swap(0, 1);
    let mut unsorted = claims.clone();
    unsorted.lean_xmss.swap(0, 1);
    vec![
        forged("forged_value", claims.clone(), defer, value),
        forged("unsorted", unsorted, node.defer.clone(), order),
    ]
}

/// One call of `aggregate`: its inputs.
struct Call<'a> {
    children: &'a [(AggregateClaims, AggregateProof)],
    raw_xmss: &'a [(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)],
    raw_sphincs: &'a [(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)],
    raw_lean_pcs: &'a [(LeanPcsClaim, Vec<u8>)],
    merge: Merge<'a>,
    blobs: Option<&'a lean_da::BlobMatrix>,
    only: Option<&'a AggregateClaims>,
    rate: usize,
}

/// `aggregate`'s call as the Lean API's check reads it (`Proofs/lean_vm/cli/AggregateDiff.lean`, format
/// `leanvm-aggregate-diff 5`): the rate, the children (each its claims' and its proof's bytes), the raw signatures as
/// passed (each its key's, message's and signature's bytes), the raw leanPCS statement's claims as passed (each its
/// bytes and its opening proof), the merge (`none`, or `some` and each statement's claim hashes), the blob matrix's
/// rows (each its symbols' little-endian bytes), the output (`all`, or `only` and the requested claims' bytes), then
/// what `aggregate` returned: the claims' and the proof's bytes, or the error's message; last, the claims and proofs
/// that the Rust's `verify` rejected, each its name, its claims' bytes and its proof's bytes (`forgeries`). Written to
/// `<LEANVM_GUEST_DIFF>/api/<case>.txt`.
fn api_case(
    name: &str,
    call: &Call,
    result: Result<(&AggregateClaims, &AggregateProof), AggregateError>,
    rejected: &[(&str, AggregateClaims, AggregateProof)],
) {
    let mut out = Out(format!("leanvm-aggregate-diff 5\ncase {name}"));
    out.tag("rate");
    out.n(call.rate);
    out.tag("children");
    out.n(call.children.len());
    for (claims, proof) in call.children {
        out.bytes(&claims.to_bytes());
        out.bytes(&proof.to_bytes());
    }
    out.tag("raw_xmss");
    out.n(call.raw_xmss.len());
    for (pk, message, sig) in call.raw_xmss {
        out.bytes(&pk.to_bytes());
        out.bytes(message);
        out.bytes(&sig.to_bytes());
    }
    out.tag("raw_sphincs");
    out.n(call.raw_sphincs.len());
    for (pk, message, sig) in call.raw_sphincs {
        out.bytes(&pk.to_bytes());
        out.bytes(message);
        out.bytes(&sig.to_bytes());
    }
    out.tag("raw_lean_pcs");
    out.opening_proofs(call.raw_lean_pcs);
    out.tag("lean_pcs_merge");
    out.merge(call.merge);
    out.tag("blobs");
    let rows: Vec<&lean_da::Codeword> = call
        .blobs
        .map_or(vec![], |m| (0..m.n_blobs()).filter_map(|i| m.row(i)).collect());
    out.n(rows.len());
    for row in rows {
        out.bytes(&row.iter().flat_map(|symbol| symbol.to_le_bytes()).collect::<Vec<u8>>());
    }
    out.tag("output");
    match call.only {
        None => out.0.push_str("all "),
        Some(requested) => {
            out.0.push_str("only ");
            out.bytes(&requested.to_bytes());
        }
    }
    match result {
        Ok((claims, proof)) => {
            out.tag("claims");
            out.bytes(&claims.to_bytes());
            out.tag("proof");
            out.bytes(&proof.to_bytes());
        }
        Err(error) => {
            out.tag("error");
            out.bytes(error.to_string().as_bytes());
        }
    }
    out.tag("rejected");
    out.n(rejected.len());
    for (name, claims, proof) in rejected {
        out.0.push_str(&format!("{name} "));
        out.bytes(&claims.to_bytes());
        out.bytes(&proof.to_bytes());
    }
    out.tag("end\n");
    let dir = std::env::var_os("LEANVM_GUEST_DIFF").expect("LEANVM_GUEST_DIFF names the output directory");
    let dir = std::path::Path::new(&dir).join("api");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(format!("{name}.txt")), out.0).unwrap();
}

/// A call at the rate the cases use.
fn call<'a>(
    children: &'a [(AggregateClaims, AggregateProof)],
    raw_xmss: &'a [(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)],
    raw_sphincs: &'a [(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)],
    blobs: Option<&'a lean_da::BlobMatrix>,
    only: Option<&'a AggregateClaims>,
) -> Call<'a> {
    Call {
        children,
        raw_xmss,
        raw_sphincs,
        raw_lean_pcs: &[],
        merge: None,
        blobs,
        only,
        rate: LOG_INV_RATE,
    }
}

/// A call `aggregate` refuses before proving, and its case (`api_case`).
fn refused(name: &str, call: &Call, expected: AggregateError) {
    let output = call.only.map_or(OutputClaims::All, OutputClaims::Only);
    let result = aggregate(
        call.children,
        call.raw_xmss.to_vec(),
        call.raw_sphincs.to_vec(),
        call.raw_lean_pcs.to_vec(),
        call.merge,
        call.blobs,
        output,
        call.rate,
    );
    let error = result.err().expect("aggregate refuses the call");
    assert_eq!(error, expected, "{name}");
    api_case(name, call, Err(error), &[]);
}

/// The calls `aggregate` refuses before proving, one per check in its order, over the leaves `left` (two claims of each
/// scheme and a DA root) and `right` (no DA root), each failing only its check: a rate out of range, too many children,
/// a requested DA root that is not the blobs' or a child's, a child's or the requested lists unsorted, a node past the
/// size budget (its request not covered either), a requested claim not covered (past a requested DA root that is a
/// child's), nothing to publish (with no input, and with a request for nothing), a leanXMSS signature whose digest is
/// not a codeword, a leanSPHINCS signature that does not verify, and a child whose proof does not read.
fn refusals(
    left: &(AggregateClaims, AggregateProof),
    right: &(AggregateClaims, AggregateProof),
    xmss: &[(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)],
    sphincs: &[(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)],
) {
    use AggregateError::{InvalidChild, InvalidInput, InvalidSignature, ProvingFailed};
    let none = AggregateClaims::default();
    let reversed = |claims: &AggregateClaims| {
        let mut claims = claims.clone();
        claims.lean_xmss.reverse();
        claims
    };
    // The VM proof's bytes dropped: it does not read.
    let unread = (
        left.0.clone(),
        AggregateProof {
            defer: left.1.defer.clone(),
            proof: vec![],
        },
    );
    let matrix = lean_da::BlobMatrix::build(&blob(2)).unwrap();
    let one = [left.clone()];

    refused(
        "rate",
        &Call {
            rate: MAX_LOG_INV_RATE + 1,
            ..call(&one, &[], &[], None, None)
        },
        InvalidInput("log_inv_rate out of range"),
    );
    let many = vec![unread.clone(); MAX_RECURSIONS + 1];
    refused(
        "recursions",
        &call(&many, &[], &[], None, None),
        InvalidInput("more than MAX_RECURSIONS children"),
    );
    refused(
        "blob_root",
        &call(&[], &xmss[..1], &[], Some(&matrix), Some(&none)),
        InvalidInput("a node with blobs publishes their root"),
    );
    let elsewhere = AggregateClaims {
        da_commitment: Some([7; 32]),
        ..none.clone()
    };
    refused(
        "da_root",
        &call(std::slice::from_ref(right), &[], &[], None, Some(&elsewhere)),
        InvalidInput("the requested DA root is not a child's"),
    );
    let unsorted_child = [(reversed(&left.0), left.1.clone())];
    refused(
        "child_unsorted",
        &call(&unsorted_child, &[], &[], None, None),
        InvalidChild,
    );
    let unsorted = reversed(&left.0);
    refused(
        "only_unsorted",
        &call(&one, &[], &[], None, Some(&unsorted)),
        InvalidInput("the requested claim lists are not strictly sorted"),
    );
    let uncovered = AggregateClaims {
        lean_xmss: right.0.lean_xmss.clone(),
        ..left.0.clone()
    };
    let heavy = vec![unread.clone(); 25];
    refused(
        "budget",
        &call(&heavy, &[], &[], None, Some(&uncovered)),
        InvalidInput("the node exceeds the size budget"),
    );
    refused(
        "uncovered",
        &call(&one, &[], &[], None, Some(&uncovered)),
        InvalidInput("a requested claim is not covered by the inputs"),
    );
    refused(
        "nothing",
        &call(&[], &[], &[], None, None),
        InvalidInput("nothing to publish"),
    );
    refused(
        "only_nothing",
        &call(std::slice::from_ref(right), &[], &[], None, Some(&none)),
        InvalidInput("nothing to publish"),
    );
    // The carried value changed: it is no longer the bytecode's at the carried point.
    let mut defer = left.1.defer.clone();
    defer.bytecode_value = defer.bytecode_value + F192::new(1, 0, 0);
    let revalued = (left.0.clone(), AggregateProof { defer, proof: left.1.proof.clone() });
    refused(
        "child_value",
        &call(std::slice::from_ref(&revalued), &[], &[], None, None),
        InvalidChild,
    );
    // The randomizer's first byte changed until the message digest is no codeword.
    let (pk, message, sig) = &xmss[0];
    let bad_xmss = (1..=u8::MAX)
        .map(|flip| {
            let mut bytes = sig.to_bytes();
            bytes[size_of::<lean_xmss::LeafIndex>()] ^= flip;
            LeanXmssSignature::from_bytes(&bytes)
        })
        .find(|sig| {
            use lean_xmss::internals::{codeword, message_digest, pk_public_param, pk_root, sig_randomizer};
            let digest = message_digest(
                sig_randomizer(sig),
                pk_public_param(pk),
                pk_root(pk),
                sig.leaf_index(),
                message,
            );
            codeword(&digest).is_none()
        })
        .expect("a randomizer whose digest is no codeword");
    refused(
        "xmss_signature",
        &call(&[], &[(*pk, *message, bad_xmss)], &[], None, None),
        InvalidSignature,
    );
    // The last sibling changed: the digest stays a codeword, and the path misses the root.
    let mut bytes = sig.to_bytes();
    *bytes.last_mut().unwrap() ^= 1;
    refused(
        "xmss_path",
        &call(&[], &[(*pk, *message, LeanXmssSignature::from_bytes(&bytes))], &[], None, None),
        InvalidSignature,
    );
    // The top layer's last sibling changed: the path misses the root.
    let (pk, message, sig) = &sphincs[0];
    let mut bytes = sig.to_bytes();
    *bytes.last_mut().unwrap() ^= 1;
    let bad_sphincs = LeanSphincsSignature::from_bytes(&bytes);
    refused(
        "sphincs_signature",
        &call(&[], &[], &[(*pk, *message, bad_sphincs)], None, None),
        InvalidSignature,
    );
    refused(
        "child_unread",
        &call(std::slice::from_ref(&unread), &[], &[], None, None),
        ProvingFailed,
    );
}

/// The node's run as `scripts/export-prover-traces-rust.sh` writes a case, for `lake exe leanvm-execute`:
/// the guest's bytecode, the public input, the advice (the installed streams) and the Rust interpreter's
/// execution; and the node's proof, which makes the case a verifier fixture too.
fn export_execution(
    dir: &std::path::Path,
    streams: &[(String, Vec<Vec<F192>>)],
    public_input: [F192; 2],
    proof: &[u8],
) {
    let program = unified_guest();
    let exec = lean_vm_core::cpu::execute(program, streams, public_input).expect("the node executes");
    std::fs::create_dir_all(dir).unwrap();
    let table: Vec<u8> = program.stacked_bytecode().iter().flat_map(|w| w.to_le_bytes()).collect();
    std::fs::write(dir.join("bytecode.bin"), table).unwrap();
    std::fs::write(dir.join("public_input.bin"), public_input_bytes(&public_input)).unwrap();
    std::fs::write(dir.join("proof.bin"), proof).unwrap();
    let scalar_streams: Vec<(String, Vec<Vec<E>>)> = (streams.iter())
        .map(|(name, entries)| (name.clone(), entries.iter().map(|e| e.iter().map(to_scalar).collect()).collect()))
        .collect();
    std::fs::write(dir.join("advice.txt"), program.export_hints(&scalar_streams)).unwrap();
    let memory: Vec<u8> = (0..exec.mem.len())
        .map(|i| exec.mem.word(i))
        .flat_map(|w| [w.c0, w.c1, w.c2])
        .flat_map(u64::to_le_bytes)
        .collect();
    std::fs::write(dir.join("memory.bin"), memory).unwrap();
    let log_mem = exec.mem.len().trailing_zeros();
    std::fs::write(dir.join("trace.txt"), format!("{log_mem} {} {LOG_INV_RATE}\n", exec.cycles)).unwrap();
}

const LOG_INV_RATE: usize = lean_vm_core::pcs::TEST_LOG_INV_RATE;

/// The guest's log size.
fn kbc() -> usize {
    unified_guest().prog.len().trailing_zeros() as usize
}

fn blob(seed: u64) -> Vec<lean_da::Blob> {
    let mut rng = StdRng::seed_from_u64(seed);
    let symbols: Vec<u128> = (0..BLOB_SYMBOLS).map(|_| rng.random()).collect();
    symbols.as_chunks().0.to_vec()
}

/// Whether the proof samples a position twice at a level: the guest then opens it again, tied to the path before it
/// at the same position (`pathTie`).
fn repeats_a_position((claims, proof): &(AggregateClaims, AggregateProof)) -> bool {
    let pi = statement_digest(claims, &proof.defer);
    let summary = verifier::replay_unchecked(unified_guest().bytecode(), &public_input_bytes(&pi), &proof.proof)
        .expect("the child replays");
    summary.read.openings.iter().any(|paths| {
        let mut positions: Vec<u64> = paths.iter().map(|path| path.leaf_index).collect();
        positions.sort_unstable();
        positions.windows(2).any(|pair| pair[0] == pair[1])
    })
}

/// Two leaves, one of both schemes with two blobs (the DA hints blob by blob), one whose leanXMSS list is longer than a group of its digest
/// (`CLAIM_GROUP` claims), and a node over them with a blob and raw signatures, one of a claim both leaves make: the
/// leaves overlap in a claim of each scheme, so every coverage region of the node has duplicate slots, and its claims
/// are held directly and through each child. A node over the first leaf publishing only some of its claims
/// (`OutputClaims::Only`). Then a node over the same leaves the other way round, with no blob and no raw signature: it
/// publishes its second child's DA digest (`da_pick` a child's slot, not the first). The first leaf's API case holds
/// the proofs `verify` must reject (`forgeries`).
fn cases() {
    let wide = CLAIM_GROUP + 3;
    let xmss = get_signers(wide + 2);
    let sphincs = get_lean_sphincs_signers(3);
    let blobs = [blob(1), blob(3)].concat();
    let left = export("left", vec![], xmss[..2].to_vec(), sphincs[..2].to_vec(), vec![], None, &blobs, None, true);
    let (xmss_right, sphincs_right) = (xmss[1..wide + 1].to_vec(), sphincs[1..].to_vec());
    let right = export("right", vec![], xmss_right, sphincs_right, vec![], None, &[], None, false);
    let raw = vec![xmss[1].clone(), xmss[wide + 1].clone()];
    export("node", vec![left.clone(), right.clone()], raw, vec![], vec![], None, &blob(2), None, false);
    // A node publishing only some of what its child covers: one leanXMSS claim fewer, and no DA root.
    let only = AggregateClaims {
        lean_xmss: left.0.lean_xmss[1..].to_vec(),
        lean_sphincs: left.0.lean_sphincs.clone(),
        lean_pcs: vec![],
        da_commitment: None,
    };
    export("only", vec![left.clone()], vec![], vec![], vec![], None, &[], Some(&only), false);
    refusals(&left, &right, &xmss, &sphincs);
    export("pass", vec![right, left], vec![], vec![], vec![], None, &[], None, false);
}

/// A node over the first leaf of up to 16 leanXMSS signatures whose proof samples a position twice: its hints hold a
/// same-position tie (`pathTie`).
fn repeat() {
    let xmss = get_signers(16);
    let leaf = (1..=xmss.len())
        .map(|n| {
            aggregate(&[], xmss[..n].to_vec(), vec![], vec![], None, None, OutputClaims::All, LOG_INV_RATE)
                .expect("the leaf aggregates")
        })
        .map(|(claims, proof, _)| (claims, proof))
        .find(repeats_a_position)
        .expect("a leaf samples a position twice");
    export("repeat", vec![leaf], vec![], vec![], vec![], None, &[], None, false);
}

/// A leaf over one leanXMSS signature and a raw leanPCS statement of several claims with one repeated. Then a node over
/// that leaf and a raw statement of one claim, publishing both statements. Then a node over that node twice, publishing
/// only the leaf's statement (`OutputClaims::Only`), so the children's carried statements are duplicates and one of
/// each is dropped. Then a node over the node of two statements that merges them, a merge of an entry of a child's list
/// walked by index, and the merges `aggregate` refuses: of a statement no child has, and of more than 255 claims. Then
/// the calls `aggregate` refuses for a raw statement or a statement list, over the node of two statements.
///
/// The claims are of `2^16` words, the smallest size, and of `2^22`, whose opening proof has what the smallest lacks:
/// levels between the first and the last, a grind in a later level's rounds, paths of two windows, and cap nodes that
/// no query reaches.
fn lean_pcs() {
    let xmss = get_signers(1);
    let (a, b) = (opening_proof(16, 1), opening_proof(22, 2));
    let one = vec![a.clone()];
    let several = vec![b.clone(), a.clone(), a.clone()];
    let mut bad = a.clone();
    *bad.1.last_mut().unwrap() ^= 1;
    let leaf = export("lean_pcs", vec![], xmss.clone(), vec![], several.clone(), None, &[], None, false);
    let node = export("lean_pcs_node", vec![leaf], vec![], vec![], one, None, &[], None, false);
    let only = AggregateClaims {
        lean_pcs: vec![statement_of(&several)],
        ..AggregateClaims::default()
    };
    export("lean_pcs_pair", vec![node.clone(), node.clone()], vec![], vec![], vec![], None, &[], Some(&only), false);
    // The node's two statements merged, the first of three claims, the second of one, and refused merges.
    let hashes = |opening_proofs: &OpeningProofs| -> Vec<ClaimHash> {
        opening_proofs.iter().map(|(claim, _)| lean_pcs::claim_hash(claim)).collect()
    };
    let (first, second) = (hashes(&several), hashes(&vec![a.clone()]));
    let merge = Some((first.as_slice(), second.as_slice()));
    export("lean_pcs_merge", vec![node.clone()], vec![], vec![], vec![], merge, &[], None, false);
    // A merge of an entry of a list walked by index: under a parent of a leaf of the smaller statement and a node
    // publishing both, the node's first entry takes a duplicate slot after its second's declared one.
    let [p, q] = [vec![a.clone()], vec![opening_proof(16, 3)]];
    let (small, big) = if statement_of(&p) < statement_of(&q) { (p, q) } else { (q, p) };
    let small_leaf = export("lean_pcs_small", vec![], vec![], vec![], small.clone(), None, &[], None, false);
    let both = export("lean_pcs_both", vec![small_leaf.clone()], vec![], vec![], big.clone(), None, &[], None, false);
    let (small, big) = (hashes(&small), hashes(&big));
    let merge = Some((big.as_slice(), small.as_slice()));
    export("lean_pcs_merge_by_index", vec![small_leaf, both], vec![], vec![], vec![], merge, &[], None, false);
    use AggregateError::InvalidInput;
    refused(
        "lean_pcs_merge_not_a_child",
        &Call {
            merge: Some((&first[1..], second.as_slice())),
            ..call(std::slice::from_ref(&node), &[], &[], None, None)
        },
        InvalidInput("a merged leanPCS statement is not a child's"),
    );
    let most = vec![second[0]; 253];
    refused(
        "lean_pcs_merge_counts",
        &Call {
            merge: Some((first.as_slice(), most.as_slice())),
            ..call(std::slice::from_ref(&node), &[], &[], None, None)
        },
        InvalidInput("a merge takes two leanPCS statements of at most 255 claims together"),
    );
    lean_pcs_refusals(&node, &xmss, &a, &bad);
}

/// The calls `aggregate` refuses before proving for their leanPCS statements: a raw statement of 17 claims, a child's
/// or the requested list unsorted, a node past the size budget by its opening proofs, a requested statement not
/// covered, a rejected opening proof after an accepted one, the same with a child whose proof does not read, and, a
/// rejected signature being checked first, both. The opening proofs of a call refused before they are verified are one
/// byte.
fn lean_pcs_refusals(
    node: &(AggregateClaims, AggregateProof),
    xmss: &[(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)],
    good: &(LeanPcsClaim, Vec<u8>),
    bad: &(LeanPcsClaim, Vec<u8>),
) {
    use AggregateError::{InvalidChild, InvalidInput, InvalidOpeningProof, InvalidSignature};
    let claim = (good.0.clone(), vec![0]);
    refused(
        "lean_pcs_seventeen",
        &Call {
            raw_lean_pcs: &vec![claim.clone(); 17],
            ..call(&[], &[], &[], None, None)
        },
        InvalidInput("a raw leanPCS statement takes at most 16 claims"),
    );
    // 16 opening proofs fill the budget, and a signature weighs past it.
    refused(
        "lean_pcs_budget",
        &Call {
            raw_lean_pcs: &vec![claim; 16],
            ..call(&[], xmss, &[], None, None)
        },
        InvalidInput("the node exceeds the size budget"),
    );
    let reversed = |claims: &AggregateClaims| {
        let mut claims = claims.clone();
        claims.lean_pcs.reverse();
        claims
    };
    let unsorted_child = [(reversed(&node.0), node.1.clone())];
    refused("lean_pcs_child_unsorted", &call(&unsorted_child, &[], &[], None, None), InvalidChild);
    let one = std::slice::from_ref(node);
    let unsorted = reversed(&node.0);
    refused(
        "lean_pcs_only_unsorted",
        &call(one, &[], &[], None, Some(&unsorted)),
        InvalidInput("the requested claim lists are not strictly sorted"),
    );
    let uncovered = AggregateClaims {
        lean_pcs: vec![[0; 40]],
        ..AggregateClaims::default()
    };
    refused(
        "lean_pcs_uncovered",
        &call(one, &[], &[], None, Some(&uncovered)),
        InvalidInput("a requested claim is not covered by the inputs"),
    );
    let rejected = [good.clone(), bad.clone()];
    refused(
        "lean_pcs_opening_proof",
        &Call {
            raw_lean_pcs: &rejected,
            ..call(&[], &[], &[], None, None)
        },
        InvalidOpeningProof,
    );
    let mut unread = node.clone();
    unread.1.proof.clear();
    refused(
        "lean_pcs_opening_proof_and_child",
        &Call {
            raw_lean_pcs: &rejected,
            ..call(std::slice::from_ref(&unread), &[], &[], None, None)
        },
        InvalidOpeningProof,
    );
    let (pk, message, sig) = &xmss[0];
    let mut bytes = sig.to_bytes();
    *bytes.last_mut().unwrap() ^= 1;
    let bad_xmss = [(*pk, *message, LeanXmssSignature::from_bytes(&bytes))];
    refused(
        "lean_pcs_opening_proof_and_signature",
        &Call {
            raw_lean_pcs: &rejected,
            ..call(&[], &bad_xmss, &[], None, None)
        },
        InvalidSignature,
    );
}

/// The smallest case: a leaf of one leanXMSS signature.
fn leaf() {
    export("leaf", vec![], get_signers(1), vec![], vec![], None, &[], None, false);
}

/// Every case: the leaf, the repeat and the leanPCS ones apart, at once, each on its own thread (the `FORGE` hook is
/// the thread's).
pub fn run() {
    TieredProver::init();
    std::thread::scope(|s| {
        s.spawn(leaf);
        s.spawn(repeat);
        s.spawn(lean_pcs);
        cases();
    });
}
