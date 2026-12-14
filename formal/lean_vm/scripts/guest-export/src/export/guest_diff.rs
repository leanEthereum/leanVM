//! Real aggregations for the Lean differential check of the guest (`lean_vm/cli/GuestDiff.lean`): per case,
//! the node's statement, its IV and witness (`LeanVM.Node.NodeWitness`: every child's statement, fresh claim and
//! raw proof, the raw signatures with their claims, the batching's hints), the streams `aggregate` installed, the public input and the
//! run's memory size, as whitespace-separated tokens. Ported from the BLAKE2s-era `guest_diff`: Flock's claims are
//! gone (a deferred and a fresh claim are a point and a value), and the installed streams are read through
//! `aggregation/hints.rs`'s test-only `FORGE` hook (compiled into this crate's overlay, `build.rs`), which hands this
//! module the node's `Hints` before they are installed. `LEANVM_GUEST_DIFF=<dir> guest-export --guest-diff` writes
//! `<dir>/<case>.txt` ([`run`]).
//!
//! The leaf and node also carry a replacement stream entry and the Rust executor's rejection pc. `guest-run`
//! applies each replacement to the captured streams and checks the Lean executor's rejection.
//!
//! The tokens: a field element is its three limbs in hex, a `K` word one hex token, a byte string one hex token, a
//! list its length then its items; a section starts with its name, which the reader checks.

use super::*;
use crate::aggregation::signers_cache::{get_lean_sphincs_signers, get_signers};
use isa::Prover;
use lean_da::BLOB_SYMBOLS;
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::StableProver;
use lean_vm_core::cpu::{Fault, execute, from_scalar, public_input_bytes, to_scalar};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F192;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use std::fmt::Write as _;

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

/// Runs one corrupt entry through the same executor that `StableProver` uses.
fn export_rejection(out: &mut Out, case: &str, hints: &mut Hints, public_input: [F192; 2]) {
    let (stream, kind) = match case {
        "leaf" => ("wots_chain", "entry_length"),
        "node" => ("bc_star_hint", "constraint"),
        _ => {
            out.tag("rejections 0");
            return;
        }
    };
    let stream_index = hints.0.iter().position(|(name, _)| name == stream).expect(stream);
    let index = 0;
    let entry = &mut hints.0[stream_index].1[index];
    let mut replacement = entry.clone();
    let len = entry.len();
    if kind == "entry_length" {
        replacement.pop().expect("one or more WOTS chain words");
    } else {
        replacement[0] += F192::ONE;
    }
    std::mem::swap(entry, &mut replacement);
    let result = execute(unified_guest(), &hints.0, public_input);
    std::mem::swap(&mut hints.0[stream_index].1[index], &mut replacement);
    let Err(error) = result else {
        panic!("{case}/{stream}: Rust accepted the corrupt stream entry");
    };
    let matches = match (kind, &error.fault) {
        ("entry_length", Fault::Witness(message)) => {
            let actual = replacement.len();
            *message == format!("witness `{stream}` entry {index} holds {actual} values, the destination {len}")
        }
        ("constraint", Fault::Conflict { hint: None, .. }) => {
            let line = GUEST_SOURCE
                .lines()
                .position(|line| line.trim() == "assert bc_running == bytecode_star * bc_wsum[n_children_g]")
                .expect("the bytecode batching assertion")
                + 1;
            error.site == format!("aggregate_claims (line {line})")
        }
        _ => false,
    };
    assert!(matches, "{case}/{stream}: expected {kind}, got {error}");
    eprintln!("{case}/{stream}: Rust rejected ({kind}): {error}");
    out.tag("rejections 1");
    out.tag(&format!("reject {stream} {index} {kind} {}", error.pc));
    out.es(&replacement);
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
        self.tag("da");
        self.bytes(&verifier::da::digest(claims.da_commitment));
        self.deferred(defer);
    }

    /// The leaf index, the randomizer, the chain values and the path: read off the signature's bytes
    /// (`to_bytes`, in that order), the crate keeping its fields private.
    fn xmss_signature(&mut self, sig: &LeanXmssSignature) {
        use lean_xmss::internals::{N, RANDOMIZER_LEN, V};
        use lean_xmss::{LOG_LIFETIME, LeafIndex};
        const LEAF_INDEX_SIZE: usize = size_of::<LeafIndex>();
        let bytes = sig.to_bytes();
        let mut at = Cursor(&bytes[..]);
        self.n(sig.leaf_index() as usize);
        at.take(LEAF_INDEX_SIZE);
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

/// Aggregate, and write the case: the statement, the witness, the installed streams.
fn export(
    name: &str,
    children: Vec<(AggregateClaims, AggregateProof)>,
    raw_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    raw_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    blobs: &[lean_da::Blob],
) -> (AggregateClaims, AggregateProof) {
    let direct =
        (!blobs.is_empty()).then(|| lean_da::BlobMatrix::build(blobs).expect("1 to DA_MAX_ROWS blobs"));
    capture_next();
    let (claims, node, _) = aggregate::<StableProver>(
        &children,
        raw_xmss.clone(),
        raw_sphincs.clone(),
        direct.as_ref(),
        OutputClaims::All,
        LOG_INV_RATE,
    )
    .expect("node aggregates");
    assert!(node.verify(&claims), "node verifies");
    let mut hints = Hints(INSTALLED.with(|i| i.take()));
    let streams = &hints.0;
    let stream = |name: &str| streams.iter().find(|(n, _)| n == name).map(|(_, e)| e.as_slice());

    let mut out = Out(format!("leanvm-guest-diff 6\ncase {name}"));
    out.tag("iv");
    let iv = fiat_shamir_iv_scalars();
    out.bytes(&cell_bytes(iv));
    out.tag("log_memory");
    out.n(u64::from_le_bytes(node.proof[..8].try_into().unwrap()) as usize);
    out.tag("public_input");
    let public_input = statement_digest(&claims, &node.defer);
    out.es(&public_input);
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
    for (name, entries) in streams {
        out.tag(&format!("stream {name}"));
        out.n(entries.len());
        for entry in entries {
            out.es(entry);
        }
    }
    export_rejection(&mut out, name, &mut hints, public_input);
    out.tag("end\n");

    let dir = std::env::var_os("LEANVM_GUEST_DIFF").expect("LEANVM_GUEST_DIFF names the output directory");
    let dir = std::path::Path::new(&dir);
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(dir.join(format!("{name}.txt")), out.0).unwrap();
    if let Some(exec_dir) = std::env::var_os("LEANVM_GUEST_EXEC") {
        export_execution(&std::path::Path::new(&exec_dir).join(name), &hints.0, public_input);
    }
    (claims, node)
}

/// The node's run as `scripts/export-prover-traces-rust.sh` writes a case, for `lake exe leanvm-execute`:
/// the guest's bytecode, the public input, the advice (the installed streams) and the Rust interpreter's
/// execution.
fn export_execution(dir: &std::path::Path, streams: &[(String, Vec<Vec<F192>>)], public_input: [F192; 2]) {
    let program = unified_guest();
    let exec = execute(program, streams, public_input).expect("the node executes");
    std::fs::create_dir_all(dir).unwrap();
    let table: Vec<u8> = program.stacked_bytecode().iter().flat_map(|w| w.to_le_bytes()).collect();
    std::fs::write(dir.join("bytecode.bin"), table).unwrap();
    std::fs::write(dir.join("public_input.bin"), public_input_bytes(&public_input)).unwrap();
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

/// Two leaves, one of both schemes with two blobs (the DA hints blob by blob), one whose leanXMSS list is longer than a group of its digest
/// (`CLAIM_GROUP` claims), and a node over them with a blob and raw signatures, one of a claim both leaves make: the
/// leaves overlap in a claim of each scheme, so every coverage region of the node has duplicate slots, and its claims
/// are held directly and through each child. Then a node over the same leaves the other way round, with no blob and no
/// raw signature: it publishes its second child's DA digest (`da_pick` a child's slot, not the first).
fn cases() {
    let wide = CLAIM_GROUP + 3;
    let xmss = get_signers::<StableProver>(wide + 2);
    let sphincs = get_lean_sphincs_signers::<StableProver>(3);
    let blobs = [blob(1), blob(3)].concat();
    let left = export("left", vec![], xmss[..2].to_vec(), sphincs[..2].to_vec(), &blobs);
    let right = export("right", vec![], xmss[1..wide + 1].to_vec(), sphincs[1..].to_vec(), &[]);
    let raw = vec![xmss[1].clone(), xmss[wide + 1].clone()];
    export("node", vec![left.clone(), right.clone()], raw, vec![], &blob(2));
    export("pass", vec![right, left], vec![], vec![], &[]);
}

/// The smallest case: a leaf of one leanXMSS signature.
fn leaf() {
    export("leaf", vec![], get_signers::<StableProver>(1), vec![], &[]);
}

/// Every case: the leaf apart, at once, each on its own thread (the `FORGE` hook is the thread's).
pub fn run() {
    StableProver::init();
    std::thread::scope(|s| {
        s.spawn(leaf);
        cases();
    });
}
