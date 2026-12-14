use super::cells::{cell_bytes, count, symbol};
use super::child::{QUERY_WINDOW_BITS, merkle_cap_depth, whir_levels};
use super::deferred::{DeferredBytecodeClaim, bytecode_sums, bytecode_vars};
use super::error::AggregateError;
use super::guest::{GUEST_SOURCE, compile_guest, unified_guest};
use super::hints::{
    DIGIT_GROUP, FORGE, Forgery, Hints, LX_WINDOW, REFUSAL, SubHints, chain_starts, digit_hints, key_grid,
    lean_sphincs_hints, lean_sphincs_hints_at, lean_xmss_hints, lean_xmss_q, randomizer_hint, sibling_cells,
    value_cells,
};
use super::placeholders::placeholder_map;
use super::proof::{AggregateProof, decode, encode};
use super::statement::{
    BIG_GROUPS, CLAIM_CELLS, CLAIM_GROUP, CLAIM_INPUT, claim_list_digest, frame_cells, lean_sphincs_cells_hint,
    lean_sphincs_claim_cells, lean_sphincs_claim_hint, lean_sphincs_claim_input, lean_sphincs_raw_cells,
    lean_xmss_cells_hint, lean_xmss_claim_cells, lean_xmss_claim_hint, lean_xmss_claim_input, lean_xmss_frame_cell,
    lean_xmss_raw_cells, list_split, statement_digest,
};
use super::*;
use fiat_shamir_prover::merkle::{hash_to_scalars, hash_words};
use isa::Program;
use isa::Prover;
use keccak256::{hash, hash_pair};
use lean_da::{BLOB_SYMBOLS, CELL_SYMBOLS, CELLS_PER_ROW, Codeword, DA_MAX_ROWS, Hash};
use lean_sphincs::LeanSphincsSignature;
use lean_vm_core::StableProver;
use lean_vm_core::cpu::{Fault, execute, from_scalar, layout_of, public_input_bytes, to_scalar};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F192;
use rand::SeedableRng;
use rand::rngs::StdRng;
use zkdsl_compiler::{compile, parse_with_replacements};

use crate::signers_cache::{
    LeanSphincsSigner, LeanXmssSigner, get_lean_sphincs_signers, get_signers, get_signers_for, message, message_for,
};

/// A second cached message, sorting after [`message`]; signer `i` holds the same
/// pubkey under both, at another leaf index.
const MESSAGE_B: u32 = 2;
const SMALL_LEAF_SIZE: usize = 6;

/// An aggregate's claims and proof.
type Node = (AggregateClaims, AggregateProof);

/// [`aggregate`](super::aggregate) on the stable prover at the test rate, without the statistics.
fn aggregate(
    children: &[Node],
    raw_lean_xmss: Vec<LeanXmssSigner>,
    raw_lean_sphincs: Vec<LeanSphincsSigner>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
) -> Result<Node, AggregateError> {
    StableProver::init();
    let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
    super::aggregate::<StableProver>(children, raw_lean_xmss, raw_lean_sphincs, blobs, output, rate)
        .map(|(claims, proof, _)| (claims, proof))
}

/// A node publishing every claim it covers, which must aggregate and verify.
fn prove(children: &[Node], raw_lean_xmss: &[LeanXmssSigner], raw_lean_sphincs: &[LeanSphincsSigner]) -> Node {
    let node = aggregate(
        children,
        raw_lean_xmss.to_vec(),
        raw_lean_sphincs.to_vec(),
        None,
        OutputClaims::All,
    )
    .expect("aggregates");
    assert!(node.1.verify(&node.0), "verifies");
    node
}

/// The blobs' matrix, `None` for no blobs.
fn matrix(blobs: &[lean_da::Blob]) -> Option<lean_da::BlobMatrix> {
    (!blobs.is_empty()).then(|| lean_da::BlobMatrix::build(blobs).unwrap())
}

fn da_rows(n_rows: usize, seed: u64) -> Vec<lean_da::Blob> {
    let mut rng = StdRng::seed_from_u64(seed);
    let symbols: Vec<u128> = (0..n_rows * BLOB_SYMBOLS)
        .map(|_| rand::Rng::random(&mut rng))
        .collect();
    symbols.as_chunks().0.to_vec()
}

/// This aggregated once `forgery` edits the node's hints.
fn aggregate_forged(
    forgery: Forgery,
    children: &[Node],
    raw: Vec<LeanXmssSigner>,
    sphincs: Vec<LeanSphincsSigner>,
    blobs: &[lean_da::Blob],
) -> Result<Node, AggregateError> {
    FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
    aggregate(children, raw, sphincs, matrix(blobs).as_ref(), OutputClaims::All)
}

/// Why the guest's run refused the node `result` failed to make: an `assert`, a write-once store, an address or a jump
/// failed, not only a read of a cell nothing wrote, whose value a prover would choose.
fn refusal(result: Result<Node, AggregateError>, what: &str) -> String {
    assert!(
        result.err() == Some(AggregateError::ProvingFailed),
        "{what}: the guest refuses"
    );
    let refusal = REFUSAL
        .with(|refusal| refusal.borrow_mut().take())
        .expect("the prover's refusal");
    assert!(
        !refusal.contains("before anything wrote them"),
        "{what}: a check refuses: {refusal}"
    );
    refusal
}

/// Aggregating this fails in the guest's run once `forgery` edits the node's hints, at a check ([`refusal`]).
fn assert_forgery_rejected(
    forgery: Forgery,
    children: &[Node],
    raw: Vec<LeanXmssSigner>,
    sphincs: Vec<LeanSphincsSigner>,
    blobs: &[lean_da::Blob],
) {
    refusal(
        aggregate_forged(forgery, children, raw, sphincs, blobs),
        "a forged hint",
    );
}

/// The guest's line that is `check`, trimmed.
fn guest_line(check: &str) -> usize {
    let mut lines = GUEST_SOURCE
        .lines()
        .enumerate()
        .filter(|(_, line)| line.trim() == check);
    let (index, _) = lines.next().expect("the check");
    assert!(lines.next().is_none(), "one line is `{check}`");
    index + 1
}

/// Whether the guest's run failed at `check`, in `function` or a specialization of it.
fn refused_at(refused: &str, function: &str, check: &str) -> bool {
    let at = refused.split(" (in ").last().unwrap_or_default();
    at.contains(function) && at.contains(&format!("(line {})", guest_line(check)))
}

fn assert_refused_at(refused: &str, function: &str, check: &str) {
    assert!(
        refused_at(refused, function, check),
        "refused in {function} at `{check}`: {refused}"
    );
}

/// What the replay of a child's proof reads.
fn replay((claims, proof): &Node) -> verifier::Summary {
    let public_input = public_input_bytes(&statement_digest(claims, &proof.defer));
    verifier::replay_unchecked(unified_guest().bytecode(), &public_input, &proof.proof).unwrap()
}

/// What a child's proof opens, a level at a time: each query's position, and the depth of the paths the guest walks.
fn opened_levels(node: &Node) -> Vec<(Vec<u64>, usize)> {
    let summary = replay(node);
    let level = |paths: &Vec<verifier::MerklePath>| {
        let depth = paths[0].siblings.len();
        let positions = paths.iter().map(|path| path.leaf_index).collect();
        (positions, depth - merkle_cap_depth(paths.len(), depth))
    };
    summary.read.openings.iter().map(level).collect()
}

/// The positions a level opens: the distinct ones, in increasing order.
fn distinct(positions: &[u64]) -> Vec<u64> {
    let mut distinct = positions.to_vec();
    distinct.sort_unstable();
    distinct.dedup();
    distinct
}

/// The guest's helpers under a `main` of their own, compiled at the bytecode size `2^kbc`.
fn guest_snippet(main: &str, kbc: usize) -> Program {
    let (helpers, _) = GUEST_SOURCE.split_once("\ndef main():").unwrap();
    let source = format!("{helpers}\ndef main():\n{main}");
    Program::from(compile(
        &parse_with_replacements(&source, &placeholder_map(kbc)).unwrap(),
    ))
}

#[test]
fn the_wire_layout_is_pinned() {
    let le = u64::to_le_bytes;
    let defer = DeferredBytecodeClaim {
        bytecode_point: vec![F192::new(1, 2, 7), F192::new(4, 5, 8)],
        bytecode_value: F192::new(6, 3, 9),
    };
    let proof = vec![9, 8, 7];
    let bytes = encode(&defer, &proof);
    let words = [1, 2, 7, 4, 5, 8, 6, 3, 9].map(le);
    assert_eq!(bytes, [words.as_flattened(), &proof].concat());
    assert_eq!(decode(&bytes, 2), Some((defer, &proof[..])));
    assert_eq!(decode(&bytes[..71], 2), None, "shorter than the claim");
}

/// The guest compiles to one program, always.
///
/// `unified_guest` finds a fixed point by compiling repeatedly and comparing
/// the result's log size, so a compiler that read a hash seed would not just
/// produce two incompatible transcripts, it could fail to converge at all.
/// The small programs in `zkdsl_compiler`'s `determinism` suite pin the
/// digests; this pins the one program large enough to hit every path that
/// walks a map. A fixed `kbc` is enough: reproducibility does not depend on
/// the size being the fixed point.
#[test]
fn guest_compiles_reproducibly() {
    let (one, two) = (compile_guest(20), compile_guest(20));
    assert_eq!(
        format!("{:?}", one.prog),
        format!("{:?}", two.prog),
        "two compilations of the guest produced different bytecode, \
             so the compiler is reading a hash seed"
    );
}

/// Changing the guest must bump [`PROTOCOL_VERSION`].
#[test]
fn protocol_version_pins_the_guest() {
    let iv: String = unified_guest()
        .bytecode()
        .fiat_shamir_iv()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    assert_eq!(
        (PROTOCOL_VERSION, iv.as_str()),
        (9, "ded5960f265a390c7f4d0e6701956bb8024175350b37184ffdc849de7a975875"),
        "the guest changed: bump PROTOCOL_VERSION"
    );
}

/// The entries of a signature's witness stream `name`, in order.
fn stream_entries(hints: &[(&str, Vec<F192>)], name: &str) -> Vec<Vec<F192>> {
    hints
        .iter()
        .filter(|(n, _)| *n == name)
        .map(|(_, e)| e.clone())
        .collect()
}

/// The bottom layer's first chain the guest walks, off its digits (`sp_digits` entry 0): a chain at its last digit is its
/// own end, its start in `wots_chain` entry 0 unread.
fn first_walked_sp_chain(hints: &mut Hints) -> usize {
    let digits = hints.entry_mut("sp_digits", 0);
    (digits.iter())
        .position(|&d| usize::from(byte(d)) < lean_sphincs::internals::CHAIN_LEN - 1)
        .expect("a walked chain")
}

/// The byte a hint holds in the exponent.
fn byte(e: F192) -> u8 {
    (0..=u8::MAX)
        .find(|&v| count(v.into()) == e)
        .expect("a byte in the exponent")
}

/// The claim cells a raw signature's claim hint holds: its first eight, the third less the 16-bit piece at 15.
fn hinted_claim_cells(hint: &[F192]) -> Vec<F192> {
    let mut cells = hint[..CLAIM_INPUT].to_vec();
    cells[2] += hint[15];
    cells
}

/// `P` as a claim's first two cells hold it, `EP0 = P[0..16]` and `EP1 = (P[16..18], 0)`.
fn claim_p(cells: &[F192]) -> Vec<u8> {
    let bytes = cell_bytes(cells[..2].iter().copied());
    assert_eq!(bytes[18..], [0; 14]);
    bytes[..18].to_vec()
}

/// The digest's block as the guest spells it: the hinted randomizer, then the claim's cells from byte 2 of its third,
/// `frame`'s cells after its fifth.
fn digest_block(rand: &[F192], cells: &[F192], frame: &[F192]) -> Vec<u8> {
    let mut block = [cell_bytes([rand[0]]), vec![byte(rand[1]), byte(rand[2])]].concat();
    block.extend(&cell_bytes([cells[2]])[2..]);
    block.extend(cell_bytes(cells[3..5].iter().chain(frame).chain(&cells[5..8]).copied()));
    block
}

/// A leanXMSS claim's cells and a signature's witness are the native verification's inputs as the guest's rows read
/// them: the claim its 72 bytes, laid out in the hinted cells, which with the hinted randomizer, FRAME's cell, the
/// padding's last byte and the leaf index spell the digest's block, their first two `P`. Honest runs and the forgery
/// tests cover the rest of the witness.
#[test]
fn lean_xmss_witness_is_the_native_verification() {
    use lean_xmss::internals::*;
    let (pk, message, sig) = get_signers::<StableProver>(1).remove(0);
    let hints = lean_xmss_hints(&pk, &sig, &message).unwrap();
    let stream = |name: &str| stream_entries(&hints, name);
    // The claim is its raw bytes, laid out as the hinted cells hold them.
    let cells = hinted_claim_cells(&stream("lx_claim")[0]);
    assert_eq!(cells, lean_xmss_claim_input(&(pk, message)));
    let pp = pk_public_param(&pk);
    let (root, m) = (pk_root(&pk), &message);
    let raw = [
        &root[12..14],
        &pp[..14],
        &pp[14..],
        &root[..12],
        &m[30..32],
        &m[..30],
        &m[32..],
        &root[14..],
        &[0; 8],
    ]
    .concat();
    assert_eq!(cell_bytes(lean_xmss_claim_cells(&(pk, message))), raw);
    assert_eq!(claim_p(&cells), pp);
    // The digest's block, then lane 16, the guest's constant: the padding's last byte.
    let mut block = digest_block(&stream("lx_rand")[0], &cells, &[lean_xmss_frame_cell()]);
    block.extend((1u64 << 63).to_le_bytes());
    // The input's last four bytes, the leaf index's, are zero in the claim: the guest adds them.
    let (e, at) = (sig.leaf_index(), DIGEST_INPUT_LEN - 4);
    assert_eq!(block[at..DIGEST_INPUT_LEN], [0; 4]);
    block[at..DIGEST_INPUT_LEN].copy_from_slice(&e.to_be_bytes());
    let digest = message_digest(sig_randomizer(&sig), pp, pk_root(&pk), e, &message);
    assert_eq!(hash(&block[..DIGEST_INPUT_LEN]), digest);
    assert!(block.iter().copied().eq(keccak256::pad(&block[..DIGEST_INPUT_LEN])));
}

/// A leanSPHINCS claim and a signature's witness are the native verification's inputs as the guest's rows read them:
/// the claim is its 72 bytes, laid out in the hinted cells, their first two `P`, which with the hinted randomizer and
/// FRAME's cells spell `H_msg`'s block. Honest runs and the forgery tests cover the rest of the witness.
#[test]
fn lean_sphincs_witness_is_the_native_verification() {
    use lean_sphincs::internals::*;
    let (pk, message, sig) = get_lean_sphincs_signers::<StableProver>(1).remove(0);
    let hints = lean_sphincs_hints(&pk, &sig, &message).unwrap();
    let stream = |name: &str| stream_entries(&hints, name);
    // The claim is its raw bytes.
    let cells = &hinted_claim_cells(&stream("sp_claim")[0]);
    assert_eq!(*cells, lean_sphincs_claim_input(&(pk, message)));
    let seed = pk_seed(&pk);
    let (root, m) = (pk_root(&pk), &message);
    let raw = [
        &root[12..14],
        &seed[..14],
        &seed[14..],
        &root[..12],
        &m[..32],
        &m[32..],
        &root[14..],
        &[0; 8],
    ]
    .concat();
    assert_eq!(cell_bytes(lean_sphincs_claim_cells(&(pk, message))), raw);
    assert_eq!(claim_p(cells), seed);
    // H_msg's block: R from its free value, then the claim's cells and FRAME's, then the padding.
    let block = digest_block(&stream("sp_rand")[0], cells, &frame_cells(&FRAME));
    let input = digest_input(sig_randomizer(&sig), seed, pk_root(&pk), &message);
    assert!(block[..keccak256::RATE].iter().copied().eq(keccak256::pad(&input)));
}

/// A leaf of both schemes, each list in its own region, with no blobs and so no root. One leanSPHINCS pubkey signs
/// two messages, the repeat the statement allows: two claims, ordered by the pair, each needing its own signature.
/// Generated here rather than cached, the cache holding one message per pubkey.
#[test]
fn aggregate_mixed_leaf() {
    let secret_key = [77; lean_sphincs::SECRET_KEY_LEN];
    let public_key = lean_sphincs::key_gen(&secret_key);
    let mut sphincs = get_lean_sphincs_signers::<StableProver>(3);
    for tag in [3u8, 9] {
        let signed: lean_sphincs::Message = std::array::from_fn(|i| tag.wrapping_mul(i as u8 + 1));
        sphincs.push((public_key, signed, lean_sphincs::sign(&secret_key, &signed)));
    }
    let leaf = prove(&[], &get_signers::<StableProver>(3), &sphincs);
    assert_eq!((leaf.0.lean_xmss.len(), leaf.0.lean_sphincs.len()), (3, 5));
    assert_eq!(leaf.0.lean_xmss[0].1, message());
    assert_eq!(leaf.0.da_commitment, None);
    let twice: Vec<_> = leaf.0.lean_sphincs.iter().filter(|(pk, _)| *pk == public_key).collect();
    assert!(
        twice.len() == 2 && twice[0].1 < twice[1].1,
        "the same pubkey twice, ordered by the message"
    );
}

/// Flips grid byte `g`, a value's, of entry `entry` of a key's hinted grid: in `grid`, its cells from 1 on, or in
/// `edges`, grid cell 0's high lane and the last value cell's low lane.
fn forge_grid_byte(grid: &'static str, edges: &'static str, entry: usize, g: usize) -> Forgery {
    let (k, at) = (g / 16, g % 16);
    let bit = |at: usize| match at {
        0..8 => F192::new(1 << (8 * at), 0, 0),
        _ => F192::new(0, 1 << (8 * (at - 8)), 0),
    };
    Box::new(move |hints: &mut Hints| {
        let cells = hints.entry_mut(grid, entry).len();
        match k {
            0 => hints.entry_mut(edges, entry)[0] += bit(at - 8),
            k if k <= cells => hints.entry_mut(grid, entry)[k - 1] += bit(at),
            _ => hints.entry_mut(edges, entry)[1] += bit(at),
        }
    })
}

/// A leanSPHINCS signature's digest and openings are bound in-circuit: a node whose hints change an index piece,
/// dispatch an index window, a FORS half or a digit group other than the digest's, change a FORS high half's or a top
/// window's part of an address, a top window's part of the tree number or the digest's unused lane, flip a bit of the
/// randomizer, a FORS secret or sibling, a counter byte, a chain's start, a sibling's or a start's tail byte, a byte of
/// the roots' grid or its edges, a key's grid or its edge, or the claim's cells, or swap two FORS secrets, two FORS
/// trees' siblings, two layers' siblings or two layers' counters fails the guest's run.
#[test]
fn forged_lean_sphincs_hints_are_rejected() {
    let signers = get_lean_sphincs_signers::<StableProver>(1);
    let mut forgeries: Vec<Forgery> = vec![
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_index", 0)[2] += F192::new(1 << 9, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_claim", 0)[13] += F192::new(0, 1 << 63, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_q", 3)[0] += F192::new(1 << 32, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_q", 12)[5] += F192::new(1 << 56, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_q", 0)[2] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_g", 0)[0] += F192::new(1 << 16, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_g", 0)[1] += F192::new(1 << 8, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_g", 0)[2] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_top_q", 0)[0] += F192::new(1 << 32, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_top_q", 0)[13] += F192::new(1 << 56, 0, 0)),
        Box::new(|hints: &mut Hints| hints.stream_mut("sp_fors").swap(1, 2)),
        Box::new(|hints: &mut Hints| hints.stream_mut("sp_fors_sibs").swap(0, 1)),
        Box::new(|hints: &mut Hints| hints.stream_mut("sp_sibs").swap(0, 1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_sibs", 2)[13] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_sibs", 2)[35] += F192::new(1 << 16, 0, 0)),
        Box::new(|hints: &mut Hints| hints.stream_mut("sp_ctr").swap(0, 1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_windows", 0)[25] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_digits", 1)[17] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_junk", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_junk", 0)[0] += F192::new(0, 1, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_rand", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_rand", 0)[1] += F192::new(1 << 15, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors", 13)[1] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_ctr", 1)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| {
            let i = first_walked_sp_chain(hints);
            hints.entry_mut("wots_chain", 0)[2 * i + 1] += F192::ONE
        }),
        Box::new(|hints: &mut Hints| {
            let i = first_walked_sp_chain(hints);
            hints.entry_mut("wots_chain", 0)[2 * i + 1] += F192::new(1 << 16, 0, 0)
        }),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_sibs", 5)[4] += F192::new(0, 1 << 60, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_sibs", 5)[3] += F192::new(1 << 16, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_sibs", 1)[5] += F192::new(1 << 16, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_roots", 0)[7] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_roots_edges", 0)[0] += F192::new(0, 1, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_roots_edges", 0)[1] += F192::new(0, 1, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_stream", 2)[10] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_stream_lane", 1)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_stream_lane", 1)[0] += F192::new(0, 1, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_claim", 0)[2] += F192::ONE),
    ];
    // Root c's byte b, of trees whose leaf, nodes or root the guest places there.
    for (c, b) in [(0, 0), (0, 9), (7, 9), (15, 17)] {
        forgeries.push(forge_grid_byte("sp_roots", "sp_roots_edges", 0, 8 + 18 * c + b));
    }
    for k in 0..5 {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("sp_index", 0)[k] += F192::ONE
        }));
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("sp_index_windows", 0)[k] *= count(1)
        }));
    }
    for forgery in forgeries {
        assert_forgery_rejected(forgery, &[], vec![], signers.clone(), &[]);
    }
}

/// A leanXMSS signature's leaf index, codeword and hashed values are bound in-circuit: a node whose hints change a
/// byte of the index or move all of it consistently, dispatch a path window other than the index's, dispatch a digit
/// group other than the digest's, change a window's part of an address, or flip a bit of the randomizer, a chain's
/// start, the end of a chain walked or not, a sibling, a sibling's or a start's tail byte, the grid's edges or a cell
/// of the claim fails the guest's run.
#[test]
fn forged_lean_xmss_hints_are_rejected() {
    use lean_xmss::internals::*;
    let signers = get_signers::<StableProver>(1);
    let (pk, message, sig) = &signers[0];
    let (p, e) = (pk_public_param(pk), sig.leaf_index());
    let x = codeword(&message_digest(sig_randomizer(sig), p, pk_root(pk), e, message)).unwrap();
    // A chain at its last digit is its own end, its value unread; the guest walks the others.
    let walked = x.iter().position(|&digit| usize::from(digit) < CHAIN_LEN - 1).unwrap();
    let unwalked = x.iter().position(|&digit| usize::from(digit) == CHAIN_LEN - 1).unwrap();
    let mut forgeries: Vec<Forgery> = vec![
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_index", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_windows", 0)[0] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_digits", 0)[0] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_rand", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_rand", 0)[1] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_rand", 0)[1] += F192::new(1 << 15, 0, 0)),
        // The one entry holds every chain's start, two cells each; a walked one's is read.
        Box::new(move |hints: &mut Hints| hints.entry_mut("wots_chain", 0)[2 * walked + 1] += F192::ONE),
        Box::new(move |hints: &mut Hints| hints.entry_mut("wots_chain", 0)[2 * walked + 1] += F192::new(1 << 16, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_q", 0)[0] += F192::new(1 << 40, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_q", 0)[7] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_q", 0)[8] += F192::new(1 << 56, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_q", 0)[23] += F192::new(1 << 32, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_sibs", 0)[16] += F192::new(0, 1 << 60, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_sibs", 0)[63] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_stream", 0)[40] += F192::new(0, 1 << 60, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_stream_edges", 0)[0] += F192::new(0, 1, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_stream_edges", 0)[1] += F192::new(0, 1, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_stream_edges", 0)[1] += F192::new(1 << 56, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[2] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[3] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[4] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[7] += F192::new(1 << 48, 0, 0)),
    ];
    for k in 1..4 {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("lx_index", 0)[k] += F192::ONE
        }));
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("lx_windows", 0)[k] *= count(1)
        }));
    }
    for bit in [0, 7, 8, 15, 16, 23, 24, 31] {
        let (moved, path) = (e ^ 1 << bit, forge_path_index(e ^ 1 << bit));
        forgeries.push(Box::new(move |hints: &mut Hints| {
            path(hints);
            hints.entry_mut("lx_index", 0)[0] = F192::new(moved.into(), 0, 0);
        }));
    }
    for group in [7, 8, 15, 16, 17] {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("lx_digits", 0)[group] *= count(1)
        }));
    }
    // Byte `b` of chain `i`'s end, the first end's and the last's, the first in grid cell 0, the last in grid cell 81.
    let ends = [walked, unwalked].into_iter().flat_map(|i| [0, 9, 17].map(|b| (i, b)));
    for (i, b) in ends.chain([(0, 0), (V - 1, 17)]) {
        forgeries.push(forge_grid_byte("lx_stream", "lx_stream_edges", 0, 8 + 18 * i + b));
    }
    // A sibling's tail byte past its value.
    for z in [0, 7, 8, 31] {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("lx_sibs", 0)[2 * z + 1] += F192::new(1 << 16, 0, 0)
        }));
    }
    for forgery in forgeries {
        assert_forgery_rejected(forgery, &[], signers.clone(), vec![], &[]);
    }
}

/// A leanXMSS claim binds the key and the message: a signature hinted and declared as the claim of another message
/// fails at the digest, and as the claim of another key fails the guest's run.
#[test]
fn forged_lean_xmss_claims_are_rejected() {
    let signers = get_signers::<StableProver>(2);
    let (pk, message, other_pk) = (signers[0].0, signers[0].1, signers[1].0);
    assert_ne!(pk, other_pk);
    let mut other_message = message;
    other_message[lean_xmss::MESSAGE_LEN - 1] ^= 1;
    for (claim, at_the_digest) in [((pk, other_message), true), ((other_pk, message), false)] {
        let (hint, cells) = (lean_xmss_claim_hint(&claim), lean_xmss_claim_cells(&claim).to_vec());
        let forgery: Forgery = Box::new(move |hints: &mut Hints| {
            *hints.entry_mut("lx_claim", 0) = hint;
            *hints.entry_mut("claims", 0) = cells;
        });
        let refused = refusal(
            aggregate_forged(forgery, &[], signers[..1].to_vec(), vec![], &[]),
            "a forged leanXMSS claim",
        );
        if at_the_digest {
            assert_refused_at(&refused, "main", "digest[0] = encoded_lo");
        }
    }
}

/// Whether the guest's run failed at `check`'s line.
fn refused_at_line(refused: &str, check: &str) -> bool {
    let at = refused.split(" (in ").last().unwrap_or_default();
    at.contains(&format!("(line {})", guest_line(check)))
}

/// Hints `hint` for the node's first raw signature of `scheme` and declares the claim `cells` hold.
fn forge_claim_cells(scheme: &'static str, hint: Vec<F192>, cells: [F192; CLAIM_INPUT]) -> Forgery {
    let raw = if scheme == "lx_claim" {
        lean_xmss_raw_cells
    } else {
        lean_sphincs_raw_cells
    };
    let claim = raw(cells).to_vec();
    Box::new(move |hints: &mut Hints| {
        *hints.entry_mut(scheme, 0) = hint;
        *hints.entry_mut("claims", 0) = claim;
    })
}

/// Bit `b` of a cell, its low limb's bits first.
fn bit(b: u32) -> F192 {
    match b {
        0..64 => F192::new(1 << b, 0, 0),
        _ => F192::new(0, 1 << (b - 64), 0),
    }
}

/// A raw signature's hinted claim cells are its claim's: cells that differ in a byte a claim holds zero or constant, or
/// in a copy of `P`, declared as the claim they hold and hinted as the host hints a claim's cells, fail the guest's run
/// where it pins that byte, before any of the signature's hashes.
#[test]
fn forged_claim_cells_are_rejected() {
    const V1: &str =
        "keccak_row([0, 0, 0, 0, c[8], c[9], c[10], c[11], 0], state, x0=c[14:16], x1=c[0:2], val=1, out_all=1)";
    const Q1: &str = "keccak_row([0, 0, 0, 0, c[2], c[3], c[4], c[5], 0], state, odd=1, out_all=1)";
    const C4: &str = "c[4] = c[15] + c[12] * HI32_X16 + d3_frame";
    const LX_C5: &str = "c[5] = LX_M0_FRAME + c[16] * GEN ** 16 + c[13] * Y_INV + c[20] * Y_TOWER";
    const LX_C7: &str = "c[7] = c[17] + c[18] * GEN ** 16 + c[19] * GEN ** 32 + LX_PAD7";
    const SP_C7: &str = "c[7] = c[16] + c[17] * GEN ** 16 + SP_PAD7";
    // Cell, bit and the check refusing the flip: P's zero tail, R's bytes, P's second copy in the third and fourth
    // cells, FRAME's bytes beside the root, then the scheme's own.
    let shared = [
        (1, 16, V1),
        (1, 127, V1),
        (2, 0, Q1),
        (2, 15, Q1),
        (2, 16, Q1),
        (2, 127, Q1),
        (3, 0, Q1),
        (3, 31, Q1),
        (4, 48, C4),
        (4, 64, C4),
        (4, 127, C4),
    ];
    // leanXMSS: FRAME's last bytes, the leaf index, the padding's first byte and the zeros past it.
    let xmss = [
        (5, 0, LX_C5),
        (5, 15, LX_C5),
        (7, 48, LX_C7),
        (7, 64, LX_C7),
        (7, 80, LX_C7),
        (7, 88, LX_C7),
    ];
    // leanSPHINCS: the padding and the zeros between its bytes, the high limb.
    let sphincs = [(7, 32, SP_C7), (7, 40, SP_C7), (7, 63, SP_C7), (7, 64, SP_C7)];

    let lean_xmss = get_signers::<StableProver>(1);
    let input = lean_xmss_claim_input(&(lean_xmss[0].0, lean_xmss[0].1));
    let honest = forge_claim_cells("lx_claim", lean_xmss_cells_hint(input), input);
    aggregate_forged(honest, &[], lean_xmss.clone(), vec![], &[]).expect("the claim's own cells");
    for (cell, b, check) in shared.into_iter().chain(xmss) {
        let mut cells = input;
        cells[cell] += bit(b);
        let forgery = forge_claim_cells("lx_claim", lean_xmss_cells_hint(cells), cells);
        let refused = refusal(
            aggregate_forged(forgery, &[], lean_xmss.clone(), vec![], &[]),
            "leanXMSS claim cells",
        );
        assert!(refused_at_line(&refused, check), "cell {cell}, bit {b}: {refused}");
    }
    let lean_sphincs = get_lean_sphincs_signers::<StableProver>(1);
    let input = lean_sphincs_claim_input(&(lean_sphincs[0].0, lean_sphincs[0].1));
    let honest = forge_claim_cells("sp_claim", lean_sphincs_cells_hint(input), input);
    aggregate_forged(honest, &[], vec![], lean_sphincs.clone(), &[]).expect("the claim's own cells");
    for (cell, b, check) in shared.into_iter().chain(sphincs) {
        let mut cells = input;
        cells[cell] += bit(b);
        let forgery = forge_claim_cells("sp_claim", lean_sphincs_cells_hint(cells), cells);
        let refused = refusal(
            aggregate_forged(forgery, &[], vec![], lean_sphincs.clone(), &[]),
            "leanSPHINCS claim cells",
        );
        assert!(refused_at_line(&refused, check), "cell {cell}, bit {b}: {refused}");
    }
}

/// The guest's function and trimmed line at which its run `refused`.
fn refused_source(refused: &str) -> (&'static str, &'static str) {
    let at = refused.split(" (in ").last().unwrap_or_default();
    let line: usize = at
        .rsplit("(line ")
        .next()
        .and_then(|rest| rest.split(')').next()?.parse().ok())
        .expect("the refusal's line");
    let source: Vec<&'static str> = GUEST_SOURCE.lines().take(line).collect();
    let def = source
        .iter()
        .rev()
        .find_map(|l| l.strip_prefix("def "))
        .expect("a function");
    (def.split('(').next().unwrap(), source[line - 1].trim())
}

/// A declared claim is the bytes its signature's check writes: a declared claim one bit off, in a byte of `P`, of the
/// root or of the message, or in a byte every claim holds zero, fails the guest's run at the check's write of that
/// cell.
#[test]
fn declared_claims_are_the_checked_bytes() {
    // Cell and bit: the root's bytes before `P`, `P`, `P` and the root, the message cells, the message's and the root's
    // last bytes, then the zero bytes after them.
    let flips = [
        (0, 0),
        (0, 16),
        (1, 0),
        (1, 127),
        (2, 0),
        (2, 16),
        (2, 127),
        (3, 0),
        (3, 127),
        (4, 0),
        (4, 32),
        (4, 64),
        (4, 127),
    ];
    let writes = [
        "signer[GEN ** 0] = ",
        "signer[GEN] = ",
        "signer[GEN ** 2] = ",
        "signer[GEN ** 3] = ",
        "signer[GEN ** 4] = ",
    ];
    let (lean_xmss, lean_sphincs) = (
        get_signers::<StableProver>(1),
        get_lean_sphincs_signers::<StableProver>(1),
    );
    let schemes = [
        (
            "verify_lean_xmss",
            lean_xmss_claim_cells(&(lean_xmss[0].0, lean_xmss[0].1)),
            (lean_xmss, vec![]),
        ),
        (
            "verify_lean_sphincs",
            lean_sphincs_claim_cells(&(lean_sphincs[0].0, lean_sphincs[0].1)),
            (vec![], lean_sphincs),
        ),
    ];
    for (check, claim, (raw, sphincs)) in schemes {
        for (cell, b) in flips {
            let mut declared = claim;
            declared[cell] += bit(b);
            let forgery: Forgery = Box::new(move |hints: &mut Hints| *hints.entry_mut("claims", 0) = declared.to_vec());
            let refused = refusal(
                aggregate_forged(forgery, &[], raw.clone(), sphincs.clone(), &[]),
                "a declared claim one bit off",
            );
            let (function, line) = refused_source(&refused);
            assert!(
                function == check && line.starts_with(writes[cell]),
                "{check}, cell {cell}, bit {b}: {refused}"
            );
        }
    }
}

/// A leanXMSS key of one leaf whose chain starts the test holds: the one-time key at leaf index `e`, under a path of
/// made-up siblings that the root folds as leaf index `folded`.
struct CraftedKey {
    e: u32,
    starts: [lean_xmss::internals::Digest; lean_xmss::internals::V],
    path: [lean_xmss::internals::Digest; lean_xmss::LOG_LIFETIME],
    pk: LeanXmssPublicKey,
}

impl CraftedKey {
    const PP: lean_xmss::internals::PublicParam = [0x51; lean_xmss::internals::PUBLIC_PARAM_LEN];

    fn new(e: u32, folded: u32) -> Self {
        use lean_xmss::internals::*;
        let starts: [Digest; V] = std::array::from_fn(|i| [i as u8 + 1; N]);
        let leaf = wots_pk(&Self::PP, e, &chain_ends(&Self::PP, e, &[0; V], &starts));
        let path: [Digest; lean_xmss::LOG_LIFETIME] = std::array::from_fn(|level| [level as u8 + 0x80; N]);
        let fold = |level: usize, j: usize, children: &[Digest; 2]| node(&Self::PP, level, j as u32, children);
        let root = keccak256::path_fold(leaf, folded as usize, &path, fold);
        let pk = LeanXmssPublicKey::from_bytes([root, Self::PP].as_flattened().try_into().unwrap());
        Self { e, starts, path, pk }
    }

    /// The first randomizer, counting up from zero, under which the digits of the key's digest of [`message`] at leaf
    /// index `e` sum to `sum`, and those digits.
    fn randomizer(
        &self,
        e: u32,
        sum: usize,
    ) -> (
        [u8; lean_xmss::internals::RANDOMIZER_LEN],
        [u8; lean_xmss::internals::V],
    ) {
        use lean_xmss::internals::*;
        let trials = (0u128..).map(|c| {
            let mut r = [0; RANDOMIZER_LEN];
            r[..16].copy_from_slice(&c.to_le_bytes());
            r
        });
        let root = pk_root(&self.pk);
        let mut trials = trials.map(|r| (r, digits(&message_digest(&r, &Self::PP, root, e, &message()))));
        trials
            .find(|(_, x)| x.iter().map(|&d| usize::from(d)).sum::<usize>() == sum)
            .unwrap()
    }

    /// The signature at the key's leaf index with `randomizer`, each chain opened at its digit of `x`.
    fn signature(
        &self,
        randomizer: &[u8; lean_xmss::internals::RANDOMIZER_LEN],
        x: &[u8; lean_xmss::internals::V],
    ) -> LeanXmssSignature {
        use lean_xmss::internals::*;
        let values: [Digest; V] =
            std::array::from_fn(|i| chain(&Self::PP, self.e, i, 0, x[i] as usize, self.starts[i]));
        let parts = [
            &self.e.to_le_bytes()[..],
            randomizer,
            values.as_flattened(),
            self.path.as_flattened(),
        ];
        LeanXmssSignature::from_bytes(parts.concat().as_slice().try_into().unwrap())
    }
}

/// Hands the guest the randomizer and the chain values of `opening` at `key`'s leaf index, with the digits `x`, and the
/// stream of the ends they walk to.
fn forge_opening(key: &CraftedKey, opening: &LeanXmssSignature, x: [u8; lean_xmss::internals::V]) -> Forgery {
    use lean_xmss::internals::*;
    let (randomizer, values, e) = (*sig_randomizer(opening), *sig_chain_values(opening), key.e);
    let (grid, edges) = key_grid(chain_ends(&CraftedKey::PP, e, &x, &values).as_flattened());
    let siblings = sibling_cells(sig_path(opening));
    Box::new(move |hints: &mut Hints| {
        *hints.entry_mut("lx_rand", 0) = randomizer_hint(&randomizer);
        *hints.entry_mut("lx_digits", 0) = digit_hints(&x, DIGIT_GROUP, lean_xmss::internals::CHAIN_LEN);
        *hints.entry_mut("lx_stream", 0) = grid;
        *hints.entry_mut("lx_stream_edges", 0) = edges;
        *hints.entry_mut("lx_sibs", 0) = siblings;
        *hints.stream_mut("wots_chain") = vec![chain_starts(&values)];
    })
}

/// Hands the guest's path the leaf index `e`: every hint of the index but the whole index, the windows' parts of the
/// addresses included.
fn forge_path_index(e: u32) -> Forgery {
    Box::new(move |hints: &mut Hints| {
        let windows = || {
            (0..lean_xmss::LOG_LIFETIME)
                .step_by(LX_WINDOW)
                .map(|s| (e >> s) as usize)
        };
        for (shifted, hint) in windows().zip(hints.entry_mut("lx_index", 0)).skip(1) {
            *hint = F192::new(shifted as u64, 0, 0);
        }
        *hints.entry_mut("lx_windows", 0) = windows().map(|shifted| count(shifted % (1 << LX_WINDOW))).collect();
        *hints.entry_mut("lx_q", 0) = lean_xmss_q(e.into());
    })
}

/// Each of the guest's leanXMSS checks alone rejects a signature that the native verifier rejects, on keys whose
/// chain starts the test holds:
/// - the target sum: an opening consistent but for its digit sum, one less or one more;
/// - the digits: digits other than the digest's, of the target sum, with the chain values they open;
/// - the digest's index: the codeword of another leaf index's digest under the same randomizer, opened at this one;
/// - the index: a one-time key at one leaf index under a path folded as another's, the path's index hinted;
/// - the root: the same key, with honest hints.
///
/// The honest signature aggregates with its hints written by the same forging helpers.
#[test]
fn forged_lean_xmss_signatures_are_rejected() {
    use lean_xmss::internals::TARGET_SUM;
    let message = message();
    let (e, other) = (0xB2D0_5EFF, 0x4D2F_A100);
    let (key, split) = (CraftedKey::new(e, e), CraftedKey::new(e, other));
    let (randomizer, x) = key.randomizer(e, TARGET_SUM);
    let signed = key.signature(&randomizer, &x);
    assert!(lean_xmss::verify(&key.pk, &message, &signed));
    let (opening, index) = (forge_opening(&key, &signed, x), forge_path_index(e));
    let honest: Forgery = Box::new(|hints| {
        opening(hints);
        index(hints)
    });
    FORGE.with(|forge| *forge.borrow_mut() = Some(honest));
    prove(&[], &[(key.pk, message, signed.clone())], &[]);

    let mut cases: Vec<(String, &CraftedKey, &LeanXmssSignature, LeanXmssSignature, Forgery)> = Vec::new();
    for sum in [TARGET_SUM - 1, TARGET_SUM + 1] {
        let (randomizer, x) = key.randomizer(e, sum);
        let forged = key.signature(&randomizer, &x);
        let forgery = forge_opening(&key, &forged, x);
        cases.push((format!("digit sum {sum}"), &key, &signed, forged, forgery));
    }
    let mut moved = x;
    moved[x.iter().position(|&digit| digit < 3).unwrap()] += 1;
    moved[x.iter().rposition(|&digit| digit > 0).unwrap()] -= 1;
    assert_ne!(moved, x);
    let forged = key.signature(&randomizer, &moved);
    let forgery = forge_opening(&key, &forged, moved);
    cases.push(("digits not the digest's".into(), &key, &signed, forged, forgery));
    let (other_randomizer, other_x) = key.randomizer(other, TARGET_SUM);
    let forged = key.signature(&other_randomizer, &other_x);
    let forgery = forge_opening(&key, &forged, other_x);
    cases.push(("digest at another index".into(), &key, &signed, forged, forgery));
    // The digest binds the root, so the split key signs under its own randomizer.
    let (split_randomizer, split_x) = split.randomizer(e, TARGET_SUM);
    let at_key = split.signature(&split_randomizer, &split_x);
    let (forgery, none): (_, Forgery) = (forge_path_index(other), Box::new(|_| {}));
    cases.push(("index not the path's".into(), &split, &at_key, at_key.clone(), forgery));
    cases.push(("root not the path's".into(), &split, &at_key, at_key.clone(), none));
    for (what, key, signed, forged, forgery) in cases {
        assert!(!lean_xmss::verify(&key.pk, &message, &forged), "{what}: natively");
        FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
        let node = aggregate(
            &[],
            vec![(key.pk, message, signed.clone())],
            vec![],
            None,
            OutputClaims::All,
        );
        refusal(node, &what);
    }
}

/// A leanSPHINCS key that signs as the scheme does, but at any index whose top leaf it keeps with any FORS leaves, each
/// layer opened at the digits of a counter whose digits have any sum.
struct SphincsKey {
    sk: lean_sphincs::internals::ExpandedKey,
    top: lean_sphincs::internals::TopTree,
    p: lean_sphincs::internals::PkSeed,
    pk: lean_sphincs::LeanSphincsPublicKey,
    /// The lower trees [`Self::path`] built, by layer and tree.
    trees: std::cell::RefCell<std::collections::HashMap<(usize, u64), Levels>>,
}

/// A tree's levels, its leaves first.
type Levels = Vec<Vec<lean_sphincs::internals::Digest>>;

impl SphincsKey {
    fn new(seed: [u8; lean_sphincs::SECRET_KEY_LEN]) -> Self {
        let pk = lean_sphincs::key_gen(&seed);
        let sk = lean_sphincs::internals::expand_key(&seed);
        Self {
            top: lean_sphincs::internals::TopTree::build(&sk),
            sk,
            p: *lean_sphincs::internals::pk_seed(&pk),
            pk,
            trees: Default::default(),
        }
    }

    /// The path of `key` in its tree, from the leaf up, and the tree's root.
    fn path(&self, key: &lean_sphincs::internals::OtsKey) -> (Vec<lean_sphincs::internals::Digest>, [u8; 18]) {
        use lean_sphincs::internals::*;
        if key.layer + 1 == LAYERS {
            return (self.top.path(key.leaf).to_vec(), *self.top.root());
        }
        let mut trees = self.trees.borrow_mut();
        let levels = trees
            .entry((key.layer, key.tree))
            .or_insert_with(|| tree_levels(&self.sk, key));
        let height = LAYER_HEIGHTS[key.layer];
        let path = (0..height).map(|z| levels[z][(key.leaf as usize >> z) ^ 1]).collect();
        (path, levels[height][0])
    }

    /// The first randomizer of a fixed pattern whose index, under `root`, has a kept top leaf.
    fn randomizer(&self, root: &[u8; 18], message: &lean_sphincs::Message) -> [u8; 18] {
        use lean_sphincs::internals::*;
        let kept = 1 << lean_sphincs::KEPT_HEIGHT;
        let pattern = |k: u32| std::array::from_fn(|i| if i < 4 { k.to_be_bytes()[i] } else { 0x42 });
        (0..)
            .map(pattern)
            .find(|r| {
                OtsKey::of_index(LAYERS - 1, digest_fields(&message_digest(r, &self.p, root, message)).0).leaf < kept
            })
            .unwrap()
    }

    /// The signature with randomizer `r` at index `idx` and FORS leaves `leaves`, layer `l` opened at the digits of
    /// the `skip[l]`-th counter whose digits sum to `sums[l]`.
    fn sign_at(
        &self,
        r: &lean_sphincs::internals::Digest,
        idx: u64,
        leaves: &[usize; lean_sphincs::internals::FORS_TREES],
        sums: [usize; 3],
        skip: [usize; 3],
    ) -> LeanSphincsSignature {
        self.sign_opened(r, idx, leaves, sums, skip, |_, _| {}).0
    }

    /// [`Self::sign_at`], layer `l`'s one-time key opened at the digits `open(l, x)` makes of its codeword's `x`; and
    /// the digits each layer opens.
    fn sign_opened(
        &self,
        r: &lean_sphincs::internals::Digest,
        idx: u64,
        leaves: &[usize; lean_sphincs::internals::FORS_TREES],
        sums: [usize; 3],
        skip: [usize; 3],
        open: impl Fn(usize, &mut [u8; lean_sphincs::internals::V]),
    ) -> (LeanSphincsSignature, Vec<[u8; lean_sphincs::internals::V]>) {
        use lean_sphincs::internals::*;
        let sk = &self.sk;
        let (mut signed, fors) = fors_open(sk, &OtsKey::of_index(0, idx), leaves);
        let mut bytes = r.to_vec();
        for tree in &fors {
            bytes.extend(tree.secret());
            bytes.extend(tree.path().as_flattened());
        }
        let mut opened = Vec::new();
        for layer in 0..LAYERS {
            let key = OtsKey::of_index(layer, idx);
            let (counter, mut x) = (0u32..)
                .map(|c| (c, digits(&encoding(&self.p, &key, &signed, c))))
                .filter(|(_, x)| x.iter().map(|&d| usize::from(d)).sum::<usize>() == sums[layer])
                .nth(skip[layer])
                .unwrap();
            open(layer, &mut x);
            opened.push(x);
            bytes.extend(counter.to_be_bytes());
            bytes.extend(wots_open(sk, &key, &x).as_flattened());
            let (path, root) = self.path(&key);
            bytes.extend(path.as_flattened());
            signed = root;
        }
        (
            LeanSphincsSignature::from_bytes(bytes.as_slice().try_into().unwrap()),
            opened,
        )
    }
}

/// Moves one digit of `x` among `at` up and another down, keeping their sum, the walked chains' ends and the digit
/// bounds `0..top`.
fn move_two_digits(x: &mut [u8], at: std::ops::Range<usize>, top: u8) {
    let up = at.clone().find(|&i| x[i] + 1 < top).expect("a digit to raise");
    let down = at.clone().find(|&i| i != up && x[i] > 0).expect("a digit to lower");
    x[up] += 1;
    x[down] -= 1;
}

/// Whether the guest refused a leanSPHINCS signature at one of the checks of its digest's bytes.
fn refused_at_the_digest(refused: &str) -> bool {
    let checks = ["d[0] = acc0", "d[1] = acc1 + junk * Y_TOWER"];
    checks.iter().any(|check| refused_at(refused, "main", check))
}

/// Replaces every stream `entries` names with its entries there.
fn replace_streams(entries: SubHints) -> Forgery {
    Box::new(move |hints: &mut Hints| {
        let mut streams: Vec<(&str, Vec<Vec<F192>>)> = Vec::new();
        for (name, entry) in entries {
            match streams.iter_mut().find(|(n, _)| *n == name) {
                Some((_, stream)) => stream.push(entry),
                None => streams.push((name, vec![entry])),
            }
        }
        for (name, stream) in streams {
            *hints.stream_mut(name) = stream;
        }
    })
}

/// Each of the guest's leanSPHINCS checks alone rejects an internally consistent signature that the native verifier
/// rejects, on a key whose secrets the test holds: FORS leaves or an index other than the digest's, every hash
/// consistent, at the digest; a layer's digit sum one off the target at the target sum. The witness of an honest
/// signature is the host's, and a counter other than the least, which the native verifier accepts, aggregates.
#[test]
fn forged_lean_sphincs_signatures_are_rejected() {
    use lean_sphincs::internals::*;
    let key = SphincsKey::new([0x5a; lean_sphincs::SECRET_KEY_LEN]);
    let message = message();
    let r = key.randomizer(pk_root(&key.pk), &message);
    let (idx, leaves) = digest_fields(&message_digest(&r, &key.p, pk_root(&key.pk), &message));
    let honest = key.sign_at(&r, idx, &leaves, [TARGET_SUM; 3], [0; 3]);
    assert!(lean_sphincs::verify(&key.pk, &message, &honest));
    let host = lean_sphincs_hints(&key.pk, &honest, &message).unwrap();
    assert_eq!(host, lean_sphincs_hints_at(&key.pk, &honest, &message, (idx, leaves)).0);
    let signer = vec![(key.pk, message, honest)];
    let later = key.sign_at(&r, idx, &leaves, [TARGET_SUM; 3], [0, 1, 2]);
    assert!(lean_sphincs::verify(&key.pk, &message, &later));
    let (witness, _) = lean_sphincs_hints_at(&key.pk, &later, &message, (idx, leaves));
    FORGE.with(|forge| *forge.borrow_mut() = Some(replace_streams(witness)));
    prove(&[], &[], &signer);

    let mut cases: Vec<(String, u64, [usize; FORS_TREES], [usize; 3])> = Vec::new();
    for c in [0, 7, 12, 15] {
        for bit in [0, 4, 5, 9] {
            let mut moved = leaves;
            moved[c] ^= 1 << bit;
            cases.push((format!("FORS leaf {c}, bit {bit}"), idx, moved, [TARGET_SUM; 3]));
        }
    }
    // The index bits below the top leaf's 10 kept ones: a top leaf the key does not keep has no path.
    for bit in [0, 4, 5, 9, 10, 12, 13, 19] {
        cases.push((format!("index bit {bit}"), idx ^ 1 << bit, leaves, [TARGET_SUM; 3]));
    }
    for layer in 0..LAYERS {
        for sum in [TARGET_SUM - 1, TARGET_SUM + 1] {
            let mut sums = [TARGET_SUM; 3];
            sums[layer] = sum;
            cases.push((format!("layer {layer}, digit sum {sum}"), idx, leaves, sums));
        }
    }
    for (what, at, fors, sums) in cases {
        let forged = key.sign_at(&r, at, &fors, sums, [0; 3]);
        assert!(!lean_sphincs::verify(&key.pk, &message, &forged), "{what}: natively");
        let (witness, _) = lean_sphincs_hints_at(&key.pk, &forged, &message, (at, fors));
        let refused = refusal(
            aggregate_forged(replace_streams(witness), &[], vec![], signer.clone(), &[]),
            &what,
        );
        if sums == [TARGET_SUM; 3] {
            assert!(
                refused_at_the_digest(&refused),
                "{what}: refused at the digest: {refused}"
            );
        } else {
            assert_refused_at(&refused, "sp_layer", "assert digit_product == GEN ** SP_TARGET_SUM");
        }
    }
}

/// A leanSPHINCS claim binds the key and the message: a signature consistent in every hash under a key with another
/// root, the digest over that root, fails past the digest, at the top node's write of the root; a valid signature of another message
/// fails at the digest.
#[test]
fn forged_lean_sphincs_claims_are_rejected() {
    use lean_sphincs::internals::*;
    let key = SphincsKey::new([0x5a; lean_sphincs::SECRET_KEY_LEN]);
    let message = message();
    let r = key.randomizer(pk_root(&key.pk), &message);
    let (idx, leaves) = digest_fields(&message_digest(&r, &key.p, pk_root(&key.pk), &message));
    let signer = vec![(key.pk, message, key.sign_at(&r, idx, &leaves, [TARGET_SUM; 3], [0; 3]))];

    let mut root = *pk_root(&key.pk);
    root[0] ^= 1;
    let other = lean_sphincs::LeanSphincsPublicKey::from_bytes(&[&key.p[..], &root].concat().try_into().unwrap());
    let r = key.randomizer(&root, &message);
    let (idx, leaves) = digest_fields(&message_digest(&r, &key.p, &root, &message));
    let forged = key.sign_at(&r, idx, &leaves, [TARGET_SUM; 3], [0; 3]);
    assert!(!lean_sphincs::verify(&other, &message, &forged));
    let streams = replace_streams(lean_sphincs_hints_at(&other, &forged, &message, (idx, leaves)).0);
    let claim = lean_sphincs_claim_cells(&(other, message)).to_vec();
    let forgery: Forgery = Box::new(move |hints: &mut Hints| {
        streams(hints);
        *hints.entry_mut("claims", 0) = claim;
    });
    let refused = refusal(
        aggregate_forged(forgery, &[], vec![], signer.clone(), &[]),
        "another root",
    );
    assert!(!refused_at_the_digest(&refused), "refused past the digest: {refused}");

    let other_message: lean_sphincs::Message = std::array::from_fn(|i| i as u8);
    let r = key.randomizer(pk_root(&key.pk), &other_message);
    let (idx, leaves) = digest_fields(&message_digest(&r, &key.p, pk_root(&key.pk), &other_message));
    let of_other = key.sign_at(&r, idx, &leaves, [TARGET_SUM; 3], [0; 3]);
    assert!(lean_sphincs::verify(&key.pk, &other_message, &of_other));
    let (mut witness, _) = lean_sphincs_hints_at(&key.pk, &of_other, &other_message, (idx, leaves));
    witness[0] = ("sp_claim", lean_sphincs_claim_hint(&(key.pk, message)));
    let refused = refusal(
        aggregate_forged(replace_streams(witness), &[], vec![], signer, &[]),
        "another message",
    );
    assert!(refused_at_the_digest(&refused), "{refused}");
}

/// A hinted byte, the randomizer's last two or a counter's, is range checked: one at 256 fails at the check, before the
/// byte table's read.
#[test]
fn hinted_bytes_are_range_checked() {
    let (lean_xmss, lean_sphincs) = (
        get_signers::<StableProver>(1),
        get_lean_sphincs_signers::<StableProver>(1),
    );
    let cases = [
        ("lx_rand", 0, 1, "main"),
        ("lx_rand", 0, 2, "main"),
        ("sp_rand", 0, 1, "main"),
        ("sp_ctr", 1, 2, "sp_layer"),
    ];
    for (stream, entry, byte, function) in cases {
        let forgery: Forgery = Box::new(move |hints: &mut Hints| hints.entry_mut(stream, entry)[byte] = count(256));
        let refused = refusal(
            aggregate_forged(forgery, &[], lean_xmss.clone(), lean_sphincs.clone(), &[]),
            stream,
        );
        assert_refused_at(&refused, function, "assert log(e) < BYTE_VALUES");
    }
}

/// The codeword's last two bytes are the digest's: a leanXMSS opening and a leanSPHINCS layer's, each consistent but for
/// two digits of those bytes moved apart, their sum kept, fail where the guest compares the bytes.
#[test]
fn a_codewords_last_bytes_are_bound() {
    use lean_sphincs::internals as sp;
    use lean_xmss::internals as lx;
    let message = message();
    let e = 0xB2D0_5EFF;
    let key = CraftedKey::new(e, e);
    let (randomizer, x) = key.randomizer(e, lx::TARGET_SUM);
    let signed = key.signature(&randomizer, &x);
    let mut moved = x;
    move_two_digits(&mut moved, 4 * 16..lx::V, lx::CHAIN_LEN as u8);
    let forged = key.signature(&randomizer, &moved);
    assert!(!lean_xmss::verify(&key.pk, &message, &forged));
    FORGE.with(|forge| *forge.borrow_mut() = Some(forge_opening(&key, &forged, moved)));
    let node = aggregate(&[], vec![(key.pk, message, signed)], vec![], None, OutputClaims::All);
    assert_refused_at(&refusal(node, "leanXMSS"), "main", "digest[1] = encoded_hi");

    let key = SphincsKey::new([0x5a; lean_sphincs::SECRET_KEY_LEN]);
    let r = key.randomizer(sp::pk_root(&key.pk), &message);
    let (idx, leaves) = sp::digest_fields(&sp::message_digest(&r, &key.p, sp::pk_root(&key.pk), &message));
    let (honest, _) = key.sign_opened(&r, idx, &leaves, [sp::TARGET_SUM; 3], [0; 3], |_, _| {});
    let signer = vec![(key.pk, message, honest.clone())];
    let (host, _) = lean_sphincs_hints_at(&key.pk, &honest, &message, (idx, leaves));
    let top = sp::CHAIN_LEN as u8;
    let (forged, opened) = key.sign_opened(&r, idx, &leaves, [sp::TARGET_SUM; 3], [0; 3], |layer, x| {
        if layer == 1 {
            move_two_digits(x, 2 * 16..sp::V, top);
        }
    });
    assert!(!lean_sphincs::verify(&key.pk, &message, &forged));
    // The moved digits' chains end where the honest ones do: only the digits and the chain starts change.
    let mut witness: SubHints = (host.into_iter())
        .filter(|(name, _)| !["sp_digits", "wots_chain"].contains(name))
        .collect();
    for (x, layer) in opened.iter().zip(sp::sig_layers(&forged)) {
        witness.push(("sp_digits", digit_hints(x, 1, sp::CHAIN_LEN)));
        witness.push(("wots_chain", chain_starts(layer.wots())));
    }
    let refused = refusal(
        aggregate_forged(replace_streams(witness), &[], vec![], signer, &[]),
        "leanSPHINCS",
    );
    assert_refused_at(&refused, "sp_layer", "enc[1] = encoded_hi");
}

/// A FORS tree's root is the one its opening reaches: a tree opened at another secret fails, its top node writing
/// another root into the FORS key's grid.
#[test]
fn a_fors_root_is_its_trees() {
    use lean_sphincs::internals::*;
    let signers = get_lean_sphincs_signers::<StableProver>(1);
    let (pk, message, sig) = &signers[0];
    let seed = pk_seed(pk);
    let (idx, leaves) = digest_fields(&message_digest(sig_randomizer(sig), seed, pk_root(pk), message));
    let key = OtsKey::of_index(0, idx);
    let c = 5;
    let tree = &sig_fors(sig)[c];
    let mut secret = *tree.secret();
    secret[0] ^= 1;
    let leaf = fors_leaf(seed, &key, c, leaves[c] as u32, &secret);
    let fold = |z: usize, i: usize, pair: &[Digest; 2]| fors_node(seed, &key, c, z, i as u32, pair);
    let roots = fors_roots(seed, &key, &leaves, sig_fors(sig));
    assert_ne!(keccak256::path_fold(leaf, leaves[c], tree.path(), fold), roots[c]);
    let forgery: Forgery = Box::new(move |hints: &mut Hints| *hints.entry_mut("sp_fors", c) = value_cells(&secret));
    let refused = refusal(
        aggregate_forged(forgery, &[], vec![], signers.clone(), &[]),
        "another FORS secret",
    );
    assert!(!refused_at_the_digest(&refused), "refused past the digest: {refused}");
}

/// Signatures at the first and the last leaf index, and on both sides of the top path window's first boundary,
/// aggregate.
#[test]
fn aggregate_boundary_leaf_indices() {
    let message = message();
    let signer = |(k, e): (usize, u32)| {
        let sk = lean_xmss::LeanXmssExpandedSecretKey::pruned(&[k as u8; lean_xmss::SECRET_KEY_LEN], e..=e).unwrap();
        (sk.public_key(), message, lean_xmss::sign(&sk, &message, e))
    };
    let indices = [0, 0x00FF_FFFF, 0x0100_0000, u32::MAX];
    let signers: Vec<LeanXmssSigner> = indices.into_iter().enumerate().map(signer).collect();
    assert_eq!(prove(&[], &signers, &[]).0.lean_xmss.len(), indices.len());
}

/// A leanSPHINCS signature at top leaf `top`, which no honest signer reaches, as it keeps only the first `2^10` top
/// leaves: the key's top tree has a real one-time key there and made-up siblings, and the randomizer is searched until
/// the digest picks that leaf.
fn lean_sphincs_signer_at_top_leaf(top: u32) -> LeanSphincsSigner {
    use lean_sphincs::internals::*;
    let seed = [0x5A; lean_sphincs::SECRET_KEY_LEN];
    let sk = expand_key(&seed);
    let pk_seed = *pk_seed(&lean_sphincs::key_gen(&seed));
    let top_key = OtsKey {
        layer: LAYERS - 1,
        tree: 0,
        leaf: top,
    };
    let top_leaf = wots_pk(&pk_seed, &top_key, &wots_open(&sk, &top_key, &[CHAIN_LEN as u8 - 1; V]));
    let top_path: [Digest; LAYER_HEIGHTS[LAYERS - 1]] = std::array::from_fn(|z| [z as u8 + 1; N]);
    let root = tree_fold(&pk_seed, &top_key, top_leaf, &top_path);
    let pk = lean_sphincs::LeanSphincsPublicKey::from_bytes(&[pk_seed, root].concat().try_into().unwrap());
    let message = [0x3C; lean_sphincs::MESSAGE_LEN];
    let (r, idx, leaves) = (0u64..)
        .find_map(|i| {
            let mut r = [0; N];
            r[..8].copy_from_slice(&i.to_le_bytes());
            let (idx, leaves) = digest_fields(&message_digest(&r, &pk_seed, &root, &message));
            (OtsKey::of_index(LAYERS - 1, idx).leaf == top).then_some((r, idx, leaves))
        })
        .unwrap();
    let (mut signed, fors) = fors_open(&sk, &OtsKey::of_index(0, idx), &leaves);
    let mut bytes = r.to_vec();
    for tree in &fors {
        bytes.extend(tree.secret());
        bytes.extend(tree.path().as_flattened());
    }
    for (layer, &height) in LAYER_HEIGHTS.iter().enumerate() {
        let key = OtsKey::of_index(layer, idx);
        let (counter, x) = (0..)
            .find_map(|c| codeword(&encoding(&pk_seed, &key, &signed, c)).map(|x| (c, x)))
            .unwrap();
        bytes.extend(counter.to_be_bytes());
        bytes.extend(wots_open(&sk, &key, &x).as_flattened());
        if layer + 1 < LAYERS {
            let levels = tree_levels(&sk, &key);
            bytes.extend((0..height).flat_map(|z| levels[z][(key.leaf as usize >> z) ^ 1]));
            signed = levels[height][0];
        } else {
            bytes.extend(top_path.as_flattened());
        }
    }
    let sig = LeanSphincsSignature::from_bytes(&bytes.try_into().unwrap());
    assert!(lean_sphincs::verify(&pk, &message, &sig), "top leaf {top:#x}");
    (pk, message, sig)
}

/// leanSPHINCS signatures at top leaves `2^10` and above, which the native verifier accepts, aggregate: the guest's top
/// path windows above the kept subtree run.
#[test]
fn aggregate_unkept_top_leaves() {
    let signers = [0x3FFFF, 0x2A5C3].map(lean_sphincs_signer_at_top_leaf);
    assert_eq!(prove(&[], &[], &signers).0.lean_sphincs.len(), signers.len());
}

/// The guest reads each child's root off its statement and publishes the one the
/// node picks, which must be its own with blobs: a child's root other than the one
/// its proof carries, a pick past the children, a child's root picked over the
/// node's blobs, or a membership challenge other than the root's fails the guest's run.
#[test]
fn forged_da_hints_are_rejected() {
    let child = aggregate(
        &[],
        get_signers::<StableProver>(SMALL_LEAF_SIZE),
        vec![],
        matrix(&da_rows(1, 7)).as_ref(),
        OutputClaims::All,
    )
    .unwrap();
    let forgeries: [(Forgery, bool); 4] = [
        (
            Box::new(|hints: &mut Hints| hints.entry_mut("child_da", 0)[0] += F192::ONE),
            false,
        ),
        (
            Box::new(|hints: &mut Hints| hints.entry_mut("da_pick", 0)[0] *= count(2)),
            false,
        ),
        (
            Box::new(|hints: &mut Hints| hints.entry_mut("da_pick", 0)[0] = count(0)),
            true,
        ),
        (
            Box::new(|hints: &mut Hints| hints.entry_mut("da_challenge", 0)[0] += F192::ONE),
            true,
        ),
    ];
    for (forgery, with_blobs) in forgeries {
        let blobs = if with_blobs { da_rows(1, 8) } else { vec![] };
        assert_forgery_rejected(forgery, std::slice::from_ref(&child), vec![], vec![], &blobs);
    }
}

/// The child's opening rides in as hints: a forged opened row or cap node fails the guest's Merkle check, and so does
/// a top limb forged into a deeper row's cell or a child's carried word, a position opened twice, a path tied to the one
/// before it somewhere else, a first path tied to any, and a cap leaf a path reaches left unflagged.
#[test]
fn forged_opening_hints_are_rejected() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let top = F192::new(0, 0, 1);
    let forgeries: [Forgery; 7] = [
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_leaf_rows", 0)[0] += F192::ONE),
        Box::new(move |hints: &mut Hints| hints.stream_mut("merkle_leaf_rows").last_mut().unwrap()[1] += top),
        Box::new(move |hints: &mut Hints| hints.entry_mut("child_defer", 0)[0] += top),
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_caps", 0)[4] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_slots", 1)[0] = hints.entry_mut("merkle_slots", 0)[0]),
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_slots", 1)[1] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_cap_active", 0).fill(F192::ZERO)),
    ];
    for forgery in forgeries {
        assert_forgery_rejected(forgery, std::slice::from_ref(&child), vec![], vec![], &[]);
    }
    // No path is before the first: it is tied at no cap leaf and at no level.
    for tie in [1, 2, 1 + QUERY_WINDOW_BITS] {
        let forgery = Box::new(move |hints: &mut Hints| hints.entry_mut("merkle_slots", 0)[1] = count(tie));
        assert_forgery_rejected(forgery, std::slice::from_ref(&child), vec![], vec![], &[]);
    }
}

/// An unflagged cap node unflags its children, so the root hashes every cap leaf a path reaches: with each node
/// between the root and the leaves unflagged, and the leaves the paths reach still flagged, every level is refused. A
/// node with one reached child, its left or its right, is refused where it unflags that child, which nothing else checks.
#[test]
fn an_unflagged_cap_node_unflags_its_children() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let unflag = ["flags[GEN ** (2 * node)] = 0", "flags[GEN ** (2 * node + 1)] = 0"];
    for (side, check) in unflag.into_iter().enumerate() {
        let forgery = Box::new(move |hints: &mut Hints| {
            let (flags, node) = hints
                .stream_mut("merkle_cap_active")
                .iter_mut()
                .find_map(|flags| {
                    let one =
                        |node: &usize| flags[2 * node + side] != F192::ZERO && flags[2 * node + 1 - side] == F192::ZERO;
                    let node = (2..flags.len() / 2).find(one)?;
                    Some((flags, node))
                })
                .expect("a cap node with one reached child");
            flags[node] = F192::ZERO;
        });
        let refused = refusal(
            aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
            "a cap node with one reached child unflagged",
        );
        assert_refused_at(&refused, "verify_merkle_cap", check);
    }
    for level in 0..opened_levels(&child).len() {
        let forgery = Box::new(move |hints: &mut Hints| {
            let flags = hints.entry_mut("merkle_cap_active", level);
            let leaves = flags.len() / 2;
            flags[2..leaves].fill(F192::ZERO);
        });
        let refused = refusal(
            aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
            "internal cap nodes unflagged",
        );
        // The reached leaf is a left or a right child.
        let at_cap = unflag
            .iter()
            .any(|check| refused_at(&refused, "verify_merkle_cap", check));
        assert!(at_cap, "refused where the cap check unflags a reached leaf: {refused}");
    }
}

/// Every sampled query is opened, or repeats an opened query at its position: with the last level's last position
/// left out, its query repeats no other opened query, and not itself.
#[test]
fn a_sampled_query_cannot_go_unopened() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let levels = opened_levels(&child);
    let level = levels.len() - 1;
    let (positions, path_depth) = levels[level].clone();
    let left = distinct(&positions).len() - 1;
    assert!(left > 0, "a level of one position");
    for itself in [false, true] {
        let forgery = Box::new(move |hints: &mut Hints| {
            hints.entry_mut("merkle_distinct", level)[0] = count(left);
            let slots = hints.stream_mut("merkle_slots");
            let query = slots.pop().unwrap()[0];
            let first = slots[slots.len() - left][0];
            hints.stream_mut("merkle_leaf_rows").pop();
            let siblings = hints.stream_mut("merkle_children");
            siblings.truncate(siblings.len() - path_depth);
            hints.push("merkle_repeats", vec![query, if itself { query } else { first }]);
        });
        assert_forgery_rejected(forgery, std::slice::from_ref(&child), vec![], vec![], &[]);
    }
}

/// A level's count of distinct positions is bounded where it is read, before anything loops on it or sizes a buffer
/// by it: a count past `LIG_POS_CAP` fails there.
#[test]
fn a_distinct_count_past_its_cap_is_refused_at_once() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let forgery = Box::new(|hints: &mut Hints| hints.entry_mut("merkle_distinct", 0)[0] = count(1 << 40));
    let refused = refusal(
        aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
        "a count past its cap",
    );
    assert_refused_at(&refused, "level_queries", "assert log(counts[0]) < LIG_POS_CAP");
}

/// Level 0 opens one position before its pairs exactly when it opens an odd count of them: the flag saying so is 1 or
/// g, and any other value is refused where it is read.
#[test]
fn the_odd_position_flag_is_one_or_g() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let forgery = Box::new(|hints: &mut Hints| hints.entry_mut("merkle_distinct", 0)[1] = count(2));
    let refused = refusal(
        aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
        "an odd flag past g",
    );
    assert_refused_at(&refused, "opening_queries", "assert odd_g == GEN");
}

/// A path's tie is bounded before the dispatch on it: a tie past the walk's levels is refused there.
#[test]
fn a_tie_past_the_walk_is_refused_at_once() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let ties = 2 + opened_levels(&child)[0].1;
    let forgery = Box::new(move |hints: &mut Hints| hints.entry_mut("merkle_slots", 0)[1] = count(ties));
    let refused = refusal(
        aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
        "a tie past the walk",
    );
    // The bound is inlined, and the compiled function holding it varies with the guest: the line names it.
    assert_refused_at(&refused, "", &format!("assert log(tie) < {ties}"));
}

/// Two queries at one position open it once, either of them, and the other repeats that one: not another opened
/// query, and the one that opened it repeats nothing.
#[test]
fn a_repeated_position_opens_once() {
    let signers = get_signers::<StableProver>(SMALL_LEAF_SIZE);
    let repeats = |(positions, _): &(Vec<u64>, usize)| distinct(positions).len() < positions.len();
    // The first child sampling a position twice, with its opening.
    let (child, levels) = (0..SMALL_LEAF_SIZE)
        .flat_map(|lo| (lo + 1..=SMALL_LEAF_SIZE).map(move |hi| lo..hi))
        .map(|range| prove(&[], &signers[range], &[]))
        .map(|child| (opened_levels(&child), child))
        .find_map(|(levels, child)| levels.iter().any(repeats).then_some((child, levels)))
        .expect("a child sampling a position twice");
    // The first level doing so, whose first repeat is the hints' first: of the first position it samples twice.
    let level = levels.iter().position(repeats).unwrap();
    let positions = &levels[level].0;
    let twice = |at: &u64| positions.iter().filter(|&position| position == at).count() > 1;
    let rank = distinct(positions).iter().position(twice).unwrap();
    // The levels before it open as many positions as they sample, so this is where the level's opened queries start.
    let start: usize = levels[..level].iter().map(|(positions, _)| positions.len()).sum();
    let (opener, other) = (start + rank, start + usize::from(rank == 0));
    let run = |forgery: Forgery| aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]);
    // The repeat opens the position and the query that opened it repeats: the same opening.
    let node = run(Box::new(move |hints: &mut Hints| {
        let [repeat, opened] = hints.entry_mut("merkle_repeats", 0)[..] else {
            panic!("a repeat names two queries");
        };
        assert_eq!(
            hints.entry_mut("merkle_slots", opener)[0],
            opened,
            "the query that opened it"
        );
        hints.entry_mut("merkle_slots", opener)[0] = repeat;
        *hints.entry_mut("merkle_repeats", 0) = vec![opened, repeat];
    }))
    .expect("either query opens the position");
    assert!(node.1.verify(&node.0), "verifies");
    let forgeries: [Forgery; 2] = [
        Box::new(move |hints: &mut Hints| {
            hints.entry_mut("merkle_repeats", 0)[1] = hints.entry_mut("merkle_slots", other)[0]
        }),
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_repeats", 0)[0] = hints.entry_mut("merkle_repeats", 0)[1]),
    ];
    for forgery in forgeries {
        refusal(run(forgery), "a forged repeat");
    }
}

/// The link's shape and the program's value ride in as hints: a forged table height, tallest height or pointer width
/// fails its certification, and a forged program value the link's terminal check.
#[test]
fn forged_link_hints_are_rejected() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let up = |name: &'static str, at: usize| -> Forgery {
        Box::new(move |hints: &mut Hints| {
            let entry = hints.entry_mut(name, 0);
            entry[at] *= count(1);
        })
    };
    let forgeries: [Forgery; 4] = [
        up("table_logs", 1),
        up("link_shape", 0),
        up("link_shape", 1),
        Box::new(|hints: &mut Hints| hints.entry_mut("split_values", 0)[0] += F192::ONE),
    ];
    for forgery in forgeries {
        assert_forgery_rejected(forgery, std::slice::from_ref(&child), vec![], vec![], &[]);
    }
}

#[test]
fn guest_column_selectors_match_native_eq() {
    let kbc = 18;
    let guest = guest_snippet(
        r#"    # The selector tables read whole nibbles of coordinates, zero past the stack.
    point = HeapBuf(4 * SEL_NIBBLES)
    hint_witness(point[0:MAX_STACK_LOG], "point")
    for k in unroll(MAX_STACK_LOG, 4 * SEL_NIBBLES):
        point[GEN ** k] = 0
    point1 = HeapBuf(4 * SEL_NIBBLES)
    for k in unroll(0, 4 * SEL_NIBBLES):
        point1[GEN ** k] = 1 + point[GEN ** k]
    sel_eq = selector_tables(point, point1)
    g_squares = exponent_tables()
    sel_g = g_squares * GEN ** SIZE_BITS
    offset = hint_witness("offset")
    kappa_g = hint_witness("kappa")
    weight = match(log(kappa_g), range(0, N_COLUMN_LOGS), lambda kappa: column_selector(offset, sel_eq, sel_g, kappa))
    public = GEN ** 0
    assert public[1] == weight
    return
"#,
        kbc,
    );
    let mut rng = StdRng::seed_from_u64(813);
    for mu in verifier::min_execution_stacked_log(kbc)..=verifier::MAX_STACKED_LOG {
        let mut point: Vec<F192> = (0..mu)
            .map(|_| {
                let (c0, c1) = rand::Rng::random(&mut rng);
                F192::new(c0, c1, 0)
            })
            .collect();
        point.resize(verifier::MAX_STACKED_LOG, F192::ZERO);
        for kappa in 0..=mu {
            let mask = ((1usize << mu) - 1) & !((1usize << kappa) - 1);
            for offset in [0, mask, 0x0555_5555 & mask] {
                let selector: Vec<_> = (kappa..mu)
                    .map(|k| F192::new(((offset >> k) & 1) as u64, 0, 0))
                    .collect();
                let expected = selector
                    .iter()
                    .zip(&point[kappa..mu])
                    .fold(F192::ONE, |acc, (&s, &r)| acc * (F192::ONE + s + r));
                let mut hints = Hints::default();
                hints.push("point", point.clone());
                hints.push("offset", vec![count(offset)]);
                hints.push("kappa", vec![count(kappa)]);
                let execution = execute(&guest, &hints.0, [expected, F192::ZERO]).unwrap();
                assert!(execution.unconstrained_reads.is_empty());
            }
        }
    }
}

/// The right leaf holds more claims than one loop frame of its list hashes
/// ([`CLAIM_GROUP`]), so both that leaf and the parent rebuilding it run the
/// list's group loop and then a partial last group, while the left leaf's list is
/// a partial group alone. The leaves share three signers, so the parent rebuilds the
/// right list on the walk that allows repeated slots (`child_claim_list_any`). The executor faults on a `KECCAK` block
/// across its window ([`isa::KECCAK_WINDOW`]), so the three runs also check the compiler lays the blocks out in them.
#[test]
fn aggregate_two_to_one() {
    let big = 2 * CLAIM_GROUP + 3;
    let signers = get_signers::<StableProver>(SMALL_LEAF_SIZE + big);
    let left = prove(&[], &signers[..SMALL_LEAF_SIZE], &[]);
    let right = prove(&[], &signers[SMALL_LEAF_SIZE - 3..], &[]);
    let cover = super::coverage::plan_coverage(&[], &[], &[left.clone(), right.clone()], None).unwrap();
    assert!(
        !cover.lean_xmss.children[1].is_sorted_by(|a, b| a < b),
        "the right list takes the repeated-slot walk"
    );
    // A child whose claims are out of order, or whose proof the replay cannot walk, is refused before proving.
    let node_of = |left: Node| aggregate(&[left, right.clone()], vec![], vec![], None, OutputClaims::All).err();
    let mut unsorted = left.clone();
    unsorted.0.lean_xmss.reverse();
    assert_eq!(node_of(unsorted), Some(AggregateError::InvalidChild));
    let mut cut = left.clone();
    cut.1.proof.truncate(cut.1.proof.len() / 2);
    assert_eq!(node_of(cut), Some(AggregateError::InvalidChild));
    let mut long = left.clone();
    long.1.proof.push(0);
    assert_eq!(node_of(long), Some(AggregateError::InvalidChild));
    // A flipped byte of the closing sumcheck, the last scalar, then of the final Merkle opening, which the openings
    // after the scalars put first: the replay walks it, the guest refuses.
    let summary = replay(&left);
    // 24 bytes a scalar, but a digest, one a level, travels as its 32 bytes and is read as two halves.
    let scalars = 24 * summary.read.scalars.len() - 16 * summary.read.openings.len();
    for at in [scalars - 1, scalars] {
        let mut forged = left.clone();
        forged.1.proof[at] ^= 1;
        assert!(!forged.1.verify(&forged.0));
        assert_eq!(node_of(forged), Some(AggregateError::ProvingFailed));
    }
    // A flipped byte of level 0's first sibling, read right below its rows at the proof's end: the paths climb to
    // another root, refused where it meets the commitment.
    let kbc = unified_guest().prog.len().trailing_zeros() as usize;
    let rows = std::array::from_fn(|t| summary.table_rows[t] as usize);
    let lanes = layout_of(kbc, summary.log_memory, rows).shape.n_lanes;
    let positions: Vec<u64> = summary.read.openings[0].iter().map(|path| path.leaf_index).collect();
    let mut forged = left.clone();
    let at = forged.1.proof.len() - 8 * lanes * distinct(&positions).len() - 1;
    forged.1.proof[at] ^= 1;
    let leaves = |node: &Node| {
        replay(node).read.openings[0]
            .iter()
            .map(|path| path.leaf.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(leaves(&forged), leaves(&left), "a sibling, not a row");
    let refused = refusal(
        aggregate(&[forged, right.clone()], vec![], vec![], None, OutputClaims::All),
        "a forged level-0 sibling",
    );
    assert_refused_at(&refused, "open_stacked", "level_roots[GEN ** (2 * lvl)] = root_0");
    let node = prove(&[left, right], &[], &[]);
    assert_eq!(node.0.lean_xmss.len(), SMALL_LEAF_SIZE + big);
}

/// A LeanDA payload of the most blobs a node takes, proven without signatures and published in the statement. The
/// node has to reach the native committer's root, and the aggregate verifies against the receiver's claims only.
#[test]
fn aggregate_with_a_da_payload() {
    let rows = da_rows(DA_MAX_ROWS, 97);
    let matrix = lean_da::BlobMatrix::build(&rows).unwrap();
    let node = aggregate(&[], vec![], vec![], Some(&matrix), OutputClaims::All).expect("node aggregates");
    let expected = AggregateClaims {
        da_commitment: Some(matrix.commitment()),
        ..AggregateClaims::default()
    };
    assert_eq!(node.0, expected, "the guest committed to something else");
    // The receiver's own claims verify, any others fail.
    let bytes = node.1.to_bytes();
    let received = AggregateProof::from_bytes(&bytes).unwrap();
    assert!(received.verify(&expected));
    let other = AggregateClaims {
        da_commitment: Some([0; 32]),
        ..AggregateClaims::default()
    };
    assert!(!received.verify(&other));
    let claim = (
        LeanXmssPublicKey::from_bytes(&[0; lean_xmss::PUB_KEY_SIZE]),
        [0; lean_xmss::MESSAGE_LEN],
    );
    let unsorted = AggregateClaims {
        lean_xmss: vec![claim, claim],
        ..expected.clone()
    };
    assert!(!received.verify(&unsorted));
    let trailing = AggregateProof::from_bytes(&[&bytes[..], &[0]].concat()).unwrap();
    assert!(!trailing.verify(&expected));
}

/// A node publishes a root it holds, and with blobs only their matrix's.
#[test]
fn invalid_da_selections_are_rejected_before_building_the_proof() {
    let select = AggregateClaims {
        da_commitment: Some([0xa5; 32]),
        ..AggregateClaims::default()
    };
    let blobs = matrix(&da_rows(1, 3));
    let with = |blobs: Option<&lean_da::BlobMatrix>, declare: &AggregateClaims| {
        aggregate(&[], vec![], vec![], blobs, OutputClaims::Only(declare)).unwrap_err()
    };
    assert_eq!(
        with(None, &select),
        AggregateError::InvalidInput("the requested DA root is not a child's")
    );
    let blobs_root = AggregateError::InvalidInput("a node with blobs publishes their root");
    assert_eq!(with(blobs.as_ref(), &select), blobs_root);
    assert_eq!(with(blobs.as_ref(), &AggregateClaims::default()), blobs_root);
}

/// A proof carries one blob matrix. A node without blobs passes on one child's
/// root, the first's by default or the one it selects, or none; a node with blobs
/// publishes their matrix's, whatever its children hold.
#[test]
fn a_node_passes_on_one_childs_da_root() {
    let signers = get_signers::<StableProver>(SMALL_LEAF_SIZE);
    let mut children = vec![prove(&[], &signers, &[])];
    for (n_rows, seed) in [(1, 509), (2, 510)] {
        let rows = da_rows(n_rows, seed);
        children.push(aggregate(&[], signers.clone(), vec![], matrix(&rows).as_ref(), OutputClaims::All).unwrap());
    }
    let (first, second) = (
        children[1].0.da_commitment.unwrap(),
        children[2].0.da_commitment.unwrap(),
    );
    assert_ne!(first, second);
    let pass_on = |selected: Option<Option<[u8; 32]>>, blobs: &[lean_da::Blob]| {
        let declare = selected.map(|da_commitment| AggregateClaims {
            lean_xmss: children[0].0.lean_xmss.clone(),
            lean_sphincs: vec![],
            da_commitment,
        });
        let node = aggregate(
            &children,
            vec![],
            vec![],
            matrix(blobs).as_ref(),
            declare.as_ref().map_or(OutputClaims::All, OutputClaims::Only),
        )
        .unwrap();
        assert!(node.1.verify(&node.0));
        node.0.da_commitment
    };
    assert_eq!(pass_on(None, &[]), Some(first));
    assert_eq!(pass_on(Some(Some(second)), &[]), Some(second));
    assert_eq!(pass_on(Some(None), &[]), None);
    let rows = da_rows(1, 511);
    assert_eq!(
        pass_on(None, &rows),
        Some(lean_da::BlobMatrix::build(&rows).unwrap().commitment())
    );

    // Passed on again, one level up.
    let middle = prove(&children[1..], &[], &[]);
    let top = prove(&[children[0].clone(), middle], &[], &[]);
    assert_eq!(top.0.da_commitment, Some(first));
}

/// A list hash's split is advice the guest then dispatches on, so the claim count
/// after the last group has to be bounded before the `match`: a negative
/// exponent that satisfies the product identity must fail the range check in
/// `list_split` itself, not reach the dispatch as a wild jump.
#[test]
fn list_split_rejects_a_negative_rest() {
    let guest = guest_snippet(
        r#"    n_g = hint_witness("n")
    bigs, body, rest = list_split(n_g)
    public = GEN ** 0
    assert public[1] == body
    assert public[GEN] == rest
    return
"#,
        20,
    );
    let split = |body: F192, rest: F192| {
        let mut hints = Hints::default();
        hints.push("n", vec![count(6)]);
        hints.push("signers_split", vec![count(0), body, rest]);
        execute(&guest, &hints.0, [body, rest])
    };
    // Six claims: no whole group, then six.
    assert!(split(count(0), count(6)).is_ok());
    // One group and -11 claims after it: the product identity holds, the range
    // check must not.
    let negative = count(11).inv();
    let Err(err) = split(count(1), negative) else {
        panic!("a negative last-block count was accepted");
    };
    assert!(err.to_string().contains("list_split"), "rejected elsewhere: {err}");
}

/// `grind_check` rebuilds a lane from bit windows: an honest run cannot show a proof of work
/// is checked, so this pins that a set bit below the window fails and one at or above it passes.
#[test]
fn grind_check_reads_the_low_bits() {
    let guest = guest_snippet(
        r#"    word = hint_witness("w")
    grind_check(word, exponent_tables() * GEN ** WIN_TAB_AT, 3)
    return
"#,
        20,
    );
    let check = |lane: u64| {
        let mut hints = Hints::default();
        hints.push("w", vec![F192::new(lane, 0, 0)]);
        execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
    };
    for lane in [0, 0b1000, 1 << 63, 0xFEDC_BA98_7654_3218] {
        assert!(check(lane).is_ok(), "{lane:#x} has its low 3 bits zero");
    }
    for lane in [1, 0b100, 0xFEDC_BA98_7654_321A] {
        assert!(check(lane).is_err(), "{lane:#x} has a low bit set");
    }
}

/// A grind checks the nonce it absorbs, with one scalar waiting or three: a nonce whose proof of work has a low bit set
/// is refused at the grind check.
#[test]
fn a_grind_checks_its_nonce() {
    let mut rng = StdRng::seed_from_u64(10);
    for k in [1, 3] {
        let guest = guest_snippet(
            &format!(
                r#"    tabs = exponent_tables() * GEN ** WIN_TAB_AT
    cap = StackBuf(2)
    hint_witness(cap, "cap")
    stream = HeapBuf(GEN ** {n})
    hint_witness(stream[0:{n}], "stream")
    sp = StackBuf(KECCAK_STATE)
    keccak_cells([cap[0], cap[1], 0, 0], sp, final=0)
    cursor = stream
    rate = StackBuf(8)
    for j in unroll(0, {k}):
        x, cursor = fs_next(rate, j, cursor)
    nxt = fs_absorb_nonce(sp, rate, {k}, cursor[GEN ** 0])
    challenge, pow_lane = challenge_lanes(nxt)
    grind_check(pow_lane, tabs, 16)
    return
"#,
                n = k + 1
            ),
            20,
        );
        let mut hints = Hints::default();
        let mut word = || F192::new(rand::Rng::random(&mut rng), rand::Rng::random(&mut rng), 0);
        hints.push("cap", (0..2).map(|_| word()).collect());
        hints.push("stream", (0..k + 1).map(|_| word()).collect());
        let refused = execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
            .err()
            .expect("a nonce that does not grind");
        assert_refused_at(&refused.to_string(), "", "assert rebuilt * GEN ** nbits == lane");
    }
}

/// A forged grinding nonce is refused at the grind that reads it, each at a grind of its own: the final level's query
/// nonce and the level before's.
#[test]
fn a_forged_nonce_is_refused_at_its_grind() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let summary = replay(&child);
    let kbc = unified_guest().prog.len().trailing_zeros() as usize;
    let rows = std::array::from_fn(|t| summary.table_rows[t] as usize);
    let mu = layout_of(kbc, summary.log_memory, rows).shape.mu;
    let (config, columns, _) = whir_levels(mu, summary.log_inv_rate).unwrap();
    let (folds, yr) = (*config.folds.last().unwrap(), *columns.last().unwrap());
    // Back from the stream's end: the closing sumcheck, two scalars a round, the final query nonce, the final
    // polynomial, the final level's fold rounds, two scalars each, then the level before's query nonce.
    let final_query = summary.read.scalars.len() - 1 - 2 * yr;
    let query = final_query - (1 << yr) - 2 * folds - 1;
    let nonces = [final_query, query];
    let pcs: std::collections::BTreeSet<String> = nonces
        .into_iter()
        .map(|at| {
            let forgery = Box::new(move |hints: &mut Hints| hints.entry_mut("stream", 0)[at] += F192::ONE);
            let refused = refusal(
                aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
                "a forged nonce",
            );
            assert_refused_at(&refused, "open_stacked", "assert rebuilt * GEN ** nbits == lane");
            let (_, pc) = refused.split_once(" at pc ").unwrap();
            pc.split_once(' ').unwrap().0.to_string()
        })
        .collect();
    assert_eq!(pcs.len(), nonces.len(), "each refused at its own grind");
}

/// No honest proof has a zero challenge, so `level_residual_slow`, the sum for a level with one, never runs on a real
/// opening: this pins it to the factored sum `level_residual` takes on the same level, lam^(n+2) prod_t b_t times the
/// chain, for runtime query counts n = RES_BATCH b + r.
#[test]
fn level_residual_slow_is_the_factored_sum() {
    let guest = guest_snippet(
        r#"    lam = hint_witness("lam")
    lam_n = hint_witness("lam_n")
    batches_g = hint_witness("batches")
    rest_g = hint_witness("rest")
    seed = hint_witness("seed")
    cs = HeapBuf(GEN ** 5)
    hint_witness(cs[0:5], "cs")
    positions = HeapBuf(GEN ** (Q_FOLD + 64))
    for xq in mul_range(1, batches_g ** RES_BATCH * rest_g):
        positions[xq] = seed * xq + xq
        positions[GEN ** Q_FOLD * xq] = 0
    row_d = HeapBuf(GEN ** 5)
    scale = lam * lam * lam_n
    for t in unroll(0, 5):
        b = cs[GEN ** t] * VANISH_INVS_BY_COLS[15 + t]
        row_d[GEN ** t] = (1 + cs[GEN ** t]) * (1 / b)
        scale *= b
    h, h_fold = level_residual(positions, row_d, 1 / lam, batches_g, rest_g, 5)
    slow = level_residual_slow(positions, cs, cs * GEN ** 3, lam, 1, batches_g, rest_g, 3, 2, 15)
    off = level_residual_slow(positions, cs, cs * GEN ** 3, lam, 0, batches_g, rest_g, 3, 2, 15)
    public = GEN ** 0
    assert public[1] == slow + scale * h
    assert public[1] == off
    return
"#,
        20,
    );
    let mut rng = StdRng::seed_from_u64(5);
    let mut random = || {
        let limbs: [u64; 3] = rand::Rng::random(&mut rng);
        F192::from_limbs(limbs)
    };
    for (batches, rest) in [(0, 1), (1, 0), (1, 3), (3, 7)] {
        let lam = random();
        let n = 8 * batches + rest;
        let mut hints = Hints::default();
        hints.push("lam", vec![lam]);
        hints.push("lam_n", vec![(0..n).fold(F192::ONE, |acc, _| acc * lam)]);
        hints.push("batches", vec![count(batches)]);
        hints.push("rest", vec![count(rest)]);
        hints.push("seed", vec![random()]);
        hints.push("cs", (0..5).map(|_| random()).collect());
        let execution = execute(&guest, &hints.0, [F192::ZERO, F192::ZERO]).unwrap();
        assert!(execution.unconstrained_reads.is_empty());
    }
}

/// `level0_row` and `level0_rows`, at every count of zero lanes, give the native verifier's leaf digest and fold of
/// the leaf, its zeros then the row (`verifier::whir`'s `fold_row` of the leaf reversed), and refuse a row word outside `K`.
#[test]
fn level0_rows_are_the_native_leaves() {
    const FOLDS: usize = verifier::INITIAL_FOLDING_FACTOR;
    const EQ_CELLS: usize = (2 << FOLDS) - 2;
    const EQ_START: usize = (1 << FOLDS) - 2;
    let guest = guest_snippet(
        &format!(
            r#"    zeros = hint_witness("zeros")
    alphas = HeapBuf(GEN ** {FOLDS})
    hint_witness(alphas[0:{FOLDS}], "alphas")
    eqs = HeapBuf(GEN ** {EQ_CELLS})
    eqtree(alphas, eqs, {FOLDS})
    eqw = eqs * GEN ** {EQ_START}
    want = StackBuf(6)
    hint_witness(want[0:6], "want")
    queries = HeapBuf(GEN ** (Q_FOLD + 3))
    hint_witness(queries[0:3], "points")
    h0, h1 = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: level0_row(eqw, queries, {FOLDS}, z))
    assert h0 == want[0]
    assert h1 == want[1]
    assert queries[GEN ** Q_FOLD] == want[2]
    first = queries * GEN
    second = queries * GEN ** 2
    a0, a1, b0, b1 = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: level0_rows(eqw, first, second, {FOLDS}, z))
    assert a0 == want[0]
    assert a1 == want[1]
    assert first[GEN ** Q_FOLD] == want[2]
    assert b0 == want[3]
    assert b1 == want[4]
    assert second[GEN ** Q_FOLD] == want[5]
    return
"#
        ),
        20,
    );
    let mut rng = StdRng::seed_from_u64(6);
    for z in 0..(1 << FOLDS) / 2 {
        let alphas: Vec<F192> = (0..FOLDS)
            .map(|_| {
                let limbs: [u64; 3] = rand::Rng::random(&mut rng);
                F192::from_limbs(limbs)
            })
            .collect();
        let fold = |leaf: &[u64], _x: F192| {
            let mut lanes: Vec<F192> = leaf.iter().rev().map(|&word| F192::new(word, 0, 0)).collect();
            for &alpha in &alphas {
                lanes = lanes
                    .chunks(2)
                    .map(|pair| pair[0] + alpha * (pair[0] + pair[1]))
                    .collect();
            }
            lanes[0]
        };
        let digest = |leaf: &[u64]| hash_to_scalars::<F192>(&hash_words(leaf.iter().copied()));
        let mut leaf = || -> Vec<u64> {
            let words = (z..1 << FOLDS).map(|_| rand::Rng::random(&mut rng));
            std::iter::repeat_n(0, z).chain(words).collect()
        };
        let (leaf0, leaf1) = (leaf(), leaf());
        let [x0, x1] = [(); 2].map(|()| F192::new(rand::Rng::random(&mut rng), 0, 0));
        let row = |leaf: &[u64]| -> Vec<F192> { leaf[z..].iter().map(|&word| F192::new(word, 0, 0)).collect() };
        let run = |forge: &dyn Fn(&mut Hints)| {
            let mut hints = Hints::default();
            hints.push("zeros", vec![count(z)]);
            hints.push("points", vec![x0, x0, x1]);
            hints.push("alphas", alphas.clone());
            let (d0, d1) = (digest(&leaf0), digest(&leaf1));
            hints.push(
                "want",
                vec![d0[0], d0[1], fold(&leaf0, x0), d1[0], d1[1], fold(&leaf1, x1)],
            );
            // `level0_row`'s row, then `level0_rows`' two.
            for leaf in [&leaf0, &leaf0, &leaf1] {
                hints.push("merkle_leaf_rows", row(leaf));
            }
            forge(&mut hints);
            execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
        };
        assert!(run(&|_| ()).is_ok(), "{z} zero lanes");
        // The first hinted word of the single row, the last of the pair's second.
        for (entry, word) in [(0, 0), (2, (1 << FOLDS) - z - 1)] {
            let Err(err) = run(&|hints| hints.entry_mut("merkle_leaf_rows", entry)[word] += F192::new(0, 1, 0)) else {
                panic!("a row word outside K passed, {z} zero lanes");
            };
            assert!(err.to_string().contains("K-valued"), "rejected elsewhere: {err}");
        }
    }
}

/// `walk_link` takes two paths in increasing order, tied where they part, and nothing else, at every walked depth.
/// Each path is walked into a cap of its own, so only the tie compares them: no honest proof shows it, since its
/// paths meet in one cap.
#[test]
fn walk_link_ties_consecutive_paths() {
    // A position: its path bits, then its cap leaf.
    type Position = (usize, usize);
    // A path: its position, its leaf's digest, its siblings from the leaf up.
    type Path = (Position, Hash, Vec<Hash>);
    const BITS: usize = QUERY_WINDOW_BITS;
    const CAP: usize = 1;
    const LEVELS: usize = 2;
    let mut rng = StdRng::seed_from_u64(7);
    for depth in (1..=4).map(|windows| windows * BITS) {
        let windows = depth / BITS + 1;
        let guest = guest_snippet(
            &format!(
                r#"    tabs = exponent_tables() * GEN ** WIN_TAB_AT
    wins = HeapBuf(GEN ** {both})
    hint_witness(wins[0:{both}], "wins")
    ties = StackBuf(2)
    hint_witness(ties, "ties")
    caps = HeapBuf(GEN ** 64)
    hint_witness(caps[0:64], "caps")
    flags = HeapBuf(GEN ** 32)
    none = StackBuf(1)
    none[0] = 0
    walk_a = walk_run({depth})
    hint_witness(walk_a[0:2], "leaves")
    run_a = addr(walk_a)
    walk_path(walk_a, run_a, wins, none[0], ties[0], tabs, caps, flags, {depth})
    walk_b = walk_run({depth})
    hint_witness(walk_b[0:2], "leaves")
    run_b = addr(walk_b)
    walk_path(walk_b, run_b, wins * GEN ** {windows}, run_a, ties[1], tabs, caps * GEN ** 32, flags * GEN ** 16, {depth})
    return
"#,
                both = 2 * windows
            ),
            20,
        );
        // The node of a path at a level.
        let node = |(position, leaf, siblings): &Path, level: usize| {
            let below = siblings[..level].iter().enumerate();
            below.fold(*leaf, |node, (at, sibling)| match position.0 >> at & 1 {
                0 => hash_pair(&node, sibling),
                _ => hash_pair(sibling, &node),
            })
        };
        // A path at `position` in a tree of its own.
        let path = |rng: &mut StdRng, position: Position| -> Path {
            let siblings = (0..depth).map(|_| rand::Rng::random(rng)).collect();
            (position, rand::Rng::random(rng), siblings)
        };
        // Walks `a`, then `b` tied at `tie`, each into a cap of its own, with `tops` at the leaves they reach.
        let run_into = |a: &Path, b: &Path, tie: usize, tops: [Hash; 2]| {
            let wins = |(path, leaf): Position| {
                let mask = (1 << BITS) - 1;
                (0..depth / BITS).map(move |i| path >> (BITS * i) & mask).chain([leaf])
            };
            let mut hints = Hints::default();
            hints.push("wins", wins(a.0).chain(wins(b.0)).map(count).collect());
            hints.push("ties", vec![count(0), count(tie)]);
            let mut caps = vec![F192::ZERO; 64];
            for (half, (path, top)) in [a, b].into_iter().zip(&tops).enumerate() {
                let at = 32 * half + 2 * path.0.1;
                caps[at..at + 2].copy_from_slice(&hash_to_scalars::<F192>(top));
            }
            hints.push("caps", caps);
            for (_, leaf, siblings) in [a, b] {
                hints.push("leaves", hash_to_scalars::<F192>(leaf).to_vec());
                for sibling in siblings {
                    hints.push("merkle_children", hash_to_scalars::<F192>(sibling).to_vec());
                }
            }
            execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
        };
        // Each cap leaf is its path's top node.
        let run = |a: &Path, b: &Path, tie: usize| run_into(a, b, tie, [node(a, depth), node(b, depth)]);
        let accepts = |a: &Path, b: &Path, tie: usize| {
            let execution = run(a, b, tie).expect("a tie where the paths part");
            assert!(execution.unconstrained_reads.is_empty());
        };
        for parting in 0..depth {
            // Two paths of one tree, parting at `parting`: each one's node there is the other's sibling.
            let low = |rng: &mut StdRng| rand::Rng::random_range(rng, 0..1usize << parting);
            let high = rand::Rng::random_range(&mut rng, 0..1usize << (depth - 1 - parting)) << (parting + 1);
            let (below, above) = (low(&mut rng), low(&mut rng));
            let mut a = path(&mut rng, (high | below, 5));
            let mut b = path(&mut rng, (high | 1 << parting | above, 5));
            a.2[parting] = node(&b, parting);
            b.2[parting] = node(&a, parting);
            b.2[parting + 1..].clone_from_slice(&a.2[parting + 1..]);
            accepts(&a, &b, LEVELS + parting);
            // Any other tie, the first position's among them, and the other order.
            for tie in (0..LEVELS + depth).filter(|&tie| tie != LEVELS + parting) {
                assert!(run(&a, &b, tie).is_err(), "parting at {parting}, tied at {tie}");
            }
            assert!(run(&b, &a, LEVELS + parting).is_err(), "out of order at {parting}");
            // Above where they part the two positions are one: the next bit, the next window, the cap leaf.
            for bit in [parting + 1, BITS * (parting / BITS + 1)] {
                let mut far = b.clone();
                far.0.0 ^= 1 << bit;
                let refused = bit >= depth || run(&a, &far, LEVELS + parting).is_err();
                assert!(refused, "bit {bit} apart, parting at {parting}");
            }
            let mut far = b.clone();
            far.0.1 += 1;
            let refused = run(&a, &far, LEVELS + parting).is_err();
            assert!(refused, "a cap leaf apart, parting at {parting}");
            // The second path's siblings are tied to the first: where they part to its node, which hashes its siblings
            // below, as its sibling there is to the second's node, and above to its siblings.
            for level in 0..depth {
                let mut forged = a.clone();
                forged.2[level][0] ^= 1;
                let refused = run(&forged, &b, LEVELS + parting).is_err();
                assert!(refused, "a sibling forged at {level}, parting at {parting}");
            }
        }
        // Two cap leaves, in order; then out of order, one position twice, and a tie below the cap across two cap
        // leaves.
        let mut at = |position| path(&mut rng, position);
        let (left, right) = (at((5, 4)), at((3, 5)));
        accepts(&left, &right, CAP);
        assert!(run(&right, &left, CAP).is_err(), "two cap leaves out of order");
        // A tie past the walk's levels is refused at its bound, before the dispatch on it.
        let refused = run(&left, &right, LEVELS + depth)
            .err()
            .expect("a tie past the walk")
            .to_string();
        assert_refused_at(&refused, "", &format!("assert log(tie) < {}", LEVELS + depth));
        // A path that reaches a cap leaf first hashes to it, in both of its cells.
        for (path, byte) in [(0, 0), (0, 31), (1, 0), (1, 31)] {
            let mut tops = [node(&left, depth), node(&right, depth)];
            tops[path][byte] ^= 1;
            assert!(
                run_into(&left, &right, CAP, tops).is_err(),
                "another cap leaf for path {path}"
            );
        }
        for tie in 0..LEVELS + depth {
            assert!(run(&left, &left, tie).is_err(), "a position twice, tied at {tie}");
        }
        assert!(run(&at((4, 4)), &at((5, 5)), LEVELS).is_err(), "two cap leaves' paths");
    }
}

/// `open_query` and `level_repeats` take the level's queries and no others, and give a query the fold of the query that
/// opened its position: with two of four queries opened, the two repeats must be the other two, each of an opened query
/// at its own position. The buffer has room for every level's queries, as the guest's does, so a query past the level's
/// is a cell of the next level's, which nothing wrote yet. The folds are stored last, so a query left out takes any.
#[test]
fn level_repeats_take_opened_queries() {
    let guest = guest_snippet(
        r#"    queries = HeapBuf(GEN ** (Q_FOLD + LIG_POS_CAP))
    hint_witness(queries[0:4], "positions")
    last = StackBuf(1)
    hint_witness(last, "last")
    for opened in unroll(0, 2):
        query, tie = open_query(queries, last[0])
        query[GEN ** Q_FOLD] = 7 + opened
    level_repeats(queries, GEN ** 2, GEN ** 3)
    want = StackBuf(2)
    hint_witness(want, "want")
    queries[GEN ** (Q_FOLD + 2)] = want[0]
    queries[GEN ** (Q_FOLD + 3)] = want[1]
    return
"#,
        20,
    );
    // The positions, the opened queries, each repeat with the query it names, and the openers the repeats' folds are.
    let run = |positions: [u64; 4], opened: [usize; 2], repeats: [(usize, usize); 2], want: [usize; 2]| {
        let mut hints = Hints::default();
        hints.push("positions", positions.map(|x| F192::new(x, 0, 0)).to_vec());
        hints.push("last", vec![count(3)]);
        for query in opened {
            hints.push("merkle_slots", vec![count(query), count(0)]);
        }
        for (repeat, opened) in repeats {
            hints.push("merkle_repeats", vec![count(repeat), count(opened)]);
        }
        hints.push("want", want.map(|opener| F192::new(7 ^ opener as u64, 0, 0)).to_vec());
        execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
    };
    for (positions, repeats, want) in [
        ([5, 6, 5, 6], [(2, 0), (3, 1)], [0, 1]),
        ([5, 6, 6, 5], [(3, 0), (2, 1)], [1, 0]),
        ([5, 6, 6, 6], [(2, 1), (3, 1)], [1, 1]),
    ] {
        let execution = run(positions, [0, 1], repeats, want).expect("repeats of opened queries");
        assert!(execution.unconstrained_reads.is_empty());
    }
    let refused = [
        ("another position", [5, 6, 5, 6], [0, 1], [(2, 1), (3, 1)]),
        ("itself", [5, 6, 5, 6], [0, 1], [(2, 2), (3, 1)]),
        ("a repeat", [5, 6, 6, 6], [0, 1], [(2, 1), (3, 2)]),
        ("an opened query", [5, 5, 5, 5], [0, 1], [(1, 0), (2, 0)]),
        ("one query twice", [5, 6, 5, 6], [0, 1], [(2, 0), (2, 0)]),
        ("past the queries", [5, 6, 5, 6], [0, 1], [(2, 0), (4, 1)]),
        ("a query past them", [5, 6, 5, 6], [0, 1], [(2, 0), (3, 4)]),
        ("an opening past them", [5, 6, 5, 5], [0, 4], [(2, 0), (3, 0)]),
    ];
    for (what, positions, opened, repeats) in refused {
        let all = (0..2).all(|a| (0..2).all(|b| run(positions, opened, repeats, [a, b]).is_err()));
        assert!(all, "{what}");
    }
}

/// The final level's queries are checks: `level_queries` walks each into the level's Merkle tree and checks its row's
/// fold against the final polynomial at its position (`final_folds`). At a real final level's shape, rows that fold onto
/// the polynomial pass, and a polynomial off by one in any coefficient is refused there.
#[test]
fn a_final_query_off_the_lane_is_refused() {
    let kbc = unified_guest().prog.len().trailing_zeros() as usize;
    let mu = verifier::min_execution_stacked_log(kbc);
    let (config, columns, depths) = whir_levels(mu, verifier::MIN_LOG_INV_RATE).unwrap();
    let last = config.folds.len() - 1;
    let (folds, depth, n, yr) = (config.folds[last], depths[last], config.queries[last], columns[last]);
    let (cap, per_word, n_hs) = (merkle_cap_depth(n, depth), 192 / depth, 1 << yr);
    let path_depth = depth - cap;
    let guest = guest_snippet(
        &format!(
            r#"    tabs = exponent_tables() * GEN ** WIN_TAB_AT
    queries = HeapBuf(GEN ** (Q_FOLD + LIG_POS_CAP))
    words = HeapBuf(GEN ** {words})
    hint_witness(words[0:{words}], "words")
    for k in unroll(0, {words}):
        decode_query_windows(words[GEN ** k], queries * GEN ** (k * {per_word}), tabs, {depth}, {cap})
    alphas = HeapBuf(GEN ** {folds})
    hint_witness(alphas[0:{folds}], "alphas")
    lane = HeapBuf(GEN ** {n_hs})
    hint_witness(lane[0:{n_hs}], "lane")
    hs = HeapBuf(GEN ** {n_hs})
    for c in unroll(0, {n_hs}):
        sc = 1
        for i in unroll(0, {yr}):
            if const((c // 2 ** i) % 2 == 1):
                sc = sc * VANISH_INVS_BY_COLS[{vanish} + i]
        hs[GEN ** c] = lane[GEN ** c] * sc
    root_0, root_1, lam_pow = level_queries(0, alphas, hs, queries, 1, tabs, {n}, 0, {folds}, {cells}, {depth}, {cap}, {yr}, 1)
    return
"#,
            words = n.div_ceil(per_word),
            vanish = yr * (yr + 1) / 2,
            cells = 3 * (1 << folds) / 2,
        ),
        kbc,
    );
    let mut rng = StdRng::seed_from_u64(9);
    let mut scalar = || {
        let limbs: [u64; 3] = rand::Rng::random(&mut rng);
        F192::from_limbs(limbs)
    };
    let alphas: Vec<F192> = (0..folds).map(|_| scalar()).collect();
    let lane: Vec<F192> = (0..n_hs).map(|_| scalar()).collect();
    let mut rows: Vec<Vec<F192>> = (0..1 << depth)
        .map(|_| (0..1 << folds).map(|_| scalar()).collect())
        .collect();
    let fold = |row: &[F192]| {
        let mut lanes = row.to_vec();
        for &alpha in &alphas {
            lanes = lanes
                .chunks(2)
                .map(|pair| pair[0] + alpha * (pair[0] + pair[1]))
                .collect();
        }
        lanes[0]
    };
    // The polynomial at x, sum_c p_c prod_(i in c) What_i(x), as `verifier::whir` evaluates it.
    let lane_at = |lane: &[F192], x: u64| {
        let what = verifier::Subspace::new(yr).at(verifier::K(x));
        let term = |(c, &p): (usize, &F192)| {
            let bits = (0..what.len()).filter(|i| c >> i & 1 == 1);
            bits.fold(p, |term, i| term * F192::new(what[i].0, 0, 0))
        };
        lane.iter()
            .enumerate()
            .map(term)
            .fold(F192::ZERO, |sum, term| sum + term)
    };
    // Distinct positions, each row set to fold onto the polynomial by its last lane, whose weight in the fold is the
    // product of the alphas.
    let mut positions: Vec<u64> = Vec::new();
    while positions.len() < n {
        let x = rand::Rng::random_range(&mut rng, 0..1u64 << depth);
        if !positions.contains(&x) {
            positions.push(x);
        }
    }
    let weight = alphas.iter().fold(F192::ONE, |acc, &alpha| acc * alpha);
    for &x in &positions {
        let row = &mut rows[x as usize];
        let last = row.len() - 1;
        row[last] = F192::ZERO;
        row[last] = (fold(row) + lane_at(&lane, x)) * weight.inv();
    }
    let words_of = |row: &[F192]| -> Vec<u64> { row.iter().flat_map(|w| w.to_limbs()).collect() };
    let mut tree = vec![rows.iter().map(|row| hash_words(words_of(row))).collect::<Vec<_>>()];
    while tree.last().unwrap().len() > 1 {
        let level = tree
            .last()
            .unwrap()
            .chunks(2)
            .map(|pair| hash_pair(&pair[0], &pair[1]))
            .collect();
        tree.push(level);
    }
    // The opening's hints, as `merkle_hints` gives them: the cap's nodes, node k at height depth - log2(k), flagged
    // where a path climbs; then the positions in increasing order, each tied to the one before where they part.
    let run = |lane: &[F192]| {
        let mut hints = Hints::default();
        let word = |chunk: &[u64]| {
            let mut limbs = [0u64; 3];
            for (j, &x) in chunk.iter().enumerate() {
                for bit in 0..depth {
                    let at = j * depth + bit;
                    limbs[at / 64] |= (x >> bit & 1) << (at % 64);
                }
            }
            F192::from_limbs(limbs)
        };
        hints.push("words", positions.chunks(per_word).map(word).collect());
        hints.push("alphas", alphas.clone());
        hints.push("lane", lane.to_vec());
        let node = |k: usize| match k {
            0 => [F192::ZERO; 2],
            _ => hash_to_scalars(&tree[depth - k.ilog2() as usize][k - (1 << k.ilog2())]),
        };
        hints.push("merkle_caps", (0..2 << cap).flat_map(node).collect());
        let mut active = vec![F192::ZERO; 2 << cap];
        for &x in &positions {
            let mut k = (1 << cap) + (x >> path_depth) as usize;
            while k > 1 {
                active[k] = F192::ONE;
                k /= 2;
            }
        }
        hints.push("merkle_cap_active", active);
        hints.push("merkle_distinct", vec![count(n)]);
        let mut by_position: Vec<usize> = (0..n).collect();
        by_position.sort_by_key(|&q| positions[q]);
        for (i, &q) in by_position.iter().enumerate() {
            let x = positions[q];
            let tie = match i {
                0 => 0,
                _ => match (x ^ positions[by_position[i - 1]]).ilog2() as usize {
                    parting if parting < path_depth => 2 + parting,
                    _ => 1,
                },
            };
            hints.push("merkle_slots", vec![count(q), count(tie)]);
            let words = words_of(&rows[x as usize]);
            let cells = words.as_chunks::<2>().0.iter().map(|&[w0, w1]| F192::new(w0, w1, 0));
            hints.push("merkle_leaf_rows", cells.collect());
            for (height, level) in tree[..path_depth].iter().enumerate() {
                hints.push(
                    "merkle_children",
                    hash_to_scalars(&level[(x >> height) as usize ^ 1]).to_vec(),
                );
            }
        }
        execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
    };
    assert!(
        run(&lane)
            .expect("rows on the polynomial")
            .unconstrained_reads
            .is_empty()
    );
    let check = "assert query[GEN ** Q_FOLD] == novel_eval(hs, ws, const(2 ** mu), mu)";
    for c in 0..n_hs {
        let mut off = lane.clone();
        off[c] += F192::ONE;
        let refused = run(&off).err().expect("a polynomial off the rows").to_string();
        assert_refused_at(&refused, "final_folds", check);
    }
}

/// A node takes a child proved at any rate: the guest dispatches each opening level on the child's rate.
#[test]
fn a_child_at_every_rate_aggregates() {
    StableProver::init();
    let signers = get_signers::<StableProver>(SMALL_LEAF_SIZE);
    for rate in verifier::MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE {
        let leaf = super::aggregate::<StableProver>(&[], signers.clone(), vec![], None, OutputClaims::All, rate);
        let (claims, proof, _) = leaf.expect("a leaf");
        prove(&[(claims, proof)], &[], &[]);
    }
}

/// The guest accepts committed codewords, and rejects a matrix with one symbol of
/// one row flipped, in either limb, though its root and vector are that matrix's: the row is no codeword.
#[test]
fn da_guest_checks_codeword_membership() {
    let guest = guest_snippet(
        r#"    byte_bits = HeapBuf(BYTE_VALUES)
    for v in unroll(0, BYTE_VALUES):
        byte_bits[GEN ** v] = v
    r0, r1, z = da_verify(byte_bits)
    digest = StackBuf(2)
    z_top = top_limb(z)
    z_low = z + Y_SQ * z_top
    keccak([r0, r1], [z_low, z_top], digest)
    public = GEN ** 0
    assert public[1] == digest[0]
    assert public[GEN] == digest[1]
    return
"#,
        20,
    );
    let blobs = da_rows(3, 101);
    let witness = lean_da::BlobMatrix::build(&blobs).unwrap();
    let rows: Vec<Codeword> = (0..blobs.len()).map(|i| *witness.row(i).unwrap()).collect();
    assert_eq!(da_root(&rows), witness.commitment());
    let verify = |rows: &[Codeword]| {
        let commitment = da_root(rows);
        let mut hints = Hints::default();
        hints.push(
            "da_challenge",
            vec![from_scalar(verifier::da::membership_challenge(&commitment))],
        );
        hints.push("da_n_blobs", vec![count(rows.len())]);
        for row in rows {
            for j in 0..CELLS_PER_ROW {
                let cell = &row.as_chunks::<CELL_SYMBOLS>().0[j];
                hints.push("da_symbols", cell.iter().copied().map(symbol).collect());
            }
        }
        execute(
            &guest,
            &hints.0,
            hash_to_scalars(&verifier::da::digest(Some(commitment))),
        )
    };
    assert!(verify(&rows).unwrap().unconstrained_reads.is_empty());
    for (position, flip) in [(0, 1), (BLOB_SYMBOLS + 5, 1 << 64)] {
        let mut corrupted = rows.clone();
        corrupted[1][position] ^= flip;
        assert!(verify(&corrupted).is_err(), "a flip of {flip:#x} at {position} passed");
    }
}

/// The commitment to rows that need not be codewords, rebuilt as `BlobMatrix::build` does it.
fn da_root(rows: &[Codeword]) -> Hash {
    fn root(mut level: Vec<Hash>) -> Hash {
        while level.len() > 1 {
            level = level.chunks(2).map(|pair| hash_pair(&pair[0], &pair[1])).collect();
        }
        level[0]
    }
    let cell_digest = |cell: &[u128]| hash(&cell.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>());
    let mut blob_roots: Vec<Hash> = rows
        .iter()
        .map(|row| root(row.chunks(CELL_SYMBOLS).map(cell_digest).collect()))
        .collect();
    blob_roots.resize(DA_MAX_ROWS, lean_da::root_of_padding_blob());
    let mut count = [0; 32];
    count[0] = rows.len() as u8;
    hash_pair(&root(blob_roots), &count)
}

/// Claims left undeclared take duplicate slots. The first narrowing drops every
/// claim on one message, the second all but one claim.
#[test]
fn a_node_may_publish_less_than_it_covers() {
    let at_a = get_signers::<StableProver>(3);
    let at_b = get_signers_for::<StableProver>(2, MESSAGE_B);
    let wide = prove(&[], &[at_a.clone(), at_b].concat(), &[]);
    assert_eq!(wide.0.lean_xmss.len(), 5);

    let narrowed = |declare: &AggregateClaims| {
        aggregate(
            std::slice::from_ref(&wide),
            vec![],
            vec![],
            None,
            OutputClaims::Only(declare),
        )
    };
    let only = |lean_xmss: Vec<LeanXmssClaim>| AggregateClaims {
        lean_xmss,
        ..AggregateClaims::default()
    };
    let on_b: Vec<LeanXmssClaim> = wide
        .0
        .lean_xmss
        .iter()
        .filter(|(_, message)| *message == message_for(MESSAGE_B))
        .cloned()
        .collect();
    assert_eq!(on_b.len(), 2);

    let narrow = narrowed(&only(on_b.clone())).expect("narrows to one message");
    assert!(narrow.1.verify(&narrow.0), "the one-message narrowing verifies");
    assert_eq!(narrow.0.lean_xmss, on_b);

    let one = vec![(at_a[0].0, message())];
    let part = narrowed(&only(one.clone())).expect("narrows to one claim");
    assert!(part.1.verify(&part.0), "the one-claim narrowing verifies");
    assert_eq!(part.0.lean_xmss, one);

    assert_eq!(
        narrowed(&AggregateClaims::default()).err(),
        Some(AggregateError::InvalidInput("nothing to publish")),
        "a declaration has to publish something"
    );
    let uncovered = Some(AggregateError::InvalidInput(
        "a requested claim is not covered by the inputs",
    ));
    // A pubkey that signed A only, declared on B: the cache reuses pubkeys.
    assert_eq!(
        narrowed(&only(vec![(at_a[2].0, message_for(MESSAGE_B))])).err(),
        uncovered
    );
    // A covered pubkey, against a message nobody signed.
    assert_eq!(
        narrowed(&only(vec![(at_a[0].0, message_for(MESSAGE_B + 1))])).err(),
        uncovered
    );
}

/// A raw signature whose claim goes undeclared covers a duplicate slot.
#[test]
fn raw_signatures_may_go_undeclared() {
    let b = get_signers_for::<StableProver>(1, MESSAGE_B);
    let claim_b = vec![(b[0].0, message_for(MESSAGE_B))];
    let declare = AggregateClaims {
        lean_xmss: claim_b.clone(),
        ..AggregateClaims::default()
    };
    let raw = [get_signers::<StableProver>(1), b].concat();
    let node = aggregate(&[], raw, vec![], None, OutputClaims::Only(&declare)).expect("the narrowing leaf aggregates");
    assert!(node.1.verify(&node.0), "it verifies");
    assert_eq!(node.0.lean_xmss, claim_b);
}

/// An `Only` request is the claims to publish as given: lists that are not strictly
/// sorted are refused, rather than published sorted and deduplicated, which the
/// request would then fail to verify.
#[test]
fn an_unsorted_request_is_refused() {
    let signers = get_signers::<StableProver>(2);
    let mut claims: Vec<LeanXmssClaim> = signers.iter().map(|(pk, message, _)| (*pk, *message)).collect();
    claims.sort();
    let (low, high) = (claims[0], claims[1]);
    for lean_xmss in [vec![high, low], vec![low, low, high]] {
        let declare = AggregateClaims {
            lean_xmss,
            ..AggregateClaims::default()
        };
        assert_eq!(
            aggregate(&[], signers.clone(), vec![], None, OutputClaims::Only(&declare)).err(),
            Some(AggregateError::InvalidInput(
                "the requested claim lists are not strictly sorted"
            ))
        );
    }
}

/// Repeated and single-scheme children aggregate: a leaf of each scheme alone, the same child twice, and a mixed child
/// twice beside a single-scheme child and raw signatures overlapping both. A node of more than `MAX_RECURSIONS`
/// children is refused before proving.
#[test]
fn aggregate_repeated_and_single_scheme_children() {
    let lean_xmss = get_signers::<StableProver>(4);
    let lean_sphincs = get_lean_sphincs_signers::<StableProver>(3);
    let one_xmss = prove(&[], &lean_xmss[..1], &[]);
    let one_sphincs = prove(&[], &[], &lean_sphincs[..1]);
    assert_eq!((one_xmss.0.lean_xmss.len(), one_xmss.0.lean_sphincs.len()), (1, 0));
    assert_eq!(
        (one_sphincs.0.lean_xmss.len(), one_sphincs.0.lean_sphincs.len()),
        (0, 1)
    );
    assert_eq!(prove(&[one_xmss.clone(), one_xmss.clone()], &[], &[]).0, one_xmss.0);
    let mixed = prove(&[], &lean_xmss[..3], &lean_sphincs[..2]);
    let node = prove(
        &[mixed.clone(), mixed, one_sphincs],
        &lean_xmss[2..],
        &lean_sphincs[1..],
    );
    assert_eq!((node.0.lean_xmss.len(), node.0.lean_sphincs.len()), (4, 3));
    let children = vec![one_xmss; MAX_RECURSIONS + 1];
    assert_eq!(
        aggregate(&children, vec![], vec![], None, OutputClaims::All).err(),
        Some(AggregateError::InvalidInput("more than MAX_RECURSIONS children"))
    );
}

/// A proof's bytes truncated, extended, with a bit flipped or replaced by random bytes never verify, nor panic.
#[test]
fn malformed_proof_bytes_never_verify() {
    let leaf = prove(
        &[],
        &get_signers::<StableProver>(2),
        &get_lean_sphincs_signers::<StableProver>(1),
    );
    let bytes = leaf.1.to_bytes();
    let n = bytes.len();
    let refused = |b: &[u8], what: String| {
        let verdict = std::panic::catch_unwind(|| AggregateProof::from_bytes(b).map(|proof| proof.verify(&leaf.0)));
        assert!(matches!(verdict, Ok(None | Some(false))), "{what}: {verdict:?}");
    };
    for len in (0..n).step_by(n / 97 + 1).chain([1, 15, 16, 17, n - 17, n - 16, n - 1]) {
        refused(&bytes[..len], format!("cut to {len} bytes"));
    }
    for extra in [1, 16] {
        refused(&[&bytes[..], &vec![0; extra]].concat(), format!("{extra} bytes more"));
    }
    let mut rng = StdRng::seed_from_u64(0x9e37_79b9_7f4a_7c15);
    let mut random = |below: usize| rand::Rng::random_range(&mut rng, 0..below);
    let flips: Vec<usize> = (0..64).chain(n - 64..n).chain((0..200).map(|_| random(n))).collect();
    for at in flips {
        let mut flipped = bytes.clone();
        let bit = random(8);
        flipped[at] ^= 1 << bit;
        refused(&flipped, format!("bit {bit} of byte {at} flipped"));
    }
    for _ in 0..4 {
        refused(
            &(0..n).map(|_| random(256) as u8).collect::<Vec<_>>(),
            "random bytes".into(),
        );
    }
}

/// Two messages in one tree. Signer `i` holds the same pubkey under both, at
/// different leaf indices, so its claims on B are distinct from those on A; the
/// left leaf holds one message, the right both, and the node needs a duplicate
/// slot for the claim both leaves cover.
#[test]
fn aggregate_two_messages() {
    let at_a = get_signers::<StableProver>(4);
    let at_b = get_signers_for::<StableProver>(2, MESSAGE_B);
    assert_eq!(at_a[0].0, at_b[0].0, "the cache reuses pubkeys across messages");
    assert_ne!(at_a[0].2.leaf_index(), at_b[0].2.leaf_index());
    let left = prove(&[], &at_a[..3], &[]);
    let right = prove(&[], &[&at_a[2..], &at_b[..]].concat(), &[]);
    // A pubkey of `left` signing a second message is a second claim of that pubkey.
    let crossed = prove(std::slice::from_ref(&left), &at_b[..1], &[]);
    let of_first: Vec<lean_xmss::Message> = crossed
        .0
        .lean_xmss
        .iter()
        .filter(|(pubkey, _)| *pubkey == at_a[0].0)
        .map(|(_, message)| *message)
        .collect();
    assert_eq!(of_first, vec![message(), message_for(MESSAGE_B)]);
    assert_eq!(crossed.0.lean_xmss.len(), 4);
    let node = prove(&[left, right], &[], &[]);
    let mut expected: Vec<LeanXmssClaim> = [at_a, at_b]
        .concat()
        .into_iter()
        .map(|(pubkey, message, _)| (pubkey, message))
        .collect();
    expected.sort();
    assert_eq!(node.0.lean_xmss, expected);
}

/// Claim `i` of a made-up list: distinct cells, the last one's high limb zero, as a claim's.
fn test_claim(i: usize) -> [F192; CLAIM_CELLS] {
    std::array::from_fn(|k| F192::new(i as u64 * 7919 + k as u64 + 1, (k as u64 + 1) % CLAIM_CELLS as u64, 0))
}

/// A child list walked by gaps (`child_claim_list_mono`) moves strictly forward. A
/// child may declare a claim twice, and a gap of `g^-1` would walk the copy back onto
/// the slot it just covered, with the same coverage mark, so write-once memory alone
/// would not see it: only the gap's `assert_gpow` does.
#[test]
fn a_child_walk_cannot_step_back() {
    let guest = guest_snippet(
        r#"    n_c = hint_witness("n")
    table = HeapBuf(GEN ** 16)
    hint_witness(table[0:10], "claims")
    cover = HeapBuf(GEN ** 2)
    d0, d1 = child_claim_list_digest(table, cover, GEN ** 3, GEN ** 2, n_c)
    public = GEN ** 0
    assert public[1] == d0
    assert public[GEN] == d1
    return
"#,
        20,
    );
    let claim = test_claim;
    let table: Vec<F192> = [claim(0), claim(1)].concat();
    let walk = |child: &[[F192; CLAIM_CELLS]], gaps: &[F192]| {
        let mut hints = Hints::default();
        hints.push("n", vec![count(child.len())]);
        hints.push("claims", table.clone());
        hints.push("signers_split", list_split(child.len()));
        hints.push("child_mono", vec![count(1)]);
        for &gap in gaps {
            hints.push("child_claim_gap", vec![gap]);
        }
        execute(&guest, &hints.0, claim_list_digest(child.iter().copied()))
    };
    assert!(walk(&[claim(0), claim(1)], &[count(0), count(0)]).is_ok());
    let back = count(1).inv();
    assert!(
        walk(&[claim(0), claim(0)], &[count(0), back]).is_err(),
        "a walk revisited a slot"
    );
}

/// A list hashes as [`claim_list_digest`] at every shape of its split: a last group alone, whole groups, big frames,
/// and every size of the last group. A node's own list, and a child's on both walks.
#[test]
fn claim_lists_hash_as_the_host_at_every_split() {
    const SLOTS: usize = 320;
    let checked = |list: &str| {
        guest_snippet(
            &format!(
                r#"    n_g = hint_witness("n")
    table = HeapBuf(GEN ** {cells})
{list}
    public = GEN ** 0
    assert public[1] == d0
    assert public[GEN] == d1
    return
"#,
                cells = CLAIM_CELLS * SLOTS
            ),
            20,
        )
    };
    let own = checked("    d0, d1 = claim_list_digest(table, n_g)");
    let child = checked(&format!(
        "    hint_witness(table[0:{}], \"claims\")\n    cover = HeapBuf(GEN ** {SLOTS})\n    d0, d1 = child_claim_list_digest(table, cover, GEN ** 3, n_g, n_g)",
        CLAIM_CELLS * SLOTS
    ));
    let claim = test_claim;
    let big = CLAIM_GROUP * BIG_GROUPS;
    let shapes = [big, big + CLAIM_GROUP + 1, 2 * big + 2 * CLAIM_GROUP + 5];
    for n in (0..=2 * CLAIM_GROUP + 1).chain(shapes) {
        let digest = claim_list_digest((0..n).map(claim));
        let mut hints = Hints::default();
        hints.push("n", vec![count(n)]);
        if n > 0 {
            hints.push("signers_split", list_split(n));
        }
        for i in 0..n {
            hints.push("claims", claim(i).to_vec());
        }
        assert!(execute(&own, &hints.0, digest).is_ok(), "own list of {n}");
        for mono in [false, true] {
            let mut hints = Hints::default();
            hints.push("n", vec![count(n)]);
            hints.push("claims", (0..SLOTS).flat_map(claim).collect());
            if n > 0 {
                hints.push("signers_split", list_split(n));
                hints.push("child_mono", vec![count(usize::from(mono))]);
            }
            for i in 0..n {
                let (stream, entry) = if mono {
                    ("child_claim_gap", 0)
                } else {
                    ("child_claim_index", i)
                };
                hints.push(stream, vec![count(entry)]);
            }
            assert!(
                execute(&child, &hints.0, digest).is_ok(),
                "child list of {n}, mono {mono}"
            );
        }
    }
}

/// A child's claim holds its zero bytes, its last cell's high limb: one byte of them set fails the guest's read of the
/// list, on both walks, at each byte, for a claim checked with the next one or alone.
#[test]
fn a_child_claims_zero_bytes_are_checked() {
    let n = CLAIM_GROUP + 3;
    let guest = guest_snippet(
        &format!(
            r#"    n_g = hint_witness("n")
    table = HeapBuf(GEN ** {cells})
    hint_witness(table[0:{cells}], "claims")
    cover = HeapBuf(GEN ** {n})
    d0, d1 = child_claim_list_digest(table, cover, GEN ** 3, n_g, n_g)
    public = GEN ** 0
    assert public[1] == d0
    assert public[GEN] == d1
    return
"#,
            cells = CLAIM_CELLS * n
        ),
        20,
    );
    let pair = guest_line(
        "assert_in_k(blk[CLAIM_CELLS * (2 * j) + CLAIM_CELLS - 1], blk[CLAIM_CELLS * (2 * j + 1) + CLAIM_CELLS - 1])",
    );
    let alone = guest_line("assert_in_k(blk[CLAIM_CELLS * n - 1], blk[CLAIM_CELLS * n - 1])");
    let run = |claims: &[[F192; CLAIM_CELLS]], mono: bool| {
        let mut hints = Hints::default();
        hints.push("n", vec![count(n)]);
        hints.push("claims", claims.as_flattened().to_vec());
        hints.push("signers_split", list_split(n));
        hints.push("child_mono", vec![count(usize::from(mono))]);
        for i in 0..n {
            let (stream, entry) = if mono {
                ("child_claim_gap", 0)
            } else {
                ("child_claim_index", i)
            };
            hints.push(stream, vec![count(entry)]);
        }
        execute(&guest, &hints.0, claim_list_digest(claims.iter().copied()))
    };
    let honest: Vec<_> = (0..n).map(test_claim).collect();
    // The group's first two claims, its last, alone, then the last group's second and third.
    let claims = [
        (0, pair),
        (1, pair),
        (CLAIM_GROUP - 1, alone),
        (CLAIM_GROUP + 1, pair),
        (n - 1, alone),
    ];
    for mono in [false, true] {
        assert!(run(&honest, mono).is_ok(), "the honest list, mono {mono}");
        for (i, line) in claims {
            for b in 0..8 {
                let mut forged = honest.clone();
                forged[i][CLAIM_CELLS - 1] += F192::new(0, 1 << (8 * b), 0);
                let Err(refused) = run(&forged, mono) else {
                    panic!("claim {i}, byte {b}, mono {mono}: accepted")
                };
                assert!(
                    matches!(refused.fault, Fault::NotInK { .. }) && refused.site.ends_with(&format!("(line {line})")),
                    "claim {i}, byte {b}, mono {mono}: {refused}"
                );
            }
        }
    }
}

/// Three levels, both schemes. Each node has a child of one scheme only, so it rebuilds a list empty on one side,
/// which is the only way the guest's claim-absorbing loops run over an empty range and reach their bound `log(x) <
/// log(g^0)` (unsatisfiable, so nothing may be written there). Leaves overlap in claims of each scheme, within a node
/// and across the two nodes, so the left node needs a duplicate slot and the root one in each region, each child's two
/// lists landing in their own; the root adds a raw signature of each scheme, leanXMSS on a second message, alongside its
/// children. The root's proof goes over the wire.
#[test]
fn aggregate_three_levels() {
    let xmss = get_signers::<StableProver>(17);
    let sphincs = get_lean_sphincs_signers::<StableProver>(5);
    let left = prove(
        &[prove(&[], &xmss[..6], &sphincs[..2]), prove(&[], &xmss[5..11], &[])],
        &[],
        &[],
    );
    let right = prove(
        &[prove(&[], &xmss[10..], &sphincs[1..3]), prove(&[], &[], &sphincs[3..4])],
        &[],
        &[],
    );
    let root = prove(
        &[left, right],
        &get_signers_for::<StableProver>(2, MESSAGE_B),
        &sphincs[4..],
    );
    assert_eq!(root.0.lean_xmss.len(), 17 + 2);
    assert_eq!(root.0.lean_sphincs.len(), 5, "the repeats merged");
    let received = AggregateProof::from_bytes(&root.1.to_bytes()).expect("round trip");
    assert_eq!(received.to_bytes(), root.1.to_bytes());
    assert!(received.verify(&root.0), "the receiver's claims verify");
}

/// A claim's value read off its sums, the split table's path, is the one recomputed by `Bytecode::split`, at a random
/// point and at a leaf's, where both take a fast path.
#[test]
fn deferred_values_agree_on_the_table_and_the_split() {
    let mut rng = StdRng::seed_from_u64(11);
    let limbs = (0..bytecode_vars()).map(|_| rand::Rng::random::<(u64, u64)>(&mut rng));
    let points = [
        limbs.map(|(c0, c1)| F192::new(c0, c1, 0)).collect(),
        DeferredBytecodeClaim::leaf().bytecode_point,
    ];
    StableProver::init();
    for (sums, point) in bytecode_sums::<StableProver>(&points).iter().zip(&points) {
        let value = DeferredBytecodeClaim::recompute(point.clone()).bytecode_value;
        assert_eq!(
            DeferredBytecodeClaim::from_sums(point.clone(), sums).bytecode_value,
            value
        );
    }
}

/// The guest never checks a leaf's deferred value, so a leaf proves under a false one and its VM proof verifies for
/// that statement: only the comparison that ends [`AggregateProof::verify`] rejects it.
#[test]
fn a_forged_deferred_value_is_rejected() {
    let captured = std::rc::Rc::new(std::cell::RefCell::new(None));
    let sink = captured.clone();
    let capture = move |hints: &mut Hints| *sink.borrow_mut() = Some(Hints(hints.0.clone()));
    FORGE.with(|forge| *forge.borrow_mut() = Some(Box::new(capture)));
    let (claims, honest) = prove(&[], &get_signers::<StableProver>(2), &[]);
    let mut hints = captured.take().expect("the leaf's hints");
    let defer = DeferredBytecodeClaim {
        bytecode_value: honest.defer.bytecode_value + F192::ONE,
        ..honest.defer
    };
    *hints.entry_mut("leaf_defer", 0) = vec![defer.bytecode_value];
    let public_input = statement_digest(&claims, &defer);
    let (scalars, rate) = (
        public_input.map(|x| to_scalar(&x)),
        lean_vm_core::pcs::TEST_LOG_INV_RATE,
    );
    let (proof, _) = StableProver::prove(unified_guest(), &hints.witness(), scalars, rate).expect("any leaf value");
    let pi = public_input_bytes(&public_input);
    assert!(verifier::verify_execution(unified_guest().bytecode(), &pi, &proof).is_ok());
    let forged = AggregateProof { defer, proof };
    assert!(!forged.verify(&claims));
    assert!(!AggregateProof::from_bytes(&forged.to_bytes()).unwrap().verify(&claims));
}

/// A raw signature the hint builder cannot walk is a typed error, not a panic: a leanXMSS randomizer whose digest is
/// not a codeword, and a leanSPHINCS counter that does not encode.
#[test]
fn malformed_raw_signatures_are_errors() {
    let message = message();
    let pk = LeanXmssPublicKey::from_bytes(&[0; lean_xmss::PUB_KEY_SIZE]);
    let randomizer = (0..=u8::MAX)
        .map(|byte| [byte; lean_xmss::internals::RANDOMIZER_LEN])
        .find(|r| {
            let digest = lean_xmss::internals::message_digest(
                r,
                lean_xmss::internals::pk_public_param(&pk),
                lean_xmss::internals::pk_root(&pk),
                0,
                &message,
            );
            lean_xmss::internals::codeword(&digest).is_none()
        })
        .expect("some randomizer fails the codeword");
    // Leaf index 0, then the randomizer, zero chain values, a zero path.
    let mut bytes = [0; lean_xmss::SIG_SIZE];
    bytes[4..4 + lean_xmss::internals::RANDOMIZER_LEN].copy_from_slice(&randomizer);
    let xmss = vec![(pk, message, LeanXmssSignature::from_bytes(&bytes))];

    let (public_key, signed, signature) = get_lean_sphincs_signers::<StableProver>(1).pop().expect("one signer");
    // The bottom layer's counter follows the randomizer and the FORS openings.
    let mut bytes = signature.to_bytes();
    bytes[lean_sphincs::internals::N
        + lean_sphincs::internals::FORS_TREES * lean_sphincs::internals::FORS_OPENING_SIZE] ^= 1;
    let signature = LeanSphincsSignature::from_bytes(&bytes);
    assert!(!lean_sphincs::verify(&public_key, &signed, &signature));
    let sphincs = vec![(public_key, signed, signature)];

    for (xmss, sphincs) in [(xmss, vec![]), (vec![], sphincs)] {
        assert_eq!(
            aggregate(&[], xmss, sphincs, None, OutputClaims::All).err(),
            Some(AggregateError::InvalidSignature)
        );
    }
}

/// A random `E` element.
fn random_e(rng: &mut StdRng) -> F192 {
    let (c0, c1, c2) = rand::Rng::random(rng);
    F192::new(c0, c1, c2)
}

/// `link_terminal` at every pointer width the guest dispatches, against the native summand (`link::Functionals`): the
/// chunks' eq values of the 64 bit-slices, chunk 0's shifted reads inside its window, and the mirror certificate.
#[test]
fn guest_link_terminal_matches_native_at_every_pointer_width() {
    let kbc = 16;
    let map = placeholder_map(kbc);
    let constant = |name: &str| map[&format!("{name}_PLACEHOLDER")].parse::<usize>().unwrap();
    let (n_sent, max_shift) = (constant("LINK_N_SENT"), constant("LINK_MAX_SHIFT"));
    let guest = guest_snippet(
        r#"    r = HeapBuf(MAX_PTR_WIDTH)
    hint_witness(r[0:MAX_PTR_WIDTH], "r")
    sent = HeapBuf(LINK_N_SENT + BASE_FIELD_BITS)
    hint_witness(sent[0:LINK_N_SENT + BASE_FIELD_BITS], "sent")
    shifts = HeapBuf(LINK_MAX_SHIFT)
    hint_witness(shifts[0:LINK_MAX_SHIFT], "shifts")
    nu = HeapBuf(CHUNK_CAP)
    hint_witness(nu[0:CHUNK_CAP], "nu")
    sc = HeapBuf(5)
    hint_witness(sc[0:5], "scalars")
    g_w = sc[GEN ** 0]
    assert log(g_w * INV_GEN ** BYTECODE_LOG) < LINK_W_ARMS
    done = match(log(g_w * INV_GEN ** BYTECODE_LOG), range(0, LINK_W_ARMS), lambda k: link_terminal(r, sent, sc[GEN ** 1], shifts, sc[GEN ** 2], nu, sc[GEN ** 3], sc[GEN ** 4], k + BYTECODE_LOG))
    return
"#,
        kbc,
    );
    let mut rng = StdRng::seed_from_u64(5);
    let eq_table = |p: &[F192]| -> Vec<F192> {
        (0..1usize << p.len())
            .map(|v| {
                (0..p.len()).fold(F192::ONE, |a, h| {
                    a * if v >> h & 1 == 1 { p[h] } else { F192::ONE + p[h] }
                })
            })
            .collect()
    };
    for w in kbc..=verifier::MAX_POINTER_WIDTH {
        let chunks = verifier::Chunks::new(w).unwrap();
        let d = chunks.d();
        let r: Vec<F192> = (0..verifier::MAX_POINTER_WIDTH).map(|_| random_e(&mut rng)).collect();
        let slices: Vec<F192> = (0..64).map(|_| random_e(&mut rng)).collect();
        let shifts: Vec<F192> = (0..max_shift).map(|_| random_e(&mut rng)).collect();
        let nu: Vec<F192> = (0..d).map(|_| random_e(&mut rng)).collect();
        let (coef, cert_w, rest) = (random_e(&mut rng), random_e(&mut rng), random_e(&mut rng));
        // Chunk i's first index bit and first word bit.
        let (mut index_at, mut word_at) = (vec![0usize], vec![0usize]);
        for &width in &chunks.widths {
            index_at.push(index_at.last().unwrap() + width);
            word_at.push(word_at.last().unwrap() + (1 << width));
        }
        let eqs: Vec<Vec<F192>> = (0..d).map(|i| eq_table(&r[index_at[i]..index_at[i + 1]])).collect();
        let at = |i: usize, v: usize| slices[word_at[i] + v];
        let value: Vec<F192> = (0..d)
            .map(|i| (0..eqs[i].len()).map(|v| eqs[i][v] * at(i, v)).sum())
            .collect();
        let mirrored: Vec<F192> = (0..d)
            .map(|i| (0..eqs[i].len()).map(|v| eqs[i][eqs[i].len() - 1 - v] * at(i, v)).sum())
            .collect();
        let window = eqs[0].len();
        let mut low = coef * value[0];
        for s in 1..=max_shift {
            let shifted: F192 = (0..window.saturating_sub(s)).map(|v| eqs[0][v + s] * at(0, v)).sum();
            low += shifts[s - 1] * shifted;
        }
        low = value[1..].iter().fold(low, |acc, &v| acc * v);
        let cert: F192 = (0..d)
            .map(|i| {
                let mirror = r[index_at[i]..index_at[i + 1]]
                    .iter()
                    .fold(F192::ONE, |a, &x| a * (x * x + x));
                cert_w * nu[i] * (value[i] * mirrored[i] + mirror)
            })
            .sum();
        let claim = low + cert + rest;
        let mut sent = vec![F192::ZERO; n_sent];
        sent.extend(&slices);
        let mut nu = nu;
        nu.resize(9, F192::ZERO);
        let run = |claim: F192| {
            let mut hints = Hints::default();
            hints.push("r", r.clone());
            hints.push("sent", sent.clone());
            hints.push("shifts", shifts.clone());
            hints.push("nu", nu.clone());
            hints.push("scalars", vec![count(w), coef, cert_w, rest, claim]);
            execute(&guest, &hints.0, [F192::ZERO; 2])
        };
        run(claim).unwrap_or_else(|e| panic!("width {w}: {e:?}"));
        assert!(run(claim + F192::ONE).is_err(), "width {w}: a wrong claim passes");
    }
}

/// The link's suffix products of `1 + x` (`below` at `r`, a table's corner at `chi`), at every pointer width and row
/// count, against the native ones with a challenge equal to one: a quotient of prefix products is `0/0` there.
#[test]
fn guest_suffix_products_match_native_at_a_challenge_of_one() {
    let kbc = 16;
    let width = verifier::MAX_POINTER_WIDTH;
    let guest = guest_snippet(
        r#"    r = HeapBuf(MAX_PTR_WIDTH)
    hint_witness(r[0:MAX_PTR_WIDTH], "r")
    want = HeapBuf(MAX_PTR_WIDTH + 1)
    hint_witness(want[0:MAX_PTR_WIDTH + 1], "want")
    sc = HeapBuf(2)
    hint_witness(sc[0:2], "scalars")
    out = HeapBuf(MAX_PTR_WIDTH + 1)
    g_w = sc[GEN ** 0]
    if sc[GEN ** 1] == 0:
        assert log(g_w * INV_GEN ** BYTECODE_LOG) < LINK_W_ARMS
        idx, eqzr, shz = match(log(g_w * INV_GEN ** BYTECODE_LOG), range(0, LINK_W_ARMS), lambda k: index_side(r, r, out, k + BYTECODE_LOG))
    else:
        assert log(g_w) < EQ_CHAIN_ARMS
        done = match(log(g_w), range(0, EQ_CHAIN_ARMS), lambda n: one_plus_suffixes(out, r, n))
    for k in unroll(0, MAX_PTR_WIDTH + 1):
        assert out[GEN ** k] == want[GEN ** k]
    return
"#,
        kbc,
    );
    let mut rng = StdRng::seed_from_u64(11);
    let r: Vec<F192> = (0..width).map(|_| random_e(&mut rng)).collect();
    let run = |r: &[F192], want: &[F192], n: usize, corners: bool| {
        let mut hints = Hints::default();
        hints.push("r", r.to_vec());
        hints.push("want", want.to_vec());
        hints.push("scalars", vec![count(n), if corners { F192::ONE } else { F192::ZERO }]);
        execute(&guest, &hints.0, [F192::ZERO; 2])
    };
    for (corners, sizes) in [(false, kbc..=width), (true, 1..=width)] {
        for n in sizes {
            for one in [0, n / 2, n - 1] {
                let mut r = r.clone();
                r[one] = F192::ONE;
                // The native verifier's `below(k)` and corner: the product over `r[k..n]`. Past `n` the guest writes
                // nothing, and the assert writes the cell.
                let mut want: Vec<F192> = (0..=n)
                    .map(|k| r[k..n].iter().fold(F192::ONE, |a, &x| a * (F192::ONE + x)))
                    .collect();
                want.resize(width + 1, F192::ZERO);
                run(&r, &want, n, corners).unwrap_or_else(|e| panic!("n {n}, one at {one}: {e:?}"));
                want[one + 1] += F192::ONE;
                assert!(
                    run(&r, &want, n, corners).is_err(),
                    "n {n}, one at {one}: a wrong product passes"
                );
            }
        }
    }
}

/// `link_rounds`, four rounds a loop frame then a `link_rounds_last` arm, against `link_round` run as many times in a
/// row: the same challenges, cursor, claim and sponge, at every remainder and over several frames.
#[test]
fn guest_link_rounds_match_a_plain_loop_of_link_round() {
    let cases: Vec<(usize, usize)> = (0..=13)
        .chain([26])
        .flat_map(|count| [1usize, 3, 7].map(|n_tail| (count, n_tail)))
        .collect();
    let mut main = String::new();
    for (count, n_tail) in &cases {
        main += &format!(
            r#"    st = HeapBuf(13)
    hint_witness(st[0:13], "st")
    stream = HeapBuf(400)
    hint_witness(stream[0:400], "stream")
    cl0 = hint_witness("cl")
    point = HeapBuf(32)
    sp_a, cur_a, cl_a = link_rounds(st, stream, cl0, point, GEN ** {count}, {n_tail})
    sp = st
    cur = stream
    cl = cl0
    for i in unroll(0, {count}):
        o = StackBuf(3)
        sp = link_round(sp, cur, cl, o, {n_tail})
        assert o[0] == point[GEN ** i]
        cur = o[1]
        cl = o[2]
    assert cur == cur_a
    assert cl == cl_a
    no_rate = StackBuf(8)
    s_a, c_a = squeeze(sp_a, no_rate, 0)
    s_b, c_b = squeeze(sp, no_rate, 0)
    assert c_a == c_b
"#
        );
    }
    main += "    return\n";
    let guest = guest_snippet(&main, 18);
    let mut rng = StdRng::seed_from_u64(11);
    let mut hints = Hints::default();
    for _ in &cases {
        // A state's cells are KECCAK cells, their top limb zero.
        let cell = |rng: &mut StdRng| {
            let (c0, c1) = rand::Rng::random(rng);
            F192::new(c0, c1, 0)
        };
        hints.push("st", (0..13).map(|_| cell(&mut rng)).collect());
        hints.push("stream", (0..400).map(|_| random_e(&mut rng)).collect());
        hints.push("cl", vec![random_e(&mut rng)]);
    }
    execute(&guest, &hints.0, [F192::ZERO; 2]).unwrap();
}

/// The guest's `message_squeeze` and `squeeze_packed` against the native sponge, at every message length mod 4 and
/// every remainder arm of `squeeze_packed`'s loop of four permutations a frame, then a plain squeeze after both.
#[test]
fn guest_message_and_packed_squeeze_match_the_native_sponge() {
    use fiat_shamir_prover::FiatShamirState;
    let cases = [
        (4usize, 1usize),
        (5, 2),
        (6, 3),
        (7, 4),
        (1, 5),
        (9, 7),
        (66, 8),
        (3, 13),
    ];
    let mut main = String::new();
    for (n, p) in cases {
        main += &format!(
            r#"    seed = StackBuf(4)
    hint_witness(seed, "seed")
    sp = StackBuf(KECCAK_STATE)
    keccak_cells([seed[0], seed[1], seed[2], seed[3]], sp, final=0)
    msg = HeapBuf({n})
    hint_witness(msg[0:{n}], "msg")
    exp = HeapBuf({e})
    hint_witness(exp[0:{e}], "exp")
    fs, c = message_squeeze(fs_ptr(sp), msg, {n})
    assert c == exp[GEN ** 0]
    out = HeapBuf({o})
    end = squeeze_packed(fs, out, GEN ** {p})
    for i in unroll(0, {o}):
        assert out[GEN ** i] == exp[GEN ** (1 + i)]
    no_rate = StackBuf(8)
    s2, c2 = squeeze(end, no_rate, 0)
    assert c2 == exp[GEN ** {last}]
"#,
            e = 4 * p + 2,
            o = 4 * p,
            last = 4 * p + 1,
        );
    }
    main += "    return\n";
    let guest = guest_snippet(&main, 18);
    let mut rng = StdRng::seed_from_u64(5);
    let mut streams = Vec::new();
    for (n, p) in cases {
        let words: [u64; 8] = std::array::from_fn(|_| rand::Rng::random(&mut rng));
        let seed: Vec<F192> = words.chunks(2).map(|w| F192::new(w[0], w[1], 0)).collect();
        let mut fs = FiatShamirState::<F192>::new(words[..4].try_into().unwrap(), words[4..].try_into().unwrap());
        let msg: Vec<F192> = (0..n).map(|_| random_e(&mut rng)).collect();
        for &x in &msg {
            fs.observe(x);
        }
        let mut expected = vec![fs.sample()];
        expected.extend(fs.sample_packed(4 * p));
        expected.push(fs.sample());
        streams.push((seed, msg, expected));
    }
    let run = |streams: &[(Vec<F192>, Vec<F192>, Vec<F192>)]| {
        let mut hints = Hints::default();
        for (seed, msg, expected) in streams {
            hints.push("seed", seed.clone());
            hints.push("msg", msg.clone());
            hints.push("exp", expected.clone());
        }
        execute(&guest, &hints.0, [F192::ZERO; 2])
    };
    run(&streams).unwrap();
    // A wrong message challenge, packed challenge or last challenge fails.
    for (case, (_, p)) in cases.into_iter().enumerate() {
        let mut wrong = streams.clone();
        wrong[case].2[[0, 4 * p, 4 * p + 1][case % 3]] += F192::ONE;
        assert!(run(&wrong).is_err(), "case {case}: a wrong challenge passes");
    }
}

/// `ring_rows`, eight coordinates a loop frame then an `rs_eq_rows_all` arm, against `rs_eq_rows` one coordinate at a
/// time, at every remainder and over several frames.
#[test]
fn guest_ring_rows_match_one_coordinate_at_a_time() {
    let counts = 0..=24;
    let mut main = String::new();
    for count in counts.clone() {
        main += &format!(
            r#"    zs = HeapBuf(32)
    hint_witness(zs[0:32], "zs")
    ps = HeapBuf(32)
    hint_witness(ps[0:32], "ps")
    c = HeapBuf(64)
    hint_witness(c[0:64], "c")
    rows = HeapBuf(({count} + 1) * 64)
    ring_rows(rows, zs, ps, c, GEN ** {count})
    ref = HeapBuf(({count} + 1) * 64)
    for k in unroll(0, 64):
        ref[GEN ** k] = c[GEN ** k]
    for m in unroll(0, {count}):
        nxt = rs_eq_rows(ref * GEN ** (64 * m), zs * GEN ** m, ps * GEN ** m, 1)
    for k in unroll(0, ({count} + 1) * 64):
        assert ref[GEN ** k] == rows[GEN ** k]
"#
        );
    }
    main += "    return\n";
    let guest = guest_snippet(&main, 18);
    let mut rng = StdRng::seed_from_u64(12);
    let mut hints = Hints::default();
    for _ in counts {
        hints.push("zs", (0..32).map(|_| random_e(&mut rng)).collect());
        hints.push("ps", (0..32).map(|_| random_e(&mut rng)).collect());
        hints.push("c", (0..64).map(|_| random_e(&mut rng)).collect());
    }
    execute(&guest, &hints.0, [F192::ZERO; 2]).unwrap();
}

/// The guest's `JUMP` identities, its own text from the row side's base terms, at random sent values and challenges
/// against the native ones (`verifier::layout`'s `JUMP` constraints): a guest that dropped or changed one would differ.
#[test]
fn guest_jump_identities_match_native() {
    use verifier::layout::{OP_JUMP, tables};
    let block = |from: &str, to: &str| {
        let start = GUEST_SOURCE.find(from).expect("the block's first line");
        assert_eq!(GUEST_SOURCE.matches(from).count(), 1, "{from}");
        let end = start + GUEST_SOURCE[start..].find(to).expect("the block's last line") + to.len();
        GUEST_SOURCE[start..end].to_string()
    };
    let state = block(
        "        pc_t = sent[GEN ** STATE_PC[t]]\n",
        "nx1 = link_form(sent, STATE_NEXT1[t])\n",
    );
    let jump = block(
        "        if const(t == TABLE_JUMP):\n",
        "            table_base = table_base + eq_tau * ids\n",
    );
    let main = format!(
        r#"    sent = HeapBuf(LINK_N_SENT)
    hint_witness(sent[0:LINK_N_SENT], "sent")
    sc = HeapBuf(5)
    hint_witness(sc[0:5], "scalars")
    jump_0 = sc[GEN ** 0]
    jump_1 = sc[GEN ** 1]
    jump_2 = sc[GEN ** 2]
    jump_3 = sc[GEN ** 3]
    eq_tau = 1
    for t in unroll(TABLE_JUMP, TABLE_JUMP + 1):
{state}        table_base = 0
{jump}        assert table_base == sc[GEN ** 4]
    return
"#
    );
    let kbc = 18;
    let map = placeholder_map(kbc);
    let guest = guest_snippet(&main, kbc);
    // The sent run is each table's non-pointer columns, in table then column order.
    let tables = tables();
    let mut at = 0;
    let mut sent_pos = Vec::new();
    for table in &tables {
        let pointers = table.links.pointers();
        let pos: Vec<Option<usize>> = (0..table.width())
            .map(|c| {
                (!pointers.contains(&c)).then(|| {
                    at += 1;
                    at - 1
                })
            })
            .collect();
        sent_pos.push(pos);
    }
    assert_eq!(at.to_string(), map["LINK_N_SENT_PLACEHOLDER"]);
    let jump = &tables[OP_JUMP];
    let named = |name: &str| jump.columns.iter().position(|c| c == name).unwrap();
    let ids = ["v_cond", "w", "b", "v_pc", "v_fp"].map(|c| sent_pos[OP_JUMP][named(c)].unwrap().to_string());
    assert_eq!(map["JUMP_IDS_PLACEHOLDER"], format!("[{}]", ids.join(", ")));
    let mut rng = StdRng::seed_from_u64(0x7a);
    for _ in 0..20 {
        let sent: Vec<F192> = (0..at).map(|_| random_e(&mut rng)).collect();
        let columns: Vec<verifier::E> = (sent_pos[OP_JUMP].iter())
            .map(|p| to_scalar(&p.map_or_else(|| random_e(&mut rng), |p| sent[p])))
            .collect();
        let alphas: Vec<F192> = (0..4).map(|_| random_e(&mut rng)).collect();
        let want = ((jump.constraints)(&columns).into_iter())
            .zip(&alphas)
            .fold(F192::ZERO, |acc, (id, &a)| acc + a * from_scalar(id));
        let run = |want: F192| {
            let mut hints = Hints::default();
            hints.push("sent", sent.clone());
            hints.push("scalars", [alphas.clone(), vec![want]].concat());
            execute(&guest, &hints.0, [F192::ZERO; 2])
        };
        run(want).unwrap_or_else(|e| panic!("{e:?}"));
        assert!(run(want + F192::ONE).is_err(), "a wrong sum passes");
    }
}

/// The guest's memory budget, `NodeWitness.memoryBudget` in `formal/Statement/LeanVmGuestCompleteness.lean`: the
/// words a node's run may use, by its children, the claims their lists hold, its raw signatures and its blob matrix's
/// rows (`None` without one). A node within `2^24` of it keeps its memory, its cycles and so its pointer width within
/// `MAX_WIDTH`.
fn memory_budget(children: usize, child_claims: usize, xmss: usize, sphincs: usize, blob_rows: Option<usize>) -> usize {
    let blobs = blob_rows.map_or(0, |rows| 131_072 + 122_000 * rows);
    66 * child_claims + 505_777 * children + 1_530 * xmss + 8_060 * sphincs + blobs + 42_648
}

/// The guest's memory against its budget ([`memory_budget`]): each shape's run within it, its cycles below its memory,
/// and each item's increment within its coefficient. Run after a change to the guest's memory per item, with
/// `-- --ignored --nocapture`; the coefficients are the formal statement's, proved there of the compiled guest.
#[test]
#[ignore]
fn guest_memory_within_its_budget() {
    StableProver::init();
    let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
    let run = |children: &[Node], xmss: &[LeanXmssSigner], sphincs: &[LeanSphincsSigner], blobs: usize| {
        let matrix = matrix(&da_rows(blobs, 5));
        let (claims, proof, stats) = super::aggregate::<StableProver>(
            children,
            xmss.to_vec(),
            sphincs.to_vec(),
            matrix.as_ref(),
            OutputClaims::All,
            rate,
        )
        .expect("aggregates");
        let child_claims: usize = children
            .iter()
            .map(|(c, _)| c.lean_xmss.len() + c.lean_sphincs.len())
            .sum();
        let rows = (blobs > 0).then_some(blobs);
        let budget = memory_budget(children.len(), child_claims, xmss.len(), sphincs.len(), rows);
        let used = stats.memory_used;
        println!(
            "children={} child_claims={child_claims} xmss={} sphincs={} blobs={blobs}: memory={used} cycles={} budget={budget}",
            children.len(),
            xmss.len(),
            sphincs.len(),
            stats.cycles
        );
        assert!(used <= budget, "within the budget");
        assert!(stats.cycles < used, "cycles below the memory");
        ((claims, proof), used)
    };
    let increment = |what: &str, (low, high): (usize, usize), allowed: usize| {
        println!("{what}: {} words, {allowed} allowed", high.saturating_sub(low));
        assert!(high <= low + allowed, "{what} within its coefficients");
    };
    let xmss = get_signers::<StableProver>(1025);
    let sphincs = get_lean_sphincs_signers::<StableProver>(96);
    let (wide, x_low) = run(&[], &xmss[..512], &[], 0);
    let (wider, x_high) = run(&[], &xmss[..1024], &[], 0);
    increment("512 leanXMSS", (x_low, x_high), 512 * 1_530);
    let (_, s_low) = run(&[], &[], &sphincs[..32], 0);
    let (_, s_high) = run(&[], &[], &sphincs, 0);
    increment("64 leanSPHINCS", (s_low, s_high), 64 * 8_060);
    let (_, b_low) = run(&[], &xmss[..512], &[], 8);
    let (_, b_high) = run(&[], &xmss[..512], &[], 16);
    increment("a matrix of 8 blob rows", (x_low, b_low), 131_072 + 8 * 122_000);
    increment("8 blob rows", (b_low, b_high), 8 * 122_000);
    let small = run(&[], &xmss[..8], &[], 0).0;
    let (_, c_low) = run(&vec![small.clone(); 4], &xmss[..512], &[], 0);
    let (_, c_high) = run(&vec![small; 8], &xmss[..512], &[], 0);
    increment("4 children", (c_low, c_high), 4 * (505_777 + 8 * 66));
    // Children with longer lists and larger proofs, the claims' cost and the proofs' within the budget.
    run(&vec![wide; 4], &xmss[..512], &[], 0);
    run(&vec![wider.clone(); 2], &[], &[], 0);
    run(&vec![wider.clone(); 4], &[], &sphincs, 16);
    // The costliest claim: a child repeating its sibling's claims around one of its own, so that they take duplicate
    // slots out of order (`child_claim_list_any`).
    let around = run(std::slice::from_ref(&wider), &xmss[1024..], &[], 0).0;
    let own = around
        .0
        .lean_xmss
        .iter()
        .position(|claim| !wider.0.lean_xmss.contains(claim));
    assert!(
        own.is_some_and(|i| i + 1 < around.0.lean_xmss.len()),
        "a claim of its own before the last"
    );
    let (_, d_low) = run(std::slice::from_ref(&wider), &[], &[], 0);
    let (_, d_high) = run(&[wider, around], &[], &[], 0);
    increment(
        "a child of 1025 claims, 1024 out of order",
        (d_low, d_high),
        505_777 + 1_025 * 66,
    );
}
