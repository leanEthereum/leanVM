use super::cells::{cell_bytes, count, low_limb, symbol};
use super::child::{QUERY_WINDOW_BITS, merkle_cap_depth, whir_levels};
use super::deferred::{DeferredBytecodeClaim, bytecode_sums, bytecode_value, bytecode_vars};
use super::error::AggregateError;
use super::guest::{GUEST_SOURCE, compile_guest, unified_guest};
use super::hints::{
    DIGIT_GROUP, FORGE, Forgery, Hints, LX_WINDOW, REFUSAL, SubHints, digit_hints, key_stream, lean_pcs_claim_hints,
    lean_sphincs_hints, lean_sphincs_hints_at, lean_xmss_hints, lean_xmss_q, value_slot, value_slots,
};
use super::placeholders::placeholder_map;
use super::proof::{AggregateProof, decode, encode};
use super::statement::{
    BIG_GROUPS, CLAIM_CELLS, CLAIM_GROUP, CLAIM_HINT, PCS_CELLS, claim_list_digest, frame_parts, lean_pcs_cells,
    lean_sphincs_claim_cells, lean_sphincs_claim_hint, lean_xmss_claim_cells, lean_xmss_claim_hint, list_split,
    statement_digest,
};
use super::*;
use dispatch::TieredProver;
use fiat_shamir_prover::merkle::{hash_to_scalars, hash_words};
use isa::Program;
use keccak256::{hash, hash_pair};
use lean_da::{BLOB_SYMBOLS, CELL_SYMBOLS, CELLS_PER_ROW, Codeword, DA_MAX_ROWS, Hash};
use lean_pcs_verifier::{Commitment, Digest as PcsDigest, PcsClaim};
use lean_sphincs::LeanSphincsSignature;
use lean_vm_core::cpu::{Fault, execute, from_scalar, layout_of, public_input_bytes, to_scalar};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::{F64, F192};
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

/// [`aggregate`](super::aggregate) on the prover at the test rate, without the statistics.
fn aggregate(
    children: &[Node],
    raw_lean_xmss: Vec<LeanXmssSigner>,
    raw_lean_sphincs: Vec<LeanSphincsSigner>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
) -> Result<Node, AggregateError> {
    TieredProver::init();
    let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
    super::aggregate(children, raw_lean_xmss, raw_lean_sphincs, vec![], blobs, output, rate)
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

/// A level's distinct positions, in increasing order.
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
        (16, "c6e666a6d1ebb92180d45d3492b0dcaea636f6c98dcfa9ab3d0565bb5e6b3a30"),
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

/// The bottom layer's first chain the guest walks, off its digits (`sp_digits` entry 0): a chain at its last digit is
/// its own end, its start in `wots_chain` entry 0 unread.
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

/// What the guest's `claim_cells` writes from a raw signature's claim hint `h`, `R`'s hinted last four bytes `r`, FRAME
/// and `tail`, the digest input's bytes after the message: the claim's cells, then the digest input's cells 1 to 8.
fn guest_claim_cells(h: &[F192], r: F192, frame: &[u8; 20], tail: F192) -> ([F192; CLAIM_CELLS], [F192; 8]) {
    assert_eq!(h.len(), CLAIM_HINT);
    let (x32, y) = (count(32), F192::new(0, 1, 0));
    let (frame0, frame_rest) = frame_parts(frame);
    let q = h[3] + x32 * h[4];
    let d1 = r + x32 * h[0] + y * (h[1] + x32 * h[2]);
    let close = F192::new(1 << 63, 0, 0);
    let input = [
        d1,
        q + y * h[6],
        h[7] + y * (h[5] + frame0),
        frame_rest,
        h[8] + y * h[9],
        h[10] + y * h[11],
        h[12] + y * tail,
        close,
    ];
    let claim = [
        h[6] + y * h[7],
        d1 + r + h[5],
        q + y * h[8],
        h[9] + y * h[10],
        h[11] + y * h[12],
    ];
    (claim, input)
}

/// The digest's block as the guest spells it, the hinted randomizer's first cell then [`guest_claim_cells`]'s input
/// cells, as bytes: its rate, the ninth cell's high limb zero.
fn guest_digest_block(rnd: &[F192], input: &[F192; 8]) -> Vec<u8> {
    assert_eq!(input[7].c1, 0, "the block ends in the ninth cell's low limb");
    let mut block = cell_bytes([rnd[0]].into_iter().chain(*input));
    block.truncate(keccak256::RATE);
    block
}

/// A leanXMSS claim's hint and a signature's witness are the native verification's inputs as the guest's rows read
/// them: the claim cells the guest writes from the hint are the claim's, its key's root, `P` and the message, and with
/// the hinted randomizer, FRAME and the leaf index's bytes off its hinted windows they spell the digest's padded
/// block, at a leaf index whose four bytes differ. Honest runs and the forgery tests cover the rest of the witness.
#[test]
fn lean_xmss_witness_is_the_native_verification() {
    use lean_xmss::internals::*;
    let (message, e) = (message(), 0xB2D0_5EFF);
    let key = CraftedKey::new(e, e);
    let (randomizer, x) = key.randomizer(e, TARGET_SUM);
    let (pk, sig) = (key.pk, key.signature(&randomizer, &x));
    assert!(lean_xmss::verify(&pk, &message, &sig));
    let hints = lean_xmss_hints(&pk, &sig, &message).unwrap();
    let stream = |name: &str| stream_entries(&hints, name);
    let (h, rnd, his) = (&stream("lx_claim")[0], &stream("lx_rand")[0], &stream("lx_index")[0]);
    // The index's bytes, most significant first, each a window, then the padding's first byte.
    let byte = |w: usize| if w == 3 { his[3] } else { his[w] + count(8) * his[w + 1] };
    let tail = byte(3) + count(8) * byte(2) + count(16) * byte(1) + count(24) * byte(0) + count(32);
    let (claim, input) = guest_claim_cells(h, rnd[1], &FRAME, tail);
    assert_eq!(claim, lean_xmss_claim_cells(&(pk, message)));
    let raw = [&pk_root(&pk)[..], pk_public_param(&pk), &message].concat();
    assert_eq!(cell_bytes(claim), raw);
    let (e, pp) = (sig.leaf_index(), pk_public_param(&pk));
    let digest_input = digest_input(sig_randomizer(&sig), pp, pk_root(&pk), e, &message);
    let block = guest_digest_block(rnd, &input);
    assert!(block.iter().copied().eq(keccak256::pad(&digest_input)));
}

/// A leanSPHINCS claim's hint and a signature's witness are the native verification's inputs as the guest's rows read
/// them: the claim cells the guest writes from the hint are the claim's, its key's root, `PK.seed` and the message, and
/// with the hinted randomizer and FRAME they spell `H_msg`'s padded block. Honest runs and the forgery tests cover the
/// rest of the witness.
#[test]
fn lean_sphincs_witness_is_the_native_verification() {
    use lean_sphincs::internals::*;
    let (pk, message, sig) = get_lean_sphincs_signers(1).remove(0);
    let hints = lean_sphincs_hints(&pk, &sig, &message).unwrap();
    let stream = |name: &str| stream_entries(&hints, name);
    let (h, rnd) = (&stream("sp_claim")[0], &stream("sp_rand")[0]);
    // The padding's first byte right after the message.
    let (claim, input) = guest_claim_cells(h, rnd[1], &FRAME, F192::ONE);
    assert_eq!(claim, lean_sphincs_claim_cells(&(pk, message)));
    let raw = [&pk_root(&pk)[..], pk_seed(&pk), &message].concat();
    assert_eq!(cell_bytes(claim), raw);
    let digest_input = digest_input(sig_randomizer(&sig), pk_seed(&pk), pk_root(&pk), &message);
    let block = guest_digest_block(rnd, &input);
    assert!(block.iter().copied().eq(keccak256::pad(&digest_input)));
}

/// A leaf of both schemes, each list in its own region, with no blobs and so no root. One leanSPHINCS pubkey signs
/// two messages, the repeat the statement allows: two claims, ordered by the pair, each needing its own signature.
/// Generated here rather than cached, the cache holding one message per pubkey.
#[test]
fn aggregate_mixed_leaf() {
    let secret_key = [77; lean_sphincs::SECRET_KEY_LEN];
    let public_key = lean_sphincs::key_gen(&secret_key);
    let mut sphincs = get_lean_sphincs_signers(3);
    for tag in [3u8, 9] {
        let signed: lean_sphincs::Message = std::array::from_fn(|i| tag.wrapping_mul(i as u8 + 1));
        sphincs.push((public_key, signed, lean_sphincs::sign(&secret_key, &signed)));
    }
    let leaf = prove(&[], &get_signers(3), &sphincs);
    assert_eq!((leaf.0.lean_xmss.len(), leaf.0.lean_sphincs.len()), (3, 5));
    assert_eq!(leaf.0.lean_xmss[0].1, message());
    assert_eq!(leaf.0.da_commitment, None);
    let twice: Vec<_> = leaf.0.lean_sphincs.iter().filter(|(pk, _)| *pk == public_key).collect();
    assert!(
        twice.len() == 2 && twice[0].1 < twice[1].1,
        "the same pubkey twice, ordered by the message"
    );
}

/// Bit `b` of a cell, its low limb's bits first.
fn bit(b: u32) -> F192 {
    match b {
        0..64 => F192::new(1 << b, 0, 0),
        64..128 => F192::new(0, 1 << (b - 64), 0),
        _ => F192::new(0, 0, 1 << (b - 128)),
    }
}

/// Flips byte `at` of a key's stream, the padded input `P | ADRSc | values` ([`key_stream`]), at a value the guest does
/// not read from a slot: in entry `entry` of the hinted `grid`, its cells up to the one before `last`, or in cell
/// `last`, in `edges`' entry 0 at `edge`: the cell's low limb, then its high limb's bytes before the padding.
fn forge_stream_byte(
    grid: &'static str,
    entry: usize,
    last: usize,
    edges: &'static str,
    edge: usize,
    at: usize,
) -> Forgery {
    let (k, b) = (at / 16, (at % 16) as u32);
    Box::new(move |hints: &mut Hints| {
        let first = last - hints.entry_mut(grid, entry).len();
        match k {
            k if k < last => hints.entry_mut(grid, entry)[k - first] += bit(8 * b),
            _ if b < 8 => hints.entry_mut(edges, 0)[edge] += bit(8 * b),
            _ => hints.entry_mut(edges, 0)[edge + 1] += bit(8 * (b - 8)),
        }
    })
}

/// The stream byte of byte `b` of a key's value `i`.
fn stream_byte(i: usize, b: usize) -> usize {
    lean_xmss::internals::PREFIX_LEN + lean_xmss::internals::N * i + b
}

/// A leanSPHINCS signature's digest and openings are bound in-circuit: a node whose hints change an index part,
/// dispatch an index window, a FORS half or a digit other than the digest's, change a FORS high half's or a top
/// window's part of an address or the digest's bits no window reads, put one of those out of its range, flip a bit of
/// the randomizer, a FORS secret or sibling, a counter, a chain's start, a byte of a value slot past its value, a byte
/// of the roots' stream or a key's stream or of their edges, or the claim's hint, or swap two FORS secrets, two FORS
/// trees' siblings, two layers' siblings or two layers' counters fails the guest's run.
#[test]
fn forged_lean_sphincs_hints_are_rejected() {
    use super::hints::{SP_LAST, SP_ROOTS_LAST};
    let signers = get_lean_sphincs_signers(1);
    let tail = F192::new(1 << 32, 0, 0);
    let mut forgeries: Vec<Forgery> = vec![
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_index", 0)[2] += F192::new(1 << 9, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_claim", 0)[12] += F192::new(0, 1 << 63, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_claim", 0)[2] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_claim", 0)[8] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_q", 3)[0] += F192::new(1 << 32, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_q", 12)[5] += F192::new(1 << 56, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_q", 0)[2] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_top_q", 0)[0] += F192::new(1 << 32, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_top_q", 0)[13] += F192::new(1 << 56, 0, 0)),
        Box::new(|hints: &mut Hints| hints.stream_mut("sp_fors").swap(1, 2)),
        Box::new(|hints: &mut Hints| hints.stream_mut("sp_fors_sibs").swap(0, 1)),
        Box::new(|hints: &mut Hints| hints.stream_mut("sp_sibs").swap(0, 1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_sibs", 2)[13] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_sibs", 2)[35] += F192::new(1 << 24, 0, 0)),
        Box::new(move |hints: &mut Hints| hints.entry_mut("sp_sibs", 2)[35] += tail),
        Box::new(|hints: &mut Hints| hints.stream_mut("sp_ctr").swap(0, 1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_windows", 0)[25] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_digits", 1)[17] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_junk", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_junk", 0)[0] += F192::new(0, 1, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_junk", 0)[0] += F192::new(1 << 32, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_junk", 0)[2] *= count(64)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_rand", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_rand", 0)[1] += F192::new(1 << 15, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors", 13)[1] += F192::ONE),
        Box::new(move |hints: &mut Hints| hints.entry_mut("sp_fors", 13)[1] += tail),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_ctr", 1)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| {
            let i = first_walked_sp_chain(hints);
            hints.entry_mut("wots_chain", 0)[2 * i + 1] += F192::ONE
        }),
        Box::new(|hints: &mut Hints| {
            let i = first_walked_sp_chain(hints);
            hints.entry_mut("wots_chain", 0)[2 * i + 1] += F192::new(1 << 24, 0, 0)
        }),
        Box::new(move |hints: &mut Hints| {
            let i = first_walked_sp_chain(hints);
            hints.entry_mut("wots_chain", 0)[2 * i + 1] += tail
        }),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_sibs", 5)[4] += F192::new(0, 1 << 60, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_fors_sibs", 5)[3] += F192::new(1 << 16, 0, 0)),
        Box::new(move |hints: &mut Hints| hints.entry_mut("sp_fors_sibs", 5)[3] += tail),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_sibs", 1)[5] += F192::new(1 << 16, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_roots", 0)[7] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_stream", 2)[10] += F192::ONE),
    ];
    // Each edge out of K, a low limb flipped, a high limb's bytes past their width.
    for k in 0..8 {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("sp_edges", 0)[k] += F192::new(0, 1, 0)
        }));
    }
    for k in [0, 2, 4, 6] {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("sp_edges", 0)[k] += F192::ONE
        }));
    }
    for (k, width) in [(1, 48), (3, 16), (5, 16), (7, 16)] {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("sp_edges", 0)[k] += F192::new(1 << width, 0, 0)
        }));
    }
    // Root c's byte b, of trees whose nodes the guest places there; the first two roots are value slots.
    for (c, b) in [(2, 0), (2, 9), (7, 9), (16, 19)] {
        forgeries.push(forge_stream_byte(
            "sp_roots",
            0,
            SP_ROOTS_LAST,
            "sp_edges",
            0,
            stream_byte(c, b),
        ));
    }
    // A layer's chain end, in its stream.
    for (layer, i, b) in [(0, 2, 0), (1, 20, 9), (2, 39, 19)] {
        forgeries.push(forge_stream_byte(
            "sp_stream",
            layer,
            SP_LAST,
            "sp_edges",
            2 + 2 * layer,
            stream_byte(i, b),
        ));
    }
    // The guest's SP_INDEX_PARTS.
    for k in 0..14 {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("sp_index", 0)[k] += F192::ONE
        }));
    }
    for k in 0..5 {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("sp_index_windows", 0)[k] *= count(1)
        }));
    }
    for forgery in forgeries {
        assert_forgery_rejected(forgery, &[], vec![], signers.clone(), &[]);
    }
}

/// [`lean_xmss_hints`] restates `lean_xmss::verify`'s walk: on valid signatures, and on the same with one byte
/// changed at random, the leaf index and the randomizer more often than their share, it gives a witness exactly when
/// `lean_xmss::verify` accepts.
#[test]
fn lean_xmss_hints_agree_with_verify() {
    let mut rng = StdRng::seed_from_u64(29);
    let head = 4 + lean_xmss::internals::RANDOMIZER_LEN;
    for (pk, message, signature) in get_signers(17) {
        assert!(lean_xmss_hints(&pk, &signature, &message).is_ok());
        let bytes = signature.to_bytes();
        for flip in 0..80 {
            let mut bytes = bytes;
            let end = if flip < 64 { lean_xmss::SIG_SIZE } else { head };
            bytes[rand::Rng::random_range(&mut rng, 0..end)] ^= rand::Rng::random_range(&mut rng, 1..=u8::MAX);
            let sig = LeanXmssSignature::from_bytes(&bytes);
            let verdict = lean_xmss::verify(&pk, &message, &sig);
            assert_eq!(lean_xmss_hints(&pk, &sig, &message).is_ok(), verdict);
        }
    }
}

/// A leanXMSS signature's leaf index, codeword and hashed values are bound in-circuit: a node whose hints change a
/// byte of the index or move all of it consistently, dispatch a path window other than the index's, dispatch a digit
/// group other than the digest's, change a window's part of an address, or flip a bit of the randomizer, a chain's
/// start, the end of a chain walked or not, a sibling, a byte of a value slot past its value, the stream's edge or the
/// claim's hint, or put the edge past its width, fails the guest's run.
#[test]
fn forged_lean_xmss_hints_are_rejected() {
    use super::hints::LX_LAST;
    use lean_xmss::internals::*;
    let signers = get_signers(1);
    let (pk, message, sig) = &signers[0];
    let (p, e) = (pk_public_param(pk), sig.leaf_index());
    let x = codeword(&message_digest(sig_randomizer(sig), p, pk_root(pk), e, message)).unwrap();
    // A chain at its last digit is its own end, its start unread; the guest walks the others. The first two chains'
    // ends are value slots, the others the stream's.
    let walked = (2..V).find(|&i| usize::from(x[i]) < CHAIN_LEN - 1).unwrap();
    let unwalked = (2..V).find(|&i| usize::from(x[i]) == CHAIN_LEN - 1).unwrap();
    let start = x.iter().position(|&digit| usize::from(digit) < CHAIN_LEN - 1).unwrap();
    let tail = F192::new(1 << 32, 0, 0);
    let mut forgeries: Vec<Forgery> = vec![
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_index", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_windows", 0)[0] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_digits", 0)[0] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_rand", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_rand", 0)[1] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_rand", 0)[1] += F192::new(1 << 15, 0, 0)),
        // The one entry holds every chain's start, a slot each; a walked one's is read.
        Box::new(move |hints: &mut Hints| hints.entry_mut("wots_chain", 0)[2 * start + 1] += F192::ONE),
        Box::new(move |hints: &mut Hints| hints.entry_mut("wots_chain", 0)[2 * start + 1] += F192::new(1 << 24, 0, 0)),
        Box::new(move |hints: &mut Hints| hints.entry_mut("wots_chain", 0)[2 * start + 1] += tail),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_q", 0)[0] += F192::new(1 << 40, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_q", 0)[7] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_q", 0)[8] += F192::new(1 << 56, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_q", 0)[23] += F192::new(1 << 32, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_sibs", 0)[16] += F192::new(0, 1 << 60, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_sibs", 0)[63] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_stream", 0)[40] += F192::new(0, 1 << 60, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_stream_edge", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_stream_edge", 0)[0] += F192::new(0, 1, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_stream_edge", 0)[1] += F192::new(0, 1, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_stream_edge", 0)[1] += F192::new(1 << 16, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[0] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[2] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[3] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[4] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[5] += F192::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[7] += F192::new(1 << 48, 0, 0)),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_claim", 0)[12] += F192::ONE),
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
    for group in [7, 8, 15, 16, 19] {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("lx_digits", 0)[group] *= count(1)
        }));
    }
    // Byte `b` of chain `i`'s end, a walked one's and an unwalked one's, the first in the stream and the last, in its
    // edge.
    let ends = [walked, unwalked].into_iter().flat_map(|i| [0, 9, 19].map(|b| (i, b)));
    for (i, b) in ends.chain([(2, 0), (V - 1, 19)]) {
        forgeries.push(forge_stream_byte(
            "lx_stream",
            0,
            LX_LAST,
            "lx_stream_edge",
            0,
            stream_byte(i, b),
        ));
    }
    // A sibling's byte past its value.
    for z in [0, 7, 8, 31] {
        forgeries.push(Box::new(move |hints: &mut Hints| {
            hints.entry_mut("lx_sibs", 0)[2 * z + 1] += tail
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
    let signers = get_signers(2);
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

/// Sets `stream`'s entry 0 cell `k` of the node's first raw signature of `scheme` (`"lx"` or `"sp"`) to `value` and, if
/// `declare`, declares the claim the guest writes from its claim hint then ([`guest_claim_cells`]).
fn forge_claim_hint(scheme: &'static str, stream: &'static str, k: usize, value: F192, declare: bool) -> Forgery {
    Box::new(move |hints: &mut Hints| {
        hints.entry_mut(stream, 0)[k] = value;
        let hint = hints.entry_mut(&format!("{scheme}_claim"), 0).clone();
        let (claim, _) = guest_claim_cells(&hint, F192::ZERO, &[0; 20], F192::ZERO);
        if declare {
            *hints.entry_mut("claims", 0) = claim.to_vec();
        }
    })
}

/// A raw signature's hinted claim values and `R`'s last four bytes are bounded where the guest reads them, before any
/// of the signature's hashes: a value past its width fails the guest's run where it bounds that value. `P`'s words, the
/// root's last bytes and `R`'s last bytes are each below `2^32`, so in `K`, as a value slot's second cell: a value past
/// `2^32` declared as the claim the guest writes from it, or outside `K` beside the claim's own cells. Every other
/// value is in `K` (`assert_in_k`), one outside it beside the claim's own cells, as a claim cell outside `K` fails the
/// list's hash. A value with its top limb set (bit 128) fails the same check, `R`'s first 16 bytes included.
#[test]
fn forged_claim_cells_are_rejected() {
    let (lean_xmss, lean_sphincs) = (get_signers(1), get_lean_sphincs_signers(1));
    let schemes = [
        ("lx", "verify_lean_xmss", (lean_xmss, vec![])),
        ("sp", "verify_lean_sphincs", (vec![], lean_sphincs)),
    ];
    for (scheme, function, (raw, sphincs)) in schemes {
        let claim: &'static str = format!("{scheme}_claim").leak();
        let rand: &'static str = format!("{scheme}_rand").leak();
        let run = |forgery: Forgery| aggregate_forged(forgery, &[], raw.clone(), sphincs.clone(), &[]);
        // The host's hint, declared as the guest writes it: the claim's own cells.
        let honest = Box::new(move |hints: &mut Hints| {
            let value = hints.entry_mut(claim, 0)[0];
            forge_claim_hint(scheme, claim, 0, value, true)(hints)
        });
        run(honest).expect("the claim's own cells");
        let words = (0..6).map(|k| (claim, k, 32, true));
        let limbs = (0..CLAIM_HINT).map(|k| (claim, k, 64, k < 6));
        let tops = (0..CLAIM_HINT).map(|k| (claim, k, 128, k < 6));
        let rands = [
            (rand, 1, 32, true),
            (rand, 1, 64, true),
            (rand, 0, 128, true),
            (rand, 1, 128, true),
        ];
        let cases = words.chain(limbs).chain(tops).chain(rands);
        for (stream, k, b, ranged) in cases {
            let forgery = Box::new(move |hints: &mut Hints| {
                let value = hints.entry_mut(stream, 0)[k] + bit(b);
                forge_claim_hint(scheme, stream, k, value, b == 32)(hints)
            });
            let refused = refusal(run(forgery), "a claim value past its width");
            let at = refused_source(&refused);
            let expected = match ranged {
                true => [function, "range_row"].contains(&at.0) && at.1.starts_with("keccak_row("),
                false => at.0 == function && at.1.starts_with("assert_in_k(h["),
            };
            assert!(expected, "{stream} {k}, bit {b}: {refused}");
        }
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

/// A declared claim is the bytes its signature's check writes: a declared claim one bit off, in a byte of the root, of
/// `P` or of the message, fails the guest's run at the check's write of that cell.
#[test]
fn declared_claims_are_the_checked_bytes() {
    // Cell and bit: the root's first bytes, its last and `P`'s first, `P`'s last and the message's first, then the
    // message's.
    let flips = [
        (0, 0),
        (0, 127),
        (1, 0),
        (1, 31),
        (1, 32),
        (1, 127),
        (2, 0),
        (2, 63),
        (2, 64),
        (2, 127),
        (3, 0),
        (3, 127),
        (4, 0),
        (4, 127),
    ];
    let writes = [
        "signer[GEN ** 0] = ",
        "signer[GEN] = ",
        "signer[GEN ** 2] = ",
        "signer[GEN ** 3] = ",
        "signer[GEN ** 4] = ",
    ];
    let (lean_xmss, lean_sphincs) = (get_signers(1), get_lean_sphincs_signers(1));
    let schemes = [
        (
            lean_xmss_claim_cells(&(lean_xmss[0].0, lean_xmss[0].1)),
            (lean_xmss, vec![]),
        ),
        (
            lean_sphincs_claim_cells(&(lean_sphincs[0].0, lean_sphincs[0].1)),
            (vec![], lean_sphincs),
        ),
    ];
    for (claim, (raw, sphincs)) in schemes {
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
                function == "claim_cells" && line.starts_with(writes[cell]),
                "cell {cell}, bit {b}: {refused}"
            );
        }
    }
}

/// A leanXMSS key whose chain starts the test holds: the one-time key at leaf index `e`, under a path of made-up
/// siblings that the root folds as leaf index `folded`, but for level 0's, the one-time key at `folded ^ 1`
/// ([`Self::valid_signature`]).
struct CraftedKey {
    e: u32,
    folded: u32,
    starts: [lean_xmss::internals::Digest; lean_xmss::internals::V],
    leaf: lean_xmss::internals::Digest,
    path: [lean_xmss::internals::Digest; lean_xmss::LOG_LIFETIME],
    pk: LeanXmssPublicKey,
}

impl CraftedKey {
    const PP: lean_xmss::internals::PublicParam = [0x51; lean_xmss::internals::PUBLIC_PARAM_LEN];

    fn new(e: u32, folded: u32) -> Self {
        use lean_xmss::internals::*;
        let starts: [Digest; V] = std::array::from_fn(|i| [i as u8 + 1; N]);
        let leaf_at = |e: u32| wots_pk(&Self::PP, e, &chain_ends(&Self::PP, e, &[0; V], &starts));
        let leaf = leaf_at(e);
        let mut path: [Digest; lean_xmss::LOG_LIFETIME] = std::array::from_fn(|level| [level as u8 + 0x80; N]);
        path[0] = leaf_at(folded ^ 1);
        let fold = |level: usize, j: usize, children: &[Digest; 2]| node(&Self::PP, level, j as u32, children);
        let root = keccak256::path_fold(leaf, folded as usize, &path, fold);
        let pk = LeanXmssPublicKey::from_bytes([Self::PP, root].as_flattened().try_into().unwrap());
        Self {
            e,
            folded,
            starts,
            leaf,
            path,
            pk,
        }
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
        self.signature_at(self.e, &self.path, randomizer, x)
    }

    /// A signature the native verifier accepts, of [`message`]: at leaf index `folded ^ 1`, whose one-time key is
    /// level 0's sibling.
    fn valid_signature(&self) -> LeanXmssSignature {
        let e = self.folded ^ 1;
        let (randomizer, x) = self.randomizer(e, lean_xmss::internals::TARGET_SUM);
        let mut path = self.path;
        path[0] = self.leaf;
        let signed = self.signature_at(e, &path, &randomizer, &x);
        assert!(lean_xmss::verify(&self.pk, &message(), &signed));
        signed
    }

    fn signature_at(
        &self,
        e: u32,
        path: &[lean_xmss::internals::Digest; lean_xmss::LOG_LIFETIME],
        randomizer: &[u8; lean_xmss::internals::RANDOMIZER_LEN],
        x: &[u8; lean_xmss::internals::V],
    ) -> LeanXmssSignature {
        use lean_xmss::internals::*;
        let values: [Digest; V] = std::array::from_fn(|i| chain(&Self::PP, e, i, 0, x[i] as usize, self.starts[i]));
        let parts = [
            &e.to_be_bytes()[..],
            &randomizer[..],
            values.as_flattened(),
            path.as_flattened(),
        ];
        LeanXmssSignature::from_bytes(parts.concat().as_slice().try_into().unwrap())
    }
}

/// Hands the guest the randomizer and the chain values of `opening` at `key`'s leaf index, with the digits `x`, and the
/// stream of the ends they walk to.
fn forge_opening(key: &CraftedKey, opening: &LeanXmssSignature, x: [u8; lean_xmss::internals::V]) -> Forgery {
    use lean_xmss::internals::*;
    let (randomizer, values, e) = (*sig_randomizer(opening), *sig_chain_values(opening), key.e);
    let (grid, edge) = key_stream(chain_ends(&CraftedKey::PP, e, &x, &values).as_flattened());
    let siblings = value_slots(sig_path(opening));
    Box::new(move |hints: &mut Hints| {
        *hints.entry_mut("lx_rand", 0) = value_slot(&randomizer).to_vec();
        *hints.entry_mut("lx_digits", 0) = digit_hints(&x, DIGIT_GROUP, lean_xmss::internals::CHAIN_LEN);
        *hints.entry_mut("lx_stream", 0) = grid;
        *hints.entry_mut("lx_stream_edge", 0) = edge.to_vec();
        *hints.entry_mut("lx_sibs", 0) = siblings;
        *hints.stream_mut("wots_chain") = vec![value_slots(&values)];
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

/// Hands the guest `opening` at `key`'s leaf index ([`forge_opening`]) under a path folded as `path_index`'s
/// ([`forge_path_index`]): every hint of a signature but its claim's.
fn forge_signature(
    key: &CraftedKey,
    opening: &LeanXmssSignature,
    x: [u8; lean_xmss::internals::V],
    path_index: u32,
) -> Forgery {
    let (opening, path, e) = (forge_opening(key, opening, x), forge_path_index(path_index), key.e);
    Box::new(move |hints: &mut Hints| {
        opening(hints);
        path(hints);
        hints.entry_mut("lx_index", 0)[0] = F192::new(e.into(), 0, 0);
    })
}

/// Each of the guest's leanXMSS checks alone rejects a signature that the native verifier rejects, on keys whose
/// chain starts the test holds:
/// - the target sum: an opening consistent but for its digit sum, one less or one more;
/// - the digits: digits other than the digest's, of the target sum, with the chain values they open;
/// - the digest's index: the codeword of another leaf index's digest under the same randomizer, opened at this one;
/// - the index: a one-time key at one leaf index under a path folded as another's, the path's index hinted;
/// - the root: the same key, with the hints of its signature at that leaf index.
///
/// Each aggregates a signature the native verifier accepts, the guest handed the forgery's hints. The honest signature
/// aggregates with its hints written by the same forging helpers.
#[test]
fn forged_lean_xmss_signatures_are_rejected() {
    use lean_xmss::internals::TARGET_SUM;
    let message = message();
    let (e, other) = (0xB2D0_5EFF, 0x4D2F_A100);
    let (key, split) = (CraftedKey::new(e, e), CraftedKey::new(e, other));
    let (randomizer, x) = key.randomizer(e, TARGET_SUM);
    let signed = key.signature(&randomizer, &x);
    assert!(lean_xmss::verify(&key.pk, &message, &signed));
    FORGE.with(|forge| *forge.borrow_mut() = Some(forge_signature(&key, &signed, x, e)));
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
    let valid = split.valid_signature();
    for (what, path_index) in [("index not the path's", other), ("root not the path's", e)] {
        let forgery = forge_signature(&split, &at_key, split_x, path_index);
        cases.push((what.into(), &split, &valid, at_key.clone(), forgery));
    }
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
    fn path(
        &self,
        key: &lean_sphincs::internals::OtsKey,
    ) -> (Vec<lean_sphincs::internals::Digest>, lean_sphincs::internals::Digest) {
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
    fn randomizer(
        &self,
        root: &lean_sphincs::internals::Digest,
        message: &lean_sphincs::Message,
    ) -> lean_sphincs::internals::Digest {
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
        let mut opened = Vec::new();
        let signature = self.sign_by(r, idx, leaves, |layer, key, signed| {
            let (counter, mut x) = (0u32..)
                .map(|c| (c, digits(&encoding(&self.p, key, signed, c))))
                .filter(|(_, x)| x.iter().map(|&d| usize::from(d)).sum::<usize>() == sums[layer])
                .nth(skip[layer])
                .unwrap();
            open(layer, &mut x);
            opened.push(x);
            (counter, x)
        });
        (signature, opened)
    }

    /// The signature with randomizer `r` at index `idx` and FORS leaves `leaves`, layer `l`'s one-time key, signing
    /// `signed`, opened at the digits `x` with the counter `c` that `choose(l, key, signed)` gives as `(c, x)`.
    fn sign_by(
        &self,
        r: &lean_sphincs::internals::Digest,
        idx: u64,
        leaves: &[usize; lean_sphincs::internals::FORS_TREES],
        mut choose: impl FnMut(
            usize,
            &lean_sphincs::internals::OtsKey,
            &lean_sphincs::internals::Digest,
        ) -> (u32, [u8; lean_sphincs::internals::V]),
    ) -> LeanSphincsSignature {
        use lean_sphincs::internals::*;
        let sk = &self.sk;
        let (mut signed, fors) = fors_open(sk, &OtsKey::of_index(0, idx), leaves);
        let mut bytes = r.to_vec();
        for tree in &fors {
            bytes.extend(tree.secret());
            bytes.extend(tree.path().as_flattened());
        }
        for layer in 0..LAYERS {
            let key = OtsKey::of_index(layer, idx);
            let (counter, x) = choose(layer, &key, &signed);
            bytes.extend(counter.to_be_bytes());
            bytes.extend(wots_open(sk, &key, &x).as_flattened());
            let (path, root) = self.path(&key);
            bytes.extend(path.as_flattened());
            signed = root;
        }
        LeanSphincsSignature::from_bytes(bytes.as_slice().try_into().unwrap())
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
    let (function, line) = refused_source(refused);
    function == "verify_lean_sphincs"
        && ["d[0] = acc0", "d[1] = acc1 + "]
            .iter()
            .any(|check| line.starts_with(check))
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

/// A valid leanSPHINCS signature of [`message`] under the test key, layer `l` signed with the first counter from
/// `from[l]` whose codeword `want(l, x)` accepts; and its counters.
fn lean_sphincs_signer_where(
    from: [u32; 3],
    want: impl Fn(usize, &[u8; lean_sphincs::internals::V]) -> bool,
) -> (LeanSphincsSigner, [u32; 3]) {
    use lean_sphincs::internals::*;
    let key = SphincsKey::new([0x5a; lean_sphincs::SECRET_KEY_LEN]);
    let message = message();
    let r = key.randomizer(pk_root(&key.pk), &message);
    let (idx, leaves) = digest_fields(&message_digest(&r, &key.p, pk_root(&key.pk), &message));
    let mut counters = [0; 3];
    let signature = key.sign_by(&r, idx, &leaves, |layer, ots, signed| {
        let (counter, x) = (from[layer]..)
            .find_map(|c| Some(c).zip(codeword(&encoding(&key.p, ots, signed, c)).filter(|x| want(layer, x))))
            .unwrap();
        counters[layer] = counter;
        (counter, x)
    });
    assert!(lean_sphincs::verify(&key.pk, &message, &signature));
    ((key.pk, message, signature), counters)
}

/// A leanSPHINCS signature whose counters are above `2^24`, their first two bytes distinct, aggregates: the guest
/// hashes each of a counter's four bytes where the encoding's input holds it. A counter below `2^16` has its first two
/// bytes zero, so it does not tell them apart.
#[test]
fn lean_sphincs_counters_above_2_24_aggregate() {
    let (signer, counters) = lean_sphincs_signer_where([0xA1B2_C3D4, 0xFF80_0000, 0x0100_0000], |_, _| true);
    for counter in counters {
        let bytes = counter.to_be_bytes();
        assert_ne!(bytes[0], bytes[1], "{counter:#x}");
    }
    prove(&[], &[], &[signer]);
}

/// A leanSPHINCS signature whose first two chains are at the top digit, each its own end in the one-time key's first
/// value slots, aggregates: both chains in the bottom layer, chain 0 alone in the middle one, chain 1 alone and the
/// last chain in the top one.
#[test]
fn lean_sphincs_top_digit_first_chains_aggregate() {
    use lean_sphincs::internals::V;
    let top = |x: &[u8; V], i: usize| usize::from(x[i]) + 1 == lean_sphincs::internals::CHAIN_LEN;
    let (signer, _) = lean_sphincs_signer_where([0; 3], |layer, x| match layer {
        0 => top(x, 0) && top(x, 1),
        1 => top(x, 0) && !top(x, 1),
        _ => !top(x, 0) && top(x, 1) && top(x, V - 1),
    });
    prove(&[], &[], &[signer]);
}

/// A leanSPHINCS claim binds the key and the message: a signature consistent in every hash under a key with another
/// root, the digest over that root, fails past the digest, at the top node's write of the root; a valid signature of
/// another message fails at the digest.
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

/// A byte hinted in the exponent, a leanXMSS digit group, a counter's or the digest's last, is range checked: one at
/// 256 fails at the check, before the byte table's read or the dispatch on it.
#[test]
fn hinted_bytes_are_range_checked() {
    let (lean_xmss, lean_sphincs) = (get_signers(1), get_lean_sphincs_signers(1));
    let cases = [
        ("lx_digits", 0, 3, "main", "assert log(groups[g]) < DIGIT_GROUPS"),
        ("sp_ctr", 0, 0, "sp_layer", "assert log(e) < BYTE_VALUES"),
        ("sp_ctr", 1, 2, "sp_layer", "assert log(e) < BYTE_VALUES"),
        ("sp_junk", 0, 1, "main", "assert log(junk[1]) < 256"),
    ];
    for (stream, entry, byte, function, check) in cases {
        let forgery: Forgery = Box::new(move |hints: &mut Hints| hints.entry_mut(stream, entry)[byte] = count(256));
        let refused = refusal(
            aggregate_forged(forgery, &[], lean_xmss.clone(), lean_sphincs.clone(), &[]),
            stream,
        );
        assert_refused_at(&refused, function, check);
    }
}

/// The codeword's last two bytes are the digest's: a leanXMSS opening and a leanSPHINCS layer's, each consistent but
/// for two digits of those bytes moved apart, their sum kept, fail where the guest compares the bytes.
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
        witness.push(("wots_chain", value_slots(layer.wots())));
    }
    let refused = refusal(
        aggregate_forged(replace_streams(witness), &[], vec![], signer, &[]),
        "leanSPHINCS",
    );
    assert_refused_at(&refused, "sp_layer", "enc[1] = encoded_hi");
}

/// A FORS tree's root is the one its opening reaches: a tree opened at another secret fails, its top node writing
/// another root into the FORS key's stream.
#[test]
fn a_fors_root_is_its_trees() {
    use lean_sphincs::internals::*;
    let signers = get_lean_sphincs_signers(1);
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
    let forgery: Forgery =
        Box::new(move |hints: &mut Hints| *hints.entry_mut("sp_fors", c) = value_slot(&secret).to_vec());
    let refused = refusal(
        aggregate_forged(forgery, &[], vec![], signers.clone(), &[]),
        "another FORS secret",
    );
    assert!(!refused_at_the_digest(&refused), "refused past the digest: {refused}");
}

/// Signatures aggregate at leaf indices `0`, `2^32 - 1`, both sides of the top path window's first boundary, and one
/// whose four bytes differ.
#[test]
fn aggregate_boundary_leaf_indices() {
    let message = message();
    let signer = |e: u32| {
        let key = CraftedKey::new(e, e);
        let (randomizer, x) = key.randomizer(e, lean_xmss::internals::TARGET_SUM);
        (key.pk, message, key.signature(&randomizer, &x))
    };
    let indices = [0, 0x00FF_FFFF, 0x0100_0000, 0xB2D0_5EFF, u32::MAX];
    let signers: Vec<LeanXmssSigner> = indices.into_iter().map(signer).collect();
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
    let signers = [0xFFFFF, 0xAA555].map(lean_sphincs_signer_at_top_leaf);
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
        get_signers(SMALL_LEAF_SIZE),
        vec![],
        matrix(&da_rows(1, 7)).as_ref(),
        OutputClaims::All,
    )
    .unwrap();
    let forgeries: [(Forgery, bool); 5] = [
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
        (
            Box::new(|hints: &mut Hints| hints.entry_mut("da_n_blobs", 0)[0] = count(0)),
            true,
        ),
    ];
    for (forgery, with_blobs) in forgeries {
        let blobs = if with_blobs { da_rows(1, 8) } else { vec![] };
        assert_forgery_rejected(forgery, std::slice::from_ref(&child), vec![], vec![], &blobs);
    }
}

/// The child's opening rides in as hints: a forged opened row or cap node fails the guest's Merkle check, and so does
/// a top limb forged into a deeper row's cell or a child's carried word, a position opened twice, a path tied to the
/// one before it somewhere else, a first path tied to any, and a cap leaf a path reaches left unflagged.
#[test]
fn forged_opening_hints_are_rejected() {
    let child = prove(&[], &get_signers(SMALL_LEAF_SIZE), &[]);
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
    // No path is before the first: it is tied at no cap leaf, at no level and to no path at its position.
    let path_depth = opened_levels(&child)[0].1;
    for tie in [1, 2, 1 + QUERY_WINDOW_BITS, path_depth + 2] {
        let forgery = Box::new(move |hints: &mut Hints| hints.entry_mut("merkle_slots", 0)[1] = count(tie));
        assert_forgery_rejected(forgery, std::slice::from_ref(&child), vec![], vec![], &[]);
    }
}

/// An unflagged cap node unflags its children, so the root hashes every cap leaf a path reaches: with each node
/// between the root and the leaves unflagged, and the leaves the paths reach still flagged, every level is refused. A
/// node with one reached child, its left or its right, is refused where it unflags that child, which nothing else
/// checks.
#[test]
fn an_unflagged_cap_node_unflags_its_children() {
    let child = prove(&[], &get_signers(SMALL_LEAF_SIZE), &[]);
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

/// A path's tie is bounded before the dispatch on it: a tie past the walk's levels and the same position is refused
/// there.
#[test]
fn a_tie_past_the_walk_is_refused_at_once() {
    let child = prove(&[], &get_signers(SMALL_LEAF_SIZE), &[]);
    let ties = 3 + opened_levels(&child)[0].1;
    let forgery = Box::new(move |hints: &mut Hints| hints.entry_mut("merkle_slots", 0)[1] = count(ties));
    let refused = refusal(
        aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
        "a tie past the walk",
    );
    // The bound is inlined, and the compiled function holding it varies with the guest: the line names it.
    assert_refused_at(&refused, "", &format!("assert log(tie) < {ties}"));
}

/// Two queries at one position are both opened, the second tied to the first at the same position: its row, its
/// siblings and its position are the first's. A row or a sibling forged there is refused, and so is the same-position
/// tie where the position changes.
#[test]
fn a_repeated_position_is_opened_again() {
    let signers = get_signers(SMALL_LEAF_SIZE);
    let repeats = |(positions, _): &(Vec<u64>, usize)| distinct(positions).len() < positions.len();
    // The first child sampling a position twice, with its opening.
    let (child, levels) = (0..SMALL_LEAF_SIZE)
        .flat_map(|lo| (lo + 1..=SMALL_LEAF_SIZE).map(move |hi| lo..hi))
        .map(|range| prove(&[], &signers[range], &[]))
        .map(|child| (opened_levels(&child), child))
        .find_map(|(levels, child)| levels.iter().any(repeats).then_some((child, levels)))
        .expect("a child sampling a position twice");
    // The first level doing so, its queries in the guest's order: by position, then by index.
    let level = levels.iter().position(repeats).unwrap();
    let (positions, path_depth) = &levels[level];
    let mut order: Vec<usize> = (0..positions.len()).collect();
    order.sort_by_key(|&query| positions[query]);
    let rank = (1..order.len())
        .find(|&r| positions[order[r]] == positions[order[r - 1]])
        .unwrap();
    let moved = (1..order.len())
        .find(|&r| positions[order[r]] != positions[order[r - 1]])
        .unwrap();
    // Every level before it opens every query it samples, each with its level's path depth of siblings.
    let start: usize = levels[..level].iter().map(|(positions, _)| positions.len()).sum();
    let siblings: usize = levels[..level].iter().map(|(positions, d)| positions.len() * d).sum();
    let (again, other, depth) = (start + rank, start + moved, *path_depth);
    let same = count(depth + 2);
    let forgeries: [Forgery; 3] = [
        Box::new(move |hints: &mut Hints| {
            assert_eq!(
                hints.entry_mut("merkle_slots", again)[1],
                same,
                "the same position's tie"
            );
            hints.entry_mut("merkle_leaf_rows", again)[0] += F192::ONE;
        }),
        Box::new(move |hints: &mut Hints| {
            hints.entry_mut("merkle_children", siblings + rank * depth + depth - 1)[0] += F192::ONE
        }),
        Box::new(move |hints: &mut Hints| hints.entry_mut("merkle_slots", other)[1] = same),
    ];
    aggregate(std::slice::from_ref(&child), vec![], vec![], None, OutputClaims::All).expect("the honest hints");
    for forgery in forgeries {
        assert_forgery_rejected(forgery, std::slice::from_ref(&child), vec![], vec![], &[]);
    }
}

/// Every query is opened once: an opening that takes the query the opening before it took, with its row, its siblings
/// and the same-position tie, is refused at its mark, the second stored into that query's cell. At every level, and at
/// level 0 after its odd first query, within a pair and across two pairs, whose marks are `0`, `xi^2` and `xi^2 * g`;
/// and the first pair's second taking the odd first's query.
#[test]
fn no_query_is_opened_twice() {
    let child = prove(&[], &get_signers(SMALL_LEAF_SIZE), &[]);
    let levels = opened_levels(&child);
    assert_eq!(levels[0].0.len() % 2, 1, "level 0 has an odd first query");
    let (mut start, mut siblings) = (0, 0);
    for (positions, depth) in levels {
        let n = positions.len();
        for rank in [1, 2, 3, n - 1].into_iter().filter(|&rank| rank < n) {
            let forgery = Box::new(move |hints: &mut Hints| {
                let (at, before) = (start + rank, start + rank - 1);
                let query = hints.entry_mut("merkle_slots", before)[0];
                *hints.entry_mut("merkle_slots", at) = vec![query, count(depth + 2)];
                *hints.entry_mut("merkle_leaf_rows", at) = hints.entry_mut("merkle_leaf_rows", before).clone();
                for level in 0..depth {
                    let sibling = hints
                        .entry_mut("merkle_children", siblings + (rank - 1) * depth + level)
                        .clone();
                    *hints.entry_mut("merkle_children", siblings + rank * depth + level) = sibling;
                }
            });
            let refused = refusal(
                aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
                "a query opened twice",
            );
            assert_refused_at(&refused, "", "query[GEN ** Q_MARK] = mark");
        }
        start += n;
        siblings += n * depth;
    }
    let forgery =
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_slots", 2)[0] = hints.entry_mut("merkle_slots", 0)[0]);
    let refused = refusal(
        aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
        "the odd first query opened twice",
    );
    assert_refused_at(&refused, "", "query[GEN ** Q_MARK] = mark");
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

/// A node child whose deferred value is altered is refused like a leaf's.
#[test]
fn a_node_child_with_a_forged_deferred_value_is_refused() {
    let signers = get_signers(3 * SMALL_LEAF_SIZE);
    let leaf = |i: usize| prove(&[], &signers[i * SMALL_LEAF_SIZE..(i + 1) * SMALL_LEAF_SIZE], &[]);
    let (a, b, c) = (leaf(0), leaf(1), leaf(2));
    let mut node = prove(&[a, b], &[], &[]);
    node.1.defer.bytecode_value += F192::ONE;
    assert!(!node.1.verify(&node.0));
    assert_eq!(
        aggregate(&[node, c], vec![], vec![], None, OutputClaims::All).err(),
        Some(AggregateError::InvalidChild)
    );
}

/// The right leaf holds more claims than one loop frame of its list hashes
/// ([`CLAIM_GROUP`]), so both that leaf and the parent rebuilding it run the
/// list's group loop and then a partial last group, while the left leaf's list is
/// a partial group alone. The leaves share three signers, so the parent rebuilds the
/// right list on the walk that allows repeated slots (`child_claim_list_any`).
#[test]
fn aggregate_two_to_one() {
    let big = 2 * CLAIM_GROUP + 3;
    let signers = get_signers(SMALL_LEAF_SIZE + big);
    let left = prove(&[], &signers[..SMALL_LEAF_SIZE], &[]);
    let right = prove(&[], &signers[SMALL_LEAF_SIZE - 3..], &[]);
    let cover = super::coverage::plan_coverage(&[], &[], &[], &[left.clone(), right.clone()], None).unwrap();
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
    // A flipped bit of a child's deferred value, which `verify` refuses.
    let mut forged = left.clone();
    forged.1.defer.bytecode_value += F192::ONE;
    assert!(!forged.1.verify(&forged.0));
    assert_eq!(node_of(forged), Some(AggregateError::InvalidChild));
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
    let signers = get_signers(SMALL_LEAF_SIZE);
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
            ..AggregateClaims::default()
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
    let child = prove(&[], &get_signers(SMALL_LEAF_SIZE), &[]);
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

/// The leanPCS form of the same branch, which no honest opening reaches either: `pcs_glued`, on a level with a zero
/// challenge and on one without, adds to the weight lam times the eq weight of the out-of-domain point and lam^(2+q)
/// times the column weight of each query q, `prod_t (1 + c_t (1 + What_t(x_q)))`, and adds to the claim lam^(2+q)
/// times prod_t c_t times query q's row fold. `What_t` is the native verifier's [`verifier::Subspace`].
#[test]
fn pcs_glued_takes_a_zero_challenge() {
    let guest = guest_snippet(
        r#"    batches_g = hint_witness("batches")
    rest_g = hint_witness("rest")
    mu_g = hint_witness("mu")
    pts = HeapBuf(PCS_MU_CAP)
    hint_witness(pts[0:PCS_MU_CAP], "pts")
    ood = HeapBuf(PCS_MU_CAP)
    hint_witness(ood[0:PCS_MU_CAP], "ood")
    pts1 = HeapBuf(PCS_MU_CAP)
    for t in unroll(0, PCS_MU_CAP):
        pts1[GEN ** t] = 1 + pts[GEN ** t]
    queries = HeapBuf(GEN ** (Q_FOLD + 64))
    for xq in mul_range(1, batches_g ** RES_BATCH * rest_g):
        x = hint_witness("position")
        f = hint_witness("fold")
        queries[xq] = x
        queries[GEN ** Q_FOLD * xq] = f
    lv = HeapBuf(PCS_LV)
    lv[GEN ** LV_QUERIES] = queries
    lam = hint_witness("lam")
    lv[GEN ** LV_LAM] = lam
    lv[GEN ** LV_LAM_INV] = 1 / lam
    scale = hint_witness("scale")
    lv[GEN ** LV_SCALE] = scale
    lv[GEN ** LV_OOD] = ood
    ls = HeapBuf(PCS_LS)
    musel = hint_witness("musel")
    ls[GEN ** LS_MUSEL] = musel
    ls[GEN ** LS_MU] = mu_g
    ls[GEN ** LS_QB] = batches_g
    ls[GEN ** LS_QR] = rest_g
    acc = HeapBuf(4)
    weight = hint_witness("weight")
    claim = hint_witness("claim")
    acc[GEN ** 0] = weight
    acc[GEN ** 1] = claim
    pcs_glued(lv, ls, pts, pts1, acc)
    want_weight = hint_witness("want_weight")
    want_claim = hint_witness("want_claim")
    assert acc[GEN ** 2] == want_weight
    assert acc[GEN ** 3] == want_claim
    return
"#,
        20,
    );
    // The message variables of the levels before the final one.
    let mus: Vec<usize> = super::lean_pcs::sizes()
        .map(super::lean_pcs::levels)
        .flat_map(|levels| levels[..levels.len() - 1].iter().map(|l| l.mu).collect::<Vec<_>>())
        .collect();
    let (least, most) = (*mus.iter().min().unwrap(), *mus.iter().max().unwrap());
    let mut rng = StdRng::seed_from_u64(6);
    let element = |rng: &mut StdRng| {
        let [c0, c1, c2]: [u64; 3] = rand::Rng::random(rng);
        verifier::E::new(c0, c1, c2)
    };
    for (mu, zero, batches, rest) in [
        (least, None, 1, 3),
        (least, Some(0), 1, 3),
        (least, Some(least - 1), 3, 7),
        (most, Some(0), 0, 1),
        (most, Some(most - 1), 1, 0),
    ] {
        let mut challenges: Vec<verifier::E> = (0..=most).map(|_| element(&mut rng)).collect();
        if let Some(t) = zero {
            challenges[t] = verifier::E::ZERO;
        }
        let ood: Vec<verifier::E> = (0..=most).map(|_| element(&mut rng)).collect();
        let [lam, weight, claim] = [(); 3].map(|()| element(&mut rng));
        let n = 8 * batches + rest;
        let positions: Vec<u64> = (0..n).map(|_| rand::Rng::random(&mut rng)).collect();
        let folds: Vec<verifier::E> = (0..n).map(|_| element(&mut rng)).collect();

        let subspace = verifier::Subspace::new(mu);
        let (mut columns, mut rows, mut power) = (verifier::E::ZERO, verifier::E::ZERO, lam * lam);
        for (&x, &fold) in positions.iter().zip(&folds) {
            let what = subspace.at(verifier::K(x));
            let column = challenges[..mu].iter().zip(&what).fold(power, |acc, (&c, &w)| {
                acc * (verifier::E::ONE + c * (verifier::K::ONE + w))
            });
            columns += column;
            rows += power * fold;
            power *= lam;
        }
        let eq = (ood.iter().zip(&challenges).take(mu)).fold(lam, |acc, (&z, &c)| acc * (verifier::E::ONE + z + c));
        let product = challenges[..mu].iter().fold(verifier::E::ONE, |acc, &c| acc * c);

        let mut hints = Hints::default();
        hints.push("batches", vec![count(batches)]);
        hints.push("rest", vec![count(rest)]);
        hints.push("mu", vec![count(mu)]);
        hints.push("musel", vec![count(mu - least)]);
        // `PCS_MU_CAP` is `most + 1`.
        hints.push("pts", challenges.iter().map(|&c| from_scalar(c)).collect());
        hints.push("ood", ood.iter().map(|&z| from_scalar(z)).collect());
        for (&x, &fold) in positions.iter().zip(&folds) {
            hints.push("position", vec![F192::new(x, 0, 0)]);
            hints.push("fold", vec![from_scalar(fold)]);
        }
        hints.push("lam", vec![from_scalar(lam)]);
        hints.push("scale", vec![from_scalar(power)]);
        hints.push("weight", vec![from_scalar(weight)]);
        hints.push("claim", vec![from_scalar(claim)]);
        hints.push("want_weight", vec![from_scalar(weight + columns + eq)]);
        hints.push("want_claim", vec![from_scalar(claim + product * rows)]);
        let execution = execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
            .unwrap_or_else(|err| panic!("mu = {mu}, zero = {zero:?}: {err}"));
        assert!(execution.unconstrained_reads.is_empty());
    }
}

/// `level0_row` and `level0_rows`, at every count of zero lanes, give the native verifier's leaf digest and fold of
/// the leaf, its zeros then the row (`verifier::whir`'s `fold_row` of the leaf reversed), and refuse a row word outside
/// `K`.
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
        let digest = |leaf: &[u64]| hash_to_scalars(&hash_words(leaf.iter().copied()));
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

/// `walk_link` takes two paths in increasing order, tied where they part, or one position twice, and nothing else, at
/// every walked depth.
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
    folds = StackBuf(2)
    hint_witness(folds, "folds")
    caps = HeapBuf(GEN ** 64)
    hint_witness(caps[0:64], "caps")
    flags = HeapBuf(GEN ** 32)
    none = StackBuf(1)
    none[0] = 0
    walk_a = walk_run({depth})
    hint_witness(walk_a[0:2], "leaves")
    run_a = addr(walk_a)
    walk_path(walk_a, run_a, wins, folds[0], none[0], ties[0], tabs, caps, flags, {depth})
    walk_b = walk_run({depth})
    hint_witness(walk_b[0:2], "leaves")
    run_b = addr(walk_b)
    walk_path(walk_b, run_b, wins * GEN ** {windows}, folds[1], run_a, ties[1], tabs, caps * GEN ** 32, flags * GEN ** 16, {depth})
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
        // Walks `a`, then `b` tied at `tie`, each into a cap of its own, with `tops` at the leaves they reach and
        // `folds` their queries' folds.
        let run_into = |a: &Path, b: &Path, tie: usize, tops: [Hash; 2], folds: [usize; 2]| {
            let wins = |(path, leaf): Position| {
                let mask = (1 << BITS) - 1;
                (0..depth / BITS).map(move |i| path >> (BITS * i) & mask).chain([leaf])
            };
            let mut hints = Hints::default();
            hints.push("wins", wins(a.0).chain(wins(b.0)).map(count).collect());
            hints.push("ties", vec![count(0), count(tie)]);
            hints.push("folds", folds.map(count).to_vec());
            let mut caps = vec![F192::ZERO; 64];
            for (half, (path, top)) in [a, b].into_iter().zip(&tops).enumerate() {
                let at = 32 * half + 2 * path.0.1;
                caps[at..at + 2].copy_from_slice(&hash_to_scalars(top));
            }
            hints.push("caps", caps);
            for (_, leaf, siblings) in [a, b] {
                hints.push("leaves", hash_to_scalars(leaf).to_vec());
                for sibling in siblings {
                    hints.push("merkle_children", hash_to_scalars(sibling).to_vec());
                }
            }
            execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
        };
        // Each cap leaf is its path's top node, and each fold its position's.
        let tops = |a: &Path, b: &Path| [node(a, depth), node(b, depth)];
        let run = |a: &Path, b: &Path, tie: usize| run_into(a, b, tie, tops(a, b), [a.0.0, b.0.0]);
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
            // Any other tie, the first position's and the same position's among them, and the other order.
            for tie in (0..=LEVELS + depth).filter(|&tie| tie != LEVELS + parting) {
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
        // A tie past the walk's levels and the same position is refused at its bound, before the dispatch on it.
        let refused = run(&left, &right, LEVELS + depth + 1)
            .err()
            .expect("a tie past the walk")
            .to_string();
        assert_refused_at(&refused, "", &format!("assert log(tie) < {}", LEVELS + depth + 1));
        // A path that reaches a cap leaf first hashes to it, in both of its cells.
        for (path, byte) in [(0, 0), (0, 31), (1, 0), (1, 31)] {
            let mut tops = tops(&left, &right);
            tops[path][byte] ^= 1;
            assert!(
                run_into(&left, &right, CAP, tops, [left.0.0, right.0.0]).is_err(),
                "another cap leaf for path {path}"
            );
        }
        // One position twice, tied at the same position: its leaf, its siblings, its position and its fold are the
        // first's.
        let same = LEVELS + depth;
        accepts(&left, &left, same);
        let refused = run_into(&left, &left, same, tops(&left, &left), [left.0.0, left.0.0 + 1]).is_err();
        assert!(refused, "another fold at the same position");
        for tie in 0..same {
            assert!(run(&left, &left, tie).is_err(), "a position twice, tied at {tie}");
        }
        // Each byte of a digest in either of its two cells, and every bit of the position.
        for byte in [0, 31] {
            let mut forged = left.clone();
            forged.1[byte] ^= 1;
            assert!(
                run(&left, &forged, same).is_err(),
                "another leaf at byte {byte}, the same position"
            );
            for level in 0..depth {
                let mut forged = left.clone();
                forged.2[level][byte] ^= 1;
                assert!(
                    run(&left, &forged, same).is_err(),
                    "another sibling at {level}, byte {byte}, the same position"
                );
            }
        }
        // With one fold for both, so that only the windows tell the positions apart.
        for bit in 0..depth {
            let mut forged = left.clone();
            forged.0.0 ^= 1 << bit;
            assert!(
                run_into(&left, &forged, same, tops(&left, &forged), [left.0.0; 2]).is_err(),
                "bit {bit} apart, tied at the same position"
            );
        }
        let mut forged = left.clone();
        forged.0.1 += 1;
        assert!(
            run(&left, &forged, same).is_err(),
            "a cap leaf apart, tied at the same position"
        );
        assert!(run(&at((4, 4)), &at((5, 5)), LEVELS).is_err(), "two cap leaves' paths");
    }
}

/// `open_query` takes the level's queries, each once: two openings take two queries below the bound, in either order,
/// and one query twice or one past the bound is refused.
#[test]
fn open_query_takes_each_query_once() {
    let guest = guest_snippet(
        r#"    queries = HeapBuf(GEN ** (Q_FOLD + LIG_POS_CAP))
    last = StackBuf(1)
    hint_witness(last, "last")
    for k in unroll(0, 2):
        query, tie = open_query(queries, last[0], GEN ** k)
    return
"#,
        20,
    );
    let run = |opened: [usize; 2]| {
        let mut hints = Hints::default();
        hints.push("last", vec![count(3)]);
        for query in opened {
            hints.push("merkle_slots", vec![count(query), count(0)]);
        }
        execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
    };
    for opened in [[0, 1], [1, 0], [3, 2]] {
        assert!(run(opened).is_ok(), "{opened:?}");
    }
    for (what, opened) in [("one query twice", [2, 2]), ("past the queries", [0, 4])] {
        assert!(run(opened).is_err(), "{what}");
    }
}

/// The final level's queries are checks: `level_queries` walks each into the level's Merkle tree and checks its row's
/// fold against the final polynomial at its position (`final_folds`). At a real final level's shape, rows that fold
/// onto the polynomial pass, and a polynomial off by one in any coefficient is refused there.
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
    // where a path climbs; then the queries by position, here distinct, each tied to the one before where they part.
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
    TieredProver::init();
    let signers = get_signers(SMALL_LEAF_SIZE);
    for rate in verifier::MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE {
        let leaf = super::aggregate(&[], signers.clone(), vec![], vec![], None, OutputClaims::All, rate);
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
    let at_a = get_signers(3);
    let at_b = get_signers_for(2, MESSAGE_B);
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
    let b = get_signers_for(1, MESSAGE_B);
    let claim_b = vec![(b[0].0, message_for(MESSAGE_B))];
    let declare = AggregateClaims {
        lean_xmss: claim_b.clone(),
        ..AggregateClaims::default()
    };
    let raw = [get_signers(1), b].concat();
    let node = aggregate(&[], raw, vec![], None, OutputClaims::Only(&declare)).expect("the narrowing leaf aggregates");
    assert!(node.1.verify(&node.0), "it verifies");
    assert_eq!(node.0.lean_xmss, claim_b);
}

/// An `Only` request is the claims to publish as given: lists that are not strictly
/// sorted are refused, rather than published sorted and deduplicated, which the
/// request would then fail to verify.
#[test]
fn an_unsorted_request_is_refused() {
    let signers = get_signers(2);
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
    let lean_xmss = get_signers(4);
    let lean_sphincs = get_lean_sphincs_signers(3);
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

/// A node at the size budget passes it (the later coverage check refuses it) and one more claim does not, with the
/// weights of `formal/`'s `nodeWeight`; a claim signed twice weighs once.
#[test]
fn size_budget_weighs_each_input() {
    /// `n` claims: the signer's key on `n` messages, under a signature that does not verify.
    fn claims<K: Copy, S: Clone>(signer: &(K, lean_xmss::Message, S), n: u64) -> Vec<(K, lean_xmss::Message, S)> {
        let numbered = |i: u64| {
            let mut message = signer.1;
            message[..8].copy_from_slice(&i.to_le_bytes());
            (signer.0, message, signer.2.clone())
        };
        (0..n).map(numbered).collect()
    }
    let (xmss, sphincs) = (get_signers(1).remove(0), get_lean_sphincs_signers(1).remove(0));
    let (x, s) = (|n| claims(&xmss, n), |n| claims(&sphincs, n));
    let absent = (xmss.0, [0xff; lean_xmss::MESSAGE_LEN]);
    let refused = |children: &[Node], raw_xmss, raw_sphincs, n_blobs| {
        let matrix = matrix(&da_rows(n_blobs, 7));
        let request = AggregateClaims {
            lean_xmss: vec![absent],
            da_commitment: matrix.as_ref().map(lean_da::BlobMatrix::commitment),
            ..AggregateClaims::default()
        };
        match aggregate(
            children,
            raw_xmss,
            raw_sphincs,
            matrix.as_ref(),
            OutputClaims::Only(&request),
        ) {
            Err(AggregateError::InvalidInput("the node exceeds the size budget")) => true,
            Err(AggregateError::InvalidInput("a requested claim is not covered by the inputs")) => false,
            other => panic!("{:?}", other.err()),
        }
    };
    let one = prove(&[], std::slice::from_ref(&xmss), &[]);
    let two = prove(&[], std::slice::from_ref(&xmss), std::slice::from_ref(&sphincs));
    assert!(!refused(&[], x(12_500), vec![], 0) && refused(&[], x(12_501), vec![], 0));
    assert!(!refused(&[], [x(12_500), x(1)].concat(), vec![], 0));
    assert!(!refused(&[], vec![], s(2_000), 0) && refused(&[], vec![], s(2_001), 0));
    assert!(!refused(&[], x(10_900), vec![], 32) && refused(&[], x(10_901), vec![], 32));
    let mut children = vec![two.clone(); 24];
    assert!(!refused(&children, x(197), vec![], 0) && refused(&children, x(198), vec![], 0));
    children.fill(one);
    assert!(!refused(&children, x(186), s(2), 0));
    children[0] = two;
    assert!(refused(&children, x(186), s(2), 0));
}

/// A proof's bytes truncated, extended, with a bit flipped or replaced by random bytes never verify, nor panic.
#[test]
fn malformed_proof_bytes_never_verify() {
    let leaf = prove(&[], &get_signers(2), &get_lean_sphincs_signers(1));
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
    let at_a = get_signers(4);
    let at_b = get_signers_for(2, MESSAGE_B);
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

/// Claim `i` of a made-up list: distinct cells, each one's top limb zero, as a claim's.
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
    d0, d1 = child_claim_list_digest(table, cover, GEN ** 3, GEN ** 2, n_c, CLAIM_CELLS)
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
    lists_hash_as_the_host::<CLAIM_CELLS>("CLAIM_CELLS");
    lists_hash_as_the_host::<PCS_CELLS>("PCS_CELLS");
}

/// Entry `i` of a list of `CELLS`-cell entries.
fn test_entry<const CELLS: usize>(i: usize) -> [F192; CELLS] {
    std::array::from_fn(|k| F192::new(i as u64 * 7919 + k as u64 + 1, (k as u64 + 1) % CELLS as u64, 0))
}

fn lists_hash_as_the_host<const CELLS: usize>(cells: &str) {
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
                cells = CELLS * SLOTS
            ),
            20,
        )
    };
    let own = checked(&format!("    d0, d1 = claim_list_digest(table, n_g, {cells})"));
    let child = checked(&format!(
        "    hint_witness(table[0:{}], \"claims\")\n    cover = HeapBuf(GEN ** {SLOTS})\n    d0, d1 = child_claim_list_digest(table, cover, GEN ** 3, n_g, n_g, {cells})",
        CELLS * SLOTS
    ));
    let claim = test_entry::<CELLS>;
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

/// A child's claim cells are two lanes each, their top limb zero: one set fails the guest's hash of the list, on both
/// walks, at each cell, for a claim of a whole group or of the last one.
#[test]
fn a_child_claims_top_limbs_are_checked() {
    let n = CLAIM_GROUP + 3;
    let guest = guest_snippet(
        &format!(
            r#"    n_g = hint_witness("n")
    table = HeapBuf(GEN ** {cells})
    hint_witness(table[0:{cells}], "claims")
    cover = HeapBuf(GEN ** {n})
    d0, d1 = child_claim_list_digest(table, cover, GEN ** 3, n_g, n_g, CLAIM_CELLS)
    public = GEN ** 0
    assert public[1] == d0
    assert public[GEN] == d1
    return
"#,
            cells = CLAIM_CELLS * n
        ),
        20,
    );
    let honest: Vec<_> = (0..n).map(test_claim).collect();
    let digest = claim_list_digest(honest.iter().copied());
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
        execute(&guest, &hints.0, digest)
    };
    for mono in [false, true] {
        assert!(run(&honest, mono).is_ok(), "the honest list, mono {mono}");
        // The group's first and last claims, then the last group's first and last.
        for i in [0, CLAIM_GROUP - 1, CLAIM_GROUP, n - 1] {
            for cell in 0..CLAIM_CELLS {
                let mut forged = honest.clone();
                forged[i][cell] += F192::new(0, 0, 1);
                let Err(refused) = run(&forged, mono) else {
                    panic!("claim {i}, cell {cell}, mono {mono}: accepted")
                };
                assert!(
                    matches!(refused.fault, Fault::KeccakInput { .. }),
                    "claim {i}, cell {cell}, mono {mono}: {refused}"
                );
            }
        }
    }
}

/// Three levels, both schemes. Each node has a child of one scheme only, so it rebuilds a list empty on one side,
/// which is the only way the guest's claim-absorbing loops run over an empty range and reach their bound `log(x) <
/// log(g^0)` (unsatisfiable, so nothing may be written there). Leaves overlap in claims of each scheme, within a node
/// and across the two nodes, so the left node needs a duplicate slot and the root one in each region, each child's two
/// lists landing in their own; the root adds a raw signature of each scheme, leanXMSS on a second message, alongside
/// its children. The root's proof goes over the wire.
#[test]
fn aggregate_three_levels() {
    let xmss = get_signers(17);
    let sphincs = get_lean_sphincs_signers(5);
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
    let root = prove(&[left, right], &get_signers_for(2, MESSAGE_B), &sphincs[4..]);
    assert_eq!(root.0.lean_xmss.len(), 17 + 2);
    assert_eq!(root.0.lean_sphincs.len(), 5, "the repeats merged");
    let received = AggregateProof::from_bytes(&root.1.to_bytes()).expect("round trip");
    assert_eq!(received.to_bytes(), root.1.to_bytes());
    assert!(received.verify(&root.0), "the receiver's claims verify");
}

/// A claim's value, read off its sums or recomputed, is the bytecode's evaluation, at a random point and at a leaf's,
/// where both take a fast path.
#[test]
fn bytecode_values_are_the_bytecode_evaluation() {
    let mut rng = StdRng::seed_from_u64(11);
    let limbs = (0..bytecode_vars()).map(|_| rand::Rng::random::<(u64, u64)>(&mut rng));
    let points = [
        limbs.map(|(c0, c1)| F192::new(c0, c1, 0)).collect(),
        DeferredBytecodeClaim::leaf().bytecode_point,
    ];
    TieredProver::init();
    for (sums, point) in bytecode_sums(&points).iter().zip(&points) {
        let scalars: Vec<_> = point.iter().map(to_scalar).collect();
        let value = from_scalar(unified_guest().bytecode().evaluate(&scalars).unwrap());
        assert_eq!(bytecode_value(sums, point), value);
        assert_eq!(DeferredBytecodeClaim::recompute(point.clone()).bytecode_value, value);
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
    let (claims, honest) = prove(&[], &get_signers(2), &[]);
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
    let (proof, _) = TieredProver::prove(unified_guest(), &hints.witness(), scalars, rate).expect("any leaf value");
    let pi = public_input_bytes(&public_input);
    assert!(verifier::verify_execution(unified_guest().bytecode(), &pi, &proof).is_ok());
    let forged = AggregateProof { defer, proof };
    assert!(!forged.verify(&claims));
    assert!(!AggregateProof::from_bytes(&forged.to_bytes()).unwrap().verify(&claims));
}

/// A raw signature the native verifier refuses is refused before proving, not a panic: a leanXMSS randomizer whose
/// digest is not a codeword, a leanXMSS chain value flipped, a leanSPHINCS counter that does not encode, and a
/// leanSPHINCS top-layer path byte flipped, every encoding still a codeword but the top layer missing `PK.root`.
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
    // The randomizer, zero chain values, a zero path, at leaf index 0.
    let mut bytes = [0; lean_xmss::SIG_SIZE];
    bytes[4..4 + lean_xmss::internals::RANDOMIZER_LEN].copy_from_slice(&randomizer);
    let xmss = vec![(pk, message, LeanXmssSignature::from_bytes(&bytes))];

    // A valid codeword with a flipped chain-value byte, right after the leaf index and the randomizer.
    let (pk, message, signature) = get_signers(1).remove(0);
    let mut bytes = signature.to_bytes();
    bytes[4 + lean_xmss::internals::RANDOMIZER_LEN] ^= 1;
    let signature = LeanXmssSignature::from_bytes(&bytes);
    assert!(!lean_xmss::verify(&pk, &message, &signature));
    let flipped = vec![(pk, message, signature)];

    let (public_key, signed, signature) = get_lean_sphincs_signers(1).pop().expect("one signer");
    let sphincs_flipped = |at: usize| {
        let mut bytes = signature.to_bytes();
        bytes[at] ^= 1;
        let signature = LeanSphincsSignature::from_bytes(&bytes);
        assert!(!lean_sphincs::verify(&public_key, &signed, &signature));
        vec![(public_key, signed, signature)]
    };
    // The bottom layer's counter follows the randomizer and the FORS openings.
    let counter = sphincs_flipped(
        lean_sphincs::internals::N + lean_sphincs::internals::FORS_TREES * lean_sphincs::internals::FORS_OPENING_SIZE,
    );
    // The last byte is the top layer's path's: only the root it reaches changes.
    let root = sphincs_flipped(lean_sphincs::SIG_SIZE - 1);

    for (xmss, sphincs) in [(xmss, vec![]), (flipped, vec![]), (vec![], counter), (vec![], root)] {
        assert_eq!(
            aggregate(&[], xmss, sphincs, None, OutputClaims::All).err(),
            Some(AggregateError::InvalidSignature)
        );
    }
}

/// A statement of `k` copies of one claim of `2^16` words, each with its opening: the statements of different `k` differ.
fn statement_of_copies(k: usize) -> Vec<(PcsClaim, Vec<u8>)> {
    vec![crate::pcs_openings_cache::pcs_opening(16); k]
}

/// A node over children and raw entries of every list.
fn aggregate_lists(
    children: &[Node],
    raw_lean_xmss: Vec<LeanXmssSigner>,
    raw_lean_sphincs: Vec<LeanSphincsSigner>,
    raw_lean_pcs: Vec<Vec<(PcsClaim, Vec<u8>)>>,
) -> Result<Node, AggregateError> {
    TieredProver::init();
    let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
    super::aggregate(
        children,
        raw_lean_xmss,
        raw_lean_sphincs,
        raw_lean_pcs,
        None,
        OutputClaims::All,
        rate,
    )
    .map(|(claims, proof, _)| (claims, proof))
}

/// A node over raw entries of all three lists and children carrying all three, each region with a duplicate: the lists
/// keep their order in the witness streams and in the coverage table.
#[test]
fn aggregate_mixed_lists() {
    let (xmss, sphincs) = (get_signers(3), get_lean_sphincs_signers(3));
    let statements: [_; 3] = std::array::from_fn(|i| statement_of_copies(i + 1));
    let child = |i: usize| {
        let node = aggregate_lists(
            &[],
            vec![xmss[i].clone()],
            vec![sphincs[i].clone()],
            vec![statements[i].clone()],
        )
        .expect("a leaf");
        assert!(node.1.verify(&node.0));
        node
    };
    // The raw entries of index 0 are the first child's too.
    let node = aggregate_lists(
        &[child(0), child(1)],
        vec![xmss[0].clone(), xmss[2].clone()],
        vec![sphincs[0].clone(), sphincs[2].clone()],
        vec![statements[0].clone(), statements[2].clone()],
    )
    .expect("a node");
    assert!(node.1.verify(&node.0));
    let mut lean_xmss: Vec<_> = xmss.iter().map(|(pk, message, _)| (*pk, *message)).collect();
    lean_xmss.sort();
    let mut lean_sphincs: Vec<_> = sphincs.iter().map(|(pk, message, _)| (*pk, *message)).collect();
    lean_sphincs.sort();
    let expected = AggregateClaims {
        lean_xmss,
        lean_sphincs,
        lean_pcs: sorted(statements.iter().map(|s| statement_of(s)).collect()),
        da_commitment: None,
    };
    assert_eq!(node.0, expected);
}

/// Each raw entry's hinted offset stays in its list's region of the coverage table: a signature cannot take a
/// statement's slot, nor a statement a signature's.
#[test]
fn raw_indices_stay_in_their_region() {
    let (xmss, sphincs) = (get_signers(1), get_lean_sphincs_signers(1));
    let lx = "assert log(idx) < log(lx_slots_g)";
    let sp = "assert log(off_hint) < log(lean_sphincs_slots_g)";
    let pcs = "assert log(off_hint) < log(pc_slots_g)";
    // One slot a region, in order leanXMSS, leanSPHINCS, leanPCS. An offset is from the writer's own region, so a
    // statement's offset into a signature region is a negative one.
    let cases = [
        ("raw_index", count(1), lx),
        ("raw_index", count(2), lx),
        ("sp_raw_index", count(1), sp),
        ("pcs_raw_index", count(1).inv(), pcs),
        ("pcs_raw_index", count(2).inv(), pcs),
        ("pcs_raw_index", count(1), pcs),
    ];
    for (stream, offset, check) in cases {
        FORGE.with(|forge| {
            *forge.borrow_mut() = Some(Box::new(move |hints| hints.entry_mut(stream, 0)[0] = offset));
        });
        let result = aggregate_lists(&[], xmss.clone(), sphincs.clone(), vec![statement_of_copies(1)]);
        assert_refused_at(&refusal(result, stream), "main", check);
    }
}

/// Two statements declared and one raw one: the second slot is written by nothing, which the count of writes refuses.
#[test]
fn a_declared_statement_without_a_writer_is_refused() {
    let second = lean_pcs_cells(&statement_of(&statement_of_copies(2)));
    FORGE.with(|forge| {
        *forge.borrow_mut() = Some(Box::new(move |hints| {
            hints.entry_mut("meta", 0)[6] = count(2);
            *hints.entry_mut("signers_split", 0) = list_split(2);
            hints.push("claims", second.to_vec());
        }));
    });
    let result = aggregate_lists(&[], vec![], vec![], vec![statement_of_copies(1)]);
    assert_refused_at(
        &refusal(result, "a slot without a writer"),
        "main",
        "assert written[n_children_g] == n_total_g",
    );
}

/// The guest does not check that a list is sorted, so a node proves one with a repeated or an unsorted statement:
/// only [`AggregateProof::verify`]'s check refuses those claims.
#[test]
fn verify_refuses_repeated_or_unsorted_statements() {
    // `low` sorts before `high`, which the child attests and the node also verifies, so the node has a duplicate slot.
    let mut both = [statement_of_copies(1), statement_of_copies(2)];
    both.sort_by_key(|openings| statement_of(openings));
    let [low, high] = both;
    let child = aggregate_lists(&[], vec![], vec![], vec![high.clone()]).expect("a leaf");

    let captured = std::rc::Rc::new(std::cell::RefCell::new(None));
    let sink = captured.clone();
    FORGE.with(|forge| {
        *forge.borrow_mut() = Some(Box::new(move |hints: &mut Hints| {
            *sink.borrow_mut() = Some(Hints(hints.0.clone()));
        }));
    });
    let (claims, honest) =
        aggregate_lists(std::slice::from_ref(&child), vec![], vec![], vec![low, high]).expect("a node");
    assert!(honest.verify(&claims));
    let hints = captured.take().expect("the node's hints");
    let [low, high] = <[LeanPcsStatement; 2]>::try_from(claims.lean_pcs.clone()).expect("two statements");

    // The duplicate slot, the third, declared: the list repeats `high` and stays in order.
    let mut repeated = Hints(hints.0.clone());
    repeated.entry_mut("meta", 0)[6..8].copy_from_slice(&[count(3), count(0)]);
    *repeated.entry_mut("signers_split", 0) = list_split(3);
    for dup in std::mem::take(repeated.stream_mut("dup_claims")) {
        repeated.push("claims", dup);
    }
    // The declared statements swapped, with the slot each raw one writes.
    let mut unsorted = hints;
    unsorted.stream_mut("claims").swap(0, 1);
    unsorted.stream_mut("pcs_raw_index").swap(0, 1);

    for (hints, lean_pcs) in [(repeated, vec![low, high, high]), (unsorted, vec![high, low])] {
        let forged_claims = AggregateClaims {
            lean_pcs,
            ..AggregateClaims::default()
        };
        let public_input = statement_digest(&forged_claims, &honest.defer);
        let scalars = public_input.map(|x| to_scalar(&x));
        let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
        let (proof, _) = TieredProver::prove(unified_guest(), &hints.witness(), scalars, rate).expect("the guest");
        let pi = public_input_bytes(&public_input);
        assert!(verifier::verify_execution(unified_guest().bytecode(), &pi, &proof).is_ok());
        let forged = AggregateProof {
            defer: honest.defer.clone(),
            proof,
        };
        assert!(!forged.verify(&forged_claims));
    }
}

/// The largest number of raw openings within the size budget passes it (the later coverage check refuses the node) and
/// one more does not; a statement given twice weighs once.
#[test]
fn size_budget_weighs_each_raw_opening() {
    let (claim, _) = crate::pcs_openings_cache::pcs_opening(16);
    // `n` openings in statements of 16 claims at most, all distinct. None is verified before the refusal, so their
    // proofs are left empty.
    let statements = |n: usize| -> Vec<Vec<(PcsClaim, Vec<u8>)>> {
        let claims: Vec<_> = (0..n as u64)
            .map(|i| {
                let value = verifier::E::new(i, 0, 0);
                (PcsClaim { value, ..claim.clone() }, Vec::new())
            })
            .collect();
        claims
            .chunks(lean_pcs_verifier::MAX_CLAIMS_PER_STATEMENT)
            .map(<[_]>::to_vec)
            .collect()
    };
    let request = AggregateClaims {
        lean_pcs: vec![[0xff; 40]],
        ..AggregateClaims::default()
    };
    let refused = |raw| aggregate_pcs(&[], raw, OutputClaims::Only(&request)).err();
    let over = Some(AggregateError::InvalidInput("the node exceeds the size budget"));
    let within = Some(AggregateError::InvalidInput(
        "a requested claim is not covered by the inputs",
    ));
    let most = 200_000 / RAW_PCS_WEIGHT;
    assert_eq!(refused(statements(most)), within);
    assert_eq!(refused(statements(most + 1)), over);
    let mut twice = statements(most);
    twice.push(twice[0].clone());
    assert_eq!(refused(twice), within);
}

/// Claims of distinct polynomials of `2^16` words, each with its opening.
fn openings(seeds: std::ops::Range<u64>) -> Vec<(PcsClaim, Vec<u8>)> {
    seeds
        .map(|seed| {
            let words = (0..1u64 << 16).map(|i| F64(i ^ seed)).collect();
            let point: Vec<verifier::E> = (0..16).map(|i| verifier::E::new(i + seed, 1, 2)).collect();
            lean_pcs_prover::open(lean_pcs_prover::commit(words), &point)
        })
        .collect()
}

/// The statement of the claims of `openings`.
fn statement_of(openings: &[(PcsClaim, Vec<u8>)]) -> LeanPcsStatement {
    let claims: Vec<PcsClaim> = openings.iter().map(|(claim, _)| claim.clone()).collect();
    lean_pcs_verifier::statement(&claims).expect("1 to 16 claims")
}

fn sorted(mut statements: Vec<LeanPcsStatement>) -> Vec<LeanPcsStatement> {
    statements.sort();
    statements
}

/// A node over raw leanPCS statements and children.
fn aggregate_pcs(
    children: &[Node],
    raw_lean_pcs: Vec<Vec<(PcsClaim, Vec<u8>)>>,
    output: OutputClaims,
) -> Result<Node, AggregateError> {
    TieredProver::init();
    let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
    super::aggregate(children, vec![], vec![], raw_lean_pcs, None, output, rate)
        .map(|(claims, proof, _)| (claims, proof))
}

/// Leaves verify statements of one claim, of several and with a claim repeated, one given twice; a parent carries
/// statements up from both, verifies one of its own, and publishes only part.
#[test]
fn aggregate_lean_pcs_statements() {
    let claims = openings(0..3);
    let one = claims[..1].to_vec();
    let two = claims[..2].to_vec();
    let twice = vec![claims[2].clone(), claims[2].clone()];
    let left = aggregate_pcs(&[], vec![two.clone(), one.clone(), one.clone()], OutputClaims::All).expect("a leaf");
    assert!(left.1.verify(&left.0));
    assert_eq!(left.0.lean_pcs, sorted(vec![statement_of(&one), statement_of(&two)]));
    let right = aggregate_pcs(&[], vec![twice.clone(), one.clone()], OutputClaims::All).expect("a leaf");
    assert_eq!(right.0.lean_pcs, sorted(vec![statement_of(&one), statement_of(&twice)]));

    let kept = sorted(vec![statement_of(&twice), statement_of(&claims)]);
    let only = AggregateClaims {
        lean_pcs: kept.clone(),
        ..AggregateClaims::default()
    };
    let root = aggregate_pcs(&[left.clone(), right], vec![claims.clone()], OutputClaims::Only(&only)).expect("a node");
    assert!(root.1.verify(&root.0));
    assert_eq!(root.0.lean_pcs, kept);
    let mut other = root.0.clone();
    // Its last byte is in the fifth lane, and flipping it keeps the order.
    other.lean_pcs[0][39] ^= 1;
    assert!(!root.1.verify(&other));

    // A request out of order, and one the inputs do not cover.
    let refused = |lean_pcs: Vec<LeanPcsStatement>| {
        let request = AggregateClaims {
            lean_pcs,
            ..AggregateClaims::default()
        };
        aggregate_pcs(std::slice::from_ref(&left), vec![], OutputClaims::Only(&request)).err()
    };
    let mut reversed = left.0.lean_pcs.clone();
    reversed.reverse();
    assert!(matches!(refused(reversed), Some(AggregateError::InvalidInput(_))));
    assert!(matches!(
        refused(vec![statement_of(&twice)]),
        Some(AggregateError::InvalidInput(_))
    ));
}

#[test]
fn invalid_lean_pcs_statements_are_refused() {
    let claim = openings(0..1);
    let refused = |raw| aggregate_pcs(&[], vec![raw], OutputClaims::All).err();
    let bad_size = Some(AggregateError::InvalidInput("a leanPCS statement takes 1 to 16 claims"));
    assert_eq!(refused(vec![]), bad_size);
    assert_eq!(refused(vec![claim[0].clone(); 17]), bad_size);
    // Two statements of 16 and 9 openings weigh past the budget.
    assert_eq!(
        aggregate_pcs(
            &[],
            vec![vec![claim[0].clone(); 16], vec![claim[0].clone(); 9]],
            OutputClaims::All
        )
        .err(),
        Some(AggregateError::InvalidInput("the node exceeds the size budget"))
    );
    let mut forged = claim[0].clone();
    *forged.1.last_mut().unwrap() ^= 1;
    assert_eq!(refused(vec![forged]), Some(AggregateError::InvalidOpening));
}

/// A raw statement's slot takes the statement its witness gives.
#[test]
fn forged_lean_pcs_hints_are_rejected() {
    let claim = openings(0..1);
    let forgeries: [Forgery; 1] = [Box::new(|hints| hints.entry_mut("pcs_elem", 0)[0] += F192::ONE)];
    for forgery in forgeries {
        FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
        refusal(
            aggregate_pcs(&[], vec![claim.clone()], OutputClaims::All),
            "a forged hint",
        );
    }
}

/// The guest refuses a node whose raw statements hold more claims than the size budget admits, which `aggregate`
/// refuses first: here a statement of 16 claims and one of 1, past the budget's check.
#[test]
fn the_guest_refuses_too_many_raw_openings() {
    let opening = openings(0..1).remove(0);
    let statements = vec![vec![opening.clone(); 16], vec![opening]];
    assert_eq!(
        aggregate_pcs(&[], statements.clone(), OutputClaims::All).err(),
        Some(AggregateError::InvalidInput("the node exceeds the size budget"))
    );
    super::node::OVER_BUDGET.with(|over| over.set(true));
    let refused = refusal(aggregate_pcs(&[], statements, OutputClaims::All), "17 raw openings");
    assert_refused_at(
        &refused,
        "main",
        "assert log(pcs_opened[n_raw_p_g]) < PCS_MAX_OPENINGS + 1",
    );
}

/// A statement a child attests enters the node's list from a table slot whose three cells are the witness's: the
/// guest refuses one whose last cell holds anything past the statement's fifth lane, where it reads the entry for
/// the child's list.
#[test]
fn a_child_statement_with_padding_is_refused() {
    let statement = openings(0..1);
    let child = aggregate_pcs(&[], vec![statement], OutputClaims::All).expect("a leaf");
    // The node's declared leanPCS list is the child's one statement: its entry's last cell.
    let cell = super::statement::PCS_CELLS - 1;
    let forgery: Forgery = Box::new(move |hints| {
        let entry = (hints.stream_mut("claims").iter_mut())
            .find(|entry| entry.len() == super::statement::PCS_CELLS)
            .expect("the declared statement");
        entry[cell] += F192::new(0, 1, 0);
    });
    FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
    let refused = refusal(
        aggregate_pcs(std::slice::from_ref(&child), vec![], OutputClaims::All),
        "a statement with padding",
    );
    assert!(
        refused_at(&refused, "child_claim", "assert_in_k(padded, padded)")
            || refused_at(&refused, "child_claim", "assert_in_k(fifth, fifth)"),
        "refused where the entry is read: {refused}"
    );
}

// ------------------------------------------------------------------ leanPCS openings in the guest

/// `pcs_open` under a `main` that takes the claim's record, its point and its out-of-domain point as hints, which
/// `pcs_claim` pins in the guest proper.
fn pcs_open_guest() -> Program {
    guest_snippet(
        r#"    g_squares = exponent_tables()
    tabs = g_squares * GEN ** WIN_TAB_AT
    nsel = hint_witness("t_n")
    assert log(nsel) < PCS_N_SIZES
    crec = HeapBuf(10)
    hint_witness(crec[0:10], "t_claim")
    point = HeapBuf(PCS_MAX_VARIABLES)
    hint_witness(point[0:PCS_MAX_VARIABLES], "t_point")
    oodp = HeapBuf(PCS_MAX_VARIABLES)
    hint_witness(oodp[0:PCS_MAX_VARIABLES], "t_oodp")
    pcs_open(nsel, crec, point, oodp, tabs)
    return
"#,
        20,
    )
}

/// The hints of [`pcs_open_guest`] for an opening: the claim's values as `pcs_claim` leaves them, then the opening's
/// witness.
fn pcs_open_hints(claim: &PcsClaim, proof: &[u8]) -> Result<Hints, AggregateError> {
    let n = claim.n();
    let padded = |mut point: Vec<verifier::E>| {
        point.resize(lean_pcs_verifier::MAX_VARIABLES, verifier::E::ZERO);
        point.into_iter().map(from_scalar).collect::<Vec<_>>()
    };
    let [w0, w1, w2, w3, w4] = claim.commitment.root.words();
    let [iv, public_input] = lean_pcs_verifier::claim_seed(claim);
    let ([s0, s1, s2, s3], [s4, ..]) = (iv.words(), public_input.words());
    let lane = |w: u64| F192::new(w, 0, 0);
    let mut hints = Hints::default();
    hints.push("t_n", vec![count(n - lean_pcs_verifier::MIN_VARIABLES)]);
    hints.push(
        "t_claim",
        vec![
            lane(w0),
            lane(w1),
            lane(w2),
            lane(w3),
            lane(w4),
            from_scalar(claim.commitment.ood),
            from_scalar(claim.value),
            F192::new(s0, s1, 0),
            F192::new(s2, s3, 0),
            lane(s4),
        ],
    );
    hints.push("t_point", padded(claim.point.clone()));
    hints.push(
        "t_oodp",
        padded(lean_pcs_verifier::ood_point(n as u8, &claim.commitment.root)),
    );
    hints.extend(super::lean_pcs::opening_hints(claim, proof)?);
    Ok(hints)
}

/// The guest accepts an honest opening of `2^16` words.
#[test]
fn pcs_open_accepts_an_honest_opening() {
    let (claim, proof) = &openings(7..8)[0];
    assert!(lean_pcs_verifier::verify(claim, proof));
    let hints = pcs_open_hints(claim, proof).expect("an honest opening");
    let run = execute(&pcs_open_guest(), &hints.0, [F192::ZERO, F192::ZERO]).expect("the guest accepts");
    assert!(run.unconstrained_reads.is_empty(), "{:?}", run.unconstrained_reads);
}

/// Whether the guest accepts the opening's hints.
fn pcs_open_accepts(guest: &Program, hints: &Hints) -> bool {
    match execute(guest, &hints.0, [F192::ZERO, F192::ZERO]) {
        Ok(run) => {
            assert!(run.unconstrained_reads.is_empty(), "{:?}", run.unconstrained_reads);
            true
        }
        Err(_) => false,
    }
}

/// The guest accepts an honest opening of every size, from the openings cache (`PCS_OPENINGS_CACHE`).
#[test]
#[ignore = "proving the largest openings takes much memory: run it on a machine that holds the cache"]
fn pcs_open_accepts_every_size() {
    let guest = pcs_open_guest();
    for n in lean_pcs_verifier::MIN_VARIABLES..=lean_pcs_verifier::MAX_VARIABLES {
        let (claim, proof) = crate::pcs_openings_cache::pcs_opening(n);
        let hints = pcs_open_hints(&claim, &proof).expect("an honest opening");
        let run = execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
            .unwrap_or_else(|refused| panic!("the guest accepts an opening of 2^{n} words: {refused}"));
        assert!(run.unconstrained_reads.is_empty(), "n = {n}");
        eprintln!(
            "n = {n}: {} cycles, {} KECCAK rows, {} memory cells",
            run.cycles,
            run.rows()[5],
            run.mem_used
        );
    }
}

/// The guest refuses an opening of another claim: each value of the claim's record enters a check. An opening of
/// `2^16` words, whose level 0 walks one window, and one of `2^19`, whose level 0 walks two.
#[test]
fn pcs_open_refuses_another_claim() {
    let guest = pcs_open_guest();
    for n in [16, 19] {
        let (claim, proof) = crate::pcs_openings_cache::pcs_opening(n);
        let honest = pcs_open_hints(&claim, &proof).unwrap();
        assert!(pcs_open_accepts(&guest, &honest));
        // The root's lanes, the out-of-domain value, the value and the seed's cells; a coordinate of each point.
        let cells = (0..10).map(|k| ("t_claim", k));
        for (stream, cell) in cells.chain([("t_point", 0), ("t_point", n - 1), ("t_oodp", 0), ("t_oodp", n - 1)]) {
            let mut forged = pcs_open_hints(&claim, &proof).unwrap();
            forged.entry_mut(stream, 0)[cell] += F192::ONE;
            assert!(!pcs_open_accepts(&guest, &forged), "n = {n}: {stream}[{cell}]");
        }
        // Another size's shape does not fit.
        for other in [n + 1, n + 2] {
            let mut forged = pcs_open_hints(&claim, &proof).unwrap();
            forged.entry_mut("t_n", 0)[0] = count(other - lean_pcs_verifier::MIN_VARIABLES);
            assert!(!pcs_open_accepts(&guest, &forged), "n = {n} read as the size {other}");
        }
    }
}

/// The guest refuses a changed opening of `2^n` words: every scalar of the transcript, cells of rows, siblings and cap
/// nodes, the low limb of every cap node under a hashed one, the flags of the cap, a query's slot, every other tie of
/// its path and other owners of the level it meets an earlier path at. From `2^19` words on, the forged ties and owners
/// include merges above a path's first window.
fn pcs_open_refuses_forgeries(guest: &Program, n: usize) {
    use super::lean_pcs::{levels, stream_cap, stream_len};
    let mut rng = StdRng::seed_from_u64(0x9C5 + n as u64);
    let (claim, proof) = crate::pcs_openings_cache::pcs_opening(n);
    let honest = pcs_open_hints(&claim, &proof).unwrap();
    assert!(pcs_open_accepts(guest, &honest), "n = {n}");
    let entries = |name: &str| honest.0.iter().find(|(stream, _)| stream == name).unwrap().1.clone();
    let refuses = |what: &str, forge: &dyn Fn(&mut Hints)| {
        let mut forged = pcs_open_hints(&claim, &proof).unwrap();
        forge(&mut forged);
        assert!(!pcs_open_accepts(guest, &forged), "n = {n}: {what}");
    };
    // Every scalar the opening reads; the zero padding past them is not read.
    for at in 0..stream_len(n) {
        refuses(&format!("scalar {at}"), &|hints| {
            hints.entry_mut("pcs_stream", 0)[at] += F192::ONE
        });
    }
    // The size whose opening reads the most scalars has no padding.
    if stream_len(n) < stream_cap() {
        let mut accepted = pcs_open_hints(&claim, &proof).unwrap();
        accepted.entry_mut("pcs_stream", 0)[stream_len(n)] += F192::ONE;
        assert!(pcs_open_accepts(guest, &accepted), "the padding is not read");
    }
    // Rows and siblings: a changed lane, and a lane outside K.
    for stream in ["pcs_rows", "pcs_siblings"] {
        let all = entries(stream);
        for _ in 0..60 {
            let at = rand::Rng::random_range(&mut rng, 0..all.len());
            let cell = rand::Rng::random_range(&mut rng, 0..all[at].len());
            for delta in [F192::ONE, F192::new(0, 1, 0), F192::new(0, 0, 1)] {
                refuses(&format!("{stream}[{at}][{cell}] + {delta:?}"), &|hints| {
                    hints.entry_mut(stream, at)[cell] += delta;
                });
            }
        }
    }
    // A level's cap: every flag below the root's, and the cells of every node the queries need, the hashed
    // nodes' children. A node they do not need is not read.
    for (level, shape) in levels(n).iter().enumerate() {
        let (nodes, flags) = (&entries("pcs_caps")[level], &entries("pcs_cap_active")[level]);
        let flag = |node: usize| node == 1 || flags[node - 2] != F192::ZERO;
        for node in 2..2 << shape.cap {
            let leaf = node >= 1 << shape.cap;
            // A set flag is a hashed node or a reached cap leaf; a clear one under a hashed parent is an
            // unreached cap leaf, which nothing reads, or a node whose children must then hash to it.
            if flag(node) || !leaf {
                refuses(&format!("level {level} flag {node}"), &|hints| {
                    let flags = hints.entry_mut("pcs_cap_active", level);
                    flags[node - 2] = if flags[node - 2] == F192::ZERO {
                        F192::ONE
                    } else {
                        F192::ZERO
                    };
                });
            }
            // The parent's hash takes each child's first cell with nothing below its first lane.
            if flag(node / 2) {
                refuses(&format!("level {level} node {node}'s low limb"), &|hints| {
                    hints.entry_mut("pcs_caps", level)[3 * (node - 1)] += F192::ONE;
                });
            }
            if flag(node / 2) && rand::Rng::random_range(&mut rng, 0..8) == 0 {
                let cell = 3 * (node - 1) + rand::Rng::random_range(&mut rng, 0..3);
                refuses(&format!("level {level} cap cell {cell}"), &|hints| {
                    hints.entry_mut("pcs_caps", level)[cell] += F192::new(1, 1, 0);
                });
            }
        }
        assert_eq!(nodes.len(), 3 * ((2 << shape.cap) - 1));
        // The root's first cell holds its first lane in its high limb: a low limb is refused.
        refuses(&format!("level {level} root's low limb"), &|hints| {
            hints.entry_mut("pcs_caps", level)[0] += F192::ONE;
        });
    }
    // A query's slot: another query's, one past the level's, and every other tie.
    let slots = entries("merkle_slots");
    let has = |tie| slots.iter().any(|slot| slot[1] == count(tie));
    assert!(has(1), "two paths that part in the cap");
    // The trees of the large openings are too deep for two queries to repeat a position.
    assert!(n > 19 || has(2), "a repeated position");
    // Each merge as its slot and its entry of `pcs_owners`. Those of `high` part above the first
    // window, fewer than `QUERY_WINDOW_BITS * (windows - 1)` levels below the cap's leaves.
    let owners = entries("pcs_owners");
    let (mut merges, mut high, mut first) = (Vec::new(), Vec::new(), 0);
    for shape in levels(n) {
        for slot in first..first + shape.queries {
            // A tie of `PCS_TIE_LEVEL + d` or more is a merge `d` levels below the cap's leaves.
            let walked = QUERY_WINDOW_BITS * shape.windows();
            if let Some(d) = (0..walked).find(|&d| slots[slot][1] == count(3 + d)) {
                if d < QUERY_WINDOW_BITS * (shape.windows() - 1) {
                    high.push((slot, merges.len()));
                }
                merges.push((slot, merges.len()));
            }
        }
        first += shape.queries;
    }
    assert_eq!(first, slots.len());
    assert_eq!(merges.len(), owners.len());
    assert_eq!(high.is_empty(), n < 19, "n = {n}: merges above the first window");
    // A path that meets an earlier one below the cap names the one path hashed there: no other passes.
    assert!(owners.len() > 12, "paths that part below the cap");
    let pick = |rng: &mut StdRng, from: &[(usize, usize)], k: usize| {
        let mut picked = Vec::new();
        if !from.is_empty() {
            picked.extend((0..k).map(|_| from[rand::Rng::random_range(rng, 0..from.len())]));
        }
        picked
    };
    let targets = [pick(&mut rng, &merges, 12), pick(&mut rng, &high, 6)].concat();
    for &(_, at) in &targets {
        for owner in 0..40 {
            if owners[at][0] != count(owner) {
                refuses(&format!("the owner {owner} of merge {at}"), &|hints| {
                    hints.entry_mut("pcs_owners", at)[0] = count(owner);
                });
            }
        }
    }
    let mut targets: Vec<usize> = (0..12)
        .map(|_| rand::Rng::random_range(&mut rng, 0..slots.len()))
        .collect();
    targets.extend(pick(&mut rng, &high, 6).into_iter().map(|(slot, _)| slot));
    for at in targets {
        refuses(&format!("slot {at}'s query"), &|hints| {
            hints.entry_mut("merkle_slots", at)[0] *= F192::new(2, 0, 0);
        });
        for tie in 0..=30 {
            if slots[at][1] != count(tie) {
                refuses(&format!("slot {at} with the tie {tie}"), &|hints| {
                    hints.entry_mut("merkle_slots", at)[1] = count(tie);
                });
            }
        }
    }
}

/// Forged openings are refused ([`pcs_open_refuses_forgeries`]) where level 0's paths walk one window and two.
#[test]
fn forged_pcs_opening_hints_are_rejected() {
    let guest = pcs_open_guest();
    for n in [16, 19] {
        pcs_open_refuses_forgeries(&guest, n);
    }
}

/// Forged openings are refused ([`pcs_open_refuses_forgeries`]) where level 0's paths walk three windows and four.
#[test]
#[ignore = "on the openings cache; proving these openings takes much memory"]
fn forged_large_pcs_opening_hints_are_rejected() {
    let guest = pcs_open_guest();
    for n in [25, 31] {
        pcs_open_refuses_forgeries(&guest, n);
    }
}

/// Prints the cost of one opening of each size in the guest, the claim's bytes and hashes apart.
#[test]
#[ignore = "a measurement, on the openings cache"]
fn print_pcs_opening_costs() {
    let whole = guest_snippet(
        r#"    g_squares = exponent_tables()
    tabs = g_squares * GEN ** WIN_TAB_AT
    hl = HeapBuf(5)
    pcs_claim_opening(hl, tabs)
    return
"#,
        20,
    );
    let tables = guest_snippet("    g_squares = exponent_tables()\n    return\n", 20);
    let base = execute(&tables, &[], [F192::ZERO, F192::ZERO]).unwrap();
    let opening = pcs_open_guest();
    for n in lean_pcs_verifier::MIN_VARIABLES..=lean_pcs_verifier::MAX_VARIABLES {
        let (claim, proof) = crate::pcs_openings_cache::pcs_opening(n);
        let mut hints = Hints::default();
        hints.push("pcs_n", vec![count(n - lean_pcs_verifier::MIN_VARIABLES)]);
        hints.extend(super::hints::lean_pcs_claim_hints(&claim));
        hints.extend(super::lean_pcs::opening_hints(&claim, &proof).unwrap());
        let run = execute(&whole, &hints.0, [F192::ZERO, F192::ZERO]).unwrap();
        let alone = execute(
            &opening,
            &pcs_open_hints(&claim, &proof).unwrap().0,
            [F192::ZERO, F192::ZERO],
        )
        .unwrap();
        // Rows by table: XOR, MUL, SET, DEREF, JUMP, KECCAK.
        let rows: Vec<usize> = (run.rows().iter().zip(base.rows()))
            .map(|(rows, base)| rows - base)
            .collect();
        eprintln!(
            "n = {n}: claim and opening {} cycles, rows {rows:?}, {} cells; the opening alone {} cycles, {} KECCAK rows",
            run.cycles - base.cycles,
            run.mem_used - base.mem_used,
            alone.cycles - base.cycles,
            alone.rows()[5],
        );
    }
}

/// A statement of the most claims, each the opening of `2^32` words, aggregates in one node.
#[test]
#[ignore = "on the openings cache; the largest node of leanPCS openings"]
fn a_statement_of_the_largest_openings_aggregates() {
    TieredProver::init();
    let n = std::env::var("PCS_N").map_or(lean_pcs_verifier::MAX_VARIABLES, |n| n.parse().unwrap());
    let k = std::env::var("PCS_K").map_or(lean_pcs_verifier::MAX_CLAIMS_PER_STATEMENT, |k| k.parse().unwrap());
    let statement = vec![crate::pcs_openings_cache::pcs_opening(n); k];
    let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
    let (claims, proof, stats) = super::aggregate(
        &[],
        vec![],
        vec![],
        vec![statement.clone()],
        None,
        OutputClaims::All,
        rate,
    )
    .expect("a node");
    assert_eq!(claims.lean_pcs, vec![statement_of(&statement)]);
    assert!(proof.verify(&claims));
    eprintln!("{k} openings of 2^{n} words: {stats:?}");
}

// ============================ leanPCS: the claim's bytes and hashes ============================

/// A claim of `n` variables, its root, `ood`, point and value random.
fn random_pcs_claim(rng: &mut StdRng, n: usize) -> PcsClaim {
    let word = |rng: &mut StdRng| rand::Rng::random::<u64>(rng);
    let element = |rng: &mut StdRng| verifier::E::new(word(rng), word(rng), word(rng));
    let mut root = [0; lean_pcs_verifier::DIGEST_BYTES];
    rand::Rng::fill(rng, &mut root[..]);
    PcsClaim {
        commitment: Commitment {
            root: PcsDigest(root),
            ood: element(rng),
        },
        point: (0..n).map(|_| element(rng)).collect(),
        value: element(rng),
    }
}

/// Bytes as the little-endian lanes of K values.
fn lanes(bytes: &[u8]) -> Vec<F192> {
    bytes.chunks(8).map(low_limb).collect()
}

/// What `pcs_claim` writes for `claim`, from `lean_pcs_verifier`: its record, its point and its out-of-domain point.
fn pcs_claim_expected(claim: &PcsClaim) -> (Vec<F192>, Vec<F192>, Vec<F192>) {
    let root = claim.commitment.root;
    let mut record: Vec<F192> = root.words().map(|lane| F192::new(lane, 0, 0)).to_vec();
    record.extend([claim.commitment.ood, claim.value].map(from_scalar));
    // The seed is the hash's 40 bytes, then zeros.
    let seed = lean_pcs_verifier::claim_seed(claim);
    let seed = lanes(&seed.map(|digest| digest.0).as_flattened()[..40]);
    record.extend([
        seed[0] + seed[1] * F192::new(0, 1, 0),
        seed[2] + seed[3] * F192::new(0, 1, 0),
        seed[4],
    ]);
    record.extend(lanes(&lean_pcs_verifier::h40(
        lean_pcs_verifier::CLAIM_TAG,
        &claim.encode(),
    )));
    let point = claim.point.iter().map(|&x| from_scalar(x)).collect();
    let ood_point = lean_pcs_verifier::ood_point(claim.n() as u8, &root);
    (record, point, ood_point.into_iter().map(from_scalar).collect())
}

/// A `main` running `pcs_claim` on the hinted claim and asserting each word it writes.
const PCS_CLAIM_MAIN: &str = r#"    nsel = hint_witness("nsel")
    assert log(nsel) < PCS_N_SIZES
    tabs = exponent_tables() * GEN ** WIN_TAB_AT
    point = HeapBuf(PCS_MAX_VARIABLES)
    oodp = HeapBuf(PCS_MAX_VARIABLES)
    out = HeapBuf(PCS_CLAIM_REC)
    pcs_claim(nsel, tabs, point, oodp, out)
    for i in unroll(0, PCS_CLAIM_REC):
        want = hint_witness("want")
        assert out[GEN ** i] == want
    for b in mul_range(1, nsel * GEN ** PCS_MIN_VARIABLES):
        want_point = hint_witness("want_point")
        assert point[b] == want_point
        want_ood = hint_witness("want_ood")
        assert oodp[b] == want_ood
    return
"#;

/// The hints of [`PCS_CLAIM_MAIN`]: `hinted`'s claim, checked against what `lean_pcs_verifier` gives for `checked`.
fn pcs_claim_run(hinted: &PcsClaim, checked: &PcsClaim) -> Hints {
    let mut hints = Hints::default();
    hints.push("nsel", vec![count(hinted.n() - lean_pcs_verifier::MIN_VARIABLES)]);
    hints.extend(lean_pcs_claim_hints(hinted));
    let (record, point, ood_point) = pcs_claim_expected(checked);
    for (name, words) in [("want", record), ("want_point", point), ("want_ood", ood_point)] {
        for word in words {
            hints.push(name, vec![word]);
        }
    }
    hints
}

#[test]
fn pcs_claim_reads_and_hashes_the_claim() {
    let guest = guest_snippet(PCS_CLAIM_MAIN, 20);
    let mut rng = StdRng::seed_from_u64(20);
    for n in lean_pcs_verifier::MIN_VARIABLES..=lean_pcs_verifier::MAX_VARIABLES {
        let claim = random_pcs_claim(&mut rng, n);
        let hints = pcs_claim_run(&claim, &claim);
        let run = execute(&guest, &hints.0, [F192::ZERO, F192::ZERO]);
        let run = run.unwrap_or_else(|refused| panic!("n = {n}: {refused}"));
        assert!(
            run.unconstrained_reads.is_empty(),
            "n = {n}: {:?}",
            run.unconstrained_reads
        );
    }
}

/// A changed hint is a different claim: the guest's words are then that claim's, and not the original's. A root lane
/// outside K is refused.
#[test]
fn forged_pcs_claim_hints_are_rejected() {
    let guest = guest_snippet(PCS_CLAIM_MAIN, 20);
    let mut rng = StdRng::seed_from_u64(21);
    let run = |hints: Hints| execute(&guest, &hints.0, [F192::ZERO, F192::ZERO]);
    for n in [16, 17] {
        let claim = random_pcs_claim(&mut rng, n);
        let mut changed = Vec::new();
        for byte in [0, 2, 3, 6, 8, 39] {
            let mut other = claim.clone();
            other.commitment.root.0[byte] ^= 1;
            changed.push(other);
        }
        // Each limb of ood, a point's coordinate at either parity, and the value, at bytes of each of the four pieces.
        for (limb, bit) in [(0, 0), (0, 15), (0, 16), (1, 0), (1, 63), (2, 0), (2, 16), (2, 63)] {
            let mut flip = [0u64; 3];
            flip[limb] = 1 << bit;
            let flip = verifier::E::new(flip[0], flip[1], flip[2]);
            for at in [0, 1, 2, n, n + 1] {
                let mut other = claim.clone();
                match at {
                    0 => other.commitment.ood += flip,
                    _ if at == n + 1 => other.value += flip,
                    _ => other.point[at - 1] += flip,
                }
                changed.push(other);
            }
        }
        for other in changed {
            let against_original = run(pcs_claim_run(&other, &claim));
            assert!(against_original.is_err(), "n = {n}: a changed hint kept the words");
            let against_itself = run(pcs_claim_run(&other, &other)).expect("a changed hint is its own claim");
            assert!(against_itself.unconstrained_reads.is_empty(), "n = {n}");
        }
        // The claim hash alone moves with every change too.
        let mut other = claim.clone();
        other.value += verifier::E::ONE;
        assert_ne!(pcs_claim_expected(&claim).0[10..], pcs_claim_expected(&other).0[10..]);
        for lane in 0..5 {
            for outside in [F192::new(0, 1, 0), F192::new(0, 0, 1)] {
                let mut hints = pcs_claim_run(&claim, &claim);
                hints.entry_mut("pcs_root", 0)[lane] += outside;
                let refused = run(hints).err().expect("a root lane outside K").to_string();
                assert_refused_at(&refused, "pcs_lane", "assert lane == x");
            }
        }
    }
}

#[test]
fn pcs_statement_is_the_native_statement() {
    let guest = guest_snippet(
        r#"    k_g = hint_witness("k")
    assert log(k_g) < PCS_MAX_CLAIMS
    hl = HeapBuf(5 * PCS_MAX_CLAIMS)
    for i in mul_range(1, k_g * k_g * k_g * k_g * k_g * GEN ** 5):
        lane = hint_witness("lane")
        hl[i] = lane
    slot = HeapBuf(3)
    pcs_statement(hl, slot, k_g)
    for i in unroll(0, 3):
        want = hint_witness("want")
        assert slot[GEN ** i] == want
    return
"#,
        20,
    );
    let mut rng = StdRng::seed_from_u64(22);
    for k in 1..=lean_pcs_verifier::MAX_CLAIMS_PER_STATEMENT {
        let claims: Vec<PcsClaim> = (0..k).map(|_| random_pcs_claim(&mut rng, 16)).collect();
        let statement = lanes(&lean_pcs_verifier::statement(&claims).expect("1 to 16 claims"));
        let y = F192::new(0, 1, 0);
        let want = [
            statement[0] + statement[1] * y,
            statement[2] + statement[3] * y,
            statement[4],
        ];
        let run = |changed: Option<usize>| {
            let mut hints = Hints::default();
            hints.push("k", vec![count(k - 1)]);
            let hashes = claims
                .iter()
                .flat_map(|claim| lanes(&lean_pcs_verifier::h40(lean_pcs_verifier::CLAIM_TAG, &claim.encode())));
            for (i, mut lane) in hashes.enumerate() {
                if changed == Some(i) {
                    lane += F192::ONE;
                }
                hints.push("lane", vec![lane]);
            }
            for word in want {
                hints.push("want", vec![word]);
            }
            execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
        };
        let honest = run(None).unwrap_or_else(|refused| panic!("k = {k}: {refused}"));
        assert!(
            honest.unconstrained_reads.is_empty(),
            "k = {k}: {:?}",
            honest.unconstrained_reads
        );
        for lane in [0, 4, 5 * k - 1] {
            assert!(run(Some(lane)).is_err(), "k = {k}: lane {lane} is not hashed");
        }
    }
}

// ============================ leanPCS: sizes, counts and whole statements ============================

/// Why the guest refuses a node of the raw statement of `claims` once `forgery` edits its hints: a failed check, not a
/// witness stream that ran out or does not fit.
fn pcs_forgery_refusal(claims: &[(PcsClaim, Vec<u8>)], what: &str, forgery: Forgery) -> String {
    FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
    let refused = refusal(aggregate_pcs(&[], vec![claims.to_vec()], OutputClaims::All), what);
    assert!(!refused.contains("witness"), "{what}: a check refuses: {refused}");
    refused
}

/// Two claims, of `2^16` and `2^17` words.
fn two_sizes() -> Vec<(PcsClaim, Vec<u8>)> {
    [16, 17].map(crate::pcs_openings_cache::pcs_opening).to_vec()
}

/// The guest refuses a claim's size outside leanPCS's, and another size of leanPCS than the claim's, smaller or larger.
#[test]
fn forged_lean_pcs_sizes_are_rejected() {
    let claims = two_sizes();
    let forge =
        |claim: usize, size: F192| -> Forgery { Box::new(move |hints| hints.entry_mut("pcs_n", claim)[0] = size) };
    // The range check of the hinted size, the line after its hint: `pcs_open` repeats it.
    let lines: Vec<&str> = GUEST_SOURCE.lines().map(str::trim).collect();
    let hint = lines.iter().position(|&line| line == r#"nsel = hint_witness("pcs_n")"#);
    let check = hint.expect("the size's hint") + 1;
    assert_eq!(lines[check], "assert log(nsel) < PCS_N_SIZES");
    // Past the sizes, zero and a word outside K, which are no powers of the generator.
    for size in [count(17), count(18), count(1000), F192::ZERO, F192::new(0, 1, 0)] {
        let refused = pcs_forgery_refusal(&claims, &format!("the size {size:?}"), forge(0, size));
        let site = format!("(in pcs_claim_opening (line {}))", check + 1);
        assert!(refused.ends_with(&site), "{size:?}: {refused}");
    }
    // The first claim read as larger, with the second's entries behind its own, and the second read as smaller.
    for (claim, n) in [(0, 17), (0, 18), (1, 16)] {
        let size = count(n - lean_pcs_verifier::MIN_VARIABLES);
        let refused = pcs_forgery_refusal(&claims, &format!("claim {claim} read as 2^{n}"), forge(claim, size));
        // The transcript of another claim fails its first grind.
        assert_refused_at(&refused, "pcs_fold_rounds", "assert rebuilt * GEN ** nbits == lane");
    }
}

/// The guest refuses a statement's claim count outside 1 to 16, and another count than that of the claims it is given:
/// one claim fewer, or one more with its own witness.
#[test]
fn forged_lean_pcs_counts_are_rejected() {
    let claims = two_sizes();
    let forge = |last: F192| -> Forgery { Box::new(move |hints| hints.entry_mut("pcs_claims", 0)[0] = last) };
    // The hint is g^(count - 1).
    for last in [count(16), count(17), count(1000), F192::ZERO, F192::new(0, 1, 0)] {
        let refused = pcs_forgery_refusal(&claims, &format!("the count {last:?}"), forge(last));
        assert_refused_at(
            &refused,
            "verify_lean_pcs_statement",
            "assert log(last) < PCS_MAX_CLAIMS",
        );
    }
    // Another count writes another statement than the one the node publishes.
    let published = "slot[GEN ** 0] = d01";
    let refused = pcs_forgery_refusal(&claims, "one claim fewer", forge(count(0)));
    assert_refused_at(&refused, "pcs_statement", published);
    // A third claim's witness, so that no stream runs out.
    let third = super::hints::lean_pcs_hints(&claims[1..]).unwrap();
    let refused = pcs_forgery_refusal(
        &claims,
        "one claim more",
        Box::new(move |hints| {
            hints.entry_mut("pcs_claims", 0)[0] = count(2);
            hints.extend(third.into_iter().filter(|(name, _)| *name != "pcs_claims").collect());
        }),
    );
    assert_refused_at(&refused, "pcs_statement", published);
}

/// A node of the raw statement of `claims`, which must aggregate, verify and publish that statement alone.
fn aggregate_pcs_statement(claims: &[(PcsClaim, Vec<u8>)]) {
    let (published, proof) = aggregate_pcs(&[], vec![claims.to_vec()], OutputClaims::All).expect("a leaf");
    assert!(proof.verify(&published));
    assert_eq!(published.lean_pcs, vec![statement_of(claims)]);
}

/// A statement of claims of different sizes aggregates and verifies.
#[test]
fn lean_pcs_claims_of_three_sizes_aggregate() {
    aggregate_pcs_statement(&[16, 17, 19].map(crate::pcs_openings_cache::pcs_opening));
}

/// A statement of the most claims, of mixed small sizes, aggregates and verifies.
#[test]
#[ignore = "a node of 16 openings, slow to prove"]
fn the_most_lean_pcs_claims_of_mixed_sizes_aggregate() {
    let claims: Vec<_> = (0..lean_pcs_verifier::MAX_CLAIMS_PER_STATEMENT)
        .map(|i| crate::pcs_openings_cache::pcs_opening(16 + i % 4))
        .collect();
    aggregate_pcs_statement(&claims);
}

// ============================ leanPCS: the byte decompositions ============================

/// The guest's helpers under `main`, with the byte windows `function` takes as computed advice read from the witness
/// instead, from the stream `bytes<start>` for those of the bits from `start`.
fn pcs_forgeable_bytes(function: &str, main: &str, limbs: usize) -> Program {
    let (helpers, _) = GUEST_SOURCE.split_once("\ndef main():").unwrap();
    let source = format!("{helpers}\ndef main():\n{main}");
    let mut compiled = compile(&parse_with_replacements(&source, &placeholder_map(20)).unwrap());
    let mut replaced = 0;
    let ranges = compiled.fn_ranges.iter().filter(|(name, ..)| name == function);
    for pc in ranges.flat_map(|&(_, entry, len)| entry..entry + len) {
        for hint in compiled.hints.get_mut(&pc).into_iter().flatten() {
            if let &mut isa::RHint::WindowsExp {
                dest: isa::BitsDest::Stack(base),
                at,
                start,
                width: 8,
                count: 8,
                ..
            } = hint
            {
                *hint = isa::RHint::WitnessStack {
                    name: format!("bytes{start}"),
                    base: base + at,
                    len: 8,
                };
                replaced += 1;
            }
        }
    }
    assert_eq!(replaced, limbs, "one window hint a limb");
    Program::from(compiled)
}

/// The guest refuses forged bytes of a value it splits: a changed byte no longer rebuilds the value, and a window past a
/// byte is refused by `byte_value`. It refuses a value outside K where it splits one of K.
#[test]
fn forged_pcs_byte_windows_are_rejected() {
    // Bytes 0 and 255 included, the two ends of `byte_value`'s range.
    let lanes = [0x00FF_4567_89AB_CD01_u64, 0xFF00_8040_2010_0804, 0xF1E2_D3C4_B5A6_9788];
    let cases = [
        (
            "pcs_lane",
            "lane, a, b, c, d = pcs_lane(tabs, x)",
            1,
            "assert lane == x",
        ),
        ("pcs_reverse", "back = pcs_reverse(tabs, x)", 1, "assert forward == x"),
        (
            "pcs_element",
            "p, q, r, s = pcs_element(tabs, x)",
            3,
            "assert limb0 + Y_TOWER * limb1 + Y_SQ * limb2 == x",
        ),
    ];
    for (function, call, limbs, rebuild) in cases {
        let main = format!(
            "    tabs = exponent_tables() * GEN ** WIN_TAB_AT\n    x = hint_witness(\"x\")\n    {call}\n    return\n"
        );
        let guest = pcs_forgeable_bytes(function, &main, limbs);
        let mut x = [0; 3];
        x[..limbs].copy_from_slice(&lanes[..limbs]);
        let x = F192::new(x[0], x[1], x[2]);
        let run = |x: F192, forged: Option<(usize, usize, F192)>| {
            let mut hints = Hints::default();
            hints.push("x", vec![x]);
            for (limb, lane) in lanes[..limbs].iter().enumerate() {
                let mut windows = lane.to_le_bytes().map(|byte| count(byte.into()));
                if let Some((_, i, window)) = forged.filter(|&(at, ..)| at == limb) {
                    windows[i] = window;
                }
                hints.push(&format!("bytes{}", 64 * limb), windows.to_vec());
            }
            execute(&guest, &hints.0, [F192::ZERO, F192::ZERO])
        };
        let honest = run(x, None).unwrap_or_else(|refused| panic!("{function}: {refused}"));
        assert!(honest.unconstrained_reads.is_empty(), "{function}");
        let refused_by = |x: F192, forged, function: &str, check: &str| {
            let refused = run(x, forged).err().expect("refused").to_string();
            assert_refused_at(&refused, function, check);
        };
        for (limb, lane) in lanes[..limbs].iter().enumerate() {
            for (i, byte) in lane.to_le_bytes().into_iter().enumerate() {
                let changed = Some((limb, i, count(usize::from(byte ^ 1))));
                refused_by(x, changed, function, rebuild);
                let past = Some((limb, i, count(256)));
                // `byte_value` is inlined, so its refusal is in the caller.
                refused_by(x, past, function, "assert log(e) < BYTE_VALUES");
            }
        }
        if limbs == 1 {
            for outside in [F192::new(0, 1, 0), F192::new(0, 0, 1)] {
                refused_by(x + outside, None, function, rebuild);
            }
        }
    }
}
