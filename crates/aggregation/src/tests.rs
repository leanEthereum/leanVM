use super::cells::{cell_bytes, count};
use super::child::{QUERY_WINDOW_BITS, merkle_cap_depth, whir_levels};
use super::deferred::{DeferredBytecodeClaim, bytecode_sums, bytecode_value, bytecode_vars};
use super::error::AggregateError;
use super::guest::{COMPILED_GUEST, parse, unified_guest};
use super::hints::{
    DIGIT_GROUP, FORGE, Forgery, Hints, LX_WINDOW, REFUSAL, SubHints, digit_hints, key_stream, lean_sphincs_hints,
    lean_sphincs_hints_at, lean_xmss_hints, lean_xmss_q, value_slot, value_slots,
};
use super::proof::{AggregateProof, decode, encode};
use super::statement::{
    CLAIM_CELLS, CLAIM_GROUP, CLAIM_HINT, SLOT_CELLS, frame_parts, lean_pcs_cells, lean_sphincs_claim_cells,
    lean_sphincs_claim_hint, lean_xmss_claim_cells, lean_xmss_claim_hint, list_split, statement_digest,
};
use super::*;
use dispatch::TieredProver;
use lean_da::{BLOB_SYMBOLS, DA_MAX_ROWS};
use lean_pcs::{ClaimHash, LeanPcsClaim};
use lean_sphincs::LeanSphincsSignature;
use lean_vm_core::cpu::{execute, from_scalar, layout_of, public_input_bytes, to_scalar};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F192;
use rand::SeedableRng;
use rand::rngs::StdRng;
use std::sync::LazyLock;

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
    super::aggregate(
        children,
        raw_lean_xmss,
        raw_lean_sphincs,
        vec![],
        None,
        blobs,
        output,
        rate,
    )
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

/// The guest's source files, from the repository's root as a failure report names them, with their text.
fn guest_sources() -> &'static [(String, String)] {
    static SOURCES: LazyLock<Vec<(String, String)>> = LazyLock::new(|| {
        let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
        let dir = "formal/Proofs/lean_vm/LeanVM/Guest/Program";
        let mut sources: Vec<(String, String)> = std::fs::read_dir(root.join(dir))
            .expect("the guest's sources")
            .map(|entry| {
                let path = format!("{dir}/{}", entry.unwrap().file_name().to_str().unwrap());
                let text = std::fs::read_to_string(root.join(&path)).unwrap();
                (path, text)
            })
            .collect();
        sources.sort();
        sources
    });
    &SOURCES
}

/// Whether the guest's run failed in the compiled function `function`, or a specialization of it, at a source line that
/// is `check`, trimmed and without a trailing comment: the refusal ends `(in function (path:line))`.
fn refused_at(refused: &str, function: &str, check: &str) -> bool {
    let at = refused.split(" (in ").last().unwrap_or_default();
    let line = || {
        let (path, line) = at.split_once('(')?.1.strip_suffix("))")?.rsplit_once(':')?;
        let text = &guest_sources().iter().find(|(source, _)| source == path)?.1;
        text.lines().nth(line.parse::<usize>().ok()?.checked_sub(1)?)
    };
    at.contains(function) && line().is_some_and(|line| line.split("  -- ").next().unwrap_or_default().trim() == check)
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

/// The compiled guest survives `isa`'s line format: written again, it is the text the Lean back end wrote.
#[test]
fn the_compiled_guest_round_trips_through_text() {
    let (_, text) = COMPILED_GUEST.split_once('\n').unwrap();
    assert_eq!(unified_guest().__to_text(), text);
}

/// A guest compiled at other placeholders than this crate's at its own size is refused.
#[test]
fn a_stale_compiled_guest_is_refused() {
    let (_, program) = COMPILED_GUEST.split_once('\n').unwrap();
    let stale = format!("placeholders {}\n{program}", "0".repeat(64));
    assert!(parse(&stale).unwrap_err().starts_with("stale"));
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
        (19, "17d7126fee6493938c08d5aea9769f940d7d876f0045ccefc621517b85edf063"),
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

/// A covered entry sits on a slot of its table: a raw signature's, a raw statement's or a child's entry moved off its
/// slot by less than a slot, or past the table's last, is refused, on the gap walk and by offsets.
#[test]
fn a_claim_off_its_slot_is_rejected() {
    let (signers, sphincs) = (get_signers(4), get_lean_sphincs_signers(1));
    let moves = |stream: &'static str, at: usize, by: F192| -> Forgery {
        Box::new(move |hints: &mut Hints| hints.entry_mut(stream, at)[0] *= by)
    };
    let mut statements = [1, 2, 3].map(statement_of_copies);
    statements.sort_by_key(|opening_proofs| statement_of(opening_proofs));
    let leaves = statements
        .clone()
        .map(|raw| aggregate_lists(&[], vec![], vec![], raw, OutputClaims::All).expect("a leaf"));
    for by in 1..=SLOT_CELLS {
        // The raw statement's slot is 0 beside a child's later statement, and 1 beside a child's earlier one.
        for (raw, beside, by) in [(0, 1, count(by)), (1, 0, count(by)), (1, 0, count(by).inv())] {
            assert_forgery_rejected(moves("raw_index", raw, by), &[], signers[..2].to_vec(), vec![], &[]);
            FORGE.with(|forge| *forge.borrow_mut() = Some(moves("lean_pcs_raw_index", 0, by)));
            let beside = std::slice::from_ref(&leaves[beside]);
            let result = aggregate_lists(beside, vec![], vec![], statements[raw].clone(), OutputClaims::All);
            refusal(result, "a statement off its slot");
        }
    }
    let child = prove(&[], &signers[..2], &[]);
    let overlapping = prove(&[], &signers[1..3], &[]);
    // Children of statements, over a leanSPHINCS table of one slot. The first child's slots are 0 and 1, the gap walk;
    // the second's are the duplicate slot 3, then 2, by offsets.
    let pair =
        |children: &[Node]| aggregate_lists(children, vec![], vec![], vec![], OutputClaims::All).expect("a node");
    let attesting = [pair(&leaves[..2]), pair(&leaves[1..])];
    let statement_refusal = |forgery: Forgery| {
        FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
        let result = aggregate_lists(&attesting, vec![], sphincs.clone(), vec![], OutputClaims::All);
        refusal(result, "a child's statement off its slot")
    };
    for by in 1..=SLOT_CELLS {
        let gap = moves("child_claim_gap", 0, count(by));
        assert_forgery_rejected(gap, std::slice::from_ref(&child), signers[2..].to_vec(), vec![], &[]);
        for by in [count(by), count(by).inv()] {
            let offset = moves("child_claim_index", 0, by);
            assert_forgery_rejected(offset, &[child.clone(), overlapping.clone()], vec![], vec![], &[]);
        }
        for at in [0, 1] {
            statement_refusal(moves("child_claim_gap", at, count(by)));
            statement_refusal(moves("child_claim_index", at, count(by)));
            statement_refusal(moves("child_claim_index", at, count(by).inv()));
        }
    }
    // A slot back from the leanPCS table's first: the leanSPHINCS table's.
    let onto = statement_refusal(Box::new(|hints| {
        hints.entry_mut("child_claim_index", 1)[0] = count(SLOT_CELLS).inv()
    }));
    assert_eq!(
        refused_source(&onto),
        ("childClaims", "assert log offHint ≤ log lastG"),
        "{onto}"
    );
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
            assert_refused_at(&refused, "main", "digest[0] := encodedLo");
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
        ("lx", "verifyLeanXmss", (lean_xmss, vec![])),
        ("sp", "verifyLeanSphincs", (vec![], lean_sphincs)),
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
                true => [function, "rangeRow"].contains(&at.0) && at.1.starts_with("keccak_row "),
                false => at.0 == function && at.1.starts_with("assert_in_k h["),
            };
            assert!(expected, "{stream} {k}, bit {b}: {refused}");
        }
    }
}

/// The guest's source function (a `guest_fn` or an `inline_fn`, by its Lean name) and trimmed line at which its run
/// `refused`, which ends `(in function (path:line))`.
fn refused_source(refused: &str) -> (&'static str, &'static str) {
    let at = refused.split(" (in ").last().unwrap_or_default();
    let (path, line) = at
        .rsplit_once(" (")
        .and_then(|(_, site)| site.trim_end_matches(')').rsplit_once(':'))
        .expect("the refusal's position");
    let line: usize = line.parse().expect("the refusal's line");
    let (_, text) = guest_sources().iter().find(|(p, _)| p == path).expect("a guest source");
    let source: Vec<&'static str> = text.lines().take(line).collect();
    let def = source
        .iter()
        .rev()
        .find_map(|l| l.strip_prefix("guest_fn ").or_else(|| l.strip_prefix("inline_fn ")))
        .expect("a function");
    (def.split([' ', ':']).next().unwrap(), source[line - 1].trim())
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
        "signer[GEN ^ 0] := ",
        "signer[GEN] := ",
        "signer[GEN ^ 2] := ",
        "signer[GEN ^ 3] := ",
        "signer[GEN ^ 4] := ",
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
                function == "claimCells" && line.starts_with(writes[cell]),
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
    function == "verifyLeanSphincs"
        && ["d[0] := acc0", "d[1] := acc1 + "]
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
            assert_refused_at(&refused, "sp_layer", "assert digitProduct == GEN ^ SP_TARGET_SUM");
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
        ("lx_digits", 0, 3, "main", "assert log groups[g] < DIGIT_GROUPS"),
        ("sp_ctr", 0, 0, "sp_layer", "assert log e < BYTE_VALUES"),
        ("sp_ctr", 1, 2, "sp_layer", "assert log e < BYTE_VALUES"),
        ("sp_junk", 0, 1, "main", "assert log junk[1] < 256"),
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
    assert_refused_at(&refusal(node, "leanXMSS"), "main", "digest[1] := encodedHi");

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
    assert_refused_at(&refused, "sp_layer", "enc[1] := encodedHi");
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
    let unflag = ["flags[GEN ^ (2 * node)] := 0", "flags[GEN ^ (2 * node + 1)] := 0"];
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
    assert_refused_at(&refused, "", "assert log tie < pathDepth + 3");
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
            assert_refused_at(&refused, "", "query[GEN ^ Q_MARK] := mark");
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
    assert_refused_at(&refused, "", "query[GEN ^ Q_MARK] := mark");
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
    // A child whose claims are out of order is invalid, and one whose proof the replay cannot walk fails the proving.
    let node_of = |left: Node| aggregate(&[left, right.clone()], vec![], vec![], None, OutputClaims::All).err();
    let mut unsorted = left.clone();
    unsorted.0.lean_xmss.reverse();
    assert_eq!(node_of(unsorted), Some(AggregateError::InvalidChild));
    let mut cut = left.clone();
    cut.1.proof.truncate(cut.1.proof.len() / 2);
    assert_eq!(node_of(cut), Some(AggregateError::ProvingFailed));
    let mut long = left.clone();
    long.1.proof.push(0);
    assert_eq!(node_of(long), Some(AggregateError::ProvingFailed));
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
    assert_refused_at(&refused, "open_stacked", "levelRoots[GEN ^ (2 * lvl)] := root0");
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

/// A forged grinding nonce is refused at the grind that reads it, each at a grind of its own: the final level's query
/// nonce and the level before's.
#[test]
fn a_forged_nonce_is_refused_at_its_grind() {
    let child = prove(&[], &get_signers(SMALL_LEAF_SIZE), &[]);
    let summary = replay(&child);
    let kbc = unified_guest().prog.len().trailing_zeros() as usize;
    let rows = std::array::from_fn(|t| summary.table_rows[t] as usize);
    let mu = layout_of(kbc, summary.log_memory, rows).shape.mu;
    let config = verifier::derive_config(mu, summary.log_inv_rate).unwrap();
    let (columns, _) = whir_levels(&config);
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
            assert_refused_at(&refused, "open_stacked", "assert rebuilt * GEN ^ nbits == lane");
            let (_, pc) = refused.split_once(" at pc ").unwrap();
            pc.split_once(' ').unwrap().0.to_string()
        })
        .collect();
    assert_eq!(pcs.len(), nonces.len(), "each refused at its own grind");
}

/// A node takes a child proved at any rate: the guest dispatches each opening level on the child's rate.
#[test]
fn a_child_at_every_rate_aggregates() {
    TieredProver::init();
    let signers = get_signers(SMALL_LEAF_SIZE);
    for rate in verifier::MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE {
        let leaf = super::aggregate(
            &[],
            signers.clone(),
            vec![],
            vec![],
            None,
            None,
            OutputClaims::All,
            rate,
        );
        let (claims, proof, _) = leaf.expect("a leaf");
        prove(&[(claims, proof)], &[], &[]);
    }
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
    let refused_with = |children: &[Node], raw_xmss, raw_sphincs, raw_lean_pcs, n_blobs| {
        let matrix = matrix(&da_rows(n_blobs, 7));
        let request = AggregateClaims {
            lean_xmss: vec![absent],
            da_commitment: matrix.as_ref().map(lean_da::BlobMatrix::commitment),
            ..AggregateClaims::default()
        };
        let (blobs, output) = (matrix.as_ref(), OutputClaims::Only(&request));
        let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
        TieredProver::init();
        match super::aggregate(children, raw_xmss, raw_sphincs, raw_lean_pcs, None, blobs, output, rate) {
            Err(AggregateError::InvalidInput("the node exceeds the size budget")) => true,
            Err(AggregateError::InvalidInput("a requested claim is not covered by the inputs")) => false,
            other => panic!("{:?}", other.err()),
        }
    };
    let refused = |children: &[Node], raw_xmss, raw_sphincs, n_blobs| {
        refused_with(children, raw_xmss, raw_sphincs, vec![], n_blobs)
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
    // A raw opening proof weighs 12500, here 15 of them, their proofs empty: the refusal comes before any is verified.
    let (claim, _) = opening_proof(16, 0);
    let valued = |i| LeanPcsClaim {
        value: verifier::E::new(i, 0, 0),
        ..claim.clone()
    };
    let fifteen: Vec<(LeanPcsClaim, Vec<u8>)> = (0..15).map(|i| (valued(i), Vec::new())).collect();
    let lean_pcs = |n| refused_with(&[], x(n), vec![], fifteen.clone(), 0);
    assert!(!lean_pcs(781) && lean_pcs(782));
    // A statement a child attests weighs as its claims do.
    let attesting = aggregate_lists(&[], vec![], vec![], statement_of_copies(1), OutputClaims::All).expect("a leaf");
    children.fill(attesting);
    assert!(!refused(&children, x(198), vec![], 0) && refused(&children, x(199), vec![], 0));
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

/// A statement of `k` copies of one claim of `2^16` words, each with its opening proof: the statements of different `k`
/// differ.
fn statement_of_copies(k: usize) -> Vec<(LeanPcsClaim, Vec<u8>)> {
    vec![opening_proof(16, 0); k]
}

/// A node over children and raw entries of every list, without the statistics.
fn aggregate_lists(
    children: &[Node],
    raw_lean_xmss: Vec<LeanXmssSigner>,
    raw_lean_sphincs: Vec<LeanSphincsSigner>,
    raw_lean_pcs: Vec<(LeanPcsClaim, Vec<u8>)>,
    output: OutputClaims,
) -> Result<Node, AggregateError> {
    TieredProver::init();
    let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
    super::aggregate(
        children,
        raw_lean_xmss,
        raw_lean_sphincs,
        raw_lean_pcs,
        None,
        None,
        output,
        rate,
    )
    .map(|(claims, proof, _)| (claims, proof))
}

/// A node over children and a raw statement, with the hints its guest ran on.
fn aggregate_with_hints(children: &[Node], raw_lean_pcs: Vec<(LeanPcsClaim, Vec<u8>)>) -> (Node, Hints) {
    let captured = std::rc::Rc::new(std::cell::RefCell::new(None));
    let sink = captured.clone();
    FORGE.with(|forge| {
        *forge.borrow_mut() = Some(Box::new(move |hints: &mut Hints| {
            *sink.borrow_mut() = Some(Hints(hints.0.clone()));
        }));
    });
    let node = aggregate_lists(children, vec![], vec![], raw_lean_pcs, OutputClaims::All).expect("a node");
    (node, captured.take().expect("the node's hints"))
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
            statements[i].clone(),
            OutputClaims::All,
        )
        .expect("a leaf");
        assert!(node.1.verify(&node.0));
        node
    };
    let third = aggregate_lists(&[], vec![], vec![], statements[2].clone(), OutputClaims::All).expect("a leaf");
    // The raw entries of index 0 are the first child's too. The third statement is a child's alone.
    let node = aggregate_lists(
        &[child(0), child(1), third],
        vec![xmss[0].clone(), xmss[2].clone()],
        vec![sphincs[0].clone(), sphincs[2].clone()],
        statements[0].clone(),
        OutputClaims::All,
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
    let lx = "assert log idx ≤ log lxLastG";
    let sp = "assert log offHint ≤ log leanSphincsLastG";
    let lean_pcs = "assert log offHint ≤ log lastG";
    // One slot a region, in order leanXMSS, leanSPHINCS, leanPCS. An offset is from the writer's own region, in cells,
    // so a statement's offset into a signature region is a negative one.
    let slots = |n: usize| count(SLOT_CELLS * n);
    let cases = [
        ("raw_index", slots(1), lx),
        ("raw_index", slots(2), lx),
        ("sp_raw_index", slots(1), sp),
        ("lean_pcs_raw_index", slots(1).inv(), lean_pcs),
        ("lean_pcs_raw_index", slots(2).inv(), lean_pcs),
        ("lean_pcs_raw_index", slots(1), lean_pcs),
    ];
    for (stream, offset, check) in cases {
        FORGE.with(|forge| {
            *forge.borrow_mut() = Some(Box::new(move |hints| hints.entry_mut(stream, 0)[0] = offset));
        });
        let result = aggregate_lists(
            &[],
            xmss.clone(),
            sphincs.clone(),
            statement_of_copies(1),
            OutputClaims::All,
        );
        assert_refused_at(&refusal(result, stream), "main", check);
    }
}

/// Two statements declared and one raw one: the second slot is marked by nothing, which the count of marks refuses.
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
    let result = aggregate_lists(&[], vec![], vec![], statement_of_copies(1), OutputClaims::All);
    assert_refused_at(
        &refusal(result, "a slot without a writer"),
        "main",
        "assert written[nChildrenG] == MARK * nTotalG",
    );
}

/// The guest does not check that a list is sorted, so a node proves one with a repeated or an unsorted statement:
/// only [`AggregateProof::verify`]'s check refuses those claims.
#[test]
fn verify_refuses_repeated_or_unsorted_statements() {
    // `low` sorts before `high`. A child attests each, and the node also verifies `high`, so it has a duplicate slot.
    let mut both = [statement_of_copies(1), statement_of_copies(2)];
    both.sort_by_key(|opening_proofs| statement_of(opening_proofs));
    let [low, high] = both;
    let children =
        [low, high.clone()].map(|raw| aggregate_lists(&[], vec![], vec![], raw, OutputClaims::All).expect("a leaf"));

    let ((claims, honest), hints) = aggregate_with_hints(&children, high);
    assert!(honest.verify(&claims));
    let [low, high] = <[LeanPcsStatement; 2]>::try_from(claims.lean_pcs.clone()).expect("two statements");

    // The duplicate slot, the third, declared: the list repeats `high` and stays in order.
    let mut repeated = Hints(hints.0.clone());
    repeated.entry_mut("meta", 0)[6..8].copy_from_slice(&[count(3), count(0)]);
    *repeated.entry_mut("signers_split", 0) = list_split(3);
    for dup in std::mem::take(repeated.stream_mut("dup_claims")) {
        repeated.push("claims", dup);
    }
    // The declared statements swapped, with the slots their writers take: the raw statement the first, and the first
    // child's statement, a gap of one slot on, the second.
    let mut unsorted = hints;
    unsorted.stream_mut("claims").swap(0, 1);
    unsorted.entry_mut("lean_pcs_raw_index", 0)[0] = count(0);
    unsorted.entry_mut("child_claim_gap", 0)[0] = count(SLOT_CELLS);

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

/// A claim on `2^n` random words and its opening proof, the same for the same `n` and `seed`.
fn opening_proof(n: usize, seed: u64) -> (LeanPcsClaim, Vec<u8>) {
    let mut rng = StdRng::seed_from_u64(seed << 8 | n as u64);
    let mut word = || rand::Rng::random::<u64>(&mut rng);
    let words = (0..1usize << n).map(|_| word()).collect();
    let point: Vec<verifier::E> = (0..n).map(|_| verifier::E::new(word(), word(), word())).collect();
    lean_pcs::open(lean_pcs::commit(words), &point)
}

/// The statement of the claims of `opening_proofs`.
fn statement_of(opening_proofs: &[(LeanPcsClaim, Vec<u8>)]) -> LeanPcsStatement {
    lean_pcs::statement(opening_proofs.iter().map(|(claim, _)| claim)).expect("1 to 255 claims")
}

fn sorted(mut statements: Vec<LeanPcsStatement>) -> Vec<LeanPcsStatement> {
    statements.sort();
    statements
}

/// A leaf verifies a statement of one claim; two nodes carry it up and verify one of their own, of several claims and
/// with a claim repeated; a parent carries statements up from both, verifies one of its own, of claims of three sizes,
/// and publishes only part.
#[test]
fn aggregate_lean_pcs_statements() {
    let claims: Vec<_> = [16, 17, 19].map(|n| opening_proof(n, 0)).to_vec();
    let one = claims[..1].to_vec();
    let two = claims[..2].to_vec();
    let twice = vec![claims[2].clone(), claims[2].clone()];
    let leaf = aggregate_lists(&[], vec![], vec![], one.clone(), OutputClaims::All).expect("a leaf");
    assert_eq!(leaf.0.lean_pcs, vec![statement_of(&one)]);
    let over_leaf = |raw| {
        let children = std::slice::from_ref(&leaf);
        aggregate_lists(children, vec![], vec![], raw, OutputClaims::All).expect("a node")
    };
    let left = over_leaf(two.clone());
    assert!(left.1.verify(&left.0));
    assert_eq!(left.0.lean_pcs, sorted(vec![statement_of(&one), statement_of(&two)]));
    let right = over_leaf(twice.clone());
    assert_eq!(right.0.lean_pcs, sorted(vec![statement_of(&one), statement_of(&twice)]));

    let kept = sorted(vec![statement_of(&twice), statement_of(&claims)]);
    let only = AggregateClaims {
        lean_pcs: kept.clone(),
        ..AggregateClaims::default()
    };
    let root = aggregate_lists(
        &[left.clone(), right],
        vec![],
        vec![],
        claims.clone(),
        OutputClaims::Only(&only),
    )
    .expect("a node");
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
        aggregate_lists(
            std::slice::from_ref(&left),
            vec![],
            vec![],
            vec![],
            OutputClaims::Only(&request),
        )
        .err()
    };
    let mut reversed = left.0.lean_pcs.clone();
    reversed.reverse();
    assert!(matches!(refused(reversed), Some(AggregateError::InvalidInput(_))));
    assert!(matches!(
        refused(vec![statement_of(&twice)]),
        Some(AggregateError::InvalidInput(_))
    ));
}

/// A raw statement takes at most 16 claims.
#[test]
fn a_raw_statement_of_too_many_claims_is_refused() {
    let refused = aggregate_lists(&[], vec![], vec![], statement_of_copies(17), OutputClaims::All).err();
    let too_many = AggregateError::InvalidInput("a raw leanPCS statement takes at most 16 claims");
    assert_eq!(refused, Some(too_many));
}

/// The guest refuses a node of two raw statements. Here an honest node of one gets hints for a second, of the same
/// claim, which writes a duplicate slot.
#[test]
fn the_guest_refuses_two_raw_statements() {
    let statement = statement_of_copies(1);
    let slot = lean_pcs_cells(&statement_of(&statement));
    let witness = super::lean_pcs_opening_proofs::lean_pcs_hints(&statement).expect("an honest opening proof");
    FORGE.with(|forge| {
        *forge.borrow_mut() = Some(Box::new(move |hints| {
            let meta = hints.entry_mut("meta", 0);
            // One leanPCS duplicate slot and two raw statements.
            (meta[7], meta[8]) = (count(1), count(2));
            hints.push("dup_claims", slot.to_vec());
            hints.push("lean_pcs_raw_index", vec![count(SLOT_CELLS)]);
            hints.extend(witness);
        }));
    });
    let refused = refusal(
        aggregate_lists(&[], vec![], vec![], statement, OutputClaims::All),
        "two raw statements",
    );
    assert_refused_at(&refused, "main", "assert log nRawPG < 2");
}

/// The guest refuses a child's statement, in a declared slot or a duplicate, whose hinted cells hold anything past its
/// 40 bytes: beside its fifth lane or in a zero cell.
#[test]
fn a_child_statement_with_padding_is_refused() {
    let child = aggregate_lists(&[], vec![], vec![], statement_of_copies(1), OutputClaims::All).expect("a leaf");
    let xmss = get_signers(1);
    // A node that publishes its one signature's claim alone leaves the child's statement in a duplicate slot.
    let only = AggregateClaims {
        lean_xmss: vec![(xmss[0].0, xmss[0].1)],
        ..AggregateClaims::default()
    };
    let nodes = [
        ("claims", vec![], OutputClaims::All),
        ("dup_claims", xmss, OutputClaims::Only(&only)),
    ];
    let cases = [
        (2, F192::new(0, 1, 0), "assert_in_k fifth fifth"),
        (3, F192::ONE, "slot[GEN ^ 3] := 0"),
        (4, F192::ONE, "slot[GEN ^ 4] := 0"),
    ];
    for (stream, raw, output) in nodes {
        for (cell, padding, check) in cases {
            // The child's statement is the last entry of the node's declared claims, or its one duplicate.
            let forgery: Forgery = Box::new(move |hints| {
                hints.stream_mut(stream).last_mut().expect("the statement")[cell] += padding;
            });
            FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
            let result = aggregate_lists(std::slice::from_ref(&child), raw.clone(), vec![], vec![], output);
            assert_refused_at(&refusal(result, "a statement with padding"), "main", check);
        }
    }
}

/// A leaf of one raw statement of the one claim of `opening_proof`: the hints its guest ran on and its public input.
fn lean_pcs_leaf(opening_proof: &(LeanPcsClaim, Vec<u8>)) -> (Hints, [F192; 2]) {
    let ((claims, proof), hints) = aggregate_with_hints(&[], vec![opening_proof.clone()]);
    (hints, statement_digest(&claims, &proof.defer))
}

/// Why the guest refuses the leaf's hints once `forge` edits them, `None` if it accepts them.
fn lean_pcs_leaf_refusal((hints, public_input): &(Hints, [F192; 2]), forge: &dyn Fn(&mut Hints)) -> Option<String> {
    let mut forged = Hints(hints.0.clone());
    forge(&mut forged);
    let run = execute(unified_guest(), &forged.0, *public_input);
    run.err().map(|refused| refused.to_string())
}

/// A node of one raw statement, `k` copies of a claim on `2^n` words with its opening proof, aggregates and verifies.
fn assert_statement_aggregates(k: usize, n: usize) {
    let statement = vec![opening_proof(n, 0); k];
    let (claims, proof) = aggregate_lists(&[], vec![], vec![], statement.clone(), OutputClaims::All).expect("a node");
    assert_eq!(claims.lean_pcs, vec![statement_of(&statement)]);
    assert!(proof.verify(&claims), "{k} claims on 2^{n} words");
}

/// A leaf of one opening proof of every size aggregates.
#[test]
#[ignore = "aggregating the largest opening proofs takes much memory and time"]
fn lean_pcs_open_accepts_every_size() {
    for n in lean_pcs::MIN_VARIABLES..=lean_pcs::MAX_VARIABLES {
        assert_statement_aggregates(1, n);
    }
}

/// Shapes on a boundary aggregate: a statement of 6 claims, whose claim hashes end on a block of its hash, so that
/// the count byte is alone in the last block, and one of the most claims; an opening proof of `2^22` words, the
/// smallest of four levels, and one of `2^23`, the claim whose hash leaves the least room in its last block.
#[test]
fn statements_and_sizes_on_block_boundaries_aggregate() {
    for (k, n) in [(6, 16), (MAX_RAW_LEAN_PCS_CLAIMS, 16), (1, 22), (1, 23)] {
        assert_statement_aggregates(k, n);
    }
}

/// The guest refuses an opening proof under another claim: a changed lane of the root or limb of an element seeds
/// another transcript, which fails a grind, and a root lane outside `K` fails where the guest rebuilds it. At `2^16`
/// and `2^19` words, whose level 0 walks one window and two.
#[test]
fn lean_pcs_open_refuses_another_claim() {
    let grind = "assert rebuilt * GEN ^ nbits == lane";
    for n in [16, 19] {
        let leaf = lean_pcs_leaf(&opening_proof(n, 0));
        assert_eq!(lean_pcs_leaf_refusal(&leaf, &|_| {}), None, "n = {n}");
        let assert_refuses = |stream: &str, entry: usize, cell: usize, by: F192, function: &str, check: &str| {
            let refused = lean_pcs_leaf_refusal(&leaf, &|hints| hints.entry_mut(stream, entry)[cell] += by);
            let refused = refused.unwrap_or_else(|| panic!("n = {n}: {stream}[{entry}][{cell}] + {by:?}"));
            assert_refused_at(&refused, function, check);
        };
        for lane in 0..5 {
            assert_refuses("lean_pcs_root", 0, lane, F192::ONE, "lean_pcs_", grind);
            for outside in [bit(64), bit(128)] {
                let rebuilt = "let lane ← val (lo6 + top * GEN ^ 48)";
                assert_refuses("lean_pcs_root", 0, lane, outside, "lean_pcs_lane", rebuilt);
            }
        }
        // `lean_pcs_elem`'s entries are the out-of-domain value, the point's coordinates and the value.
        for at in [0, 1, 2, n, n + 1] {
            for b in [0, 15, 16, 64, 127, 128, 144, 191] {
                assert_refuses("lean_pcs_elem", at, 0, bit(b), "lean_pcs_", grind);
            }
        }
    }
}

/// The guest refuses a changed opening proof of `2^n` words, in every stream of its witness: the scalars, the rows,
/// the siblings, the cap's nodes and flags, and a query's slot, tie and owner. From `2^19` words on, the forged ties
/// and owners include merges above a path's first window.
fn lean_pcs_open_refuses_forgeries(n: usize) {
    use super::lean_pcs_opening_proofs::{all_levels, levels, stream_cap, stream_len};
    let mut rng = StdRng::seed_from_u64(0x9C5 + n as u64);
    let leaf = lean_pcs_leaf(&opening_proof(n, 0));
    assert_eq!(lean_pcs_leaf_refusal(&leaf, &|_| {}), None, "n = {n}");
    let entries = |name: &str| leaf.0.0.iter().find(|(stream, _)| stream == name).unwrap().1.clone();
    let refuses = |what: &str, forge: &dyn Fn(&mut Hints)| {
        let refused = lean_pcs_leaf_refusal(&leaf, forge).unwrap_or_else(|| panic!("n = {n}: {what}"));
        assert!(
            !refused.contains("witness"),
            "n = {n}: {what}: a check refuses: {refused}"
        );
    };
    // Every scalar the opening proof reads; the zero padding past them is not read.
    let read = stream_len(&levels(n));
    for at in 0..read {
        refuses(&format!("scalar {at}"), &|hints| {
            hints.entry_mut("lean_pcs_stream", 0)[at] += F192::ONE
        });
    }
    // The size whose opening proof reads the most scalars has no padding.
    if read < stream_cap(&all_levels()) {
        let padded = lean_pcs_leaf_refusal(&leaf, &|hints| hints.entry_mut("lean_pcs_stream", 0)[read] += F192::ONE);
        assert_eq!(padded, None, "the padding is not read");
    }
    // Rows and siblings: a changed lane, and a lane outside K.
    for stream in ["lean_pcs_rows", "lean_pcs_siblings"] {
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
    // Only its leaf's hash pins a cell of a level-0 row, here the first walked, each limb where the hash takes it: a
    // lane where the leaf's node meets the tree, the top limb in the sponge. Cells 8 and 25 are in two blocks each.
    for cell in [0, 7, 8, 9, 16, 17, 24, 25, 26, 31] {
        for limb in 0..3 {
            let refused = lean_pcs_leaf_refusal(&leaf, &|hints| {
                hints.entry_mut("lean_pcs_rows", 0)[cell] += bit(64 * limb)
            });
            let refused = refused.unwrap_or_else(|| panic!("n = {n}: cell {cell}, limb {limb}"));
            let at = refused_source(&refused);
            let pinned = match limb {
                2 => refused.contains("lean_pcs_leaf0") && at.0 == "spongeBlocks" && at.1.starts_with("keccak_row "),
                _ => at == ("leanPcsReach", "node[GEN ^ j] := top[GEN ^ j]"),
            };
            assert!(pinned, "n = {n}: cell {cell}, limb {limb}: {refused}");
        }
    }
    // A level's cap: every flag below the root's, and the cells of every node the queries need, the hashed
    // nodes' children. A node they do not need is not read.
    for (level, shape) in levels(n).iter().enumerate() {
        let (nodes, flags) = (&entries("lean_pcs_caps")[level], &entries("lean_pcs_cap_active")[level]);
        let flag = |node: usize| node == 1 || flags[node - 2] != F192::ZERO;
        for node in 2..2 << shape.cap {
            let leaf = node >= 1 << shape.cap;
            // A set flag is a hashed node or a reached cap leaf; a clear one under a hashed parent is an
            // unreached cap leaf, which nothing reads, or a node whose children must then hash to it.
            if flag(node) || !leaf {
                refuses(&format!("level {level} flag {node}"), &|hints| {
                    let flags = hints.entry_mut("lean_pcs_cap_active", level);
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
                    hints.entry_mut("lean_pcs_caps", level)[3 * (node - 1)] += F192::ONE;
                });
            }
            if flag(node / 2) && rand::Rng::random_range(&mut rng, 0..8) == 0 {
                let cell = 3 * (node - 1) + rand::Rng::random_range(&mut rng, 0..3);
                refuses(&format!("level {level} cap cell {cell}"), &|hints| {
                    hints.entry_mut("lean_pcs_caps", level)[cell] += F192::new(1, 1, 0);
                });
            }
        }
        assert_eq!(nodes.len(), 3 * ((2 << shape.cap) - 1));
        // The root's first cell holds its first lane in its high limb: a low limb is refused.
        refuses(&format!("level {level} root's low limb"), &|hints| {
            hints.entry_mut("lean_pcs_caps", level)[0] += F192::ONE;
        });
    }
    // A query's slot: another query's, one past the level's, and every other tie.
    let slots = entries("merkle_slots");
    let has = |tie| slots.iter().any(|slot| slot[1] == count(tie));
    assert!(has(1), "two paths that part in the cap");
    // The trees of the large opening proofs are too deep for two queries to repeat a position.
    assert!(n > 19 || has(2), "a repeated position");
    // Each merge as its slot and its entry of `lean_pcs_owners`. Those of `high` part above the first
    // window, fewer than `QUERY_WINDOW_BITS * (windows - 1)` levels below the cap's leaves.
    let owners = entries("lean_pcs_owners");
    let (mut merges, mut high, mut first) = (Vec::new(), Vec::new(), 0);
    for shape in levels(n) {
        for slot in first..first + shape.queries {
            // A tie of `LEAN_PCS_TIE_LEVEL + d` or more is a merge `d` levels below the cap's leaves.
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
                    hints.entry_mut("lean_pcs_owners", at)[0] = count(owner);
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

/// [`lean_pcs_open_refuses_forgeries`] where level 0's paths walk one window and two.
#[test]
fn forged_lean_pcs_opening_proof_hints_are_rejected() {
    for n in [16, 19] {
        lean_pcs_open_refuses_forgeries(n);
    }
}

/// [`lean_pcs_open_refuses_forgeries`] where level 0's paths walk three windows and four.
#[test]
#[ignore = "aggregating these opening proofs takes much memory"]
fn forged_large_lean_pcs_opening_proof_hints_are_rejected() {
    for n in [25, 31] {
        lean_pcs_open_refuses_forgeries(n);
    }
}

/// A statement of the most claims, each with an opening proof of `2^32` words, aggregates in one node.
#[test]
#[ignore = "the largest node of leanPCS opening proofs"]
fn a_statement_of_the_largest_opening_proofs_aggregates() {
    assert_statement_aggregates(MAX_RAW_LEAN_PCS_CLAIMS, lean_pcs::MAX_VARIABLES);
}

/// Why the guest refuses a node of the raw statement of `claims` once `forgery` edits its hints: a failed check, not a
/// witness stream that ran out or does not fit.
fn lean_pcs_forgery_refusal(claims: &[(LeanPcsClaim, Vec<u8>)], what: &str, forgery: Forgery) -> String {
    FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
    let refused = refusal(
        aggregate_lists(&[], vec![], vec![], claims.to_vec(), OutputClaims::All),
        what,
    );
    assert!(!refused.contains("witness"), "{what}: a check refuses: {refused}");
    refused
}

/// Two claims, of `2^16` and `2^17` words.
fn two_sizes() -> Vec<(LeanPcsClaim, Vec<u8>)> {
    [16, 17].map(|n| opening_proof(n, 0)).to_vec()
}

/// The guest refuses a claim's size outside leanPCS's, and another size of leanPCS than the claim's, smaller or larger.
#[test]
fn forged_lean_pcs_sizes_are_rejected() {
    let claims = two_sizes();
    let forge =
        |claim: usize, size: F192| -> Forgery { Box::new(move |hints| hints.entry_mut("lean_pcs_n", claim)[0] = size) };
    // Past the sizes, zero and a word outside K, no powers of the generator, are refused where the size is hinted.
    for size in [count(17), count(18), count(1000), F192::ZERO, F192::new(0, 1, 0)] {
        let refused = lean_pcs_forgery_refusal(&claims, &format!("the size {size:?}"), forge(0, size));
        assert_refused_at(
            &refused,
            "lean_pcs_claim_opening_proof",
            "assert log nsel < LEAN_PCS_N_SIZES",
        );
    }
    // The first claim read as larger, with the second's entries behind its own, and the second read as smaller.
    for (claim, n) in [(0, 17), (0, 18), (1, 16)] {
        let size = count(n - lean_pcs::MIN_VARIABLES);
        let refused = lean_pcs_forgery_refusal(&claims, &format!("claim {claim} read as 2^{n}"), forge(claim, size));
        // The transcript of another claim fails its first grind.
        assert_refused_at(&refused, "lean_pcs_fold_rounds", "assert rebuilt * GEN ^ nbits == lane");
    }
}

/// The guest refuses a raw statement's claim count outside 1 to 16, and another count than that of the claims it is given:
/// one claim fewer, or one more with its own witness.
#[test]
fn forged_lean_pcs_counts_are_rejected() {
    let claims = two_sizes();
    let forge = |last: F192| -> Forgery { Box::new(move |hints| hints.entry_mut("lean_pcs_claims", 0)[0] = last) };
    // The hint is g^(count - 1).
    for last in [count(16), count(17), count(1000), F192::ZERO, F192::new(0, 1, 0)] {
        let refused = lean_pcs_forgery_refusal(&claims, &format!("the count {last:?}"), forge(last));
        assert_refused_at(
            &refused,
            "verify_lean_pcs_statement",
            "assert log last < LEAN_PCS_MAX_RAW_CLAIMS",
        );
    }
    // Another count writes another statement than the one the node publishes.
    let published = "out[GEN ^ 0] := d01";
    let refused = lean_pcs_forgery_refusal(&claims, "one claim fewer", forge(count(0)));
    assert_refused_at(&refused, "lean_pcs_statement", published);
    // A third claim's witness, so that no stream runs out.
    let third = super::lean_pcs_opening_proofs::lean_pcs_hints(&claims[1..]).unwrap();
    let refused = lean_pcs_forgery_refusal(
        &claims,
        "one claim more",
        Box::new(move |hints| {
            hints.entry_mut("lean_pcs_claims", 0)[0] = count(2);
            hints.extend(
                third
                    .into_iter()
                    .filter(|(name, _)| !["lean_pcs_claims", "lean_pcs_periods"].contains(name))
                    .collect(),
            );
        }),
    );
    assert_refused_at(&refused, "lean_pcs_statement", published);
}

/// A node over `children` that merges the statements of the claim hashes `merge`, with a raw statement `raw`.
fn merge_node(
    children: &[Node],
    merge: (&[ClaimHash], &[ClaimHash]),
    raw: Vec<(LeanPcsClaim, Vec<u8>)>,
) -> Result<Node, AggregateError> {
    TieredProver::init();
    let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
    super::aggregate(
        children,
        vec![],
        vec![],
        raw,
        Some(merge),
        None,
        OutputClaims::All,
        rate,
    )
    .map(|(claims, proof, _)| (claims, proof))
}

/// The claim hashes of `opening_proofs`.
fn hashes_of(opening_proofs: &[(LeanPcsClaim, Vec<u8>)]) -> Vec<ClaimHash> {
    opening_proofs
        .iter()
        .map(|(claim, _)| lean_pcs::claim_hash(claim))
        .collect()
}

/// Two leaves' statements merge, beside a raw statement of the node's own; the merged statement merges with itself a
/// level up, and with a leaf's under a child that publishes it alone.
#[test]
fn merged_lean_pcs_statements_aggregate() {
    let claims: Vec<_> = [16, 17, 18].map(|n| opening_proof(n, 1)).to_vec();
    let (a, b) = (hashes_of(&claims[..1]), hashes_of(&claims[1..]));
    let left = aggregate_lists(&[], vec![], vec![], claims[..1].to_vec(), OutputClaims::All).expect("a leaf");
    let right = aggregate_lists(&[], vec![], vec![], claims[1..].to_vec(), OutputClaims::All).expect("a leaf");
    let node = merge_node(&[left.clone(), right], (&a, &b), claims[2..].to_vec()).expect("a merge");
    assert!(node.1.verify(&node.0));
    let merged = statement_of(&claims);
    assert!(node.0.lean_pcs.contains(&merged) && node.0.lean_pcs.contains(&statement_of(&claims[2..])));
    let both = [a.as_slice(), &b].concat();
    let up =
        merge_node(std::slice::from_ref(&node), (&both, &both), vec![]).expect("a merge of a statement with itself");
    assert!(up.1.verify(&up.0));
    let twice = lean_pcs::statement_of_hashes(&[both.as_slice(), &both].concat()).unwrap();
    assert!(up.0.lean_pcs.contains(&twice));
    let only = AggregateClaims {
        lean_pcs: vec![merged],
        ..AggregateClaims::default()
    };
    let narrowed = aggregate_lists(&[node], vec![], vec![], vec![], OutputClaims::Only(&only)).expect("a narrowing");
    let mixed = merge_node(&[narrowed, left], (&both, &a), vec![]).expect("a merge across children");
    assert!(mixed.1.verify(&mixed.0));
}

/// `aggregate` refuses a merge of a statement no child publishes, and of no claim or more than 255.
#[test]
fn a_merge_the_children_do_not_cover_is_refused() {
    let claims = statement_of_copies(2);
    let leaf = aggregate_lists(&[], vec![], vec![], claims.clone(), OutputClaims::All).expect("a leaf");
    let hashes = hashes_of(&claims);
    let refused = |merge: (&[ClaimHash], &[ClaimHash])| merge_node(std::slice::from_ref(&leaf), merge, vec![]).err();
    let not_a_child = AggregateError::InvalidInput("a merged leanPCS statement is not a child's");
    assert_eq!(refused((&hashes, &hashes[..1])), Some(not_a_child));
    let counts = AggregateError::InvalidInput("a merge takes two leanPCS statements of at most 255 claims together");
    assert_eq!(refused((&hashes, &[])), Some(counts));
    assert_eq!(refused((&hashes, &[hashes[0]; 254])), Some(counts));
}

/// The guest refuses a merge's forged witness: a statement's slot outside the children's, its own, the raw statement's
/// or one off a slot's start; a changed claim hash; a lane outside `K`; and counts other than the statements'.
#[test]
fn forged_merges_are_rejected() {
    let claims = statement_of_copies(2);
    let leaf = aggregate_lists(&[], vec![], vec![], claims.clone(), OutputClaims::All).expect("a leaf");
    let hashes = hashes_of(&claims);
    let raw = vec![opening_proof(17, 2)];
    let refusal_of = |what: &str, forgery: Forgery| {
        FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
        let result = merge_node(std::slice::from_ref(&leaf), (&hashes, &hashes), raw.clone());
        refusal(result, what)
    };
    // The node's slots: the child's statement, the raw one, the merged one, sorted by their bytes.
    let node = merge_node(std::slice::from_ref(&leaf), (&hashes, &hashes), raw.clone()).expect("an honest merge");
    let at = |statement: &LeanPcsStatement| {
        let slot = node
            .0
            .lean_pcs
            .iter()
            .position(|s| s == statement)
            .expect("a published statement");
        count(SLOT_CELLS * slot)
    };
    let own = [
        statement_of(&raw),
        node.0
            .lean_pcs
            .iter()
            .copied()
            .find(|s| *s != statement_of(&raw) && *s != statement_of(&claims))
            .expect("the merged statement"),
    ];
    // A slot past the child's by one cell has a claim cell where the mark goes: its top limb is zero, a mark's is not.
    let misaligned = at(&statement_of(&claims)) * count(1);
    for (what, slot) in [
        ("the raw statement", at(&own[0])),
        ("the merged statement", at(&own[1])),
        ("a misaligned slot", misaligned),
    ] {
        let refused = refusal_of(
            what,
            Box::new(move |hints| hints.entry_mut("lean_pcs_merge", 0)[2] = slot),
        );
        assert_refused_at(
            &refused,
            "merge_lean_pcs_statements",
            "slot[GEN ^ CLAIM_CELLS] := MARK * markG",
        );
    }
    // The raw statement's slot with its own mark, the first after the node's signatures: below the children's.
    let raw_slot = at(&own[0]);
    let refused = refusal_of(
        "the raw statement with its mark",
        Box::new(move |hints| {
            let merge = hints.entry_mut("lean_pcs_merge", 0);
            (merge[2], merge[4]) = (raw_slot, count(0));
        }),
    );
    assert_refused_at(
        &refused,
        "merge_lean_pcs_statements",
        "assert log childMarks ≤ log markG",
    );
    let refused = refusal_of(
        "a changed claim hash",
        Box::new(|hints| hints.entry_mut("lean_pcs_merge_hashes", 0)[0] += F192::ONE),
    );
    assert_refused_at(&refused, "lean_pcs_statement", "out[GEN ^ 0] := d01");
    let refused = refusal_of(
        "a lane outside K",
        Box::new(|hints| hints.entry_mut("lean_pcs_merge_hashes", 1)[4] += F192::new(0, 1, 0)),
    );
    assert_refused_at(&refused, "merge_lean_pcs_statements", "assert_in_k h[4] h[4]");
    // The first statement read as one claim, the second as three, so that the total and the hashes stay.
    let refused = refusal_of(
        "other counts",
        Box::new(|hints| {
            let merge = hints.entry_mut("lean_pcs_merge", 0);
            (merge[0], merge[1]) = (count(0), count(2));
        }),
    );
    assert_refused_at(&refused, "lean_pcs_statement", "out[GEN ^ 0] := d01");
}

/// A merge reads an entry of a child's list whose slots do not increase, so that each entry has a mark of its own: the
/// child's first entry, another child's too, takes a duplicate slot after the declared ones.
#[test]
fn a_merge_reads_an_entry_of_a_list_walked_by_index() {
    let [p, q] = [3, 4].map(|seed| vec![opening_proof(16, seed)]);
    let (small, big) = if statement_of(&p) < statement_of(&q) {
        (p, q)
    } else {
        (q, p)
    };
    let leaf = aggregate_lists(&[], vec![], vec![], small.clone(), OutputClaims::All).expect("a leaf");
    let node = aggregate_lists(
        std::slice::from_ref(&leaf),
        vec![],
        vec![],
        big.clone(),
        OutputClaims::All,
    )
    .expect("a node publishing both statements");
    let merged = merge_node(&[leaf, node], (&hashes_of(&big), &hashes_of(&small)), vec![]).expect("a merge");
    assert!(merged.1.verify(&merged.0));
}

/// Merges reach every shape of a statement's hash: a chain from one claim adds one at a time up to `PERIOD` (34),
/// the shapes' period, through each arm of `lean_pcs_statement`, then merges double it up to the most claims, 255.
#[test]
fn merges_reach_every_statement_shape() {
    let claims = statement_of_copies(1);
    let leaf = aggregate_lists(&[], vec![], vec![], claims.clone(), OutputClaims::All).expect("a leaf");
    let one = (leaf, hashes_of(&claims));
    // A node over the two statements' nodes that publishes their merge alone.
    let merge = |(left, a): &(Node, Vec<ClaimHash>), (right, b): &(Node, Vec<ClaimHash>)| {
        let children = if left.0 == right.0 {
            vec![left.clone()]
        } else {
            vec![left.clone(), right.clone()]
        };
        let hashes = [a.as_slice(), b].concat();
        let only = AggregateClaims {
            lean_pcs: vec![lean_pcs::statement_of_hashes(&hashes).expect("255 claims at most")],
            ..AggregateClaims::default()
        };
        let rate = lean_vm_core::pcs::TEST_LOG_INV_RATE;
        let merged = super::aggregate(
            &children,
            vec![],
            vec![],
            vec![],
            Some((a.as_slice(), b.as_slice())),
            None,
            OutputClaims::Only(&only),
            rate,
        );
        let (claims, proof, _) = merged.expect("a merge");
        assert!(proof.verify(&claims), "{} claims", hashes.len());
        ((claims, proof), hashes)
    };
    let mut chain = vec![one];
    while chain.len() < super::lean_pcs_statements::PERIOD {
        chain.push(merge(chain.last().unwrap(), &chain[0]));
    }
    let [seventeen, period] = [16, 33].map(|k| &chain[k]);
    let twice = merge(period, period);
    let four = merge(&twice, &twice);
    let six = merge(&four, &twice);
    let seven = merge(&six, period);
    let (_, hashes) = merge(&seven, seventeen);
    assert_eq!(hashes.len(), lean_pcs::MAX_CLAIMS_PER_STATEMENT);
}
