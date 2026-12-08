use super::cells::{count, exponent_bytes, pack_16_bytes, value_cells};
use super::child::{QUERY_WINDOW_BITS, merkle_cap_depth, whir_levels};
use super::deferred::{DeferredBytecodeClaim, bytecode_sums, bytecode_value, bytecode_vars};
use super::error::AggregateError;
use super::guest::{GUEST_SOURCE, compile_guest, unified_guest};
use super::hints::{DIGIT_GROUP, FORGE, Forgery, Hints, REFUSAL, SP_LANE_END, digit_hints, lx_window_starts};
use super::placeholders::placeholder_map;
use super::proof::{AggregateProof, decode, encode};
use super::statement::{CLAIM_CELLS, CLAIM_GROUP, claim_list_digest, list_split, statement_digest};
use super::*;
use fiat_shamir_prover::merkle::{hash_to_scalars, hash_words};
use isa::Program;
use isa::Prover;
use keccak256::{hash, hash_pair};
use lean_da::{BLOB_SYMBOLS, CELL_SYMBOLS, CELLS_PER_ROW, Codeword, DA_MAX_ROWS, Hash};
use lean_sphincs::LeanSphincsSignature;
use lean_vm_core::StableProver;
use lean_vm_core::cpu::{execute, from_scalar, layout_of, public_input_bytes, to_scalar};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F128;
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
    .unwrap_or_else(|error| {
        let refusal = REFUSAL.with(|refusal| refusal.borrow_mut().take());
        panic!("aggregates: {error:?}, {refusal:?}")
    });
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

/// The guest's lines that are `check`, trimmed.
fn guest_lines(check: &str) -> impl Iterator<Item = usize> + '_ {
    GUEST_SOURCE
        .lines()
        .enumerate()
        .filter(move |(_, line)| line.trim() == check)
        .map(|(index, _)| index + 1)
}

/// The guest's line that is `check`, trimmed.
fn guest_line(check: &str) -> usize {
    let mut lines = guest_lines(check);
    let line = lines.next().expect("the check");
    assert!(lines.next().is_none(), "one line is `{check}`");
    line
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
        bytecode_point: vec![F128::new(1, 2), F128::new(4, 5)],
        bytecode_value: F128::new(6, 3),
    };
    let proof = vec![9, 8, 7];
    let bytes = encode(&defer, &proof);
    assert_eq!(
        bytes,
        [&le(1)[..], &le(2), &le(4), &le(5), &le(6), &le(3), &proof].concat()
    );
    assert_eq!(decode(&bytes, 2), Some((defer, &proof[..])));
    assert_eq!(decode(&bytes[..47], 2), None, "shorter than the claim");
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
        (13, "4854ee31be6521ce008dcb602960e4c7ead89efdd2f7cad829065abf8a7cc9cf"),
        "the guest changed: bump PROTOCOL_VERSION"
    );
}

/// The guest builds a leanXMSS hash input's second cell as P's last two bytes, then its type's cell plus `lo`, `hi`
/// and `step` times their cell bits (`LX_LO_MUL`, `LX_HI_MUL`, `LX_STEP_MUL`), which must be the native input's bytes.
#[test]
fn guest_addresses_are_the_native_ones() {
    use lean_xmss::internals::{PUBLIC_PARAM_LEN, address, tweak};
    let map = placeholder_map(20);
    let constant = |name: &str| F128::from(map[&format!("{name}_PLACEHOLDER")].parse::<u128>().unwrap());
    let pp: [u8; PUBLIC_PARAM_LEN] = std::array::from_fn(|k| 0xA0 + k as u8);
    let cell = |tw| pack_16_bytes(&[&pp[..], &address(&tw)].concat()[16..32]);
    let p_tail = pack_16_bytes(&[&pp[16..], &[0; 14]].concat());
    for (tag, name) in [
        (lean_xmss::internals::TWEAK_CHAIN, "TW_CHAIN"),
        (lean_xmss::internals::TWEAK_LEAF, "TW_LEAF"),
        (lean_xmss::internals::TWEAK_NODE, "TW_NODE"),
        (lean_xmss::internals::TWEAK_MSG, "TW_MSG"),
    ] {
        for (hi, lo, step) in [(0u32, 0u32, 0usize), (5, 0x1234_5678, 2), (72, u32::MAX, 0)] {
            let fields = F128::new(u64::from(lo), 0) * constant("LX_LO_MUL")
                + F128::new(u64::from(hi), 0) * constant("LX_HI_MUL")
                + F128::new(step as u64, 0) * constant("LX_STEP_MUL");
            assert_eq!(p_tail + constant(name) + fields, cell(tweak(tag, hi, lo).step(step)));
        }
    }
}

/// The guest builds a leanSPHINCS hash input's address cells as `PK.seed`'s last two bytes, then each address field's
/// bytes times their cell bits (`SP_LAYER_MUL`, `SP_TREE_MUL_*`, `SP_KEY_MUL_*`, `SP_WORD2_MUL`, `SP_WORD3_MUL_*`) and
/// the type's cell, which must be the native input's cells after `PK.seed`.
#[test]
fn guest_lean_sphincs_addresses_are_the_native_ones() {
    use lean_sphincs::internals::{Adrs, FORS_TREE, N, TREE, WOTS_ENC, WOTS_HASH, WOTS_PK};
    let map = placeholder_map(20);
    let constant = |name: &str| F128::from(map[&format!("{name}_PLACEHOLDER")].parse::<u128>().unwrap());
    let field = |value: u64, name: &str| F128::new(value, 0) * constant(name);
    let seed: [u8; N] = std::array::from_fn(|k| 0xA0 + k as u8);
    let seed_tail = pack_16_bytes(&[&seed[16..], &[0; 14]].concat());
    let types = [
        (WOTS_HASH, F128::ZERO),
        (WOTS_PK, constant("SP_WOTS_PK")),
        (TREE, constant("SP_TREE")),
        (FORS_TREE, constant("SP_FORS_TREE")),
        (WOTS_ENC, constant("SP_WOTS_ENC")),
    ];
    let fields = [
        (0u32, 0u64, 0u32, 0u32, 0u32),
        (2, 0x3_A5C1, 0x2B7, 71, 0x6F3D),
        (1, 0xFF_FFFF, 0xFFFF, 255, 0xFFFF),
    ];
    for ((t, type_cell), (layer, tree, key, word2, word3)) in types.into_iter().zip(fields.into_iter().cycle()) {
        let adrs = Adrs::new(layer, tree)
            .with_type(t)
            .with_key_pair(key)
            .with_chain(word2)
            .with_hash(word3);
        let input = [&seed[..], adrs.as_bytes(), &[0; 14]].concat();
        let native = [16, 32, 48].map(|at| pack_16_bytes(&input[at..at + 16]));
        let (key, word3) = (u64::from(key), u64::from(word3));
        let guest = [
            seed_tail + field(layer.into(), "SP_LAYER_MUL") + field(tree >> 16, "SP_TREE_MUL_2"),
            type_cell
                + field(tree >> 8 & 0xFF, "SP_TREE_MUL_1")
                + field(tree & 0xFF, "SP_TREE_MUL_0")
                + field(key >> 8, "SP_KEY_MUL_1")
                + field(key & 0xFF, "SP_KEY_MUL_0")
                + field(word2.into(), "SP_WORD2_MUL"),
            field(word3 >> 8, "SP_WORD3_MUL_1") + field(word3 & 0xFF, "SP_WORD3_MUL_0"),
        ];
        assert_eq!(guest, native, "type {t}");
    }
}

/// Each schedule places a value at most once a window, in as many rows as `doc/leanvm` section 10 counts: 40 for a
/// leanXMSS signature, 110 for a leanSPHINCS one outside its one-time keys and 28 for each one-time key.
#[test]
fn schedules_place_each_value_once_a_window() {
    let schedules = [
        (place::lean_xmss(), 40),
        (place::lean_sphincs(), 110),
        (place::lean_sphincs_wots(), 28),
    ];
    for (schedule, rows) in schedules {
        assert_eq!(schedule.rows.len(), rows);
        let mut placed = std::collections::HashSet::new();
        for &(first, window) in &schedule.rows {
            for k in first..(first + 6).min(schedule.fill_first()) {
                assert!(placed.insert((k, window)), "value {k} twice at window {window}");
            }
        }
    }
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

/// A leanSPHINCS signature's digest and openings are bound in-circuit: a node whose
/// hints put the digest's unused bytes off by one, change a FORS sibling's last two
/// bytes, or give a layer another counter fails the guest's run.
#[test]
fn forged_lean_sphincs_hints_are_rejected() {
    let signers = get_lean_sphincs_signers::<StableProver>(1);
    let forgeries: [Forgery; 3] = [
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_unused", 0)[0] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_path", 0)[1] += F128::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_counter", 1)[0] *= count(1)),
    ];
    for forgery in forgeries {
        assert_forgery_rejected(forgery, &[], vec![], signers.clone(), &[]);
    }
}

/// A leanXMSS signature's leaf index and codeword are bound in-circuit: a node whose
/// hints change the index, shift it to a path window wrongly, or dispatch a digit
/// group other than the digest's fails the guest's run.
#[test]
fn forged_lean_xmss_hints_are_rejected() {
    let signers = get_signers::<StableProver>(1);
    let forgeries: [Forgery; 3] = [
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_index", 0)[0] += F128::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_index", 0)[1] += F128::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("lx_digits", 0)[0] *= count(1)),
    ];
    for forgery in forgeries {
        assert_forgery_rejected(forgery, &[], signers.clone(), vec![], &[]);
    }
}

/// Every hinted hash value reaches a hash input through KECCAK's place mode, which keeps its first 18 bytes alone: a
/// node whose hints fill the bytes past every value's 18 with junk, in both schemes, still aggregates and verifies.
/// So does one whose hints are junk where no hash reads them: the fillers of the places' last rows, and the start of
/// a chain whose digit is its last position.
#[test]
fn bytes_past_a_hinted_value_are_dropped() {
    use lean_xmss::internals::CHAIN_LEN;
    let junk = F128::new(0xA5A5_A5A5_A5A5_0000, u64::MAX);
    let forgery: Forgery = Box::new(move |hints: &mut Hints| {
        for name in ["lx_fill", "sp_fill", "spw_fill"] {
            for cell in hints.stream_mut(name).iter_mut().flatten() {
                *cell += junk;
            }
        }
        // The digit groups in the exponent, leanXMSS's then leanSPHINCS's, as the chain starts are.
        let mut groups = hints.stream_mut("lx_digits").concat();
        groups.extend(hints.stream_mut("digits").concat());
        let group = |cell: &F128| {
            (0..CHAIN_LEN.pow(DIGIT_GROUP as u32))
                .find(|&k| count(k) == *cell)
                .unwrap()
        };
        let digits = (groups.iter().map(group))
            .flat_map(|k| (0..DIGIT_GROUP as u32).map(move |d| k / CHAIN_LEN.pow(d) % CHAIN_LEN));
        let mut opened = 0;
        for (start, digit) in hints.stream_mut("chain_starts").iter_mut().zip(digits) {
            if digit == CHAIN_LEN - 1 {
                start[0] += junk;
                opened += 1;
            }
        }
        assert!(opened > 0, "a chain at its last digit");
        let streams = [
            "lx_param",
            "randomizer",
            "lx_path",
            "chain_starts",
            "chain_ends",
            "sp_seed",
            "sp_root",
            "sp_rand",
            "sp_fors_secrets",
            "sp_path",
        ];
        for name in streams {
            for entry in hints.stream_mut(name) {
                entry[1] += junk;
            }
        }
    });
    FORGE.with(|forge| *forge.borrow_mut() = Some(forgery));
    prove(
        &[],
        &get_signers::<StableProver>(2),
        &get_lean_sphincs_signers::<StableProver>(1),
    );
}

/// Each slot is written once, by a raw signature inside its scheme's region: a node whose hints put two raw signatures
/// on one slot, a raw index past its region or below it in either scheme, or fewer raw signatures than slots, fails
/// the guest's run.
#[test]
fn a_raw_signature_covers_one_slot_of_its_region() {
    let (lean_xmss, lean_sphincs) = (
        get_signers::<StableProver>(2),
        get_lean_sphincs_signers::<StableProver>(1),
    );
    let below = count(usize::MAX - 1); // `g^-1`, the slot before the region
    let edits = [
        ("raw_index", 1, 0, count(0)),
        ("raw_index", 1, 0, count(2)),
        ("raw_index", 0, 0, below),
        ("sp_raw_index", 0, 0, count(1)),
        ("sp_raw_index", 0, 0, below),
        ("meta", 0, 2, count(1)),
    ];
    for (name, entry, cell, value) in edits {
        let forgery: Forgery = Box::new(move |hints: &mut Hints| hints.entry_mut(name, entry)[cell] = value);
        let node = aggregate_forged(forgery, &[], lean_xmss.clone(), lean_sphincs.clone(), &[]);
        refusal(node, &format!("{name} {entry} {cell}"));
    }
}

/// A slot's claim is the digest a signature's check computes from its own message and pubkey: a node whose `claims`
/// hints change a cell of a claim a raw signature covers, in either scheme, fails the guest's run where that check
/// stores its digest over the slot. One a child covers fails it too: the list rebuilt for the child's statement is not
/// the one its proof binds.
#[test]
fn a_claim_its_signature_does_not_hash_to_is_refused() {
    let child = prove(&[], &get_signers::<StableProver>(1), &[]);
    let forgery: Forgery = Box::new(|hints: &mut Hints| hints.entry_mut("claims", 0)[0] += F128::ONE);
    assert_forgery_rejected(forgery, &[child], vec![], vec![], &[]);
    let cases = [
        (get_signers::<StableProver>(1), vec![]),
        (vec![], get_lean_sphincs_signers::<StableProver>(1)),
    ];
    for (lean_xmss, lean_sphincs) in cases {
        for cell in 0..CLAIM_CELLS {
            let forgery: Forgery = Box::new(move |hints: &mut Hints| hints.entry_mut("claims", 0)[cell] += F128::ONE);
            let refused = refusal(
                aggregate_forged(forgery, &[], lean_xmss.clone(), lean_sphincs.clone(), &[]),
                "a forged claim",
            );
            let check = ["signer[1] = claim[0]", "signer[GEN] = claim[1]"][cell];
            let at = refused.split(" (in ").last().unwrap_or_default();
            assert!(
                guest_lines(check).any(|line| at.contains(&format!("(line {line})"))),
                "refused at `{check}`: {refused}"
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
        let ends: [Digest; V] = std::array::from_fn(|i| chain(&Self::PP, e, i, 0, CHAIN_LEN - 1, starts[i]));
        let leaf = th(&Self::PP, &tweak(TWEAK_LEAF, 0, e), ends.as_flattened());
        let path: [Digest; lean_xmss::LOG_LIFETIME] = std::array::from_fn(|level| [level as u8 + 0x80; N]);
        let node = |level: usize, j: usize, children: &[Digest; 2]| {
            th(
                &Self::PP,
                &tweak(TWEAK_NODE, level as u32, j as u32),
                children.as_flattened(),
            )
        };
        let root = keccak256::path_fold(leaf, folded as usize, &path, node);
        let pk = LeanXmssPublicKey::from_bytes([root, Self::PP].as_flattened().try_into().unwrap());
        Self { e, starts, path, pk }
    }

    /// The first randomizer, counting up from zero, under which the digits of the key's digest of [`message`] sum
    /// to `sum`, and those digits.
    fn randomizer(
        &self,
        sum: usize,
    ) -> (
        [u8; lean_xmss::internals::RANDOMIZER_LEN],
        [u8; lean_xmss::internals::V],
    ) {
        use lean_xmss::internals::*;
        let trials = (0u32..).map(|c| std::array::from_fn(|k| c.to_le_bytes().get(k).copied().unwrap_or(0)));
        let mut trials = trials.map(|r| (r, digits(&message_digest(&Self::PP, self.e, &r, &message()))));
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

/// Hands the guest the randomizer and the chain values of `opening`, with the digits `x`, and the chain ends they
/// reach under the public parameter and leaf index of `key`.
fn forge_opening(key: &CraftedKey, opening: &LeanXmssSignature, x: [u8; lean_xmss::internals::V]) -> Forgery {
    use lean_xmss::internals::{CHAIN_LEN, chain, sig_chain_values, sig_randomizer};
    let (randomizer, values) = (*sig_randomizer(opening), *sig_chain_values(opening));
    let ends: Vec<_> = (0..values.len())
        .map(|i| {
            chain(
                &CraftedKey::PP,
                key.e,
                i,
                x[i].into(),
                CHAIN_LEN - 1 - usize::from(x[i]),
                values[i],
            )
        })
        .collect();
    Box::new(move |hints: &mut Hints| {
        *hints.entry_mut("randomizer", 0) = value_cells(&randomizer);
        *hints.entry_mut("lx_digits", 0) = digit_hints(&x, DIGIT_GROUP).flatten().collect();
        for (i, value) in values.iter().enumerate() {
            *hints.entry_mut("chain_starts", i) = value_cells(value);
            *hints.entry_mut("chain_ends", i) = value_cells(&ends[i]);
        }
    })
}

/// Hands the guest's path the leaf index `e`: every hint of the index but the one its addresses read.
fn forge_path_index(e: u32) -> Forgery {
    Box::new(move |hints: &mut Hints| {
        let shifted = lx_window_starts().map(|z| e >> z);
        for (shifted, hint) in shifted.zip(hints.entry_mut("lx_index", 0)).skip(1) {
            *hint = F128::new(shifted.into(), 0);
        }
    })
}

/// Each of the guest's leanXMSS checks alone rejects a signature that the native verifier rejects, on keys whose
/// chain starts the test holds:
/// - the target sum: an opening consistent but for its digit sum, one less or one more;
/// - the digits: digits other than the digest's, of the target sum, with the chain values they open;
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
    let (randomizer, x) = key.randomizer(TARGET_SUM);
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
        let (randomizer, x) = key.randomizer(sum);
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
    let at_key = split.signature(&randomizer, &x);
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

/// Each of the guest's leanSPHINCS checks alone refuses the hints of a signature that the native verifier rejects, on
/// a key whose secret the test holds:
/// - the target sum: a layer opened at the first counter whose digits sum to one less or one more;
/// - the encoding: digits other than the encoding's, of the target sum, with the chain values they open;
/// - the root: the top layer's last sibling changed, so the root it reaches is not the placed `PK.root`;
/// - the digest: `PK.root` off by a byte, with the unused bytes of the digest that gives, so the bottom one-time key
///   is another one, whose chains do not reach the placed ends.
#[test]
fn forged_lean_sphincs_signatures_are_rejected() {
    use lean_sphincs::internals::{
        CHAIN_LEN, DIGEST_BYTES, FORS_HEIGHT, FORS_TREES, H, LAYERS, OtsKey, TARGET_SUM, V, WOTS_PRF, chain,
        digest_fields, digits, encoder, fors_recover, h_msg, pk_root, pk_seed, prf, sig_fors, sig_layers, sig_path,
        sig_randomizer, tree_fold, wots_leaf,
    };
    let secret = [5; lean_sphincs::SECRET_KEY_LEN];
    let (pk, message) = (lean_sphincs::key_gen(&secret), message());
    let signature = lean_sphincs::sign(&secret, &message);
    let (seed, randomizer) = (*pk_seed(&pk), *sig_randomizer(&signature));
    // What each layer signs: the FORS key, then the roots below.
    let (idx, leaves) = digest_fields(&h_msg(&randomizer, &seed, pk_root(&pk), &message));
    let mut signed = vec![fors_recover(&seed, idx, &leaves, sig_fors(&signature))];
    for (layer, layer_sig) in sig_layers(&signature).iter().enumerate() {
        let key = OtsKey::of_index(layer, idx);
        let (_, leaf) = wots_leaf(&seed, &key, &signed[layer], layer_sig.counter(), layer_sig.wots()).unwrap();
        signed.push(tree_fold(&seed, &key, leaf, sig_path(&signature, layer)));
    }
    let encoding = |layer: usize, counter: u32| {
        let key = OtsKey::of_index(layer, idx);
        let hash = encoder(&seed, &key, &signed[layer])
            .update(&counter.to_be_bytes())
            .finalize();
        digits(&keccak256::truncate(hash))
    };
    // Layer `layer` opened at `counter` and the digits `x`: its counter, digits and chain starts.
    let open = |layer: usize, counter: u32, x: [u8; V]| -> Forgery {
        let key = OtsKey::of_index(layer, idx);
        let starts: Vec<_> = (0..V)
            .map(|i| {
                let start = prf(&seed, &secret, &key.adrs(WOTS_PRF).with_chain(i as u32));
                value_cells(&chain(&seed, &key, i, 0, x[i].into(), start))
            })
            .collect();
        Box::new(move |hints: &mut Hints| {
            *hints.entry_mut("sp_counter", layer) = exponent_bytes(&counter.to_be_bytes());
            let groups = V / DIGIT_GROUP;
            for (g, entry) in digit_hints(&x, DIGIT_GROUP).enumerate() {
                *hints.entry_mut("digits", groups * layer + g) = entry;
            }
            for (i, start) in starts.into_iter().enumerate() {
                *hints.entry_mut("chain_starts", V * layer + i) = start;
            }
        })
    };
    // The checks, by the function the guest's run reports and the lines it may fail at.
    type Check = (&'static str, &'static [&'static str]);
    let sum_check = ("sp_wots", &["assert digit_product == GEN ** SP_TARGET_SUM"][..]);
    let encoding_check = ("sp_wots", &["assert encoded_lo == enc_lo"][..]);
    // A chain's last step writes over its placed end.
    let end_check = (
        "sp_wots",
        &["keccak([seed_lo, c1], [chain, first], pw[e:e + 2], tail=t, cap=cap, window=(2 + 2 * i) % 16)"][..],
    );
    // The top node's hash, either side, writes over the placed `PK.root`.
    let root_check = (
        "verify_sig_lean_sphincs",
        &[
            "keccak([seed_lo, c1], [c2, idx + path[2 * z]], out[o:o + 2], tail=t, cap=cap, window=s)",
            "keccak([seed_lo, c1], [c2, idx + pw[c]], out[o:o + 2], tail=t, cap=cap, window=s)",
        ][..],
    );
    let mut cases: Vec<(String, Forgery, Check)> = Vec::new();
    for layer in 0..LAYERS {
        for sum in [TARGET_SUM - 1, TARGET_SUM + 1] {
            let sums = |&c: &u32| encoding(layer, c).iter().map(|&d| usize::from(d)).sum::<usize>() == sum;
            let counter = (0..).find(sums).unwrap();
            cases.push((
                format!("layer {layer}, digit sum {sum}"),
                open(layer, counter, encoding(layer, counter)),
                sum_check,
            ));
        }
    }
    // Two of the digits the encoding digest's first cell holds, one up and one down.
    let counter = sig_layers(&signature)[0].counter();
    let x = encoding(0, counter);
    let lo = &x[..2 * V / 3];
    let (up, down) = (
        lo.iter().position(|&digit| usize::from(digit) < CHAIN_LEN - 1).unwrap(),
        lo.iter().rposition(|&digit| digit > 0).unwrap(),
    );
    let mut moved = x;
    (moved[up], moved[down]) = (x[up] + 1, x[down] - 1);
    assert_ne!(moved, x);
    cases.push((
        "digits not the encoding's".into(),
        open(0, counter, moved),
        encoding_check,
    ));
    let top_sibling: Forgery =
        Box::new(|hints: &mut Hints| hints.entry_mut("sp_path", FORS_TREES * FORS_HEIGHT + H - 1)[0] += F128::ONE);
    cases.push(("root not the path's".into(), top_sibling, root_check));
    let mut root = *pk_root(&pk);
    root[0] ^= 1;
    let unused = exponent_bytes(&h_msg(&randomizer, &seed, &root, &message)[DIGEST_BYTES..SP_LANE_END]);
    let digest: Forgery = Box::new(move |hints: &mut Hints| {
        *hints.entry_mut("sp_root", 0) = value_cells(&root);
        *hints.entry_mut("sp_unused", 0) = unused;
    });
    cases.push(("PK.root not the digest's".into(), digest, end_check));
    for (what, forgery, (function, checks)) in cases {
        let node = aggregate_forged(forgery, &[], vec![], vec![(pk, message, signature.clone())], &[]);
        let refused = refusal(node, &what);
        let at = |check: &&str| refused_at(&refused, function, check);
        assert!(checks.iter().any(at), "{what}: refused at {checks:?}: {refused}");
    }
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
    let top = 1 << lx_window_starts().last().unwrap();
    let indices = [0, top - 1, top, u32::MAX];
    let signers: Vec<LeanXmssSigner> = indices.into_iter().enumerate().map(signer).collect();
    assert_eq!(prove(&[], &signers, &[]).0.lean_xmss.len(), indices.len());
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
            Box::new(|hints: &mut Hints| hints.entry_mut("child_da", 0)[0] += F128::ONE),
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
            Box::new(|hints: &mut Hints| hints.entry_mut("da_challenge", 0)[0] += F128::ONE),
            true,
        ),
    ];
    for (forgery, with_blobs) in forgeries {
        let blobs = if with_blobs { da_rows(1, 8) } else { vec![] };
        assert_forgery_rejected(forgery, std::slice::from_ref(&child), vec![], vec![], &blobs);
    }
}

/// The child's opening rides in as hints: a forged opened row or cap node fails the guest's Merkle check, and so does
/// a position opened twice, a path tied to the one before it somewhere else, a first path tied to any, and a cap leaf a
/// path reaches left unflagged.
#[test]
fn forged_opening_hints_are_rejected() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let forgeries: [Forgery; 5] = [
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_leaf_rows", 0)[0] += F128::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_caps", 0)[4] += F128::ONE),
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_slots", 1)[0] = hints.entry_mut("merkle_slots", 0)[0]),
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_slots", 1)[1] *= count(1)),
        Box::new(|hints: &mut Hints| hints.entry_mut("merkle_cap_active", 0).fill(F128::ZERO)),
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
                        |node: &usize| flags[2 * node + side] != F128::ZERO && flags[2 * node + 1 - side] == F128::ZERO;
                    let node = (2..flags.len() / 2).find(one)?;
                    Some((flags, node))
                })
                .expect("a cap node with one reached child");
            flags[node] = F128::ZERO;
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
            flags[2..leaves].fill(F128::ZERO);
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
        let mut point: Vec<F128> = (0..mu)
            .map(|_| {
                let (c0, c1) = rand::Rng::random(&mut rng);
                F128::new(c0, c1)
            })
            .collect();
        point.resize(verifier::MAX_STACKED_LOG, F128::ZERO);
        for kappa in 0..=mu {
            let mask = ((1usize << mu) - 1) & !((1usize << kappa) - 1);
            for offset in [0, mask, 0x0555_5555 & mask] {
                let selector: Vec<_> = (kappa..mu).map(|k| F128::new(((offset >> k) & 1) as u64, 0)).collect();
                let expected = selector
                    .iter()
                    .zip(&point[kappa..mu])
                    .fold(F128::ONE, |acc, (&s, &r)| acc * (F128::ONE + s + r));
                let mut hints = Hints::default();
                hints.push("point", point.clone());
                hints.push("offset", vec![count(offset)]);
                hints.push("kappa", vec![count(kappa)]);
                let execution = execute(&guest, &hints.0, [expected, F128::ZERO]).unwrap();
                assert!(execution.unconstrained_reads.is_empty());
            }
        }
    }
}

/// The right leaf holds more claims than one loop frame of its list hashes
/// ([`CLAIM_GROUP`]), so both that leaf and the parent rebuilding it run the
/// list's group loop and then a partial last group, while the left leaf's list is
/// a partial group alone. The leaves share three signers, so the parent rebuilds the
/// right list on the walk that allows repeated slots (`child_claim_list_any`).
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
    let scalars = 16 * summary.read.scalars.len();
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
    let split = |body: F128, rest: F128| {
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
        hints.push("w", vec![F128::new(lane, 0x0123_4567_89AB_CDEF)]);
        execute(&guest, &hints.0, [F128::ZERO, F128::ZERO])
    };
    for lane in [0, 0b1000, 1 << 63, 0xFEDC_BA98_7654_3218] {
        assert!(check(lane).is_ok(), "{lane:#x} has its low 3 bits zero");
    }
    for lane in [1, 0b100, 0xFEDC_BA98_7654_321A] {
        assert!(check(lane).is_err(), "{lane:#x} has a low bit set");
    }
}

/// `fs_grind_squeeze` checks the nonce it absorbs, with four scalars waiting, which permute first, and with fewer: a
/// nonce whose proof of work has a low bit set is refused at the grind check.
#[test]
fn a_grind_squeeze_checks_its_nonce() {
    let mut rng = StdRng::seed_from_u64(10);
    for k in [1, 4] {
        let guest = guest_snippet(
            &format!(
                r#"    tabs = exponent_tables() * GEN ** WIN_TAB_AT
    cap = StackBuf(5)
    hint_witness(cap, "cap")
    stream = HeapBuf(GEN ** {n})
    hint_witness(stream[0:{n}], "stream")
    sp = fs_cap(cap[0], cap[1], cap[2], cap[3], cap[4])
    cursor = stream
    rate = StackBuf(8)
    for j in unroll(0, {k}):
        x, cursor = fs_next(rate, j, cursor)
    nxt, challenge, cursor = fs_grind_squeeze(sp, rate, {k}, cursor, tabs, 16)
    return
"#,
                n = k + 1
            ),
            20,
        );
        let mut hints = Hints::default();
        for (name, len) in [("cap", 5), ("stream", k + 1)] {
            let words = (0..len).map(|_| F128::new(rand::Rng::random(&mut rng), rand::Rng::random(&mut rng)));
            hints.push(name, words.collect());
        }
        let refused = execute(&guest, &hints.0, [F128::ZERO, F128::ZERO])
            .err()
            .expect("a nonce that does not grind");
        assert_refused_at(&refused.to_string(), "", "assert_in_k(high, lane)");
    }
}

/// A forged grinding nonce is refused at the grind that reads it, each at a grind of its own: the final level's last
/// fold round's, with four scalars waiting, and its query nonce, and the level before's OOD and query nonces.
#[test]
fn a_forged_nonce_is_refused_at_its_grind() {
    let child = prove(&[], &get_signers::<StableProver>(SMALL_LEAF_SIZE), &[]);
    let summary = replay(&child);
    let kbc = unified_guest().prog.len().trailing_zeros() as usize;
    let rows = std::array::from_fn(|t| summary.table_rows[t] as usize);
    let mu = layout_of(kbc, summary.log_memory, rows).shape.mu;
    let (config, columns, _) = whir_levels(mu, summary.log_inv_rate).unwrap();
    let (folds, yr) = (*config.folds.last().unwrap(), *columns.last().unwrap());
    // Back from the stream's end: the closing sumcheck, two scalars a round with no grind, the final query nonce, the
    // final lane, the final level's fold rounds, four scalars and a nonce each, then the level before's query nonce,
    // its OOD value and its OOD nonce.
    let final_query = summary.read.scalars.len() - 1 - 2 * yr;
    let last_round = final_query - ((1 << yr) + folds) - 1;
    let query = last_round - 5 * folds;
    let nonces = [last_round, final_query, query - 2, query];
    let pcs: std::collections::BTreeSet<String> = nonces
        .into_iter()
        .map(|at| {
            let forgery = Box::new(move |hints: &mut Hints| hints.entry_mut("stream", 0)[at] += F128::ONE);
            let refused = refusal(
                aggregate_forged(forgery, std::slice::from_ref(&child), vec![], vec![], &[]),
                "a forged nonce",
            );
            assert_refused_at(&refused, "open_stacked", "assert_in_k(high, lane)");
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
    hs = HeapBuf(GEN)
    hs[GEN ** 0] = 0
    h, h_high = level_residual(positions, row_d, hs, 1 / lam, batches_g, rest_g, 5, 1, 0)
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
        let (c0, c1) = rand::Rng::random(&mut rng);
        F128::new(c0, c1)
    };
    for (batches, rest) in [(0, 1), (1, 0), (1, 3), (3, 7)] {
        let lam = random();
        let n = 8 * batches + rest;
        let mut hints = Hints::default();
        hints.push("lam", vec![lam]);
        hints.push("lam_n", vec![(0..n).fold(F128::ONE, |acc, _| acc * lam)]);
        hints.push("batches", vec![count(batches)]);
        hints.push("rest", vec![count(rest)]);
        hints.push("seed", vec![random()]);
        hints.push("cs", (0..5).map(|_| random()).collect());
        let execution = execute(&guest, &hints.0, [F128::ZERO, F128::ZERO]).unwrap();
        assert!(execution.unconstrained_reads.is_empty());
    }
}

/// `level0_row` and `level0_rows`, at every count of zero lanes, give the native verifier's leaf digest and fold of
/// the leaf, its zeros then the row (`verifier::whir`'s `fold_row` of the leaf reversed), and refuse a row word outside `K`.
#[test]
fn level0_rows_are_the_native_leaves() {
    const FOLDS: usize = verifier::INITIAL_FOLDING_FACTOR;
    let guest = guest_snippet(
        &format!(
            r#"    zeros = hint_witness("zeros")
    coefs = HeapBuf(GEN ** {coefs})
    hint_witness(coefs[0:{coefs}], "coefs")
    want = StackBuf(6)
    hint_witness(want[0:6], "want")
    queries = HeapBuf(GEN ** (Q_FOLD + 3))
    hint_witness(queries[0:3], "points")
    h0, h1 = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: level0_row(coefs, queries, {FOLDS}, z))
    assert h0 == want[0]
    assert h1 == want[1]
    assert queries[GEN ** Q_FOLD] == want[2]
    first = queries * GEN
    second = queries * GEN ** 2
    a0, a1, b0, b1 = match(log(zeros), range(0, ZERO_LANES_CAP), lambda z: level0_rows(coefs, first, second, {FOLDS}, z))
    assert a0 == want[0]
    assert a1 == want[1]
    assert first[GEN ** Q_FOLD] == want[2]
    assert b0 == want[3]
    assert b1 == want[4]
    assert second[GEN ** Q_FOLD] == want[5]
    return
"#,
            coefs = 2 * FOLDS
        ),
        20,
    );
    let mut rng = StdRng::seed_from_u64(6);
    for z in 0..(1 << FOLDS) / 2 {
        // Each round's alpha, then its beta.
        let coefs: Vec<F128> = (0..2 * FOLDS)
            .map(|_| {
                let (c0, c1) = rand::Rng::random(&mut rng);
                F128::new(c0, c1)
            })
            .collect();
        let fold = |leaf: &[u64], x: F128| {
            let mut lanes: Vec<F128> = leaf.iter().rev().map(|&word| F128::new(word, 0)).collect();
            for round in coefs.chunks(2) {
                let affine = round[0] + round[1] * x;
                lanes = lanes.chunks(2).map(|pair| pair[1] + affine * pair[0]).collect();
            }
            lanes[0]
        };
        let digest = |leaf: &[u64]| hash_to_scalars::<F128>(&hash_words(leaf.iter().copied()));
        let mut leaf = || -> Vec<u64> {
            let words = (z..1 << FOLDS).map(|_| rand::Rng::random(&mut rng));
            std::iter::repeat_n(0, z).chain(words).collect()
        };
        let (leaf0, leaf1) = (leaf(), leaf());
        let [x0, x1] = [(); 2].map(|()| F128::new(rand::Rng::random(&mut rng), 0));
        let row = |leaf: &[u64]| -> Vec<F128> { leaf[z..].iter().map(|&word| F128::new(word, 0)).collect() };
        let run = |forge: &dyn Fn(&mut Hints)| {
            let mut hints = Hints::default();
            hints.push("zeros", vec![count(z)]);
            hints.push("points", vec![x0, x0, x1]);
            hints.push("coefs", coefs.clone());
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
            execute(&guest, &hints.0, [F128::ZERO, F128::ZERO])
        };
        assert!(run(&|_| ()).is_ok(), "{z} zero lanes");
        // The first hinted word of the single row, the last of the pair's second.
        for (entry, word) in [(0, 0), (2, (1 << FOLDS) - z - 1)] {
            let Err(err) = run(&|hints| hints.entry_mut("merkle_leaf_rows", entry)[word] += F128::new(0, 1)) else {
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
            let mut caps = vec![F128::ZERO; 64];
            for (half, (path, top)) in [a, b].into_iter().zip(&tops).enumerate() {
                let at = 32 * half + 2 * path.0.1;
                caps[at..at + 2].copy_from_slice(&hash_to_scalars::<F128>(top));
            }
            hints.push("caps", caps);
            for (_, leaf, siblings) in [a, b] {
                hints.push("leaves", hash_to_scalars::<F128>(leaf).to_vec());
                for sibling in siblings {
                    hints.push("merkle_children", hash_to_scalars::<F128>(sibling).to_vec());
                }
            }
            execute(&guest, &hints.0, [F128::ZERO, F128::ZERO])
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
        hints.push("positions", positions.map(|x| F128::new(x, 0)).to_vec());
        hints.push("last", vec![count(3)]);
        for query in opened {
            hints.push("merkle_slots", vec![count(query), count(0)]);
        }
        for (repeat, opened) in repeats {
            hints.push("merkle_repeats", vec![count(repeat), count(opened)]);
        }
        hints.push("want", want.map(|opener| F128::new(7 ^ opener as u64, 0)).to_vec());
        execute(&guest, &hints.0, [F128::ZERO, F128::ZERO])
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
/// fold against the final lane at its position (`final_folds`). At a real final level's shape, rows that fold onto the
/// lane pass, and a lane off by one in any coefficient is refused there.
#[test]
fn a_final_query_off_the_lane_is_refused() {
    let kbc = unified_guest().prog.len().trailing_zeros() as usize;
    let mu = verifier::min_execution_stacked_log(kbc);
    let (config, columns, depths) = whir_levels(mu, verifier::MIN_LOG_INV_RATE).unwrap();
    let last = config.folds.len() - 1;
    let (folds, depth, n, yr) = (config.folds[last], depths[last], config.queries[last], columns[last]);
    let (cap, per_word, n_hs) = (merkle_cap_depth(n, depth), 128 / depth, (1 << yr) + folds);
    let path_depth = depth - cap;
    let guest = guest_snippet(
        &format!(
            r#"    tabs = exponent_tables() * GEN ** WIN_TAB_AT
    queries = HeapBuf(GEN ** (Q_FOLD + LIG_POS_CAP))
    words = HeapBuf(GEN ** {words})
    hint_witness(words[0:{words}], "words")
    for k in unroll(0, {words}):
        decode_query_windows(words[GEN ** k], queries * GEN ** (k * {per_word}), tabs, {depth}, {cap})
    coefs = HeapBuf(GEN ** {coefs})
    hint_witness(coefs[0:{coefs}], "coefs")
    lane = HeapBuf(GEN ** {n_hs})
    hint_witness(lane[0:{n_hs}], "lane")
    hs = HeapBuf(GEN ** {n_hs})
    for c in unroll(0, {n_hs}):
        sc = 1
        for i in unroll(0, {hs_bits}):
            if const((c // 2 ** i) % 2 == 1):
                sc = sc * VANISH_INVS_BY_COLS[{vanish} + i]
        hs[GEN ** c] = lane[GEN ** c] * sc
    root_0, root_1, lam_pow = level_queries(0, coefs, hs, queries, 1, tabs, {n}, 0, {folds}, {cells}, {depth}, {cap}, {yr}, {n_hs}, {hs_bits}, 1)
    return
"#,
            words = n.div_ceil(per_word),
            coefs = 2 * folds,
            hs_bits = yr + 1,
            vanish = yr * (yr + 1) / 2,
            cells = 1 << folds,
        ),
        kbc,
    );
    let mut rng = StdRng::seed_from_u64(9);
    let mut scalar = || F128::new(rand::Rng::random(&mut rng), rand::Rng::random(&mut rng));
    let coefs: Vec<F128> = (0..2 * folds).map(|_| scalar()).collect();
    let lane: Vec<F128> = (0..n_hs).map(|_| scalar()).collect();
    let mut rows: Vec<Vec<F128>> = (0..1 << depth)
        .map(|_| (0..1 << folds).map(|_| scalar()).collect())
        .collect();
    let fold = |row: &[F128], x: u64| {
        let mut lanes = row.to_vec();
        for round in coefs.chunks(2) {
            let affine = round[0] + round[1] * F128::new(x, 0);
            lanes = lanes.chunks(2).map(|pair| pair[1] + affine * pair[0]).collect();
        }
        lanes[0]
    };
    // The lane at x, sum_c p_c prod_(i in c) What_i(x), as `verifier::whir` evaluates it.
    let lane_at = |lane: &[F128], x: u64| {
        let what = verifier::Subspace::new(yr).at(verifier::K(x));
        let term = |(c, &p): (usize, &F128)| {
            let bits = (0..what.len()).filter(|i| c >> i & 1 == 1);
            bits.fold(p, |term, i| term * F128::new(what[i].0, 0))
        };
        lane.iter()
            .enumerate()
            .map(term)
            .fold(F128::ZERO, |sum, term| sum + term)
    };
    // Distinct positions, each row set to fold onto the lane by its last word, whose weight in the fold is 1.
    let mut positions: Vec<u64> = Vec::new();
    while positions.len() < n {
        let x = rand::Rng::random_range(&mut rng, 0..1u64 << depth);
        if !positions.contains(&x) {
            positions.push(x);
        }
    }
    for &x in &positions {
        let row = &mut rows[x as usize];
        let last = row.len() - 1;
        row[last] = F128::ZERO;
        row[last] = fold(row, x) + lane_at(&lane, x);
    }
    let mut tree = vec![
        rows.iter()
            .map(|row| hash_words(row.iter().flat_map(|w| [w.c0, w.c1])))
            .collect::<Vec<_>>(),
    ];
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
    let run = |lane: &[F128]| {
        let mut hints = Hints::default();
        let word = |chunk: &[u64]| {
            let word = chunk
                .iter()
                .enumerate()
                .fold(0u128, |word, (j, &x)| word | u128::from(x) << (j * depth));
            F128::new(word as u64, (word >> 64) as u64)
        };
        hints.push("words", positions.chunks(per_word).map(word).collect());
        hints.push("coefs", coefs.clone());
        hints.push("lane", lane.to_vec());
        let node = |k: usize| match k {
            0 => [F128::ZERO; 2],
            _ => hash_to_scalars(&tree[depth - k.ilog2() as usize][k - (1 << k.ilog2())]),
        };
        hints.push("merkle_caps", (0..2 << cap).flat_map(node).collect());
        let mut active = vec![F128::ZERO; 2 << cap];
        for &x in &positions {
            let mut k = (1 << cap) + (x >> path_depth) as usize;
            while k > 1 {
                active[k] = F128::ONE;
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
            hints.push("merkle_leaf_rows", rows[x as usize].clone());
            for (height, level) in tree[..path_depth].iter().enumerate() {
                hints.push(
                    "merkle_children",
                    hash_to_scalars(&level[(x >> height) as usize ^ 1]).to_vec(),
                );
            }
        }
        execute(&guest, &hints.0, [F128::ZERO, F128::ZERO])
    };
    assert!(run(&lane).expect("rows on the lane").unconstrained_reads.is_empty());
    let check = "assert query[GEN ** Q_FOLD] == novel_eval(hs, ws, n_hs, hs_bits)";
    for c in 0..n_hs {
        let mut off = lane.clone();
        off[c] += F128::ONE;
        let refused = run(&off).err().expect("a lane off the rows").to_string();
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
        r#"    byte_bits = HeapBuf(SP_BYTE_VALUES)
    for v in unroll(0, SP_BYTE_VALUES):
        byte_bits[GEN ** v] = v
    r0, r1, z = da_verify(byte_bits)
    digest = StackBuf(2)
    keccak([r0, r1], [z, 0], digest)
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
                hints.push("da_symbols", cell.iter().map(|&w| F128::from(w)).collect());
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

/// A child list walked by gaps (`child_claim_list_mono`) moves strictly forward. A
/// child may declare a claim twice, and a gap of `g^-1` would walk the copy back onto
/// the slot it just covered, with the same coverage mark, so write-once memory alone
/// would not see it: only the gap's `assert_gpow` does.
#[test]
fn a_child_walk_cannot_step_back() {
    let guest = guest_snippet(
        &format!(
            r#"    n_c = hint_witness("n")
    table = HeapBuf(GEN ** {cells})
    hint_witness(table[0:{cells}], "claims")
    cover = HeapBuf(GEN ** 2)
    d0, d1 = child_claim_list_digest(table, cover, GEN ** 3, GEN ** 2, n_c)
    public = GEN ** 0
    assert public[1] == d0
    assert public[GEN] == d1
    return
"#,
            cells = 2 * CLAIM_CELLS
        ),
        20,
    );
    let claim = |i: u64| std::array::from_fn::<_, CLAIM_CELLS, _>(|k| F128::new(i * 7919 + k as u64 + 1, k as u64 + 1));
    let table: Vec<F128> = [claim(0), claim(1)].concat();
    let walk = |child: &[[F128; CLAIM_CELLS]], gaps: &[F128]| {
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

/// A claim's value, read off its sums or recomputed, is the bytecode's evaluation, at a random point and at a leaf's,
/// where both take a fast path.
#[test]
fn bytecode_values_are_the_bytecode_evaluation() {
    let mut rng = StdRng::seed_from_u64(11);
    let limbs = (0..bytecode_vars()).map(|_| rand::Rng::random::<(u64, u64)>(&mut rng));
    let points = [
        limbs.map(|(c0, c1)| F128::new(c0, c1)).collect(),
        DeferredBytecodeClaim::leaf().bytecode_point,
    ];
    StableProver::init();
    for (sums, point) in bytecode_sums::<StableProver>(&points).iter().zip(&points) {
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
    let (claims, honest) = prove(&[], &get_signers::<StableProver>(2), &[]);
    let mut hints = captured.take().expect("the leaf's hints");
    let defer = DeferredBytecodeClaim {
        bytecode_value: honest.defer.bytecode_value + F128::ONE,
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
            let digest =
                lean_xmss::internals::message_digest(lean_xmss::internals::pk_public_param(&pk), 0, r, &message);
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
