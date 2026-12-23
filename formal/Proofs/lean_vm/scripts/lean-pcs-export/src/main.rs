//! `leanvm-export-lean-pcs <output dir> [n...]`: leanPCS's openings, written to the files `cli/LeanPcsDiff.lean` reads
//! (`scripts/export-lean-pcs-rust.sh`, which documents them).

use lean_pcs_prover::{commit, open, zk};
use lean_pcs_verifier::zk::{data_index, hides, point as table_point};
use lean_pcs_verifier::{
    DIGEST_BYTES, EXT_BYTES, LOG_INV_RATE, MAX_VARIABLES, MIN_VARIABLES, PcsClaim, VERSION, config, replay, statement,
    verify, verify_at_rate,
};
use primitives::field::F64;
use rand::rand_core::{CryptoRng, RngCore};
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::path::Path;
use verifier::{E, VerifierError};

const SEED: u64 = 0x01ea_49c5;

/// The sizes `n` of the plain openings when neither the arguments nor `LEAN_PCS_SIZES` name any: the smallest size
/// with 2, with 3 and with 4 levels.
const DEFAULT_SIZES: &str = "16 17 22";

/// The proofs with one byte changed in the first size's `cases.txt`: those whose byte is anywhere in the proof, and
/// those whose byte is among the scalars. The other sizes take [`OTHER_FLIPS`]: the Lean verifier's time on a case
/// grows with the size.
const FLIPS: (usize, usize) = (96, 12);
const OTHER_FLIPS: (usize, usize) = (4, 4);

/// An rng that keeps every word it gives.
struct Recorder {
    inner: StdRng,
    words: Vec<u64>,
}

impl RngCore for Recorder {
    fn next_u32(&mut self) -> u32 {
        panic!("leanPCS draws whole words")
    }
    fn next_u64(&mut self) -> u64 {
        let word = self.inner.next_u64();
        self.words.push(word);
        word
    }
    fn fill_bytes(&mut self, _: &mut [u8]) {
        panic!("leanPCS draws whole words")
    }
}
impl CryptoRng for Recorder {}

fn element(rng: &mut StdRng) -> E {
    E::new(rng.random(), rng.random(), rng.random())
}

fn word_bytes(words: impl IntoIterator<Item = u64>) -> Vec<u8> {
    words.into_iter().flat_map(u64::to_le_bytes).collect()
}

fn elements_bytes(elements: &[E]) -> Vec<u8> {
    elements.iter().flat_map(|x| x.to_bytes()).collect()
}

fn write(dir: &Path, name: &str, bytes: &[u8]) {
    std::fs::write(dir.join(name), bytes).expect("write a fixture");
}

/// `claim.bin` and `proof.bin`, after the Rust verifier accepts them.
fn write_opening(dir: &Path, (claim, proof): &(PcsClaim, Vec<u8>)) {
    assert!(verify(claim, proof), "the Rust verifier accepts the opening");
    write(dir, "claim.bin", &claim.encode());
    write(dir, "proof.bin", proof);
}

/// A change to the bytes of a claim or of a proof, as a case of `cases.txt` names it.
#[derive(Clone, Copy)]
enum Edit {
    /// XOR a mask into the byte at an offset.
    Xor(usize, u8),
    /// Remove this many bytes from the end.
    Cut(usize),
    /// Append this many zero bytes.
    Append(usize),
    /// Insert a zero byte at an offset.
    Insert(usize),
}

impl Edit {
    fn apply(self, bytes: &mut Vec<u8>) {
        match self {
            Edit::Xor(offset, mask) => bytes[offset] ^= mask,
            Edit::Cut(count) => bytes.truncate(bytes.len() - count),
            Edit::Append(count) => bytes.resize(bytes.len() + count, 0),
            Edit::Insert(offset) => bytes.insert(offset, 0),
        }
    }

    fn text(self) -> String {
        match self {
            Edit::Xor(offset, mask) => format!("xor {offset} {mask}"),
            Edit::Cut(count) => format!("cut {count}"),
            Edit::Append(count) => format!("append {count}"),
            Edit::Insert(offset) => format!("insert {offset}"),
        }
    }
}

/// One bit changed in each of `count` bytes, spread evenly over the first `length`.
fn spread(length: usize, count: usize) -> impl Iterator<Item = Edit> {
    (0..count).map(move |i| Edit::Xor((2 * i + 1) * length / (2 * count), 1 << (i % 8)))
}

/// The Rust's verdict on the bytes of a claim and of a proof.
fn accepts(claim: &[u8], proof: &[u8]) -> bool {
    PcsClaim::decode(claim).is_some_and(|claim| verify(&claim, proof))
}

/// `cases.txt`: the opening and changes to its claim and to its proof, each with the Rust's verdict. `flips` counts
/// those that change one byte anywhere in the proof, and those that change one among the scalars.
fn write_cases(dir: &Path, claim: &PcsClaim, proof: &[u8], flips: (usize, usize)) {
    use Edit::{Append, Cut, Insert, Xor};
    let (n, bytes) = (claim.n(), claim.encode());
    let config = config(n, LOG_INV_RATE).expect("a size of leanPCS");
    // The verifier reads the scalars, nonces and roots from the front, and the openings from the back.
    let front = EXT_BYTES * replay(claim, proof).expect("an accepted opening").scalars.len();
    // The root of level 1 follows the fold rounds of level 0, each two scalars and, under a grind, a nonce.
    let sixth_word = EXT_BYTES * config.folds[0] * (2 + usize::from(config.fold_grinding_bits[0] != 0)) + DIGEST_BYTES;
    assert_eq!(proof[sixth_word..sixth_word + 8], [0; 8], "the sixth word of a root");
    // The two cases reach the check they are made for.
    let error = |edit: Edit| {
        let mut proof = proof.to_vec();
        edit.apply(&mut proof);
        verify_at_rate(claim, LOG_INV_RATE, &proof)
    };
    assert_eq!(error(Insert(front)), Err(VerifierError::ProofNotConsumed));
    assert_eq!(error(Xor(sixth_word, 1)), Err(VerifierError::MerkleRootMismatch));

    let (below, above) = (MIN_VARIABLES - 1, MAX_VARIABLES + 1);
    let variables = |m: usize| Xor(1, (n ^ m) as u8);
    let on_claim = |name: &str, edits: Vec<Edit>| (name.to_string(), edits, vec![]);
    let on_proof = |name: &str, edit: Edit| (name.to_string(), vec![], vec![edit]);
    let mut cases = vec![
        ("the opening".to_string(), vec![], vec![]),
        on_claim("version 2", vec![Xor(0, VERSION ^ 2)]),
        on_claim(&format!("{below} variables"), vec![variables(below)]),
        on_claim(&format!("{above} variables"), vec![variables(above)]),
        on_claim(
            &format!("{below} variables and a point of as many"),
            vec![variables(below), Cut(EXT_BYTES * (n - below))],
        ),
        on_claim(
            &format!("{above} variables and a point of as many"),
            vec![variables(above), Append(EXT_BYTES * (above - n))],
        ),
        on_claim("the claim without its last byte", vec![Cut(1)]),
        on_claim("the claim and one more byte", vec![Append(1)]),
        on_claim("an empty claim", vec![Cut(bytes.len())]),
        on_claim("the claim's value changed", vec![Xor(bytes.len() - 1, 1)]),
        on_proof("the proof without its last byte", Cut(1)),
        on_proof("the proof and one more byte", Append(1)),
        on_proof("an empty proof", Cut(proof.len())),
        on_proof("a byte the verifier reads from neither end", Insert(front)),
        on_proof("a root's sixth word nonzero", Xor(sixth_word, 1)),
        on_proof("the proof's first byte changed", Xor(0, 1)),
        on_proof("the proof's last byte changed", Xor(proof.len() - 1, 1)),
    ];
    cases.extend(spread(front, flips.1).map(|flip| on_proof("a byte of the scalars changed", flip)));
    cases.extend(spread(proof.len(), flips.0).map(|flip| on_proof("a byte of the proof changed", flip)));

    let mut lines = String::new();
    for (name, claim_edits, proof_edits) in cases {
        let (mut claim, mut proof) = (bytes.clone(), proof.to_vec());
        claim_edits.iter().for_each(|edit| edit.apply(&mut claim));
        proof_edits.iter().for_each(|edit| edit.apply(&mut proof));
        let edits = (claim_edits.iter().map(|edit| format!("\tclaim {}", edit.text())))
            .chain(proof_edits.iter().map(|edit| format!("\tproof {}", edit.text())));
        let verdict = u8::from(accepts(&claim, &proof));
        lines += &format!("{verdict}\t{name}{}\n", edits.collect::<String>());
    }
    std::fs::write(dir.join("cases.txt"), lines).unwrap();
}

/// The sizes named by `args`, or else by `LEAN_PCS_SIZES`, or else [`DEFAULT_SIZES`].
fn sizes(args: impl Iterator<Item = String>) -> Vec<usize> {
    let mut names: Vec<String> = args.collect();
    if names.is_empty() {
        let list = std::env::var("LEAN_PCS_SIZES").unwrap_or_default();
        let list = if list.trim().is_empty() { DEFAULT_SIZES } else { &list };
        names = list.split_whitespace().map(String::from).collect();
    }
    names
        .iter()
        .map(|name| match name.parse() {
            Ok(n) if (MIN_VARIABLES..=MAX_VARIABLES).contains(&n) => n,
            _ => panic!("a size from {MIN_VARIABLES} to {MAX_VARIABLES}: {name}"),
        })
        .collect()
}

/// Writes the opening of `2^n` words at a point to `out/plain/<n>/`, with its cases ([`write_cases`]), and returns its
/// claim.
fn plain(out: &Path, n: usize, flips: (usize, usize)) -> PcsClaim {
    let mut rng = StdRng::seed_from_u64(SEED + n as u64);
    let words: Vec<F64> = (0..1usize << n).map(|_| F64(rng.random())).collect();
    let point: Vec<E> = (0..n).map(|_| element(&mut rng)).collect();
    let opening = open(commit(words), &point);
    let dir = out.join("plain").join(n.to_string());
    std::fs::create_dir_all(&dir).unwrap();
    write_opening(&dir, &opening);
    write_cases(&dir, &opening.0, &opening.1, flips);
    opening.0
}

fn main() {
    let mut args = std::env::args().skip(1);
    let out = Path::new(&args.next().expect("an output directory")).to_path_buf();
    let sizes = sizes(args);

    // Plain mode, at the rate exponent 1: one size at a time. The first size's claim goes in the statement.
    let flips = |index| if index == 0 { FLIPS } else { OTHER_FLIPS };
    let claims: Vec<PcsClaim> = (sizes.iter().enumerate())
        .map(|(index, &n)| plain(&out, n, flips(index)))
        .collect();
    let size_lines: String = sizes.iter().map(|n| format!("{n}\n")).collect();
    std::fs::write(out.join("sizes.txt"), size_lines).unwrap();
    let mut rng = StdRng::seed_from_u64(SEED);

    // Zero-knowledge layout: 2^16 data words in a table of 2^18. The masks are the words the commitment draws, a
    // table of 2^18 per attempt: `masks.bin` holds the last attempt's.
    let zk_dir = out.join("zk");
    std::fs::create_dir_all(&zk_dir).unwrap();
    let data: Vec<F64> = (0..1 << 16).map(|_| F64(rng.random())).collect();
    let p: Vec<E> = (0..16).map(|_| element(&mut rng)).collect();
    assert!(hides(&p));
    let mut recorder = Recorder {
        inner: StdRng::seed_from_u64(0x2b0b),
        words: Vec::new(),
    };
    let opening = loop {
        recorder.words.clear();
        if let Some(opening) = zk::open(zk::commit(&data, &mut recorder), &p) {
            break opening;
        }
    };
    let table_len = 1usize << 18;
    assert_eq!(recorder.words.len() % table_len, 0, "whole tables");
    let masks = &recorder.words[recorder.words.len() - table_len..];
    let mut table: Vec<u64> = masks.to_vec();
    for (j, word) in data.iter().enumerate() {
        table[data_index(18, j)] = word.0;
    }
    write(&zk_dir, "data.bin", &word_bytes(data.iter().map(|w| w.0)));
    write(&zk_dir, "masks.bin", &word_bytes(masks.iter().copied()));
    write(&zk_dir, "table.bin", &word_bytes(table));
    write(&zk_dir, "point.bin", &elements_bytes(&p));
    write(&zk_dir, "table_point.bin", &elements_bytes(&table_point(&p)));
    write_opening(&zk_dir, &opening);

    let claims = [claims[0].clone(), opening.0];
    write(&out, "statement.bin", &statement(&claims).expect("two claims"));

    // The points `hides` is asked about and its verdict: `hides.txt`, a `0` or `1` per line, for the files `point-*.bin`.
    let all_in_k: Vec<E> = (0..16).map(|i| E::new(i, 0, 0)).collect();
    let mut one_outside = all_in_k.clone();
    one_outside[3] = element(&mut rng);
    let mut two_outside = one_outside.clone();
    two_outside[9] = element(&mut rng);
    // Two coordinates outside `K` among the last five do not count.
    let mut tail_outside = all_in_k.clone();
    tail_outside[12] = element(&mut rng);
    tail_outside[14] = element(&mut rng);
    let mut verdicts = String::new();
    for (name, q) in [
        ("point-hiding", &p),
        ("point-in-k", &all_in_k),
        ("point-one", &one_outside),
        ("point-two", &two_outside),
        ("point-tail", &tail_outside),
    ] {
        write(&zk_dir, &format!("{name}.bin"), &elements_bytes(q));
        verdicts += &format!("{name} {}\n", u8::from(hides(q)));
    }
    std::fs::write(zk_dir.join("hides.txt"), verdicts).unwrap();
}
