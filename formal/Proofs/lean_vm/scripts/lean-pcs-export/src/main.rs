//! `leanvm-export-lean-pcs <output dir> [n...]`: leanPCS's opening proofs, written to the files `cli/LeanPcsDiff.lean`
//! reads (`scripts/export-lean-pcs-rust.sh`, which documents them).

use lean_pcs::{
    DIGEST_BYTES, EXT_BYTES, LeanPcsClaim, MAX_CLAIMS_PER_STATEMENT, MAX_VARIABLES, MIN_VARIABLES, VERSION, commit,
    config, open, replay, statement, verify, verify_with,
};
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::path::Path;
use verifier::{E, VerifierError};

const SEED: u64 = 0x01ea_49c5;

/// The sizes `n` of the opening proofs when the arguments name none: the smallest size with 2, with 3 and with 4
/// levels.
const DEFAULT_SIZES: [usize; 3] = [16, 17, 22];

/// The proofs with one byte changed in the first size's `cases.txt`: those whose byte is anywhere in the proof, and
/// those whose byte is among the scalars. The other sizes take [`OTHER_FLIPS`]: the Lean verifier's time on a case
/// grows with the size.
const FLIPS: (usize, usize) = (96, 12);
const OTHER_FLIPS: (usize, usize) = (4, 4);

fn element(rng: &mut StdRng) -> E {
    E::new(rng.random(), rng.random(), rng.random())
}

fn write(dir: &Path, name: &str, bytes: &[u8]) {
    std::fs::write(dir.join(name), bytes).expect("write a fixture");
}

/// `claim.bin` and `proof.bin`, after the Rust verifier accepts them.
fn write_opening_proof(dir: &Path, (claim, proof): &(LeanPcsClaim, Vec<u8>)) {
    assert!(verify(claim, proof), "the Rust verifier accepts the opening proof");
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
    LeanPcsClaim::decode(claim).is_some_and(|claim| verify(&claim, proof))
}

/// `cases.txt`: the opening proof, then changes to its claim and to its bytes, each with the Rust's verdict. `flips`
/// counts those that change one byte anywhere in the proof, and those that change one among the scalars.
fn write_cases(dir: &Path, claim: &LeanPcsClaim, proof: &[u8], flips: (usize, usize)) {
    use Edit::{Append, Cut, Insert, Xor};
    let (n, bytes) = (claim.n(), claim.encode());
    let config = config(n).expect("a size of leanPCS");
    // The verifier reads the scalars, nonces and roots from the front, and the openings from the back.
    let front = EXT_BYTES * replay(claim, proof).expect("an accepted opening proof").scalars.len();
    // The root of level 1 follows the fold rounds of level 0, each two scalars and, under a grind, a nonce.
    let sixth_word = EXT_BYTES * config.folds[0] * (2 + usize::from(config.fold_grinding_bits[0] != 0)) + DIGEST_BYTES;
    assert_eq!(proof[sixth_word..sixth_word + 8], [0; 8], "the sixth word of a root");
    // The two cases reach the check they are made for.
    let error = |edit: Edit| {
        let mut proof = proof.to_vec();
        edit.apply(&mut proof);
        verify_with(claim, &config, &proof)
    };
    assert_eq!(error(Insert(front)), Err(VerifierError::ProofNotConsumed));
    assert_eq!(error(Xor(sixth_word, 1)), Err(VerifierError::MerkleRootMismatch));

    let (below, above) = (MIN_VARIABLES - 1, MAX_VARIABLES + 1);
    let variables = |m: usize| Xor(1, (n ^ m) as u8);
    let on_claim = |name: &str, edits: Vec<Edit>| (name.to_string(), edits, vec![]);
    let on_proof = |name: &str, edit: Edit| (name.to_string(), vec![], vec![edit]);
    let mut cases = vec![
        ("the opening proof".to_string(), vec![], vec![]),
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

/// The sizes named by `args`, or else [`DEFAULT_SIZES`].
fn sizes(args: impl Iterator<Item = String>) -> Vec<usize> {
    let named: Vec<usize> = args
        .map(|name| match name.parse() {
            Ok(n) if (MIN_VARIABLES..=MAX_VARIABLES).contains(&n) => n,
            _ => panic!("a size from {MIN_VARIABLES} to {MAX_VARIABLES}: {name}"),
        })
        .collect();
    if named.is_empty() { DEFAULT_SIZES.into() } else { named }
}

/// Writes the opening proof of `2^n` words at a point to `out/<n>/`, with its cases ([`write_cases`]), and returns its
/// claim.
fn export(out: &Path, n: usize, flips: (usize, usize)) -> LeanPcsClaim {
    let mut rng = StdRng::seed_from_u64(SEED + n as u64);
    let words: Vec<u64> = (0..1usize << n).map(|_| rng.random()).collect();
    let point: Vec<E> = (0..n).map(|_| element(&mut rng)).collect();
    let opening_proof = open(commit(words), &point);
    let dir = out.join(n.to_string());
    std::fs::create_dir_all(&dir).unwrap();
    write_opening_proof(&dir, &opening_proof);
    write_cases(&dir, &opening_proof.0, &opening_proof.1, flips);
    opening_proof.0
}

fn main() {
    let mut args = std::env::args().skip(1);
    let out = Path::new(&args.next().expect("an output directory")).to_path_buf();
    let sizes = sizes(args);

    // One size at a time.
    let flips = |index| if index == 0 { FLIPS } else { OTHER_FLIPS };
    let claims: Vec<LeanPcsClaim> = (sizes.iter().enumerate())
        .map(|(index, &n)| export(&out, n, flips(index)))
        .collect();
    let size_lines: String = sizes.iter().map(|n| format!("{n}\n")).collect();
    std::fs::write(out.join("sizes.txt"), size_lines).unwrap();
    // The statement of the first two sizes' claims, or of the only one.
    let listed = &claims[..claims.len().min(2)];
    std::fs::write(out.join("statement.bin"), statement(listed).expect("one or two claims")).unwrap();
    // Copies of the first claim: six end the hashed bytes on a block, and the other count is the most.
    for count in [6, MAX_CLAIMS_PER_STATEMENT] {
        let copies = statement(&vec![claims[0].clone(); count]).expect("a count of claims");
        write(&out, &format!("statement{count}.bin"), &copies);
    }
}
