//! `leanvm-export-lean-pcs <output dir>`: leanPCS's openings, written to the files `cli/LeanPcsDiff.lean` reads
//! (`scripts/export-lean-pcs-rust.sh`, which documents them).

use lean_pcs_prover::{commit, open, zk};
use lean_pcs_verifier::zk::{data_index, hides, point as table_point};
use lean_pcs_verifier::{PcsClaim, verify};
use primitives::field::F64;
use rand::rand_core::{CryptoRng, RngCore};
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::path::Path;
use verifier::E;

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

fn main() {
    let out = Path::new(&std::env::args().nth(1).expect("an output directory")).to_path_buf();
    let mut rng = StdRng::seed_from_u64(0x1ea4_9c5);

    // Plain mode: 2^16 words at the rate exponent 1.
    let plain = out.join("plain");
    std::fs::create_dir_all(&plain).unwrap();
    let words: Vec<F64> = (0..1 << 16).map(|_| F64(rng.random())).collect();
    let point: Vec<E> = (0..16).map(|_| element(&mut rng)).collect();
    write(&plain, "words.bin", &word_bytes(words.iter().map(|w| w.0)));
    write(&plain, "point.bin", &elements_bytes(&point));
    write_opening(&plain, &open(commit(words), &point));

    // Zero-knowledge layout: 2^16 data words in a table of 2^18. The masks are the words the commitments draw, in
    // order: a table of 2^18 per attempt, the last commitment's attempts (the others' were refused at the opening)
    // in `masks.bin`.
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
    let mut table: Vec<u64> = recorder.words[recorder.words.len() - table_len..].to_vec();
    for (j, word) in data.iter().enumerate() {
        table[data_index(18, j)] = word.0;
    }
    write(&zk_dir, "data.bin", &word_bytes(data.iter().map(|w| w.0)));
    write(&zk_dir, "masks.bin", &word_bytes(recorder.words.iter().copied()));
    write(&zk_dir, "table.bin", &word_bytes(table));
    write(&zk_dir, "point.bin", &elements_bytes(&p));
    write(&zk_dir, "table_point.bin", &elements_bytes(&table_point(&p)));
    write_opening(&zk_dir, &opening);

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
