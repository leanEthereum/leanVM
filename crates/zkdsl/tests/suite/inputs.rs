//! The compiler's test programs (`formal/Proofs/lean_vm/tests/LeanVMTests/Programs/Basic.lean`) as the Lean back end
//! compiled them: `tests/compiled/<name>.txt`, and beside it `tests/compiled/<name>.inputs`, the public input the
//! program publishes and the witness streams its hints read, both written by `lake exe guest-backend export
//! programs`. Every program is proven and verified on them.
//!
//! An inputs file is a line `public A B`, then one line `witness NAME W…` per entry of a stream, in the order the
//! program's hints pop them; each word the decimal integer its three 64-bit limbs spell, the low limb first.

use std::fs;

use isa::Program;
use lean_vm_core::cpu::{prove, verify};
use primitives::field::F192;

/// Named prover streams, each a list of entries.
pub(crate) type Streams = Vec<(String, Vec<Vec<F192>>)>;

/// A word from the decimal integer of its limbs, below `2^192`.
fn word(s: &str) -> F192 {
    let mut limbs = [0u64; 3];
    for d in s.bytes() {
        assert!(d.is_ascii_digit(), "bad word `{s}`");
        let mut carry = u128::from(d - b'0');
        for limb in &mut limbs {
            let v = u128::from(*limb) * 10 + carry;
            *limb = v as u64;
            carry = v >> 64;
        }
        assert_eq!(carry, 0, "word `{s}` past 2^192");
    }
    F192::new(limbs[0], limbs[1], limbs[2])
}

/// The public input and the streams of an inputs file.
pub(crate) fn parse_inputs(text: &str) -> ([F192; 2], Streams) {
    let mut public = [F192::ZERO; 2];
    let mut streams: Streams = Vec::new();
    for line in text.lines() {
        let mut parts = line.split_whitespace();
        match parts.next() {
            Some("public") => {
                let words: Vec<F192> = parts.map(word).collect();
                public = words
                    .try_into()
                    .unwrap_or_else(|w: Vec<F192>| panic!("`public` needs two words, got {}", w.len()));
            }
            Some("witness") => {
                let name = parts.next().expect("`witness` needs a stream name").to_string();
                let entry = parts.map(word).collect();
                match streams.iter_mut().find(|(stream, _)| *stream == name) {
                    Some((_, entries)) => entries.push(entry),
                    None => streams.push((name, vec![entry])),
                }
            }
            Some(other) => panic!("unknown inputs line `{other}`"),
            None => {}
        }
    }
    (public, streams)
}

/// The test program `name` as the Lean back end compiled it, its witness streams and its public input.
pub(crate) fn lean_compiled(name: &str) -> (Program, Streams, [F192; 2]) {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/compiled");
    let read = |ext: &str| {
        fs::read_to_string(format!("{dir}/{name}.{ext}"))
            .unwrap_or_else(|e| panic!("{name}.{ext}: {e}: run `lake exe guest-backend export programs`"))
    };
    let program = Program::__from_text(&read("txt")).unwrap_or_else(|e| panic!("{name}: {e}"));
    let (public, streams) = parse_inputs(&read("inputs"));
    (program, streams, public)
}

/// A word's three limbs, the high one included.
#[test]
fn a_word_spells_three_limbs() {
    assert_eq!(word("0"), F192::ZERO);
    assert_eq!(word("36893488147419103233"), F192::new(1, 2, 0));
    assert_eq!(
        word("6277101735386680763835789423207666416102355444464034512895"),
        F192::new(u64::MAX, u64::MAX, u64::MAX)
    );
}

/// Every test program proves and verifies on the inputs it declares.
#[test]
fn every_test_program_proves() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/compiled");
    let mut names: Vec<String> = fs::read_dir(dir)
        .expect("tests/compiled")
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "inputs"))
        .map(|p| p.file_stem().unwrap().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_eq!(names.len(), 14, "the number of test programs");
    for name in names {
        let (program, streams, want) = lean_compiled(&name);
        let (proof, _) = prove(&program, &streams, want, lean_vm_core::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &want, &proof).unwrap_or_else(|e| panic!("{name}: verify: {e:?}"));
    }
}
