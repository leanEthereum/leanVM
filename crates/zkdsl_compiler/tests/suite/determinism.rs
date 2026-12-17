//! One source compiles to one program, always, and the same program it compiled
//! to yesterday.
//!
//! The bytecode digest leads the Fiat--Shamir transcript, so two builds of one
//! source that disagree are two incompatible proof systems, and the symptom is a
//! proof that stops verifying rather than a crash.
//!
//! Two different properties, and only the first is about determinism:
//!
//! * *Within a process*, compiling twice is a real perturbation rather than a
//!   repeat, since `RandomState` bumps its seed once per map, so the second
//!   compilation hashes with different keys than the first.
//! * *Across commits*, `GOLDEN` is a SNAPSHOT of the compiler's output. It does
//!   not prove determinism (nothing iterating a hash container reaches the
//!   bytecode today, and deliberately reversing the branch-output order at a join
//!   moves no digest). It earns its place a different way: a codegen change that
//!   was not intended shows up here and nowhere else, and every entry that moved
//!   this far was a change someone then had to justify.
//!
//! So a moved digest is a question, not a chore: update `GOLDEN` in the same
//! commit and say in the message which change moved it.

use std::collections::BTreeMap;
use std::fs;

use crate::common::compile;
use isa::Program;
use zkdsl_compiler::parse;

/// `tests/programs/<name>.py` against the digest of the bytecode it compiles to.
/// The list is closed: a new program must be added here, so one cannot be added
/// without a digest.
#[rustfmt::skip]
const GOLDEN: &[(&str, &str)] = &[
    ("conditionals", "29e445347e9b626f70d8a6697098fd4b4c185df75382cebb7477d281c911f935"),
    ("const_params", "422f785a67eef6347fafaefb01e20449b731fd7033795a4ff485e5891cf2914f"),
    ("fibonacci", "d10f65f1881539f1db2ca6c4724d18cfd3c68d67eb656049cd2051ee6b15a0fe"),
    ("hash_heap_chain", "eeff54b682eefad877dbff4457dbce3a152baca6e80668de9e9a4d00ba4525b2"),
    ("hash_slices", "ea901be1adc9ddb5d918733a3a499dda06af9d885cac4a995ed54ade4729b3fe"),
    ("heapbuf_dyn", "2b2077e61104e3a0bd669617dc0bb5101aceefb6287126091917421ddc4741c4"),
    ("hint", "d2ca9d1ee27f10d2906f1a80c45874ab9607f32c556176dd986b8765f324a284"),
    ("identities", "25f406bb603e5c11e10d00e4c2823644e19d13908629563168922c2c635c4b05"),
    ("inline", "45e97139ff9796ee34db4fb4724568870acbf230c7934b7c258ee539a4f93db3"),
    ("loop_scopes", "56362921d21a83ec688d05428c1f3bf853926e6d3dd680781ffd20be2df6480e"),
    ("match", "4026b196b867f7a084f7312f1dde1779cfcf1e92406491e82ec4dc9496f010a9"),
    ("match_arms", "1b75ea7001db3f0f9d94fba27f565e5bef46676d82cca731da4637704957f1b1"),
    ("match_builtin", "52621b7e166266e5135a75bcdce3b2739ec76ab38385e0ddf611b825252e4b5d"),
    ("nested", "454e950ceed32797e93ef15d548dc91a7e3058b5346ed5a78ea8da9562464801"),
    ("range_wide", "45c33bc00cd6fae8b26bbbfbdf75db4b75df2ecfbac67a47ba723e90b9b77f0a"),
    ("runtime_loop", "efcbaea035850310b47c887071e475c366ad6dce3c016d0b62a8fb04f840b715"),
    ("scoping", "aa4497940fbd08fac861fe706dce4c47ed3f96fbabb9fa5a959be8c7438720f0"),
    ("unroll", "2bbd6372777b4b4ffb7b24e85e8c62cf829f3e20d970e2f69279e377bdef419c"),
    ("wots_walk", "686dc86e13969186db1d7f65e6b9bac27dc685841b6ff55062abd0aacd331f31"),
    ("zero_power", "b9ae57ac63b78e65269cb1472e3f741fdc29eacf465e6ee2ee6ee8a0077a802c"),
];

fn digest(p: &Program) -> String {
    primitives::hash::hash(format!("{:?}", p.prog).as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// Every program in `tests/programs/`, compiled twice.
#[test]
fn bytecode_is_reproducible() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs");
    let mut paths: Vec<_> = fs::read_dir(dir)
        .expect("tests/programs")
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "py"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no .py programs found");

    let mut actual: Vec<(String, String)> = Vec::new();
    for path in &paths {
        let name = path.file_stem().expect("file stem").to_string_lossy().into_owned();
        let src = fs::read_to_string(path).unwrap_or_else(|e| panic!("{name}: read: {e}"));
        let one = compile(&parse(&src).unwrap_or_else(|e| panic!("{name}: parse: {e}")));
        let two = compile(&parse(&src).unwrap_or_else(|e| panic!("{name}: parse: {e}")));
        assert_eq!(
            digest(&one),
            digest(&two),
            "{name}: two compilations of one source produced different bytecode, \
             so the compiler is reading a hash seed"
        );
        actual.push((name, digest(&one)));
    }

    let want: BTreeMap<&str, &str> = GOLDEN.iter().copied().collect();
    let moved: Vec<&str> = actual
        .iter()
        .filter(|(n, d)| want.get(n.as_str()) != Some(&d.as_str()))
        .map(|(n, _)| n.as_str())
        .collect();
    let dropped: Vec<&str> = want
        .keys()
        .copied()
        .filter(|n| !actual.iter().any(|(a, _)| a == n))
        .collect();
    assert!(
        dropped.is_empty(),
        "GOLDEN names a program that no longer exists: {dropped:?}"
    );
    if !moved.is_empty() {
        let table: String = actual
            .iter()
            .map(|(n, d)| format!("    (\"{n}\", \"{d}\"),\n"))
            .collect();
        panic!("bytecode changed for {moved:?}\n\nif that was intended, GOLDEN is now:\n{table}");
    }
}
