//! The compiler's test programs, with their annotated public input and witness.

use crate::recipe::Witness;
use verifier::E;

macro_rules! programs {
    ($($name:literal),*) => {
        /// `(name, source)`, in name order.
        pub const PROGRAMS: &[(&str, &str)] = &[$(
            ($name, include_str!(concat!("../../../../crates/zkdsl_compiler/tests/programs/", $name, ".py"))),
        )*];
    };
}

programs!(
    "conditionals",
    "const_params",
    "fibonacci",
    "hash_heap_chain",
    "hash_slices",
    "heapbuf_dyn",
    "hint",
    "identities",
    "inline",
    "loop_scopes",
    "match",
    "match_arms",
    "nested",
    "runtime_loop",
    "scoping",
    "unroll",
    "wots_walk"
);

/// The index of the program `name`.
pub fn index_of(name: &str) -> u8 {
    PROGRAMS
        .iter()
        .position(|(n, _)| *n == name)
        .expect("a bundled program") as u8
}

/// Program `index % count`: its source, its witness (`# witness <name>: v, ...`, one line an entry) and its public
/// input (`# public_input: a, b`, zeros without one).
pub fn program(index: u8) -> (&'static str, Witness, [E; 2]) {
    let src = PROGRAMS[usize::from(index) % PROGRAMS.len()].1;
    let constants = |values: &str| -> Vec<E> {
        values
            .split(',')
            .map(|v| zkdsl_compiler::parse_const(v).expect("an annotated constant"))
            .collect()
    };
    let annotation = |tag: &'static str| src.lines().filter_map(move |line| line.trim().strip_prefix(tag));
    let public_input = annotation("# public_input:")
        .next()
        .map_or([E::ZERO; 2], |v| constants(v).try_into().expect("two public inputs"));
    let mut witness: Witness = Vec::new();
    for (name, values) in annotation("# witness ").map(|rest| rest.split_once(':').expect("`name: values`")) {
        match witness.iter_mut().find(|(stream, _)| stream == name.trim()) {
            Some((_, entries)) => entries.push(constants(values)),
            None => witness.push((name.trim().to_string(), vec![constants(values)])),
        }
    }
    (src, witness, public_input)
}
