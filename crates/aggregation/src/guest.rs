//! The guest's compiled bytecode, checked against what it was compiled from, and what every prover and verifier
//! derives from it once.

use super::placeholders::placeholder_map;
use fiat_shamir_prover::merkle::hash_to_scalars;
use isa::Program;
use keccak256::hash;
use primitives::field::F192;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::sync::LazyLock;

/// The guest compiled by the back end written in Lean (`formal/Proofs/lean_vm/LeanVM/Compiler`), at the fixed point on
/// its own size: a `placeholders` line (the digest of the [`placeholder_lines`] it was compiled at), then the program in
/// `isa`'s line format, source lines included, which a failure report names.
/// `formal/Proofs/lean_vm/scripts/compile-guest` writes it, and it is not committed: `build.rs` finds it and
/// embeds the bytes that have the hash committed in `guest/digests.txt`.
pub(super) const COMPILED_GUEST: &str = include_str!(env!("LEANVM_COMPILED_GUEST_PATH"));

/// The aggregation bytecode: the one fixed program every node proves, and whose stacked bytecode every node's
/// bytecode claims are about.
///
/// The recursion placeholders are a function of the inner bytecode's log size, and here the inner bytecode is this
/// one, so the guest is compiled at the size it has: its placeholders are those at its own size.
///
/// # Panics
///
/// If this crate's placeholders are not those the guest was compiled at.
pub fn unified_guest() -> &'static Program {
    static GUEST: LazyLock<Program> = LazyLock::new(|| {
        parse(COMPILED_GUEST).unwrap_or_else(|e| panic!("{}: {e}", env!("LEANVM_COMPILED_GUEST_PATH")))
    });
    &GUEST
}

/// The guest's Fiat-Shamir IV as the two words a statement carries it in.
pub(super) fn fiat_shamir_iv_scalars() -> [F192; 2] {
    hash_to_scalars(&unified_guest().bytecode().fiat_shamir_iv())
}

/// The placeholders, a line `NAME = value` each.
pub(super) fn placeholder_lines(replacements: &BTreeMap<String, String>) -> String {
    replacements.iter().map(|(k, v)| format!("{k} = {v}\n")).collect()
}

pub(super) fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}

/// The program a compiled guest describes, once its `placeholders` line is this crate's at the program's size.
pub(super) fn parse(text: &str) -> Result<Program, String> {
    let (header, program) = text.split_once('\n').unwrap_or((text, ""));
    let program = Program::__from_text(program)?;
    let kbc = program.prog.len().trailing_zeros() as usize;
    let replacements = placeholder_map(kbc);
    // `DBG_PLACEHOLDERS=path`, with the `dbg-env` feature: dump the baked guest constants, to read alongside
    // a `DBG_PROF_DUMP` profile (the guest's shape is entirely in these).
    if let Some(path) = dbg_env("DBG_PLACEHOLDERS") {
        std::fs::write(&path, placeholder_lines(&replacements)).expect("write DBG_PLACEHOLDERS");
    }
    let placeholders = hex(&hash(placeholder_lines(&replacements).as_bytes()));
    if header != format!("placeholders {placeholders}") {
        return Err(format!(
            "stale: not compiled at this crate's placeholders at 2^{kbc}; run \
             `formal/Proofs/lean_vm/scripts/compile-guest --digest`"
        ));
    }
    // `DBG_DISASM=path`, with the `dbg-env` feature: dump the guest's disassembly, to read alongside a
    // `DBG_PROF_DUMP` per-pc profile. Function boundaries lead the dump, so the
    // pc a failed guest check reports can be resolved to a source function
    // without re-deriving the layout by hand.
    if let Some(path) = dbg_env("DBG_DISASM") {
        let mut ranges: Vec<_> = program.fn_ranges.iter().collect();
        ranges.sort_by_key(|(_, entry, _)| *entry);
        let mut dump = String::new();
        for (name, entry, len) in ranges {
            dump += &format!("# fn {entry:>7}..{:<7} {name}\n", entry + len);
        }
        dump += &isa::disassemble(&program.prog);
        std::fs::write(&path, dump).expect("write DBG_DISASM");
    }
    Ok(program)
}

/// A `DBG_*` environment variable, read only with the `dbg-env` feature, which no shipped build enables.
fn dbg_env(name: &str) -> Option<String> {
    cfg!(feature = "dbg-env").then(|| std::env::var(name).ok()).flatten()
}
