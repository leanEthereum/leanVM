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

/// The line `guest`, Keccak-256 of the [`ARTIFACT`]'s bytes in hexadecimal: the one guest every prover and verifier of
/// this tree loads. The line `sources` is the hash of what it is compiled from, which `build.rs` reads.
/// `formal/Proofs/lean_vm/scripts/guest-artifact --digest` writes both, and CI checks that they are the tree's.
const DIGEST: &str = include_str!("../../../guests/lean_ethereum.digest");

/// The guest compiled by the back end written in Lean (`formal/Proofs/lean_vm/LeanVM/Compiler`), at the fixed point on
/// its own size: a `placeholders` line (the digest of the [`placeholder_lines`] it was compiled at), then the program in
/// `isa`'s line format, source lines included, which a failure report names.
/// `formal/Proofs/lean_vm/scripts/guest-artifact` writes it, and it is not committed: `build.rs` finds it.
pub(super) const ARTIFACT: &str = include_str!(env!("LEANVM_GUEST_ARTIFACT_PATH"));

/// The aggregation bytecode: the one fixed program every node proves, and whose stacked bytecode every node's
/// bytecode claims are about.
///
/// The recursion placeholders are a function of the inner bytecode's log size, and here the inner bytecode is this
/// one, so the guest is compiled at the size it has: its placeholders are those at its own size.
///
/// # Panics
///
/// If the artefact is not the one of `guests/lean_ethereum.digest`, or this crate's placeholders are not those it was
/// compiled at.
pub fn unified_guest() -> &'static Program {
    static GUEST: LazyLock<Program> =
        LazyLock::new(|| load(ARTIFACT).unwrap_or_else(|e| panic!("{}: {e}", env!("LEANVM_GUEST_ARTIFACT_PATH"))));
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

/// The program of the artefact `text`, once its bytes have the committed digest.
pub(super) fn load(text: &str) -> Result<Program, String> {
    let digest = hex(&hash(text.as_bytes()));
    let committed = DIGEST
        .lines()
        .find_map(|line| line.strip_prefix("guest "))
        .unwrap_or("nothing");
    if digest != committed {
        return Err(format!(
            "not the guest of this tree: its Keccak-256 is {digest}, and `guests/lean_ethereum.digest` says {committed}; \
             after a change to the guest, its compiler or its placeholders, run \
             `formal/Proofs/lean_vm/scripts/guest-artifact --digest`, which writes both"
        ));
    }
    parse(text)
}

/// The program an artefact describes, once its `placeholders` line is this crate's at the program's size.
pub(super) fn parse(text: &str) -> Result<Program, String> {
    let (header, program) = text.split_once('\n').unwrap_or((text, ""));
    let program = Program::__from_text(program)?;
    let kbc = program.prog.len().trailing_zeros() as usize;
    let replacements = placeholder_map(kbc);
    // `DBG_PLACEHOLDERS=path`: dump the baked guest constants, to read alongside
    // a `DBG_PROF_DUMP` profile (the guest's shape is entirely in these).
    if let Ok(path) = std::env::var("DBG_PLACEHOLDERS") {
        std::fs::write(&path, placeholder_lines(&replacements)).expect("write DBG_PLACEHOLDERS");
    }
    let placeholders = hex(&hash(placeholder_lines(&replacements).as_bytes()));
    if header != format!("placeholders {placeholders}") {
        return Err(format!(
            "stale: not compiled at this crate's placeholders at 2^{kbc}; run \
             `formal/Proofs/lean_vm/scripts/guest-artifact --digest`"
        ));
    }
    // `DBG_DISASM=path`: dump the guest's disassembly, to read alongside a
    // `DBG_PROF_DUMP` per-pc profile. Function boundaries lead the dump, so the
    // pc a failed guest check reports can be resolved to a source function
    // without re-deriving the layout by hand.
    if let Ok(path) = std::env::var("DBG_DISASM") {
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
