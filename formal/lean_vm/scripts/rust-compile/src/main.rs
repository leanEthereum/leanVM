//! `rust-compile`: leanVM's Rust compiler (`crates/zkdsl_compiler`) on the guest, writing it in `isa`'s line format
//! (`crates/isa/src/text.rs`), until the compiler's Lean port writes it. Run from `lean_vm`.
//!
//! `rust-compile guest FILE --compiler DIGEST [--check]` reads the guest (`guests/lean_ethereum.py`) and the
//! placeholders `guest-export --placeholders K` wrote (`LeanVM/Guest/Data/Placeholders.txt`), compiles it and writes
//! `FILE`, the repository's `guests/lean_ethereum.compiled`, which `crates/aggregation/src/guest.rs` loads: a
//! `compiler` line, `DIGEST`; an `input` line, Keccak-256 of the digests of the guest's source and of the
//! placeholders' text; an `iv` line, the program's Fiat-Shamir IV; then the program. With `--check` it writes nothing
//! and fails when `FILE` differs. When the program does not have the `2^K` slots its placeholders are computed for,
//! nothing is written or checked, its log size is printed as `log size N` and the exit code is `3`:
//! `scripts/guest-artifact` then exports the placeholders at `N` and runs this again.

use isa::Program;
use keccak256::{hash, hash_pair};
use std::collections::BTreeMap;
use std::process::ExitCode;
use zkdsl_compiler::{compile, parse_with_replacements};

const USAGE: &str = "usage: rust-compile guest FILE --compiler DIGEST [--check]";

/// The guest's source, from `lean_vm`.
const GUEST: &str = "../../guests/lean_ethereum.py";

/// The guest's placeholders, as `guest-export --placeholders K` writes them.
const PLACEHOLDERS: &str = "LeanVM/Guest/Data/Placeholders.txt";

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The log size the placeholders are computed for, their text (a line `NAME = value` each, after the log size's) and
/// the substitutions it lists.
fn placeholders() -> (u32, String, BTreeMap<String, String>) {
    let text = read(PLACEHOLDERS);
    let (kbc, lines) = text.split_once('\n').unwrap_or_else(|| panic!("{PLACEHOLDERS}: no log size line"));
    let replacements = lines
        .lines()
        .map(|line| {
            let (name, value) = line
                .split_once(" = ")
                .unwrap_or_else(|| panic!("{PLACEHOLDERS}: `{line}` is no `NAME = value`"));
            (name.to_string(), value.to_string())
        })
        .collect();
    let kbc = kbc.parse().unwrap_or_else(|_| panic!("{PLACEHOLDERS}: `{kbc}` is no log size"));
    (kbc, lines.to_string(), replacements)
}

/// Writes `text` to `path`, or with `check` reports whether `path` holds it already: whether it is current.
fn write_or_check(path: &str, text: &str, check: bool) -> bool {
    let current = std::fs::read_to_string(path).is_ok_and(|t| t == text);
    if check && !current {
        eprintln!("{path} is stale: run `scripts/regen-guest.sh`");
    }
    // Unchanged, it is not written again: a build that watches it (`crates/aggregation/build.rs`) reruns only on a change.
    if !check && !current {
        std::fs::write(path, text).unwrap_or_else(|e| panic!("{path}: {e}"));
    }
    !check || current
}

fn guest(file: &str, compiler: &str, check: bool) -> ExitCode {
    let source = read(GUEST);
    let (kbc, placeholders, replacements) = placeholders();
    let ast = parse_with_replacements(&source, &replacements).unwrap_or_else(|e| panic!("{GUEST}: {e}"));
    let compiled = compile(&ast);
    let log = compiled.prog.len().trailing_zeros();
    if log != kbc {
        println!("log size {log}");
        eprintln!(
            "not at the fixed point: compiled with the placeholders at 2^{kbc}, the guest has 2^{log} slots; export \
             the placeholders at {log} (`scripts/guest-artifact` does)"
        );
        return ExitCode::from(3);
    }
    let input = hex(&hash_pair(&hash(source.as_bytes()), &hash(placeholders.as_bytes())));
    let text = compiled.__to_text();
    let (code, functions) = (compiled.code_len(), compiled.fn_ranges.len());
    let iv = hex(&Program::from(compiled).bytecode().fiat_shamir_iv());
    if !write_or_check(file, &format!("compiler {compiler}\ninput {input}\niv {iv}\n{text}"), check) {
        return ExitCode::FAILURE;
    }
    println!("{file}: {code} instructions in {functions} functions, size 2^{log}");
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args[..] {
        ["guest", file, "--compiler", compiler] => guest(file, compiler, false),
        ["guest", file, "--compiler", compiler, "--check"] => guest(file, compiler, true),
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}
