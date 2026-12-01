//! `rust-compile`: leanVM's Rust compiler (`crates/zkdsl_compiler`) on the guest and the test programs, writing them in
//! `isa`'s line format (`crates/isa/src/text.rs`), until the compiler's Lean port writes them. Run from `lean_vm`.
//!
//! `rust-compile guest FILE --compiler DIGEST [--check]` reads the guest (`guests/lean_ethereum.py`) and the
//! placeholders `guest-export --placeholders K` wrote (`LeanVM/Guest/Data/Placeholders.txt`), compiles it and writes
//! `FILE`, the repository's `guests/lean_ethereum.compiled`, which `crates/aggregation/src/guest.rs` loads: a
//! `compiler` line, `DIGEST`; an `input` line, Keccak-256 of the digests of the guest's source and of the
//! placeholders' text; an `iv` line, the program's Fiat-Shamir IV; then the program. With `--check` it writes nothing
//! and fails when `FILE` differs. When the program does not have the `2^K` slots its placeholders are computed for,
//! nothing is written or checked, its log size is printed as `log size N` and the exit code is `3`:
//! `scripts/guest-artifact` then exports the placeholders at `N` and runs this again.
//!
//! `rust-compile programs DIR [--check]` writes the programs the Rust tests, the benchmark and the verifiers' fixtures
//! load (`crates/zkdsl/tests/compiled/`), each as `DIR/<name>.txt`: the compiler's test programs
//! (`crates/zkdsl_compiler/tests/programs/`), with the public input and the witness streams their annotations declare
//! as `DIR/<name>.inputs` (a line `public A B`, then a line `witness NAME W…` per entry of a stream, each word the
//! decimal integer its two limbs spell), the programs of the VM's and the prover's tests (`crates/zkdsl/tests/vm/`)
//! and of the compiler's fixes (`crates/zkdsl/tests/fixes/`), and the programs `TEMPLATES` lists at each count of
//! their placeholder. A compilation in `DIR` it does not write is removed, or with `--check` reported.

use isa::Program;
use keccak256::{hash, hash_pair};
use std::collections::BTreeMap;
use std::process::ExitCode;
use zkdsl_compiler::{compile, parse_const, parse_with_replacements};

const USAGE: &str = "usage: rust-compile guest FILE --compiler DIGEST [--check] | programs DIR [--check]";

/// The guest's source, from `lean_vm`.
const GUEST: &str = "../../guests/lean_ethereum.py";

/// The guest's placeholders, as `guest-export --placeholders K` writes them.
const PLACEHOLDERS: &str = "LeanVM/Guest/Data/Placeholders.txt";

/// The compiler's test programs, each with the inputs it declares.
const BASIC: &str = "../../crates/zkdsl_compiler/tests/programs";

/// The programs of the VM's and the prover's tests.
const VM: &str = "../../crates/zkdsl/tests/vm";

/// The programs of the compiler's fixes.
const FIXES: &str = "../../crates/zkdsl/tests/fixes";

/// The programs compiled at each count of a placeholder, `{name}{count}`: the VM's `keccak_steps` at each count its
/// tests take, the verifiers' fixture program at the fixture's step count and at `export-rust.sh`'s chain cases'.
const TEMPLATES: &[(&str, &str, &str, &[u32])] = &[
    ("keccak_steps", "../../crates/zkdsl/tests/vm/keccak_steps.py", "STEPS_PLACEHOLDER", &[0, 1, 3, 512, 513]),
    (
        "chain",
        "../../crates/stable_prover/lean_vm_core/tests/verifiers/chain.py",
        "LOOP_STEPS_PLACEHOLDER",
        &[4, 16, 300, 1000, 5000, 16384],
    ),
];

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

/// The `.py` files of `dir`, sorted, each its name and its path.
fn py_files(dir: &str) -> Vec<(String, String)> {
    let mut files: Vec<(String, String)> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{dir}: {e}"))
        .filter_map(|entry| {
            let name = entry.unwrap().file_name().into_string().unwrap();
            let stem = name.strip_suffix(".py")?.to_string();
            Some((stem, format!("{dir}/{name}")))
        })
        .collect();
    files.sort();
    files
}

/// The `.inputs` text of a program: the public input and the streams its annotations declare (`# public_input: A, B`,
/// and `# witness NAME: W, …` per entry of a stream), the streams in the order they first appear.
fn inputs(path: &str, source: &str) -> String {
    let words = |values: &str| -> Vec<String> {
        let word = |v: &str| {
            let w = parse_const(v).unwrap_or_else(|e| panic!("{path}: `{v}`: {e}"));
            // the decimal integer its two limbs spell, the low limb first
            (w.c0 as u128 | (w.c1 as u128) << 64).to_string()
        };
        values.split(',').map(word).collect()
    };
    let mut public = vec!["0".to_string(); 2];
    let mut streams: Vec<(String, Vec<Vec<String>>)> = Vec::new();
    for line in source.lines().map(str::trim) {
        if let Some(rest) = line.strip_prefix("# public_input:") {
            public = words(rest);
        }
        if let Some(rest) = line.strip_prefix("# witness ") {
            let (name, values) = rest.split_once(':').unwrap_or_else(|| panic!("{path}: `{line}`"));
            let (name, entry) = (name.trim(), words(values));
            match streams.iter_mut().find(|(stream, _)| stream == name) {
                Some((_, entries)) => entries.push(entry),
                None => streams.push((name.to_string(), vec![entry])),
            }
        }
    }
    let mut text = format!("public {}\n", public.join(" "));
    for (name, entries) in &streams {
        for entry in entries {
            text += &format!("witness {name} {}\n", entry.join(" "));
        }
    }
    text
}

/// `source` compiled with the placeholders `replacements`, in the line format.
fn compiled(name: &str, source: &str, replacements: &BTreeMap<String, String>) -> String {
    compile(&parse_with_replacements(source, replacements).unwrap_or_else(|e| panic!("{name}: {e}"))).__to_text()
}

/// The programs of `rust-compile programs`, each its name, its compilation and, for a test program, its inputs.
fn programs() -> Vec<(String, String, Option<String>)> {
    let none = BTreeMap::new();
    let mut out = Vec::new();
    for (name, path) in py_files(BASIC) {
        let source = read(&path);
        out.push((name.clone(), compiled(&name, &source, &none), Some(inputs(&path, &source))));
    }
    for &(stem, path, placeholder, counts) in TEMPLATES {
        let source = read(path);
        for n in counts {
            let name = format!("{stem}{n}");
            let replacements = BTreeMap::from([(placeholder.to_string(), n.to_string())]);
            out.push((name.clone(), compiled(&name, &source, &replacements), None));
        }
    }
    let templated = |path: &String| TEMPLATES.iter().any(|(_, file, ..)| file == path);
    for (name, path) in py_files(VM).into_iter().chain(py_files(FIXES)) {
        if !templated(&path) {
            out.push((name.clone(), compiled(&name, &read(&path), &none), None));
        }
    }
    out
}

/// Writes or checks each program's files in `dir`, and removes or reports the compilations there it does not write.
fn write_all(dir: &str, programs: Vec<(String, String, Option<String>)>, check: bool) -> ExitCode {
    let mut files: BTreeMap<String, String> = BTreeMap::new();
    for (name, text, inputs) in programs {
        files.insert(format!("{name}.txt"), text);
        if let Some(inputs) = inputs {
            files.insert(format!("{name}.inputs"), inputs);
        }
    }
    if !check {
        std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{dir}: {e}"));
    }
    let mut ok = true;
    for entry in std::fs::read_dir(dir).into_iter().flatten() {
        let name = entry.unwrap().file_name().into_string().unwrap();
        if (name.ends_with(".txt") || name.ends_with(".inputs")) && !files.contains_key(&name) {
            if check {
                eprintln!("{dir}/{name} is not written: run `scripts/regen-guest.sh`");
                ok = false;
            } else {
                std::fs::remove_file(format!("{dir}/{name}")).unwrap();
            }
        }
    }
    for (name, text) in &files {
        ok &= write_or_check(&format!("{dir}/{name}"), text, check);
    }
    if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE }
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
        ["programs", dir] => write_all(dir, programs(), false),
        ["programs", dir, "--check"] => write_all(dir, programs(), true),
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}
