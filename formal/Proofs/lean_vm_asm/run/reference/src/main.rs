//! The cases of `run/check.sh`: leanVM verifier fixtures and altered copies of them, each with what the crate
//! `verifier` says (`vm.rs`).
//!
//! `reference DIR FIXTURES` writes `DIR/<stem>.case` and its files for every case, `DIR/cases.list`, their stems in
//! order, and `DIR/preconditions`, the text `work N` (`native_vm::WORK_WORDS`), for `harness --vm-preconditions`.
//! `FIXTURES` holds one directory per proof with `bytecode.bin`, `public_input.bin` and `proof.bin`.

use std::path::Path;
use std::{env, fs, process};

mod vm;

fn main() {
    let args: Vec<String> = env::args().collect();
    let [_, dir, fixtures] = args.as_slice() else {
        eprintln!("usage: reference DIR FIXTURES");
        process::exit(2);
    };
    let dir = Path::new(dir);
    fs::create_dir_all(dir).unwrap();
    let cases = vm::cases(dir, Path::new(fixtures));
    let list: String = cases.iter().map(|(stem, _)| format!("{stem}\n")).collect();
    fs::write(dir.join("cases.list"), list).unwrap();
    fs::write(dir.join("preconditions"), format!("work {}\n", native_vm::WORK_WORDS)).unwrap();
    let accepted = cases.iter().filter(|(_, expect)| *expect).count();
    println!("{} leanVM cases: {accepted} verify, {} do not", cases.len(), cases.len() - accepted);
}
