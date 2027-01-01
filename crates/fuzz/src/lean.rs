//! Cases for the Lean reference (`formal/`): while armed, every run the `isa` group checks and every proof a target
//! verifies is written out in the files `formal/Proofs/lean_vm`'s executables read, with the Rust's outcome beside
//! it, for `fuzz/lean-diff.py` to run the Lean executor, verifier and prover on in batches and compare.
//!
//! Under the output directory:
//!
//! - `programs/<iv>.bin`: a program's stacked bytecode, little-endian words, named by its Fiat-Shamir IV;
//! - `exec/<n>/`: a run: `bytecode.bin`, `public_input.bin`, `advice.txt` (`CompiledProgram::export_hints`), and
//!   `rust.txt`, the Rust executor's outcome (`ok <log cells> <cycles>`, `unconstrained <log cells> <cycles>
//!   <cells>` or `fault <kind> <pc>`). A run that succeeds also has `memory.bin` and `trace.txt` (what `leanvm-execute` and
//!   `leanvm-prove` read), and, once proved, `proof.bin` at the rate `trace.txt` names; a run that fails has an empty
//!   memory and a trace of zeros, so that `leanvm-execute` reports its own outcome;
//! - `verify.tsv`: a line per distinct proof verified, `<bytecode>\t<public input>\t<proof>\t<verdict>\t<context>`,
//!   the verdict `accept` or `reject <VerifierError>`, the proof in `proofs/`.

use isa::Program;
use primitives::field::F192;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

/// The most cells of a run's memory written out: `leanvm-execute` compares every one.
pub const MAX_LOG_CELLS: u32 = 20;
/// The longest proof written out.
pub const MAX_PROOF_BYTES: usize = 8 << 20;

struct Sink {
    dir: PathBuf,
    programs: HashMap<[u8; 32], PathBuf>,
    seen: HashSet<[u8; 32]>,
    runs: usize,
    proofs: usize,
    max_proofs: usize,
    context: String,
}

static SINK: Mutex<Option<Sink>> = Mutex::new(None);

fn with(f: impl FnOnce(&mut Sink)) {
    if let Ok(mut guard) = SINK.lock()
        && let Some(sink) = guard.as_mut()
    {
        f(sink)
    }
}

/// Write every case from now on under `dir`, at most `max_proofs` proofs.
pub fn arm(dir: &Path, max_proofs: usize) {
    for sub in ["programs", "exec", "proofs"] {
        std::fs::create_dir_all(dir.join(sub)).expect("create the export directory");
    }
    *SINK.lock().unwrap() = Some(Sink {
        dir: dir.to_path_buf(),
        programs: HashMap::new(),
        seen: HashSet::new(),
        runs: 0,
        proofs: 0,
        max_proofs,
        context: String::new(),
    });
}

/// Whether [`arm`] was called.
pub fn armed() -> bool {
    SINK.lock().is_ok_and(|s| s.is_some())
}

/// The runs and proofs written so far.
pub fn counts() -> (usize, usize) {
    let mut out = (0, 0);
    with(|s| out = (s.runs, s.proofs));
    out
}

/// What the next cases are, for `verify.tsv`.
pub fn set_context(context: &str) {
    with(|s| s.context = context.replace(['\t', '\n'], " "));
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0; 32];
    keccak256::shake256(parts, &mut out);
    out
}

fn program_file(sink: &mut Sink, program: &Program) -> PathBuf {
    let iv = program.bytecode().fiat_shamir_iv();
    if let Some(path) = sink.programs.get(&iv) {
        return path.clone();
    }
    let path = sink.dir.join("programs").join(format!("{}.bin", hex(&iv)));
    let words: Vec<u8> = program
        .stacked_bytecode()
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    std::fs::write(&path, words).expect("write a program");
    sink.programs.insert(iv, path.clone());
    path
}

/// Make `program`'s bytecode known, so that a proof of it verified by its [`verifier::Bytecode`] alone is written.
pub fn register(program: &Program) {
    with(|s| {
        program_file(s, program);
    });
}

/// A proof `verify_execution` judged, the program known by its IV; one not [`register`]ed is left out.
pub fn verified(
    bytecode: &verifier::Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
    verdict: Result<(), verifier::VerifierError>,
) {
    with(|s| {
        let Some(program) = s.programs.get(&bytecode.fiat_shamir_iv()).cloned() else {
            return;
        };
        if proof.len() > MAX_PROOF_BYTES || s.proofs >= s.max_proofs {
            return;
        }
        let key = digest(&[&bytecode.fiat_shamir_iv(), public_input, proof]);
        if !s.seen.insert(key) {
            return;
        }
        let name = hex(&key[..12]);
        let input = s.dir.join("proofs").join(format!("{name}.pi"));
        let path = s.dir.join("proofs").join(format!("{name}.bin"));
        std::fs::write(&input, public_input).expect("write a public input");
        std::fs::write(&path, proof).expect("write a proof");
        let verdict = verdict.map_or_else(|e| format!("reject {e:?}"), |()| "accept".into());
        let line = format!(
            "{}\t{}\t{}\t{verdict}\t{}\n",
            program.display(),
            input.display(),
            path.display(),
            s.context
        );
        let file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(s.dir.join("verify.tsv"));
        file.and_then(|mut f| f.write_all(line.as_bytes()))
            .expect("append to verify.tsv");
        s.proofs += 1;
    });
}

/// A run of `program` the `isa` group checked, and its honest proof if it made one.
pub fn ran(
    program: &Program,
    witness: &crate::honest::Witness,
    public_input: [F192; 2],
    run: &Result<lean_vm_core::cpu::Execution, lean_vm_core::cpu::ExecError>,
    proof: Option<(&[u8], usize)>,
) {
    use lean_vm_core::cpu::{public_input_bytes, to_scalar};
    // The statement's public input is two 128-bit halves.
    if public_input.iter().any(|h| h.c2 != 0) {
        return;
    }
    if let Ok(exec) = run
        && exec.mem.len().trailing_zeros() > MAX_LOG_CELLS
    {
        return;
    }
    with(|s| {
        let dir = s.dir.join("exec").join(s.runs.to_string());
        std::fs::create_dir_all(&dir).expect("create a run's directory");
        let bytecode = program_file(s, program);
        std::fs::copy(&bytecode, dir.join("bytecode.bin")).expect("copy the bytecode");
        std::fs::write(dir.join("public_input.bin"), public_input_bytes(&public_input)).expect("write");
        let scalar_witness: Vec<(String, Vec<Vec<verifier::E>>)> = witness
            .iter()
            .map(|(name, entries)| {
                (
                    name.clone(),
                    entries.iter().map(|e| e.iter().map(to_scalar).collect()).collect(),
                )
            })
            .collect();
        std::fs::write(dir.join("advice.txt"), program.export_hints(&scalar_witness)).expect("write");
        let (rust, memory, trace) = match run {
            Ok(exec) => {
                let log = exec.mem.len().trailing_zeros();
                let memory: Vec<u8> = (0..exec.mem.len())
                    .map(|i| exec.mem.word(i))
                    .flat_map(|w| [w.c0, w.c1, w.c2])
                    .flat_map(u64::to_le_bytes)
                    .collect();
                let rate = proof.map_or(1, |(_, r)| r);
                let outcome = if exec.unconstrained_reads.is_empty() {
                    format!("ok {log} {}", exec.cycles)
                } else {
                    format!("unconstrained {log} {} {:?}", exec.cycles, exec.unconstrained_reads)
                };
                (outcome, memory, format!("{log} {} {rate}", exec.cycles))
            }
            Err(e) => (
                format!("fault {} {} {:?}", crate::honest::fault_kind(&e.fault), e.pc, e.fault),
                Vec::new(),
                "0 0 0".into(),
            ),
        };
        std::fs::write(dir.join("memory.bin"), memory).expect("write");
        std::fs::write(dir.join("trace.txt"), trace + "\n").expect("write");
        if let Some((bytes, _)) = proof {
            std::fs::write(dir.join("proof.bin"), bytes).expect("write");
        }
        std::fs::write(dir.join("rust.txt"), format!("{rust}\t{}\n", s.context)).expect("write");
        s.runs += 1;
    });
}
