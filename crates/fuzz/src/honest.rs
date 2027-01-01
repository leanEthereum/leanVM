//! The honest prover's oracle, which every target that runs a program goes through: a valid run within the caps must
//! prove in the tier this process runs, verify, and prove to the same bytes in every other tier this build runs here.
//! And the honest fixtures the soundness targets attack: the Lean back end's compiled test programs.

use crate::{Ctx, Finding, Severity, Source, catch};
use dispatch::TieredProver;
use isa::{Program, Stats};
use lean_vm_core::cpu::{Execution, Fault, to_scalar};
use primitives::field::F192;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

/// A program's witness streams: each name with its entries, in the order the hints pop them.
pub type Witness = Vec<(String, Vec<Vec<F192>>)>;

/// Runs whose memory image is past `2^PROVE_MAX_LOG_MEM` cells are executed but not proven, so a case stays seconds.
pub const PROVE_MAX_LOG_MEM: usize = 20;
/// Runs past this many cycles are executed but not proven.
pub const PROVE_MAX_CYCLES: usize = 1 << 18;
/// How long one prove of a run within the caps may take before it is a liveness finding.
pub const PROVE_BUDGET: Duration = Duration::from_secs(120);

/// An honest proof [`prove_honest`] made, and what it proved.
pub struct Proven {
    pub proof: Vec<u8>,
    pub log_inv_rate: usize,
    pub stats: Stats,
}

/// [`TieredProver::prove`] in the current tier.
pub fn prove(
    program: &Program,
    witness: &Witness,
    public_input: [F192; 2],
    log_inv_rate: usize,
) -> Result<(Vec<u8>, Stats), String> {
    let witness: Vec<(String, Vec<Vec<verifier::E>>)> = witness
        .iter()
        .map(|(name, entries)| {
            let entries = entries.iter().map(|entry| entry.iter().map(to_scalar).collect());
            (name.clone(), entries.collect())
        })
        .collect();
    TieredProver::prove(program, &witness, public_input.map(|x| to_scalar(&x)), log_inv_rate)
}

/// The `verifier` crate's verdict on `proof` of `program` on `public_input`, its error as `{:?}`. A public input with
/// a top limb set has no statement bytes, so it is rejected.
pub fn verify(program: &Program, public_input: [F192; 2], proof: &[u8]) -> Result<(), String> {
    if public_input.iter().any(|half| half.c2 != 0) {
        return Err("a public input half past 128 bits".into());
    }
    if crate::lean::armed() {
        let bytes = lean_vm_core::cpu::public_input_bytes(&public_input);
        let verdict = catch(|| verifier::verify_execution(program.bytecode(), &bytes, proof).map(|_| ()));
        if let Ok(verdict) = verdict {
            crate::lean::register(program);
            crate::lean::verified(program.bytecode(), &bytes, proof, verdict);
        }
    }
    lean_vm_core::cpu::verify(program, &public_input, proof)
        .map(|_| ())
        .map_err(|e| format!("{e:?}"))
}

/// Run `program`, a panic of the executor a finding.
pub fn execute(
    program: &Program,
    witness: &Witness,
    public_input: [F192; 2],
) -> Result<Result<Execution, lean_vm_core::cpu::ExecError>, Finding> {
    catch(|| lean_vm_core::cpu::execute(program, witness, public_input)).map_err(|f| f.in_context("execute"))
}

/// The program of `prog` with `hints` and a main frame of `main_frame` cells.
pub fn program(prog: Vec<isa::Op>, hints: std::collections::HashMap<u32, Vec<isa::RHint>>, main_frame: u32) -> Program {
    try_program(prog, hints, main_frame).expect("a program")
}

/// [`program`], or why `isa::Program::new` refuses it.
pub fn try_program(
    prog: Vec<isa::Op>,
    hints: std::collections::HashMap<u32, Vec<isa::RHint>>,
    main_frame: u32,
) -> Result<Program, isa::ProgramError> {
    Program::new(isa::CompiledProgram {
        prog,
        hints,
        main_frame,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
        src_files: Vec::new(),
    })
    .inspect(crate::lean::register)
}

/// A short name for a fault, for notes and keys.
pub fn fault_kind(fault: &Fault) -> &'static str {
    match fault {
        Fault::Conflict { .. } => "Conflict",
        Fault::WildPointer { .. } => "WildPointer",
        Fault::NotInK { .. } => "NotInK",
        Fault::NotAGPower { .. } => "NotAGPower",
        Fault::BackSolveThroughZero => "BackSolveThroughZero",
        Fault::Witness(_) => "Witness",
        Fault::OutOfMemory => "OutOfMemory",
        Fault::HaltOutsideMain { .. } => "HaltOutsideMain",
        Fault::StepLimit => "StepLimit",
        Fault::KeccakInput { .. } => "KeccakInput",
    }
}

/// Given `exec`, the run of `program`: if it is valid and within the caps, prove it at a drawn rate and verify the
/// proof. A High finding when the prover refuses, panics or runs past [`PROVE_BUDGET`] on such a run, or the verifier
/// rejects its proof. Now and then (always at depth 2) it proves again in another tier this build runs here, in
/// low-memory mode or keeping no codeword, and the bytes must be equal; and records the proof's digest for
/// [`same_everywhere`]. `None` when there is nothing to prove: the run reads unwritten cells or is past the caps.
pub fn prove_honest(
    src: &mut Source,
    ctx: &Ctx,
    program: &Program,
    witness: &Witness,
    public_input: [F192; 2],
    exec: &Execution,
) -> Result<Option<Proven>, Finding> {
    if !exec.unconstrained_reads.is_empty() {
        ctx.note("run reads unwritten cells");
        return Ok(None);
    }
    if exec.mem.len() > 1 << PROVE_MAX_LOG_MEM || exec.cycles > PROVE_MAX_CYCLES {
        ctx.note("run past the proving caps");
        return Ok(None);
    }
    if public_input.iter().any(|half| half.c2 != 0) {
        ctx.note("public input past 128 bits");
        return Ok(None);
    }
    let log_inv_rate = src.log_inv_rate();
    let detail = |extra: &str| {
        format!(
            "{extra}\nrate {log_inv_rate}, {} instructions, public input {public_input:?}, {}",
            program.prog.len(),
            crate::pick::case_env()
        )
    };
    let start = Instant::now();
    let (proof, stats) = match catch(|| prove(program, witness, public_input, log_inv_rate)) {
        Ok(Ok(proved)) => proved,
        Ok(Err(e)) => {
            return Err(Finding::high(
                format!(
                    "liveness: prove refuses a valid run: {}",
                    crate::findings::normalize(&e)
                ),
                detail(&e),
            ));
        }
        Err(f) => {
            return Err(f
                .in_context("liveness: prove panics on a valid run")
                .with_severity(Severity::High));
        }
    };
    let elapsed = start.elapsed();
    if elapsed > PROVE_BUDGET {
        return Err(Finding::high(
            format!(
                "liveness: prove of a run within the caps over {}s",
                PROVE_BUDGET.as_secs()
            ),
            detail(&format!("took {elapsed:?}, stats {stats:?}")),
        ));
    }
    match catch(|| verify(program, public_input, &proof)) {
        Ok(Ok(())) => {}
        Ok(Err(e)) => {
            return Err(Finding::high(
                format!("completeness: honest proof rejected: {e}"),
                detail(&e),
            ));
        }
        Err(f) => {
            return Err(f
                .in_context("completeness: verify panics on an honest proof")
                .with_severity(Severity::High));
        }
    }
    ctx.note(format!(
        "stack 2^{} at rate {log_inv_rate}",
        stats.total_committed.next_power_of_two().trailing_zeros()
    ));
    for (table, &rows) in Stats::TABLES.iter().zip(&stats.table_heights) {
        ctx.note(format!("{table} rows 2^{}", rows.next_power_of_two().trailing_zeros()));
    }
    if ctx.depth >= 2 || src.chance(1, 4) {
        same_in_another_mode(src, ctx, program, witness, public_input, log_inv_rate, &proof)?;
    }
    if ctx.depth >= 2 || src.chance(1, 16) {
        let scenario = format!("{}{witness:?}{public_input:?}{log_inv_rate}", program.__to_text());
        same_everywhere(ctx, "honest", &scenario, &proof)?;
    }
    Ok(Some(Proven {
        proof,
        log_inv_rate,
        stats,
    }))
}

/// Another way to make the same proof, which must give the same bytes.
#[derive(Clone, Copy, Debug)]
enum Mode {
    /// Another tier this build runs here.
    Tier(dispatch::Tier),
    /// Low-memory mode, in this process's tier.
    LowMemory,
    /// The build's own tier, keeping no codeword above this many bytes (`pcs::whir`'s `Keep::Nothing`).
    Keep(usize),
}

/// Restores the normal mode when a recheck ends, by a panic too.
struct Restore;

impl Drop for Restore {
    fn drop(&mut self) {
        TieredProver::set_low_memory(false);
        pcs::whir::__set_keep_codeword_max_bytes(KEEP_CODEWORD_MAX_BYTES);
    }
}

/// `pcs::whir`'s bound on a kept codeword.
const KEEP_CODEWORD_MAX_BYTES: usize = 1 << 32;

/// Prove again in a drawn [`Mode`]: the bytes must be equal.
fn same_in_another_mode(
    src: &mut Source,
    ctx: &Ctx,
    program: &Program,
    witness: &Witness,
    public_input: [F192; 2],
    log_inv_rate: usize,
    proof: &[u8],
) -> Result<(), Finding> {
    use crate::pick::name;
    let here = crate::pick::tier();
    let mut modes: Vec<Mode> = crate::pick::recheck_tiers().into_iter().map(Mode::Tier).collect();
    modes.push(Mode::LowMemory);
    // The hook is the base tier's.
    if crate::pick::recheck_in_base() {
        modes.push(Mode::Keep(*src.pick(&[0, 1 << 10, 1 << 16, 1 << 20])));
    }
    let mode = *src.pick(&modes);
    let shown = match mode {
        Mode::Tier(t) => format!("tier {}", name(t)),
        other => format!("{other:?}"),
    };
    ctx.note(format!("recheck in {shown}"));
    let prove = || prove(program, witness, public_input, log_inv_rate);
    let again = catch(|| {
        let _restore = Restore;
        match mode {
            Mode::Tier(tier) => dispatch::__with_tier(tier, prove),
            Mode::LowMemory => {
                TieredProver::set_low_memory(true);
                prove()
            }
            Mode::Keep(bytes) => {
                pcs::whir::__set_keep_codeword_max_bytes(bytes);
                dispatch::__with_tier(dispatch::Tier::base, prove)
            }
        }
    });
    let detail = format!(
        "{shown} against tier {}, rate {log_inv_rate}, {} instructions, public input {public_input:?}, {} threads",
        name(here),
        program.prog.len(),
        crate::pick::threads()
    );
    let what = match mode {
        Mode::Keep(_) => "keeping no codeword".to_string(),
        _ => shown,
    };
    match again {
        Ok(Ok((again, _))) if again == proof => Ok(()),
        Ok(Ok(_)) => Err(Finding::high(
            format!("determinism: {what} proves differently from tier {}", name(here)),
            detail,
        )),
        Ok(Err(e)) => Err(Finding::high(
            format!("determinism: {what} refuses what tier {} proves", name(here)),
            format!("{detail}: {e}"),
        )),
        Err(f) => Err(f
            .in_context(&format!("determinism: {what} panics"))
            .with_severity(Severity::High)),
    }
}

/// The bytes `target` proved for `scenario` must be those every other process proved for it, in any tier, thread count
/// or build of this protocol version (`aggregation::PROTOCOL_VERSION`), on any machine that shares `ctx.dir`'s
/// `digests/`: the first writes their digest with its environment, each later one compares. Clear `digests/` after a
/// change to the proof's bytes that keeps the version.
pub fn same_everywhere(ctx: &Ctx, target: &str, scenario: &str, bytes: &[u8]) -> crate::Outcome {
    let hex = |bytes: &[u8]| -> String {
        keccak256::hash(bytes)[..16]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    };
    let path = ctx.path(&format!(
        "digests/v{}/{target}/{}",
        aggregation::PROTOCOL_VERSION,
        hex(scenario.as_bytes())
    ));
    let mine = format!("{} {}", hex(bytes), crate::pick::case_env());
    match std::fs::read_to_string(&path) {
        Ok(theirs) if theirs.split(' ').next() == mine.split(' ').next() => {
            ctx.note("same digest as an earlier process");
            Ok(())
        }
        Ok(theirs) if !theirs.is_empty() => Err(Finding::high(
            format!("determinism: {target} proves one scenario differently in two processes"),
            format!("first: {theirs}\nnow:   {mine}"),
        )),
        _ => {
            crate::write_atomic(&path, &mine);
            Ok(())
        }
    }
}

/// An honest fixture: a test program the Lean back end compiled, its inputs, and its proofs, made on first use.
pub struct Fixture {
    pub name: String,
    pub program: Program,
    pub witness: Witness,
    pub public_input: [F192; 2],
    /// Its cycles, touched memory and table heights (`total_committed` is left zero).
    pub stats: Stats,
    cache: PathBuf,
    proofs: [OnceLock<Vec<u8>>; verifier::MAX_LOG_INV_RATE + 1 - verifier::MIN_LOG_INV_RATE],
}

impl Fixture {
    /// Its honest proof at `log_inv_rate`, read from the campaign's cache and verified, else proven and cached.
    ///
    /// # Panics
    /// If the prover refuses or the proof does not verify: what [`prove_honest`] reports, not the attacker's concern.
    pub fn proof(&self, log_inv_rate: usize) -> &[u8] {
        self.proofs[log_inv_rate - verifier::MIN_LOG_INV_RATE].get_or_init(|| {
            let path = self.cache.join(format!("{}.rate{log_inv_rate}.proof", self.name));
            if let Ok(proof) = std::fs::read(&path)
                && verify(&self.program, self.public_input, &proof).is_ok()
            {
                return proof;
            }
            let (proof, _) = prove(&self.program, &self.witness, self.public_input, log_inv_rate)
                .unwrap_or_else(|e| panic!("fixture {} at rate {log_inv_rate}: prove: {e}", self.name));
            verify(&self.program, self.public_input, &proof)
                .unwrap_or_else(|e| panic!("fixture {} at rate {log_inv_rate}: verify: {e}", self.name));
            crate::write_atomic(&path, &proof);
            proof
        })
    }
}

/// The directory of the Lean back end's compiled test programs.
fn compiled_dir() -> &'static Path {
    Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../prover/lean_vm_core/tests/compiled"
    ))
}

/// The honest fixtures, in name order: every compiled test program that runs on its inputs (`<name>.inputs`, else a
/// zero public input and no witness), reads no unwritten cell, and is within the proving caps. Their proofs are
/// cached under `ctx.dir`, which the first call fixes.
pub fn fixtures(ctx: &Ctx) -> &'static [Fixture] {
    static FIXTURES: OnceLock<Vec<Fixture>> = OnceLock::new();
    FIXTURES.get_or_init(|| {
        let cache = ctx.dir.join("fixtures");
        let _ = std::fs::create_dir_all(&cache);
        let mut names: Vec<String> = std::fs::read_dir(compiled_dir())
            .unwrap_or_else(|e| panic!("{}: {e}", compiled_dir().display()))
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "txt"))
            .map(|p| p.file_stem().unwrap().to_string_lossy().into_owned())
            .collect();
        names.sort();
        names
            .into_iter()
            .filter_map(|name| {
                let (program, witness, public_input) = compiled(&name);
                let exec = lean_vm_core::cpu::execute(&program, &witness, public_input).ok()?;
                let fits = exec.unconstrained_reads.is_empty()
                    && exec.mem.len() <= 1 << PROVE_MAX_LOG_MEM
                    && exec.cycles <= PROVE_MAX_CYCLES;
                let stats = Stats {
                    cycles: exec.cycles,
                    table_heights: exec.rows(),
                    total_committed: 0,
                    memory_used: exec.mem_used,
                };
                fits.then(|| Fixture {
                    name,
                    program,
                    witness,
                    public_input,
                    stats,
                    cache: cache.clone(),
                    proofs: Default::default(),
                })
            })
            .collect()
    })
}

/// The compiled test program `name`, its witness streams and its public input.
fn compiled(name: &str) -> (Program, Witness, [F192; 2]) {
    let read = |ext: &str| std::fs::read_to_string(compiled_dir().join(format!("{name}.{ext}")));
    let text = read("txt").unwrap_or_else(|e| panic!("{name}.txt: {e}"));
    let program = Program::__from_text(&text).unwrap_or_else(|e| panic!("{name}: {e}"));
    crate::lean::register(&program);
    let (public_input, witness) = read("inputs").map_or(([F192::ZERO; 2], Vec::new()), |text| parse_inputs(&text));
    (program, witness, public_input)
}

/// An inputs file: a line `public A B`, then a line `witness NAME W…` per entry of a stream, each word the decimal
/// integer its three limbs spell, the low limb first (`lean_vm_core`'s `tests/suite/inputs.rs`).
fn parse_inputs(text: &str) -> ([F192; 2], Witness) {
    let word = |s: &str| {
        let mut limbs = [0u64; 3];
        for d in s.bytes() {
            let mut carry = u128::from(d - b'0');
            for limb in &mut limbs {
                let v = u128::from(*limb) * 10 + carry;
                *limb = v as u64;
                carry = v >> 64;
            }
        }
        F192::from_limbs(limbs)
    };
    let mut public = [F192::ZERO; 2];
    let mut streams: Witness = Vec::new();
    for line in text.lines() {
        let mut parts = line.split_whitespace();
        match parts.next() {
            Some("public") => {
                let words: Vec<F192> = parts.map(word).collect();
                public = words.try_into().expect("`public` takes two words");
            }
            Some("witness") => {
                let name = parts.next().expect("a stream name").to_string();
                let entry = parts.map(word).collect();
                match streams.iter_mut().find(|(stream, _)| *stream == name) {
                    Some((_, entries)) => entries.push(entry),
                    None => streams.push((name, vec![entry])),
                }
            }
            _ => {}
        }
    }
    (public, streams)
}
