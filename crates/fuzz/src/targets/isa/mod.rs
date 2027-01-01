//! The `isa` group: hand-assembled bytecode straight into the VM, for the prover's liveness.
//!
//! Every program a generator builds valid runs, and every run that reads no unwritten cell and is within the caps
//! proves, verifies, and proves alike in another tier ([`crate::honest::prove_honest`]). A program valid by
//! construction that faults is a finding; an executor panic is one on any program. A loop the executor may run as
//! parallel segments runs as the serial executor runs it: memory, counts of rows, and, now and then, the proof's bytes.

use crate::honest::{self, Proven, Witness, fault_kind, program};
use crate::{Cost, Ctx, Finding, Outcome, Source, Target};
use isa::{CompiledProgram, Op, Program};
use lean_vm_core::cpu::{ExecError, Execution};
use primitives::field::F192;

mod asm;
mod edge;
mod loops;
mod random;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "isa-random",
        about: "random functions and main over every opcode, KECCAK flag word and hint, calls in static frames and buffers: valid runs prove, verify, and prove alike across tiers",
        cost: Cost::Medium,
        run: run_random,
    },
    &Target {
        name: "isa-loop",
        about: "loops the executor may run as parallel segments, iterations alike or not, frames above and below LOW: the run is the serial one, and proves",
        cost: Cost::Medium,
        run: loops::run,
    },
    &Target {
        name: "isa-edge",
        about: "corner programs: empty, table rows at powers of two and either side, memory at powers of two, DEREF past the cells, links, invalid hints and witnesses",
        cost: Cost::Medium,
        run: edge::run,
    },
];

/// The highest cell a generated program touches, short of an operand past every cell: the executor's memory image is
/// dense, 32 bytes a cell up to the highest touched, so this keeps a case within a few GiB.
pub const MAX_TOUCH: u32 = 1 << 26;

/// Cells `main` may use: static frames start here.
pub const STATIC_BASE: u32 = 1 << 12;

/// A program to run, and whether the generator built it to run.
pub struct Case {
    pub program: Program,
    pub witness: Witness,
    pub public_input: [F192; 2],
    pub valid: bool,
}

/// The case of a finished program.
fn case(prog: asm::Prog, main_frame: u32, public_input: [F192; 2], valid: bool) -> Case {
    Case {
        program: program(prog.code, prog.hints, main_frame),
        witness: prog.witness,
        public_input,
        valid,
    }
}

/// The program as text (`isa`'s line format), its public input and its witness: what a finding about it shows.
pub fn repro(case: &Case) -> String {
    let mut out = text(case);
    const CAP: usize = 1 << 18;
    if out.len() > CAP {
        out.truncate(CAP);
        out += "\n...";
    }
    out
}

/// The whole case as text.
fn text(case: &Case) -> String {
    let mut out = format!("public {:?}\n", case.public_input);
    for (name, entries) in &case.witness {
        for e in entries {
            let words: Vec<String> = e.iter().map(|w| format!("{:x}:{:x}:{:x}", w.c2, w.c1, w.c0)).collect();
            out += &format!("witness {name} {}\n", words.join(" "));
        }
    }
    out += &case.program.__to_text();
    out
}

fn run_random(src: &mut Source, ctx: &Ctx) -> Outcome {
    let mut case = random::build(src);
    if src.chance(1, 8) {
        mutate(src, &mut case);
        ctx.note("mutated");
    }
    check(src, ctx, &case, "isa-random")
}

/// One instruction, operand or hint changed: the program is not valid by construction, but the executor must give
/// an error or a run, and a run proves.
fn mutate(src: &mut Source, case: &mut Case) {
    let mut c: CompiledProgram = (*case.program).clone();
    let len = c.prog.len();
    let bump = |x: u32, src: &mut Source| match src.below(3) {
        0 => x.wrapping_add(1),
        1 => x ^ 1 << src.below(MAX_TOUCH.ilog2() as usize),
        _ => src.below(64) as u32,
    };
    match src.below(4) {
        0 => {
            let at = src.below(len);
            c.prog[at] = asm::garbage(src);
        }
        1 => {
            let at = src.below(len);
            c.prog[at] = match c.prog[at] {
                Op::Xor { a, b, c } => Op::Mul { a, b, c },
                Op::Mul { a, b, c } => Op::Xor { a, b: bump(b, src), c },
                Op::Set { o, k } => Op::Set { o: bump(o, src), k },
                Op::Deref { o1, o2, o3 } => asm::deref(o1, bump(o2, src), o3),
                Op::Jump { oc, od, of } => asm::jump(od, oc, of),
                mut op @ Op::Keccak { .. } => {
                    if let Op::Keccak { flags, .. } = &mut op {
                        *flags = *src.pick(asm::valid_flags());
                    }
                    op
                }
            };
        }
        2 => {
            // A witness entry one word longer or shorter, or a stream gone.
            if !case.witness.is_empty() {
                let s = src.below(case.witness.len());
                match src.below(3) {
                    0 => drop(case.witness.remove(s)),
                    _ => {
                        let entries = &mut case.witness[s].1;
                        if let Some(e) = entries.last_mut() {
                            if src.bool() {
                                e.push(F192::ONE)
                            } else {
                                let _ = e.pop();
                            }
                        }
                    }
                }
            }
        }
        _ => {
            // A hint moved to another pc.
            // Sorted: a `HashMap`'s order differs between runs.
            let mut pcs: Vec<u32> = c.hints.keys().copied().collect();
            pcs.sort_unstable();
            if !pcs.is_empty() {
                let from = pcs[src.below(pcs.len())];
                let hs = c.hints.remove(&from).unwrap();
                c.hints.entry(src.below(len) as u32).or_default().extend(hs);
            }
        }
    }
    case.program = Program::from(c);
    case.valid = false;
}

/// For the Lean reference (`crate::lean`), which refuses a program with an operand past its cells before it runs,
/// reached or not (`formal/Spec/Prover/Execute.lean`): the program with every such operand brought below them, run.
fn lean_decodable(case: &Case) {
    const FAR: u32 = 1 << (verifier::MAX_STACKED_LOG - 3);
    let changed = std::cell::Cell::new(false);
    let near = |x: &mut u32, far: u32| {
        if *x >= far {
            *x &= FAR - 1;
            changed.set(true);
        }
    };
    let cells = 1u32 << (verifier::MAX_STACKED_LOG - 2);
    let mut c: CompiledProgram = (*case.program).clone();
    for op in &mut c.prog {
        match op {
            Op::Xor { a, b, c } | Op::Mul { a, b, c } => [a, b, c].into_iter().for_each(|x| near(x, cells)),
            Op::Set { o, .. } => near(o, cells),
            Op::Deref { o1, o2, o3 } => [o1, o2, o3].into_iter().for_each(|x| near(x, cells)),
            Op::Jump { oc, od, of } => [oc, od, of].into_iter().for_each(|x| near(x, cells)),
            Op::Keccak { o, out, .. } => {
                let (last, rest) = o.split_last_mut().unwrap();
                rest.iter_mut().chain([out]).for_each(|x| near(x, cells));
                // The two words after the last offset are read too.
                near(last, cells - 2);
            }
        }
    }
    if !changed.get() {
        return;
    }
    let program = Program::from(c);
    if let Ok(run) = honest::execute(&program, &case.witness, case.public_input) {
        crate::lean::ran(&program, &case.witness, case.public_input, &run, None);
    }
}

/// `f` in `what`'s context, the case's program in its detail.
pub fn with_repro(f: Finding, case: &Case, what: &str) -> Finding {
    let mut f = f.in_context(what);
    f.detail = format!("{}\n{}", f.detail, repro(case));
    f
}

/// The oracle on one case. A run of a valid program must succeed and read no unwritten cell; every run that does
/// goes to [`honest::prove_honest`].
pub fn check(src: &mut Source, ctx: &Ctx, case: &Case, what: &str) -> Outcome {
    let run =
        honest::execute(&case.program, &case.witness, case.public_input).map_err(|f| with_repro(f, case, what))?;
    check_run(src, ctx, case, what, run).map(|_| ())
}

/// [`check`] on the case's run, `run`: the honest proof, if one was made.
pub fn check_run(
    src: &mut Source,
    ctx: &Ctx,
    case: &Case,
    what: &str,
    run: Result<Execution, ExecError>,
) -> Result<Option<Proven>, Finding> {
    let lean = crate::lean::armed();
    if lean {
        crate::lean::register(&case.program);
        lean_decodable(case);
    }
    let record = |proof: Option<(&[u8], usize)>| {
        if lean {
            crate::lean::ran(&case.program, &case.witness, case.public_input, &run, proof);
        }
    };
    let proven = match &run {
        Err(e) => {
            record(None);
            ctx.note(format!("fault {}", fault_kind(&e.fault)));
            if case.valid {
                return Err(Finding::high(
                    format!(
                        "{what}: a program valid by construction faults: {}",
                        fault_kind(&e.fault)
                    ),
                    format!("{e}\n{}", repro(case)),
                ));
            }
            return Ok(None);
        }
        Ok(exec) => {
            if !exec.unconstrained_reads.is_empty() {
                record(None);
                ctx.note("reads unwritten cells");
                if case.valid {
                    return Err(Finding::high(
                        format!("{what}: a program valid by construction reads unwritten cells"),
                        format!(
                            "cells {:?}\n{}",
                            &exec.unconstrained_reads[..exec.unconstrained_reads.len().min(8)],
                            repro(case)
                        ),
                    ));
                }
                return Ok(None);
            }
            ctx.note(format!("mem 2^{}", exec.mem.len().trailing_zeros()));
            ctx.note(format!("bytecode 2^{}", case.program.prog.len().trailing_zeros()));
            honest::prove_honest(src, ctx, &case.program, &case.witness, case.public_input, exec)
                .map_err(|f| with_repro(f, case, what))
        }
    };
    record(
        proven
            .as_ref()
            .ok()
            .and_then(|p| p.as_ref())
            .map(|p| (&p.proof[..], p.log_inv_rate)),
    );
    let proven = proven?;
    // `LEANVM_FUZZ_DIGESTS=<file>`: a line per proof, the case's digest, the rate and the proof's, for runs of the
    // same seeds at other thread counts and tiers, or on other machines, to compare.
    if let (Some(p), Some(path)) = (&proven, std::env::var_os("LEANVM_FUZZ_DIGESTS")) {
        use std::io::Write;
        let hex = |bytes: &[u8]| {
            let mut out = [0; 32];
            keccak256::shake256(&[bytes], &mut out);
            out.iter().map(|b| format!("{b:02x}")).collect::<String>()
        };
        let line = format!(
            "{what} {} {} {}\n",
            hex(text(case).as_bytes()),
            p.log_inv_rate,
            hex(&p.proof)
        );
        let file = std::fs::OpenOptions::new().create(true).append(true).open(path);
        let _ = file.and_then(|mut f| f.write_all(line.as_bytes()));
    }
    Ok(proven)
}
