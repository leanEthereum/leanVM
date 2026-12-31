//! The `isa` group: hand-assembled bytecode straight into the VM, for the prover's liveness.
//!
//! Every program a generator builds valid runs, and every run that reads no unwritten cell and is within the caps
//! proves, verifies, and proves alike in another tier ([`crate::honest::prove_honest`]). A program valid by
//! construction that faults is a finding; an executor panic is one on any program. A loop the executor may run as
//! parallel segments runs as the serial executor runs it: memory, counts of rows, and, now and then, the proof's bytes.

use crate::honest::{self, Witness, fault_kind};
use crate::{Cost, Ctx, Finding, Outcome, Source, Target};
use isa::{CompiledProgram, Op, Program, RHint};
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

pub fn program(prog: Vec<Op>, hints: std::collections::HashMap<u32, Vec<RHint>>, main_frame: u32) -> Program {
    Program::from(CompiledProgram {
        prog,
        hints,
        main_frame,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
        src_files: Vec::new(),
    })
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

/// One instruction, operand or hint changed: the program is no longer valid by construction, but the executor must
/// give an error or a run, and a run proves.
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
                Op::Deref { o1, o2, o3 } => Op::Deref {
                    o1,
                    o2: bump(o2, src),
                    o3,
                },
                Op::Jump { oc, od, of } => Op::Jump { oc: od, od: oc, of },
                Op::Keccak {
                    m,
                    tail,
                    b8,
                    cap,
                    out,
                    x,
                    ..
                } => Op::Keccak {
                    m,
                    tail,
                    b8,
                    cap,
                    out,
                    x,
                    flags: *src.pick(asm::valid_flags()),
                },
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
            let pcs: Vec<u32> = c.hints.keys().copied().collect();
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
    match run {
        Err(e) => {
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
            return Ok(());
        }
        Ok(exec) => {
            if !exec.unconstrained_reads.is_empty() {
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
                return Ok(());
            }
            ctx.note(format!("mem 2^{}", exec.mem.len().trailing_zeros()));
            ctx.note(format!("bytecode 2^{}", case.program.prog.len().trailing_zeros()));
        }
    }
    let proven = honest::prove_honest(src, ctx, &case.program, &case.witness, case.public_input)
        .map_err(|f| with_repro(f, case, what))?;
    // `LEANVM_FUZZ_DIGESTS=<file>`: a line per proof, the case's digest, the rate and the proof's, for runs of the
    // same seeds at other thread counts and tiers, or on other machines, to compare.
    if let (Some(p), Some(path)) = (proven, std::env::var_os("LEANVM_FUZZ_DIGESTS")) {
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
    Ok(())
}
