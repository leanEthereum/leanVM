//! `isa-loop`: loops whose iterations run in frames a stride apart and pop a stream once each, which the executor may
//! run as parallel segments (`lean_vm_core`'s `cpu/segments.rs`). An iteration's frame holds an argument the previous
//! one wrote (cell 0), its own frame pointer (1), the next frame's (2), whether there is a next iteration (3) and
//! whether it takes an extra path (4), which pops one more entry or allocates one more buffer, so that iterations are
//! not alike. Frames are static, possibly with one iteration detoured to a spare frame, or reserved by `AllocFrames`
//! and computed by each iteration from its own. The run must be the serial one: the same program with a `Print` hint
//! on the halt pc, which never runs but turns segments off, gives the same memory and rows, and now and then the same
//! proof.

use super::asm::{Frame, Kind, Prog, addr, word};
use super::random::{ONE, finish, start};
use super::{Case, STATIC_BASE, check};
use crate::honest::{self, Witness};
use crate::{Ctx, Finding, Outcome, Source};
use isa::{Op, Program, RHint};
use primitives::field::F192;

/// The segments' own cells start here (`segments::LOW`).
const LOW: u32 = 1 << 16;

const ARG: u32 = 0;
const SELF: u32 = 1;
const NEXT: u32 = 2;
const MORE: u32 = 3;
const EXTRA: u32 = 4;

/// How an iteration finds its frames.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Frames {
    /// Static frames, both pointers from the loop's stream.
    Hinted,
    /// Reserved by `AllocFrames`; the next pointer is the own one times `g^stride`.
    Computed,
}

/// How an iteration writes the next one's argument.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Arg {
    None,
    /// The own times a constant: geometric, as the segments predict.
    Geometric,
    /// From a stream: geometric up to an iteration, then not.
    Hinted,
}

/// A stream whose entries the loop draws itself, per iteration.
enum Custom {
    /// A pointer to a cell of the iteration's own in a static scratch area.
    Scratch { base: u32, width: u32 },
    /// The argument: `a0 · r^(k+1)` up to iteration `until`, then any nonzero word of `K`.
    Arg { a0: u64, r: u64, until: usize },
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let case = build(src, ctx);
    check(src, ctx, &case, "isa-loop")?;
    serial_matches(src, ctx, &case)
}

fn build(src: &mut Source, ctx: &Ctx) -> Case {
    let public_input = src.public_input();
    let mut prog = Prog::new(STATIC_BASE);
    let funcs = src.below(3);
    let mut main = start(src, &mut prog, public_input, funcs);
    for _ in 0..src.size(8) {
        main.step(src, &mut prog);
    }
    for _ in 0..1 + usize::from(src.chance(1, 4)) {
        one_loop(src, ctx, &mut prog, &mut main, funcs);
        for _ in 0..src.size(4) {
            main.step(src, &mut prog);
        }
    }
    finish(src, prog, main, public_input, false)
}

fn one_loop(src: &mut Source, ctx: &Ctx, prog: &mut Prog, main: &mut Frame, funcs: usize) {
    let n = match src.below(4) {
        0 => src.range(2, 24),
        1 => src.range(22, 30),
        2 => src.range(30, 80),
        _ => src.range(80, 400),
    };
    let frames = if src.bool() { Frames::Hinted } else { Frames::Computed };
    let arg = *src.pick(&[Arg::None, Arg::Geometric, Arg::Hinted]);
    ctx.note(format!("loop {frames:?} arg {arg:?}"));
    // Iterations taking the extra path: none, one, or many.
    let extra: Vec<bool> = match src.below(4) {
        0 | 1 => vec![false; n],
        2 => {
            let k = src.below(n);
            (0..n).map(|i| i == k).collect()
        }
        _ => (0..n).map(|_| src.chance(1, 4)).collect(),
    };
    let extra_alloc = src.bool();
    // An iteration in a spare frame past the others.
    let detour = (frames == Frames::Hinted && src.chance(1, 4)).then(|| src.range(1, n - 1).max(1));

    // `main`: reserve or point to the first frame, write its argument, enter.
    let a0 = src.edgy_u64().max(1);
    let a0_cell = main.set(word(a0));
    let (p, patch) = match frames {
        Frames::Hinted => {
            let p = main.fresh(1);
            let at = main.base as usize + main.code.len();
            main.set_at(p, F192::ZERO);
            (p, Some(at))
        }
        Frames::Computed => {
            let end = main.set(addr(n as u32 + 2));
            let p = main.fresh(1);
            main.hint(RHint::AllocFrames {
                ptr: p,
                size: 0,
                end,
                start_inverse: verifier::K(1),
                tail: src.below(64) as u32,
            });
            main.wrote(p, Kind::NzK.info());
            (p, None)
        }
    };
    let alloc_pc = main.pc();
    if arg != Arg::None {
        main.op(Op::Deref {
            o1: p,
            o2: ARG,
            o3: a0_cell,
        });
    }
    if frames == Frames::Computed {
        main.op(Op::Deref { o1: p, o2: SELF, o3: p });
    }
    let t = main.set(addr(main.pc() + 2));
    main.op(Op::Jump { oc: ONE, od: t, of: p });
    prog.flush(main);

    // The body.
    let head = prog.code.len() as u32;
    let loop_stream = prog.stream();
    let mut body = Frame::new(head, EXTRA + 1, SELF, 1 << 12);
    match frames {
        Frames::Hinted => body.hint(RHint::WitnessStack {
            name: loop_stream.clone(),
            base: SELF,
            len: 4,
        }),
        Frames::Computed => body.hint(RHint::WitnessStack {
            name: loop_stream.clone(),
            base: MORE,
            len: 2,
        }),
    }
    let mut customs: Vec<(String, Custom)> = Vec::new();
    let mut stride_set = None;
    for c in [SELF, NEXT, EXTRA] {
        body.wrote(c, Kind::NzK.info());
    }
    body.wrote(MORE, Kind::Bit.info());
    body.wrote(EXTRA, Kind::Bit.info());
    if frames == Frames::Computed {
        body.cells.remove(&NEXT);
        let s = body.fresh(1);
        stride_set = Some((body.code.len(), s));
        body.set_at(s, F192::ONE);
        body.op(Op::Mul { a: SELF, b: s, c: NEXT });
        body.wrote(NEXT, Kind::NzK.info());
        body.op(Op::Deref {
            o1: NEXT,
            o2: SELF,
            o3: NEXT,
        });
    }
    let one = body.set(F192::ONE);
    if arg != Arg::None {
        body.wrote(ARG, Kind::NzK.info());
        let a = match arg {
            Arg::Geometric => {
                let f = body.set(word(src.edgy_u64().max(1)));
                let a = body.fresh(1);
                body.op(Op::Mul { a: ARG, b: f, c: a });
                a
            }
            _ => {
                let name = prog.stream();
                let a = body.fresh(1);
                body.hint(RHint::WitnessStack {
                    name: name.clone(),
                    base: a,
                    len: 1,
                });
                let until = if src.bool() { n } else { src.below(n) };
                customs.push((
                    name,
                    Custom::Arg {
                        a0,
                        r: src.edgy_u64().max(1),
                        until,
                    },
                ));
                body.set(word(1));
                a
            }
        };
        body.wrote(a, Kind::NzK.info());
        body.op(Op::Deref {
            o1: NEXT,
            o2: ARG,
            o3: a,
        });
    }
    // Pointers to cells of the iteration's own, in a static scratch area.
    if src.bool() {
        let width = src.range(1, 4) as u32;
        let base = prog.static_frame(width * n as u32 + 8);
        let name = prog.stream();
        let ptr = body.fresh(1);
        body.hint(RHint::WitnessStack {
            name: name.clone(),
            base: ptr,
            len: 1,
        });
        body.wrote(ptr, Kind::NzK.info());
        customs.push((name, Custom::Scratch { base, width }));
        for o2 in 0..width {
            let (w, _) = body.pick(src, |_| true).unwrap();
            body.op(Op::Deref { o1: ptr, o2, o3: w });
        }
    }
    for _ in 0..src.size(40) {
        if body.full() {
            break;
        }
        if funcs > 0 && src.chance(1, 8) {
            let f = src.below(funcs);
            body.call(src, prog, f, None);
        } else {
            body.step(src, prog);
        }
    }
    // To the extra path, and back.
    let to_extra = body.fresh(1);
    let to_extra_at = body.code.len();
    body.set_at(to_extra, F192::ZERO);
    body.op(Op::Jump {
        oc: EXTRA,
        od: to_extra,
        of: SELF,
    });
    let back = body.pc();
    let to_head = body.set(addr(head));
    body.op(Op::Jump {
        oc: MORE,
        od: to_head,
        of: NEXT,
    });
    // The exit, to `main`'s frame past the body.
    let main_fp = body.set(F192::ONE);
    let exit = body.fresh(1);
    let exit_at = body.code.len();
    body.set_at(exit, F192::ZERO);
    body.op(Op::Jump {
        oc: main_fp,
        od: exit,
        of: main_fp,
    });
    let extra_pc = body.pc();
    let extra_stream = prog.stream();
    if extra_alloc {
        let x = body.fresh(1);
        body.hint(RHint::Alloc {
            ptr: x,
            size: src.range(1, 40) as u32,
        });
    } else {
        let x = body.fresh(2);
        body.hint(RHint::WitnessStack {
            name: extra_stream.clone(),
            base: x,
            len: 2,
        });
    }
    let to_back = body.set(addr(back));
    body.op(Op::Jump {
        oc: one,
        od: to_back,
        of: SELF,
    });
    let stride = body.next + src.below(8) as u32;
    let end = body.pc();
    body.code[to_extra_at] = Op::Set {
        o: to_extra,
        k: addr(extra_pc).into(),
    };
    body.code[exit_at] = Op::Set {
        o: exit,
        k: addr(end).into(),
    };
    if let Some((at, o)) = stride_set {
        body.code[at] = Op::Set {
            o,
            k: addr(stride).into(),
        };
    }
    let body_per_run = std::mem::take(&mut body.per_run);
    prog.flush(&mut body);

    // The frames.
    let frame0 = match (frames, patch) {
        (Frames::Hinted, Some(at)) => {
            let lowest = prog.static_next;
            let want = match src.below(4) {
                0 => lowest,
                1 => LOW.saturating_sub(stride * src.range(1, n + 2) as u32),
                2 => LOW + src.below(1 << 14) as u32,
                _ => lowest + src.below(1 << 12) as u32,
            };
            let frame0 = want.max(lowest);
            prog.static_next = frame0 + (n as u32 + 2) * stride;
            prog.code[at] = Op::Set {
                o: p,
                k: addr(frame0).into(),
            };
            frame0
        }
        _ => {
            for h in prog.hints.get_mut(&alloc_pc).into_iter().flatten() {
                if let RHint::AllocFrames { size, .. } = h {
                    *size = stride;
                }
            }
            0
        }
    };
    ctx.note(format!(
        "frames {}",
        match frame0 {
            0 => "allocated",
            f if f + n as u32 * stride <= LOW => "below LOW",
            f if f < LOW => "across LOW",
            _ => "above LOW",
        }
    ));

    // The entries, per iteration.
    // The argument's next value per custom stream.
    let mut next_arg: Vec<F192> = customs
        .iter()
        .map(|(_, c)| match *c {
            Custom::Arg { a0, r, .. } => word(a0) * word(r),
            Custom::Scratch { .. } => F192::ZERO,
        })
        .collect();
    let spare = frame0 + (n as u32 + 1) * stride;
    let fp = |k: usize| {
        if detour == Some(k) {
            spare
        } else {
            frame0 + k as u32 * stride
        }
    };
    for k in 0..n {
        let more = word(u64::from(k + 1 < n));
        let ex = word(u64::from(extra[k]));
        let entry = match frames {
            Frames::Hinted => vec![addr(fp(k)), addr(fp(k + 1)), more, ex],
            Frames::Computed => vec![more, ex],
        };
        prog.push_entry(&loop_stream, entry);
        for ((name, custom), next) in customs.iter().zip(&mut next_arg) {
            let v = match *custom {
                Custom::Scratch { base, width } => addr(base + k as u32 * width),
                Custom::Arg { r, until, .. } => {
                    let v = if k < until { *next } else { word(src.u64().max(1)) };
                    *next = *next * word(r);
                    v
                }
            };
            prog.push_entry(name, vec![v]);
        }
        prog.draw_run(&body_per_run, src);
        if extra[k] && !extra_alloc {
            let e = vec![src.f192(), src.f192()];
            prog.push_entry(&extra_stream, e);
        }
    }
    main.base = prog.code.len() as u32;
}

/// The program with a `Print` hint on its halt pc: it never runs, and a printing program runs no segment.
fn serial(program: &Program) -> Program {
    let mut c = (**program).clone();
    let halt = c.prog.len() as u32 - 1;
    c.hints.entry(halt).or_default().push(RHint::Print {
        label: "serial".into(),
        cell: 0,
    });
    Program::from(c)
}

/// The run as the executor gives it and as the serial executor does: the same memory, cycles and rows, and with
/// chance the same proof.
fn serial_matches(src: &mut Source, ctx: &Ctx, case: &Case) -> Outcome {
    let serial_program = serial(&case.program);
    let w: &Witness = &case.witness;
    let a = honest::execute(&case.program, w, case.public_input)?;
    let b = honest::execute(&serial_program, w, case.public_input)?;
    let differ = |what: String| {
        Err(super::with_repro(
            Finding::high("isa-loop: segments: the run differs from the serial one", what),
            case,
            "isa-loop",
        ))
    };
    match (a, b) {
        (Ok(a), Ok(b)) => {
            if (a.cycles, a.mem_used, a.mem.len(), a.rows(), &a.unconstrained_reads)
                != (b.cycles, b.mem_used, b.mem.len(), b.rows(), &b.unconstrained_reads)
            {
                return differ(format!(
                    "cycles {} / {}, cells {} / {}, rows {:?} / {:?}, unwritten reads {} / {}",
                    a.cycles,
                    b.cycles,
                    a.mem_used,
                    b.mem_used,
                    a.rows(),
                    b.rows(),
                    a.unconstrained_reads.len(),
                    b.unconstrained_reads.len()
                ));
            }
            if let Some(i) = (0..a.mem_used).find(|&i| a.mem.word(i) != b.mem.word(i)) {
                return differ(format!("cell {i}: {:?} / {:?}", a.mem.word(i), b.mem.word(i)));
            }
            let provable = a.unconstrained_reads.is_empty()
                && a.mem.len() <= 1 << honest::PROVE_MAX_LOG_MEM
                && a.cycles <= honest::PROVE_MAX_CYCLES;
            drop((a, b));
            if provable && (ctx.depth >= 2 || src.chance(1, 4)) {
                let rate = src.log_inv_rate();
                let pa = honest::prove(&case.program, w, case.public_input, rate);
                let pb = honest::prove(&serial_program, w, case.public_input, rate);
                ctx.note("serial proof compared");
                if pa.as_ref().map(|p| &p.0) != pb.as_ref().map(|p| &p.0) {
                    return differ(format!(
                        "rate {rate}: the proofs differ ({:?} / {:?})",
                        pa.map(|p| p.0.len()),
                        pb.map(|p| p.0.len())
                    ));
                }
            }
            Ok(())
        }
        (Err(a), Err(b)) if a == b => Ok(()),
        (a, b) => differ(format!(
            "run {:?} / serial {:?}",
            a.map(|e| e.cycles),
            b.map(|e| e.cycles)
        )),
    }
}
