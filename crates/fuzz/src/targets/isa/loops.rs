//! `isa-loop`: loops whose iterations run in frames a stride apart and pop a stream once each, which the executor may
//! run as parallel segments (`lean_vm_core`'s `cpu/segments.rs`). An iteration's frame holds an argument the previous
//! one wrote (cell 0), its own frame pointer (1), the next frame's (2), whether there is a next iteration (3) and
//! whether it takes an extra path (4), which pops one more entry or allocates one more buffer, so that iterations are
//! not alike. Frames are static, possibly with one iteration detoured to a spare frame, or reserved by `AllocFrames`
//! and computed by each iteration from its own. The run must be the serial one: the same program with a `Print` hint
//! on the halt pc, which never runs but turns segments off, gives the same memory and rows, and now and then the same
//! proof.

use super::asm::{Frame, Info, Kind, LoopRun, Prog, Region, addr, word};
use super::random::{finish, start};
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
/// The host frame's `g^fp`, which every iteration passes on to the next and the exit jumps to.
const HOST: u32 = 5;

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
    /// A buffer's size as `g^size`: `size`, but `other` in iteration `odd`.
    Size { size: u32, odd: Option<(usize, u32)> },
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let (case, alike) = build(src, ctx);
    check(src, ctx, &case, "isa-loop")?;
    serial_matches(src, ctx, &case, alike)
}

/// The case, and whether its loops' iterations are all alike.
fn build(src: &mut Source, ctx: &Ctx) -> (Case, bool) {
    let public_input = src.public_input();
    let mut prog = Prog::new(STATIC_BASE);
    // Functions, the last one now and then with a loop of its own: a loop nested in the loop that calls it.
    let funcs = src.below(4);
    let nested = funcs > 0 && src.bool();
    let mut notes = Vec::new();
    let mut main = start(src, &mut prog, public_input, funcs, nested);
    if nested {
        ctx.note("nested loop");
    }
    for _ in 0..src.size(8) {
        main.step(src, &mut prog);
    }
    for _ in 0..1 + usize::from(src.chance(1, 4)) {
        one_loop(src, &mut notes, &mut prog, &mut main, funcs, false);
        for _ in 0..src.size(4) {
            main.step(src, &mut prog);
        }
    }
    // A nested loop's own iterations may be unlike: its notes are not kept.
    let alike = !nested && !notes.iter().any(|n| n.starts_with("unlike"));
    for n in notes {
        ctx.note(n);
    }
    (finish(src, prog, main, public_input, false), alike)
}

/// A loop run from `host`, which goes on past it: in `main`, its entries drawn here; in a function (`in_fn`), whose
/// every call runs it, what one run pops. It calls functions below `funcs`.
pub fn one_loop(
    src: &mut Source,
    notes: &mut Vec<String>,
    prog: &mut Prog,
    host: &mut Frame,
    funcs: usize,
    in_fn: bool,
) -> Option<LoopRun> {
    let n = match src.below(4) {
        0 => src.range(2, 24),
        1 => src.range(22, 30),
        2 => src.range(30, 80),
        // Long loops of short bodies: runs near the proving caps, and past them, which run and are not proven.
        3 if !in_fn && src.chance(1, 4) => {
            if src.chance(1, 3) {
                1 << src.range(14, 17)
            } else {
                src.range(1000, 6000)
            }
        }
        _ => src.range(80, 400),
    };
    let steps = if n < 1000 {
        src.size(40)
    } else if n < 10_000 {
        src.size(6)
    } else {
        src.size(2)
    };
    let frames = if src.bool() && !in_fn {
        Frames::Hinted
    } else {
        Frames::Computed
    };
    let arg = if in_fn {
        *src.pick(&[Arg::None, Arg::Geometric])
    } else {
        *src.pick(&[Arg::None, Arg::Geometric, Arg::Hinted])
    };
    notes.push(format!("loop {frames:?} arg {arg:?}"));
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
    if extra.iter().any(|&x| x) {
        notes.push("unlike: extra path".into());
    }
    if detour.is_some() {
        notes.push("unlike: detour".into());
    }

    // The host: reserve or point to the first frame, write its argument, enter.
    let a0 = src.edgy_u64().max(1);
    // A geometric argument may lie outside `K`: its ratio is in `K`.
    let a0_word = if arg == Arg::Geometric && src.bool() {
        F192::new(a0, src.u64(), src.u64())
    } else {
        word(a0)
    };
    let a0_cell = host.set(a0_word);
    let (p, patch) = match frames {
        Frames::Hinted => {
            let p = host.fresh(1);
            let at = host.base as usize + host.code.len();
            // Patched to the first frame once the stride is known.
            host.set_at(p, F192::ZERO);
            host.wrote(p, Kind::NzK.info());
            (p, Some(at))
        }
        Frames::Computed => {
            let end = host.set(addr(n as u32 + 2));
            let p = host.fresh(1);
            host.hint(RHint::AllocFrames {
                ptr: p,
                size: 0,
                end,
                start_inverse: verifier::K(1),
                tail: src.below(64) as u32,
            });
            host.wrote(p, Kind::NzK.info());
            (p, None)
        }
    };
    let alloc_pc = host.pc();
    if arg != Arg::None {
        host.op(Op::Deref {
            o1: p,
            o2: ARG,
            o3: a0_cell,
        });
    }
    if frames == Frames::Computed {
        host.op(Op::Deref { o1: p, o2: SELF, o3: p });
    }
    host.op(Op::Deref {
        o1: p,
        o2: HOST,
        o3: host.self_ptr,
    });
    let one = host.need(src, |i| i.val == Some(F192::ONE), |_| F192::ONE);
    let t = host.set(addr(host.pc() + 2));
    host.op(Op::Jump { oc: one, od: t, of: p });
    prog.flush(host);

    // The body.
    let head = prog.code.len() as u32;
    let loop_stream = prog.stream();
    let mut body = Frame::new(head, HOST + 1, SELF, 1 << 12);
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
    body.wrote(HOST, Kind::NzK.info());
    if frames == Frames::Computed {
        body.cells.remove(&NEXT);
        let s = body.fresh(1);
        stride_set = Some((body.code.len(), s));
        // Patched to `g^stride` once it is known.
        body.set_at(s, F192::ONE);
        body.wrote(s, Kind::NzK.info());
        body.op(Op::Mul { a: SELF, b: s, c: NEXT });
        body.wrote(NEXT, Kind::NzK.info());
        body.op(Op::Deref {
            o1: NEXT,
            o2: SELF,
            o3: NEXT,
        });
    }
    body.op(Op::Deref {
        o1: NEXT,
        o2: HOST,
        o3: HOST,
    });
    let one = body.set(F192::ONE);
    // A cell of the next frame this one writes, beyond its argument, and a cell of the previous frame it reads.
    let ahead = src.chance(1, 4).then(|| body.fresh(1));
    let behind = (frames == Frames::Hinted && src.chance(1, 4)).then(|| {
        let s = body.fresh(1);
        let at = body.code.len();
        // Patched to `g^-stride` once it is known.
        body.set_at(s, F192::ONE);
        body.wrote(s, Kind::NzK.info());
        let prev = body.fresh(1);
        body.op(Op::Mul { a: SELF, b: s, c: prev });
        body.wrote(prev, Kind::NzK.info());
        (at, s, prev)
    });
    // The argument written to the next frame through a link, before the iteration computes it.
    let mut linked_arg = false;
    if arg != Arg::None {
        let info = if a0_word.c1 == 0 && a0_word.c2 == 0 {
            Kind::NzK.info()
        } else {
            Info { nz: true, ..Info::ANY }
        };
        body.wrote(ARG, info);
        let a = match arg {
            Arg::Geometric => {
                let f = body.set(word(src.edgy_u64().max(1)));
                let a = body.fresh(1);
                if src.chance(1, 3) {
                    body.op(Op::Deref {
                        o1: NEXT,
                        o2: ARG,
                        o3: a,
                    });
                    linked_arg = true;
                    // A test of a linked own cell, the `MUL`'s of `a`: a segment gives up there.
                    notes.push("unlike: argument through a link".into());
                }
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
                if until < n {
                    notes.push("unlike: argument".into());
                }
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
        body.wrote(a, info);
        if !linked_arg {
            body.op(Op::Deref {
                o1: NEXT,
                o2: ARG,
                o3: a,
            });
        }
    }
    // The cell written ahead holds one word, which each iteration may also write itself.
    let ahead_word = ahead.map(|x| {
        let v = Frame::value(src);
        if src.bool() {
            body.set_at(x, v);
            notes.push("loop writes ahead and its own".into());
        }
        v
    });
    // Pointers to cells of the iteration's own, in a static scratch area.
    if src.bool() && !in_fn {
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
    if !in_fn && src.chance(1, 3) {
        shared(src, prog, &mut body, notes);
    }
    // A buffer whose size each iteration pops: one iteration's may differ, which makes it unlike the others.
    if !in_fn && n < 10_000 && src.chance(1, 4) {
        let size = src.range(1, 40) as u32;
        let odd = src.bool().then(|| (src.below(n), src.range(1, 40) as u32));
        if odd.is_some() {
            notes.push("unlike: buffer size".into());
        }
        let name = prog.stream();
        let (c, ptr) = (body.fresh(1), body.fresh(1));
        body.hint(RHint::WitnessStack {
            name: name.clone(),
            base: c,
            len: 1,
        });
        body.hint(RHint::AllocDyn { ptr, size: c });
        body.wrote(c, Kind::NzK.info());
        body.wrote(ptr, Kind::NzK.info());
        let min = odd.map_or(size, |o| o.1.min(size));
        body.heap.push(Region {
            ptr,
            size: min,
            cells: Default::default(),
            linked: Vec::new(),
        });
        let v = Frame::value(src);
        body.set(v);
        customs.push((name, Custom::Size { size, odd }));
        notes.push(format!("loop dyn buffer{}", if odd.is_some() { " unlike" } else { "" }));
    }
    for _ in 0..steps {
        if body.full() {
            break;
        }
        // A call allocates its frame, and the nested loop's, per iteration: not in a long loop, whose memory would
        // pass `MAX_TOUCH`.
        if funcs > 0 && n < 1000 && src.chance(1, 8) {
            let f = src.below(funcs);
            body.call(src, prog, f, None);
        } else {
            body.step(src, prog);
        }
    }
    if let (Some(x), Some(v)) = (ahead, ahead_word) {
        let w = body.set(v);
        body.op(Op::Deref { o1: NEXT, o2: x, o3: w });
        notes.push("loop writes ahead".into());
    }
    if let Some((_, _, prev)) = behind {
        // Linked to an unwritten cell, or a copy of a written one: never read.
        let o2 = src.below(body.next as usize) as u32;
        let f = body.fresh(1);
        body.op(Op::Deref { o1: prev, o2, o3: f });
        body.linked.push(f);
        // Another segment's cells: a segment gives up there.
        notes.push("unlike: reads behind".into());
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
    // The exit, to the host's frame past the body.
    let exit = body.fresh(1);
    let exit_at = body.code.len();
    body.set_at(exit, F192::ZERO);
    body.op(Op::Jump {
        oc: one,
        od: exit,
        of: HOST,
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
    if let Some((at, o, _)) = behind {
        body.code[at] = Op::Set {
            o,
            k: addr(stride).inv().into(),
        };
    }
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
    notes.push(format!(
        "frames {}",
        match frame0 {
            0 => "allocated",
            f if f + n as u32 * stride <= LOW => "below LOW",
            f if f < LOW => "across LOW",
            _ => "above LOW",
        }
    ));

    let spare = frame0 + (n as u32 + 1) * stride;
    let fp = |k: usize| {
        if detour == Some(k) {
            spare
        } else {
            frame0 + k as u32 * stride
        }
    };
    host.base = prog.code.len() as u32;
    let entries = (0..n).map(|k| {
        let (more, ex) = (word(u64::from(k + 1 < n)), word(u64::from(extra[k])));
        match frames {
            Frames::Hinted => vec![addr(fp(k)), addr(fp(k + 1)), more, ex],
            Frames::Computed => vec![more, ex],
        }
    });
    if in_fn {
        // What each run of the host pops: no custom stream, so the same entries every run.
        return Some(LoopRun {
            fixed: vec![(loop_stream, entries.collect())],
            extra: (!extra_alloc).then(|| (extra_stream, extra.iter().filter(|&&x| x).count())),
            body: body_per_run,
            n,
        });
    }
    // The entries, per iteration.
    // The argument's next value per custom stream.
    let mut next_arg: Vec<F192> = customs
        .iter()
        .map(|(_, c)| match *c {
            Custom::Arg { a0, r, .. } => word(a0) * word(r),
            Custom::Scratch { .. } | Custom::Size { .. } => F192::ZERO,
        })
        .collect();
    // Entries past the last iteration, which no hint pops.
    let surplus = if src.chance(1, 6) { src.range(1, 40) } else { 0 };
    if surplus > 0 {
        notes.push("unlike: stream surplus".into());
    }
    let surplus = (0..surplus).map(|_| match frames {
        Frames::Hinted => vec![addr(fp(n)), addr(fp(n)), word(1), word(0)],
        Frames::Computed => vec![word(1), word(0)],
    });
    for (k, entry) in entries.chain(surplus).enumerate() {
        prog.push_entry(&loop_stream, entry);
        if k >= n {
            continue;
        }
        for ((name, custom), next) in customs.iter().zip(&mut next_arg) {
            let v = match *custom {
                Custom::Scratch { base, width } => addr(base + k as u32 * width),
                Custom::Size { size, odd } => addr(odd.filter(|o| o.0 == k).map_or(size, |o| o.1)),
                Custom::Arg { r, until, .. } => {
                    let v = if k < until { *next } else { word(src.u64().max(1)) };
                    *next *= word(r);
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
    None
}

/// Cells shared by every iteration, in a static area: each written with one word by any iteration that writes it,
/// linked to an iteration's fresh cell, or copied from where an earlier iteration wrote it.
fn shared(src: &mut Source, prog: &mut Prog, body: &mut Frame, notes: &mut Vec<String>) {
    let len = src.range(1, 8) as u32;
    let base = prog.static_frame(len);
    let words: Vec<F192> = (0..len).map(|_| Frame::value(src)).collect();
    let sp = body.set(addr(base));
    for _ in 0..src.range(1, 6) {
        let j = src.below(len as usize) as u32;
        match src.below(3) {
            0 => {
                let c = body.set(words[j as usize]);
                body.op(Op::Deref { o1: sp, o2: j, o3: c });
            }
            _ => {
                // Linked, or a copy once some iteration wrote the cell: never read.
                let f = body.fresh(1);
                body.op(Op::Deref { o1: sp, o2: j, o3: f });
                body.linked.push(f);
            }
        }
    }
    notes.push("loop shares cells".into());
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
fn serial_matches(src: &mut Source, ctx: &Ctx, case: &Case, alike: bool) -> Outcome {
    let serial_program = serial(&case.program);
    let w: &Witness = &case.witness;
    lean_vm_core::cpu::__take_segment_loops();
    let a = honest::execute(&case.program, w, case.public_input)?;
    let (dispatched, merged, segments) = lean_vm_core::cpu::__take_segment_loops();
    if dispatched == 0 {
        ctx.note("segments: none");
    } else {
        ctx.note(format!("segments: {merged} of {dispatched} loops merged"));
        ctx.note(format!(
            "segments: {}",
            if merged == dispatched { "merged" } else { "fell back" }
        ));
        if alike && merged < dispatched {
            ctx.note("segments: alike loop fell back");
        }
        ctx.note(format!("segments: 2^{} per loop", (segments / dispatched).ilog2()));
    }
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
