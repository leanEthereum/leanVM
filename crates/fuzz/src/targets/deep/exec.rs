//! `deep-exec-*`: the executor and the witness it builds, on honest programs the `isa` group does not draw: exponents
//! near the order of `g`, pointers that are no address, hints keyed past the bytecode, and loops of range checks,
//! shared cells, pointer walks, heap buffers and `KECCAK` rows, which the executor may run as parallel segments.

use crate::honest::{self, Witness, program, try_program};
use crate::{Cost, Ctx, Finding, Outcome, Source, Target, catch};
use isa::{BitsDest, KeccakFlags, Op, Program, RHint};
use primitives::field::{F64, F192};
use std::collections::HashMap;
use std::time::{Duration, Instant};
use verifier::layout::{KECCAK_INPUT_LAYOUTS, KECCAK_OUTPUT_LAYOUTS};

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "deep-exec-dlog",
        about: "an exponent hint on `g^n` for `n` of up to 44 bits, which `isa::Program::new` admits up to 64: the run writes `n`'s digits, in time that does not grow with `n`",
        cost: Cost::Medium,
        run: dlog,
    },
    &Target {
        name: "deep-exec-offset-deref",
        about: "`DEREF`s through a pointer that is no address, whose product with `g^o2` is one: the run takes the time of as many `DEREF`s through an address",
        cost: Cost::Medium,
        run: offset_deref,
    },
    &Target {
        name: "deep-exec-segments",
        about: "a loop of gadgets valid by construction (range checks on shared low cells, written or not, pointer walks, heap buffers, geometric arguments, `KECCAK` rows, back-solved `MUL`s), frames and globals on either side of the segments' `LOW`: the run and its proof are the serial run's, and the proof verifies",
        cost: Cost::Medium,
        run: segments,
    },
    &Target {
        name: "deep-exec-trap",
        about: "a loop that checks its argument against a hinted copy and spins on a mismatch, which no iteration has, the argument changing once past the iterations the executor checks: the run takes the serial run's time, not a segment's run to the step limit",
        cost: Cost::Heavy,
        run: trap,
    },
    &Target {
        name: "deep-exec-hint-pc",
        about: "a hint keyed at or past the bytecode's length, which no instruction runs: refused at load or ignored, never a panic",
        cost: Cost::Cheap,
        run: hint_pc,
    },
];

fn addr(i: u32) -> F192 {
    F192::new(isa::g_pow(i), 0, 0)
}

fn set(o: u32, v: F192) -> Op {
    Op::Set { o, k: v.into() }
}

/// `ops`, then `SET`s of cell 2 to one up to a power of two, the last the halt slot.
fn padded(mut ops: Vec<Op>) -> Vec<Op> {
    let len = (ops.len() + 1).next_power_of_two();
    ops.resize(len, set(2, F192::ONE));
    ops
}

/// The longest a run of a few thousand instructions may take.
const RUN_BUDGET: Duration = Duration::from_millis(250);

fn dlog(src: &mut Source, ctx: &Ctx) -> Outcome {
    let bits = src.range(1, 44) as u32;
    let n = 1u64 << (bits - 1) | src.u64() & ((1 << (bits - 1)) - 1);
    let nbits = src.range(bits as usize, 64) as u32;
    let digit_bits = src.range(1, 8) as u32;
    let digits = src.bool();
    ctx.note(format!(
        "exponent of {bits} bits, {}",
        if digits { "digits" } else { "bits" }
    ));
    let dest = BitsDest::Stack(8);
    let (hint, cells) = if digits {
        let ndigits = nbits.div_ceil(digit_bits);
        let hint = RHint::DigitDecomposeExp {
            value: 3,
            dst: dest,
            nbits,
            ndigits,
            digit_bits,
            start: 0,
            start_cell: None,
        };
        (hint, ndigits)
    } else {
        let hint = RHint::BitDecomposeExp {
            value: 3,
            bits: dest,
            nbits,
        };
        (hint, nbits)
    };
    let ops = padded(vec![
        set(3, F192::new(F64::G.pow(u128::from(n)).0, 0, 0)),
        set(2, F192::ONE),
    ]);
    let program = program(ops, HashMap::from([(1, vec![hint])]), 8 + cells);
    let start = Instant::now();
    let run = honest::execute(&program, &Vec::new(), src.public_input())?;
    let elapsed = start.elapsed();
    let detail = format!("n = {n:#x} ({bits} bits), nbits {nbits}, digits of {digit_bits} bits: {digits}");
    let run = run.map_err(|e| {
        Finding::high(
            "deep-exec-dlog: an honest exponent hint faults",
            format!("{e}\n{detail}"),
        )
    })?;
    let width = if digits { digit_bits } else { 1 };
    for j in 0..cells {
        let d = u128::from(n).checked_shr(j * width).unwrap_or(0) & ((1 << width) - 1);
        let want = if digits {
            addr(d as u32)
        } else {
            F192::new(d as u64, 0, 0)
        };
        if run.mem.word(8 + j as usize) != want {
            return Err(Finding::high(
                "deep-exec-dlog: an exponent hint writes a wrong digit",
                format!("digit {j}\n{detail}"),
            ));
        }
    }
    if elapsed > RUN_BUDGET {
        return Err(Finding::high(
            "deep-exec-dlog: the executor's time grows with the exponent a hint decomposes",
            format!("{elapsed:?} for a 4-instruction run\n{detail}"),
        ));
    }
    Ok(())
}

fn offset_deref(src: &mut Source, ctx: &Ctx) -> Outcome {
    let rows = 1 << src.range(10, 14);
    // Cell 3 holds `g^(x - o2)`: no address, and `DEREF 3 o2 c` reaches cell `x`. Cell 4 holds `g^x`.
    let x = 5;
    let o2 = src.range(x as usize + 1, 1 << 20) as u32;
    let run = |through_address: bool| {
        let (o1, o2) = if through_address { (4, 0) } else { (3, o2) };
        let mut ops = vec![
            set(2, F192::ONE),
            set(3, addr(x) * addr(o2).inv()),
            set(4, addr(x)),
            set(x, F192::new(7, 0, 0)),
        ];
        ops.extend((0..rows).map(|r| Op::Deref { o1, o2, o3: 8 + r }));
        let program = program(padded(ops), HashMap::new(), 8 + rows);
        let start = Instant::now();
        let run = honest::execute(&program, &Vec::new(), [F192::ZERO; 2])?;
        let elapsed = start.elapsed();
        let ok = run.is_ok_and(|r| r.unconstrained_reads.is_empty() && r.mem.word(8) == F192::new(7, 0, 0));
        Ok::<_, Finding>((ok, elapsed))
    };
    let (ok, fast) = run(true)?;
    let (ok_offset, slow) = run(false)?;
    ctx.note(format!("2^{} rows", rows.trailing_zeros()));
    if !ok || !ok_offset {
        return Err(Finding::high(
            "deep-exec-offset-deref: an honest DEREF faults",
            format!("o2 {o2}, through an address {ok}, through a product {ok_offset}"),
        ));
    }
    if slow > RUN_BUDGET / 4 && slow > 20 * fast {
        return Err(Finding::low(
            "deep-exec-offset-deref: a DEREF through a pointer that is no address is far slower",
            format!("{rows} rows, o2 {o2}: {slow:?} against {fast:?} through an address"),
        ));
    }
    Ok(())
}

fn hint_pc(src: &mut Source, ctx: &Ctx) -> Outcome {
    let ops = padded(vec![set(2, F192::ONE); src.range(1, 6)]);
    let len = ops.len() as u32;
    let pc = match src.below(3) {
        0 => len,
        1 => len + src.below(1 << 10) as u32,
        _ => u32::MAX - src.below(4) as u32,
    };
    let hints = HashMap::from([(pc, vec![RHint::Inverse { value: 2, dst: 3 }])]);
    let Ok(program) = try_program(ops, hints, 8) else {
        ctx.note("refused at load");
        return Ok(());
    };
    honest::execute(&program, &Vec::new(), src.public_input())
        .map(|_| ())
        .map_err(|f| f.in_context("deep-exec-hint-pc"))
}

/// The segments' own cells start here (`lean_vm_core`'s `segments::LOW`).
const LOW: u32 = 1 << 16;

// An iteration's frame: its own address, the next frame's, whether another iteration follows, the host's frame, one,
// then its arguments.
const SELF: u32 = 0;
const NEXT: u32 = 1;
const MORE: u32 = 2;
const HOST: u32 = 3;
const ONE: u32 = 4;
const ARGS: u32 = 5;

/// The loop's body, in frame offsets, with its hints by instruction index and the streams its iterations pop.
struct Body {
    code: Vec<Op>,
    hints: Vec<(usize, RHint)>,
    next: u32,
    witness: Witness,
    n: usize,
}

impl Body {
    fn fresh(&mut self, cells: u32) -> u32 {
        self.next += cells;
        self.next - cells
    }

    fn set(&mut self, v: F192) -> u32 {
        let c = self.fresh(1);
        self.code.push(set(c, v));
        c
    }

    /// A hint before the next instruction.
    fn hint(&mut self, h: RHint) {
        self.hints.push((self.code.len(), h));
    }

    /// A fresh cell that pops a stream of one word an iteration, `entry(k)` in iteration `k`.
    fn pop(&mut self, mut entry: impl FnMut(usize) -> Vec<F192>) -> u32 {
        let name = format!("s{}", self.witness.len());
        let entries: Vec<Vec<F192>> = (0..self.n).map(&mut entry).collect();
        let len = entries[0].len() as u32;
        let base = self.fresh(len);
        self.hint(RHint::WitnessStack {
            name: name.clone(),
            base,
            len,
        });
        self.witness.push((name, entries));
        base
    }

    /// An instruction's read of `c`, which has to be written.
    fn read(&mut self, c: u32) {
        let out = self.fresh(1);
        self.code.push(Op::Xor { a: c, b: ONE, c: out });
    }
}

/// The main frame's cells every iteration may reach: constants, cells nothing writes, cells written with one word by
/// whichever iteration touches them, and an array the loop walks.
struct Globals {
    consts: u32,
    unwritten: u32,
    written: u32,
    array: u32,
    /// Cells a region holds.
    cells: u32,
    word: F192,
}

fn gadget(src: &mut Source, b: &mut Body, g: &Globals, walker: Option<u32>, notes: &mut Vec<&'static str>) {
    match src.below(8) {
        // A range check: a `DEREF` through a hinted small address, its local cell written before, after or never.
        0 | 1 => {
            let region = if src.bool() { g.unwritten } else { g.written };
            let spread = src.range(1, g.cells as usize);
            let xs: Vec<u32> = (0..b.n).map(|_| src.below(spread) as u32).collect();
            let t = b.pop(|k| vec![addr(region + xs[k])]);
            let f = b.fresh(1);
            let write = region == g.written && src.bool();
            let first = src.bool();
            if write && first {
                b.code.push(set(f, g.word));
            }
            for _ in 0..src.range(1, 2) {
                b.code.push(Op::Deref { o1: t, o2: 0, o3: f });
            }
            if write && !first {
                b.code.push(set(f, g.word));
            }
            if src.chance(1, 4) {
                // A hint's read of the linked cell.
                let dst = b.fresh(1);
                b.hint(RHint::Inverse { value: f, dst });
                notes.push("reads a linked cell");
            }
            notes.push(if write { "range check, written" } else { "range check" });
        }
        // A constant of the main frame, or a half of the public input, copied and read.
        2 => {
            let (p, j) = if src.bool() {
                (ONE, src.below(2) as u32)
            } else {
                (b.set(addr(g.consts)), src.below(g.cells as usize) as u32)
            };
            let f = b.fresh(1);
            b.code.push(Op::Deref { o1: p, o2: j, o3: f });
            b.read(f);
            notes.push("global read");
        }
        // A `KECCAK` of zero words, its offsets aliased.
        3 => {
            let z = b.fresh(3);
            b.code.extend((0..3).map(|i| set(z + i, F192::ZERO)));
            let flags = KeccakFlags {
                input: src.below(KECCAK_INPUT_LAYOUTS.len()),
                output: src.below(KECCAK_OUTPUT_LAYOUTS.len()),
            };
            let mut o = [z; 10];
            for o in &mut o[..9] {
                *o = z + src.below(3) as u32;
            }
            let out = b.fresh(KECCAK_OUTPUT_LAYOUTS[flags.output].len() as u32);
            b.code.push(Op::Keccak { o, out, flags });
            notes.push("keccak");
        }
        // A buffer, a hinted word in it read back, and its last cell linked.
        4 => {
            let most = if src.chance(1, 8) { 4000 } else { 40 };
            let size = src.range(2, most) as u32;
            let ptr = b.fresh(1);
            if src.bool() {
                b.hint(RHint::Alloc { ptr, size });
            } else {
                let odd = src.chance(1, 8).then(|| src.below(b.n));
                let c = b.pop(|k| vec![addr(if odd == Some(k) { size + 1 } else { size })]);
                b.hint(RHint::AllocDyn { ptr, size: c });
                notes.push(if odd.is_some() { "unlike: buffer" } else { "dyn buffer" });
            }
            let lo = src.below(size as usize - 1) as u32;
            let name = format!("s{}", b.witness.len());
            let entries = (0..b.n).map(|_| vec![src.f192()]).collect();
            b.witness.push((name.clone(), entries));
            b.hint(RHint::WitnessHeap { name, ptr, lo, len: 1 });
            let (r, l) = (b.fresh(1), b.fresh(1));
            b.code.push(Op::Deref { o1: ptr, o2: lo, o3: r });
            b.read(r);
            b.code.push(Op::Deref {
                o1: ptr,
                o2: size - 1,
                o3: l,
            });
            notes.push("buffer");
        }
        // The array's cell of this iteration written or linked, and the previous one's linked.
        5 | 6 => {
            let Some(p) = walker else { return };
            let c = if src.bool() { b.set(g.word) } else { b.fresh(1) };
            b.code.push(Op::Deref { o1: p, o2: 0, o3: c });
            if src.bool() {
                let back = b.set(addr(1).inv());
                let (q, r) = (b.fresh(1), b.fresh(1));
                b.code.push(Op::Mul { a: p, b: back, c: q });
                b.code.push(Op::Deref { o1: q, o2: 0, o3: r });
                notes.push("walk, looks behind");
            }
            notes.push("walk");
        }
        // A back-solved product.
        _ => {
            let a = b.set(F192::new(src.u64().max(1), 0, 0));
            let c = b.set(src.f192());
            let x = b.fresh(1);
            b.code.push(Op::Mul { a, b: x, c });
            b.read(x);
        }
    }
}

fn segments(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = match src.below(4) {
        0 => src.range(22, 40),
        1 | 2 => src.range(40, 300),
        _ => src.range(300, 1500),
    };
    let mut notes = Vec::new();
    // The globals on either side of `LOW`.
    let region = src.range(1, 24) as u32;
    let base = match src.below(3) {
        0 => 16 + n as u32,
        1 => LOW - src.below(3 * region as usize) as u32,
        _ => LOW + src.below(1 << 10) as u32,
    };
    let g = Globals {
        consts: base,
        unwritten: base + region,
        written: base + 2 * region,
        array: base + 3 * region + 1,
        cells: region,
        word: value(src),
    };
    let globals_end = g.array + n as u32 + 2;

    // The arguments: a word times a factor each iteration, the first a pointer walking the array.
    let args = src.range(0, 3);
    let walks = args > 0 && src.bool();
    let first: Vec<F192> = (0..args)
        .map(|i| match (i, walks) {
            (0, true) => addr(g.array),
            _ => F192::new(src.u64().max(1), if src.bool() { 0 } else { src.u64() }, 0),
        })
        .collect();
    let factors: Vec<F192> = (0..args)
        .map(|i| match (i, walks) {
            (0, true) => addr(1),
            _ if src.chance(1, 3) => F192::ONE,
            _ => F192::new(src.u64().max(1), 0, 0),
        })
        .collect();
    let writes: Vec<usize> = (0..args).map(|_| src.range(1, 3)).collect();

    let mut b = Body {
        code: Vec::new(),
        hints: Vec::new(),
        next: ARGS + args as u32,
        witness: vec![(
            "loop".into(),
            (0..n).map(|k| vec![F192::new(u64::from(k + 1 < n), 0, 0)]).collect(),
        )],
        n,
    };
    b.hints.push((
        0,
        RHint::WitnessStack {
            name: "loop".into(),
            base: MORE,
            len: 1,
        },
    ));
    b.code.push(set(ONE, F192::ONE));
    let (stride_at, stride_cell) = (b.code.len(), b.fresh(1));
    b.code.push(set(stride_cell, F192::ZERO));
    b.code.push(Op::Mul {
        a: SELF,
        b: stride_cell,
        c: NEXT,
    });
    b.code.push(Op::Deref {
        o1: NEXT,
        o2: SELF,
        o3: NEXT,
    });
    b.code.push(Op::Deref {
        o1: NEXT,
        o2: HOST,
        o3: HOST,
    });
    for i in 0..args {
        let arg = ARGS + i as u32;
        let f = b.set(factors[i]);
        let a = b.fresh(1);
        b.code.push(Op::Mul { a: arg, b: f, c: a });
        for _ in 0..writes[i] {
            b.code.push(Op::Deref {
                o1: NEXT,
                o2: arg,
                o3: a,
            });
        }
    }
    for _ in 0..src.range(1, 10) {
        gadget(src, &mut b, &g, walks.then_some(ARGS), &mut notes);
    }
    let stride = b.next + 2 + src.below(6) as u32;
    b.code[stride_at] = set(stride_cell, addr(stride));

    // The frames: reserved by a hint past the main frame, or static in it, on either side of `LOW`.
    let frames = (n as u32 + 1) * stride;
    let reserved = src.bool();
    let (frame0, main_frame) = if reserved {
        (None, globals_end)
    } else {
        let frame0 = match src.below(3) {
            0 => globals_end,
            1 => globals_end.max(LOW.saturating_sub(stride * src.range(1, n + 1) as u32)),
            _ => globals_end.max(LOW) + src.below(1 << 12) as u32,
        };
        (Some(frame0), frame0 + frames + src.below(8) as u32)
    };
    notes.push(match (frame0, base < LOW) {
        (None, true) => "reserved frames, globals below LOW",
        (None, false) => "reserved frames, globals above LOW",
        (Some(f), _) if f + frames <= LOW => "static frames below LOW",
        (Some(f), _) if f < LOW => "static frames across LOW",
        (Some(_), _) => "static frames above LOW",
    });

    // The host, in the main frame: cell 2 holds one, its own address; 3 a jump target, 4 the first frame, 5 the
    // frames' count, then the arguments' first words.
    let mut ops = vec![set(2, F192::ONE)];
    let mut hints: HashMap<u32, Vec<RHint>> = HashMap::new();
    ops.extend((0..region).map(|j| set(g.consts + j, F192::new(u64::from(j) + 3, 0, 0))));
    match frame0 {
        Some(frame0) => ops.push(set(4, addr(frame0))),
        None => {
            ops.push(set(5, addr(n as u32 + 1)));
            let frames = RHint::AllocFrames {
                ptr: 4,
                size: stride,
                end: 5,
                start_inverse: verifier::K(1),
                tail: src.below(8) as u32,
            };
            hints.insert(ops.len() as u32, vec![frames]);
        }
    }
    ops.push(Op::Deref { o1: 4, o2: SELF, o3: 4 });
    ops.push(Op::Deref { o1: 4, o2: HOST, o3: 2 });
    for i in 0..args {
        let (cell, arg) = (8 + i as u32, ARGS + i as u32);
        ops.push(set(cell, first[i]));
        ops.extend((0..writes[i]).map(|_| Op::Deref {
            o1: 4,
            o2: arg,
            o3: cell,
        }));
    }
    let head = ops.len() as u32 + 2;
    ops.push(set(3, addr(head)));
    ops.push(Op::Jump { oc: 2, od: 3, of: 4 });
    // The body's end: back to the head in the next frame, or out to the host past the body.
    let exit = head + b.code.len() as u32 + 4;
    let (to_head, to_exit) = (b.set(addr(head)), b.fresh(1));
    b.code.push(Op::Jump {
        oc: MORE,
        od: to_head,
        of: NEXT,
    });
    b.code.push(set(to_exit, addr(exit)));
    b.code.push(Op::Jump {
        oc: ONE,
        od: to_exit,
        of: HOST,
    });
    assert!(b.next <= stride && exit == head + b.code.len() as u32);
    for (at, h) in b.hints {
        hints.entry(head + at as u32).or_default().push(h);
    }
    ops.extend(b.code);
    let program = program(padded(ops), hints, main_frame);
    let witness = b.witness;
    let public_input = src.public_input();
    for note in &notes {
        ctx.note(*note);
    }
    let detail = |what: &str| {
        format!(
            "{what}\n{n} iterations, stride {stride}, frames {frame0:?}, globals at {base}, {} threads, {notes:?}\n{}",
            crate::pick::threads(),
            program.__to_text()
        )
    };

    lean_vm_core::cpu::__take_segment_loops();
    let run = honest::execute(&program, &witness, public_input)?;
    let (dispatched, merged, _) = lean_vm_core::cpu::__take_segment_loops();
    ctx.note(match (dispatched, merged) {
        (0, _) => "segments: none",
        (d, m) if d == m => "segments: merged",
        _ => "segments: fell back",
    });
    let run = match run {
        Ok(run) if run.unconstrained_reads.is_empty() => run,
        Ok(run) => {
            return Err(Finding::high(
                "deep-exec-segments: a loop valid by construction reads unwritten cells",
                detail(&format!(
                    "{:?}",
                    &run.unconstrained_reads[..run.unconstrained_reads.len().min(8)]
                )),
            ));
        }
        Err(e) => {
            return Err(Finding::high(
                "deep-exec-segments: a loop valid by construction faults",
                detail(&e.to_string()),
            ));
        }
    };
    let serial_program = serial(&program);
    let serial = honest::execute(&serial_program, &witness, public_input)?
        .map_err(|e| Finding::high("deep-exec-segments: the serial run faults", detail(&e.to_string())))?;
    let differs =
        |what: String| Finding::high("deep-exec-segments: the run differs from the serial one", detail(&what));
    if (run.cycles, run.mem_used, run.mem.len(), run.rows())
        != (serial.cycles, serial.mem_used, serial.mem.len(), serial.rows())
    {
        return Err(differs(format!(
            "cycles {} / {}, cells {} / {}, rows {:?} / {:?}",
            run.cycles,
            serial.cycles,
            run.mem_used,
            serial.mem_used,
            run.rows(),
            serial.rows()
        )));
    }
    if let Some(i) = (0..run.mem_used).find(|&i| run.mem.word(i) != serial.mem.word(i)) {
        return Err(differs(format!("cell {i}")));
    }
    if run.mem.len() > 1 << 21 {
        ctx.note("past the proving cap");
        return Ok(());
    }
    drop((run, serial));
    // The access counts are in the proof alone: the serial program proves to the same bytes.
    let rate = src.log_inv_rate();
    let prove = |program: &Program| {
        catch(|| honest::prove(program, &witness, public_input, rate))
            .map_err(|f| f.in_context("deep-exec-segments: prove panics on a valid run"))?
            .map_err(|e| Finding::high("deep-exec-segments: prove refuses a valid run", detail(&e)))
    };
    let (proof, _) = prove(&program)?;
    honest::verify(&program, public_input, &proof)
        .map_err(|e| Finding::high("deep-exec-segments: an honest proof is rejected", detail(&e)))?;
    if dispatched > 0 && proof != prove(&serial_program)?.0 {
        return Err(differs(format!("rate {rate}: the proofs differ")));
    }
    Ok(())
}

/// The program with a `Print` hint on its halt pc, which never runs: a printing program runs no segment.
fn serial(program: &Program) -> Program {
    let mut c = (**program).clone();
    let halt = c.prog.len() as u32 - 1;
    c.hints.entry(halt).or_default().push(RHint::Print {
        label: "serial".into(),
        cell: 0,
    });
    Program::from(c)
}

/// A word: zero, small, in `K`, or any.
fn value(src: &mut Source) -> F192 {
    match src.below(4) {
        0 => F192::ZERO,
        1 => F192::new(src.below(4) as u64, 0, 0),
        2 => F192::new(src.edgy_u64(), 0, 0),
        _ => src.f192(),
    }
}

/// The loop of `deep-exec-trap`, of `n` iterations in static frames above `LOW`: its argument is one up to iteration
/// `change`, then two, each iteration taking the next one's from a stream and checking its own against another.
fn trap_program(n: usize, change: usize) -> (Program, Witness) {
    const ARG: u32 = ARGS;
    let (stride, frame0) = (16, LOW + 64);
    let value = |k: usize| F192::new(if k <= change { 1 } else { 2 }, 0, 0);
    let stack = |name: &str, base| RHint::WitnessStack {
        name: name.into(),
        base,
        len: 1,
    };
    // The host's seven instructions come first.
    let head = 7;
    let body = [
        set(ONE, F192::ONE),
        set(6, addr(stride)),
        Op::Mul { a: SELF, b: 6, c: NEXT },
        Op::Deref {
            o1: NEXT,
            o2: SELF,
            o3: NEXT,
        },
        Op::Deref {
            o1: NEXT,
            o2: HOST,
            o3: HOST,
        },
        Op::Deref {
            o1: NEXT,
            o2: ARG,
            o3: 7,
        },
        // Zero in every iteration: the argument is the hinted copy.
        Op::Xor { a: ARG, b: 8, c: 9 },
        set(10, addr(head + 13)),
        Op::Jump {
            oc: 9,
            od: 10,
            of: SELF,
        },
        set(11, addr(head)),
        Op::Jump {
            oc: MORE,
            od: 11,
            of: NEXT,
        },
        set(12, addr(head + 14)),
        Op::Jump {
            oc: ONE,
            od: 12,
            of: HOST,
        },
        // The trap: a jump to itself.
        Op::Jump {
            oc: ONE,
            od: 10,
            of: SELF,
        },
    ];
    let mut ops = vec![
        set(2, F192::ONE),
        set(4, addr(frame0)),
        Op::Deref { o1: 4, o2: SELF, o3: 4 },
        Op::Deref { o1: 4, o2: HOST, o3: 2 },
        Op::Deref { o1: 4, o2: ARG, o3: 2 },
    ];
    ops.push(set(3, addr(head)));
    ops.push(Op::Jump { oc: 2, od: 3, of: 4 });
    assert_eq!(ops.len() as u32, head);
    ops.extend(body);
    let hints = HashMap::from([(head, vec![stack("loop", MORE), stack("next", 7), stack("copy", 8)])]);
    let entries = |f: &dyn Fn(usize) -> F192| (0..n).map(|k| vec![f(k)]).collect::<Vec<_>>();
    let witness = vec![
        ("loop".to_string(), entries(&|k| F192::new(u64::from(k + 1 < n), 0, 0))),
        ("next".to_string(), entries(&|k| value(k + 1))),
        ("copy".to_string(), entries(&value)),
    ];
    let main_frame = frame0 + (n as u32 + 1) * stride;
    (program(padded(ops), hints, main_frame), witness)
}

fn trap(src: &mut Source, ctx: &Ctx) -> Outcome {
    // Two segments at two threads or more: only the second, which starts past the change, is mispredicted.
    let n = src.range(22, 29);
    let change = src.range(6, 9);
    if !crate::fits_memory(20 << 30) {
        ctx.note("past the memory limit");
        return Ok(());
    }
    let (program, witness) = trap_program(n, change);
    let time = |program: &Program| {
        let start = Instant::now();
        let run = honest::execute(program, &witness, [F192::ZERO; 2])?;
        let ok = run.is_ok_and(|r| r.unconstrained_reads.is_empty());
        Ok::<_, Finding>((ok, start.elapsed()))
    };
    let (ok_serial, serial_time) = time(&serial(&program))?;
    lean_vm_core::cpu::__take_segment_loops();
    let (ok, elapsed) = time(&program)?;
    let (dispatched, merged, _) = lean_vm_core::cpu::__take_segment_loops();
    ctx.note(format!("dispatched {dispatched}, merged {merged}"));
    if !ok || !ok_serial {
        return Err(Finding::high(
            "deep-exec-trap: a loop valid by construction faults",
            format!("{n} iterations, the argument changes after {change}"),
        ));
    }
    if elapsed > RUN_BUDGET && elapsed > 20 * serial_time {
        return Err(Finding::high(
            "deep-exec-trap: a mispredicted segment runs to the step limit",
            format!(
                "{n} iterations, the argument changes after iteration {change}: {elapsed:?} with segments \
                 ({dispatched} loops dispatched, {merged} merged), {serial_time:?} serially, {} threads",
                crate::pick::threads()
            ),
        ));
    }
    Ok(())
}
