//! Deep liveness hunts on the prover's numeric edges: exponents that wrap the order of `g`, addresses no allocation
//! announced, access counts far past the cells and the bytecode, zero and edge words where the prover inverts,
//! multiplies or skips, and the field kernels on every pairing of edge words.
//!
//! A case is its first bytes, so `repro --input` of a few bytes names one: the scenario, then its sizes.

use crate::honest::{self, Witness, fault_kind};
use crate::targets::isa::{Case, check_run, repro};
use crate::{Cost, Ctx, Finding, Outcome, Source, Target, catch};
use isa::{Op, RHint};
use primitives::field::{F64, F192};
use std::collections::HashMap;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "deep-numeric-programs",
        about: "programs valid by construction on numeric edges: DEREF pointers that wrap the order of g, frames and cells no allocation announced (the discrete-log path), a cell read far more often than there are cells, edge words under XOR, MUL, the back-solve and the inverse hint, JUMP conditions and value columns zero in runs around the lane kernels' widths: each runs, proves, verifies, and proves alike in another tier",
        cost: Cost::Heavy,
        run: programs,
    },
    &Target {
        name: "deep-numeric-kernels",
        about: "the field kernels of this build's target features on every pairing of edge words (zero, one, g, the reduction's 0x1B, single bits, runs of ones, y, y^2), in every lane: K and E against bit loops, the eight-lane kernels and the AVX2 and AVX-512 lane types against the scalars",
        cost: Cost::Cheap,
        run: kernels,
    },
    &Target {
        name: "deep-numeric-inputs",
        about: "a public input half past 128 bits, which the executor runs on: the prover refuses it with an error, not a panic",
        cost: Cost::Medium,
        run: inputs,
    },
];

/// `g^e` for any exponent, as a machine word.
fn gpow(e: u128) -> F192 {
    F192::from(F64::G.pow(e))
}

fn k(v: u64) -> F192 {
    F192::new(v, 0, 0)
}

fn set(o: u32, v: F192) -> Op {
    Op::Set { o, k: v.into() }
}

fn xor(a: u32, b: u32, c: u32) -> Op {
    Op::Xor { a, b, c }
}

fn mul(a: u32, b: u32, c: u32) -> Op {
    Op::Mul { a, b, c }
}

fn deref(o1: u32, o2: u32, o3: u32) -> Op {
    Op::Deref { o1, o2, o3 }
}

fn jump(oc: u32, od: u32, of: u32) -> Op {
    Op::Jump { oc, od, of }
}

/// A word on an edge of the field: zero, one, `y`, `y^2`, all ones, one limb, or drawn.
fn special(src: &mut Source) -> F192 {
    match src.below(10) {
        0 => F192::ZERO,
        1 => F192::ONE,
        2 => F192::Y,
        3 => F192::Y.square(),
        4 => F192::new(u64::MAX, u64::MAX, u64::MAX),
        5 => F192::new(0, 0, src.edgy_u64()),
        6 => F192::new(0, src.edgy_u64(), 0),
        7 => k(src.edgy_u64()),
        8 => F192::new(src.edgy_u64(), src.edgy_u64(), src.edgy_u64()),
        _ => src.f192(),
    }
}

/// A program being written: main's cells are `0..`, cell 2 holds `1` (a taken condition, the address `g^0`, the
/// frame pointer of main) and cell 3 holds `0`.
struct Asm {
    ops: Vec<Op>,
    hints: HashMap<u32, Vec<RHint>>,
    witness: Witness,
    /// The next cell of main no instruction names yet.
    next: u32,
}

const ONE: u32 = 2;
const ZERO: u32 = 3;

impl Asm {
    fn new() -> Self {
        Self {
            ops: vec![set(ONE, F192::ONE), set(ZERO, F192::ZERO)],
            hints: HashMap::new(),
            witness: Vec::new(),
            next: 4,
        }
    }

    fn pc(&self) -> u32 {
        self.ops.len() as u32
    }

    /// `n` fresh cells of main: the first.
    fn cells(&mut self, n: u32) -> u32 {
        let first = self.next;
        self.next += n;
        first
    }

    /// A fresh cell of main holding `v`.
    fn constant(&mut self, v: F192) -> u32 {
        let c = self.cells(1);
        self.ops.push(set(c, v));
        c
    }

    /// `hint` before the next instruction.
    fn hint(&mut self, hint: RHint) {
        self.hints.entry(self.pc()).or_default().push(hint);
    }

    /// Fault unless cell `c` holds `want`: an `XOR` of it with zero into a cell that holds `want`.
    fn expect(&mut self, c: u32, want: F192) {
        let e = self.constant(want);
        self.ops.push(xor(c, ZERO, e));
    }

    /// The case: the code padded with `SET`s of cell 2 to a power of two, the halt its last slot, main's frame at
    /// least `main_frame` cells.
    fn case(mut self, main_frame: u32, public_input: [F192; 2]) -> Case {
        let len = (self.ops.len() + 1).next_power_of_two();
        self.ops.resize(len, set(ONE, F192::ONE));
        Case {
            program: honest::program(self.ops, self.hints, main_frame.max(self.next)),
            witness: self.witness,
            public_input,
            valid: true,
        }
    }
}

const SCENARIOS: &[&str] = &[
    "range check",
    "deref wraps",
    "far frame",
    "far cell",
    "counts",
    "words",
    "jump conditions",
    "zero",
    "runs",
];

fn programs(src: &mut Source, ctx: &Ctx) -> Outcome {
    let which = src.below(SCENARIOS.len());
    ctx.note(SCENARIOS[which]);
    let case = match which {
        0 => range_check(src, ctx),
        1 => deref_wraps(src),
        2 => far_frame(src, ctx),
        3 => far_cell(src, ctx),
        4 => counts(src, ctx),
        5 => words(src),
        6 => jump_conditions(src),
        7 => zero(src),
        _ => runs(src, ctx),
    };
    prove_valid(src, ctx, &case, SCENARIOS[which])
}

/// The oracle on a program valid by construction: it runs, reads no unwritten cell, proves and verifies. Within the
/// isa group's caps the proof is its oracle's (`honest::prove_honest`, which proves again in another mode); past them
/// it is proven once, at rate 1, if the worker's memory allows.
fn prove_valid(src: &mut Source, ctx: &Ctx, case: &Case, what: &str) -> Outcome {
    let what = format!("deep-numeric {what}");
    let fail = |key: String, detail: String| Finding::high(key, format!("{detail}\n{}", repro(case)));
    let run = honest::execute(&case.program, &case.witness, case.public_input)
        .map_err(|f| fail(format!("{what}: {}", f.key), f.detail))?;
    let exec = match &run {
        Ok(exec) => exec,
        Err(e) => {
            return Err(fail(
                format!(
                    "{what}: a program valid by construction faults: {}",
                    fault_kind(&e.fault)
                ),
                e.to_string(),
            ));
        }
    };
    let (mem, cycles, rows) = (exec.mem.len(), exec.cycles, exec.rows());
    ctx.note(format!("memory 2^{}", mem.trailing_zeros()));
    if mem <= 1 << honest::PROVE_MAX_LOG_MEM && cycles <= honest::PROVE_MAX_CYCLES {
        return check_run(src, ctx, case, &what, run).map(|_| ());
    }
    if !exec.unconstrained_reads.is_empty() {
        return Err(fail(
            format!("{what}: a program valid by construction reads unwritten cells"),
            format!(
                "{:?}",
                &exec.unconstrained_reads[..exec.unconstrained_reads.len().min(8)]
            ),
        ));
    }
    drop(run);
    let log_bytecode = case.program.prog.len().trailing_zeros() as usize;
    let mu = lean_vm_core::cpu::layout_of(log_bytecode, mem.trailing_zeros() as usize, rows)
        .shape
        .mu;
    if mu > 26 || !crate::fits_memory((256 << 20) + (40usize << mu)) {
        ctx.note("past the memory limit");
        return Ok(());
    }
    ctx.note(format!(
        "stack 2^{mu}, cycles 2^{}",
        cycles.next_power_of_two().trailing_zeros()
    ));
    let proof = match catch(|| honest::prove(&case.program, &case.witness, case.public_input, 1)) {
        Ok(Ok((proof, _))) => proof,
        Ok(Err(e)) => {
            return Err(fail(
                format!("{what}: prove refuses a valid run: {}", crate::findings::normalize(&e)),
                e,
            ));
        }
        Err(f) => {
            return Err(fail(
                format!("{what}: prove panics on a valid run: {}", f.key),
                f.detail,
            ));
        }
    };
    honest::verify(&case.program, case.public_input, &proof)
        .map_err(|e| fail(format!("{what}: an honest proof is rejected: {e}"), String::new()))?;
    // Now and then (always at depth 2) again in another tier this build runs here: the same bytes.
    if let Some(tier) = crate::pick::other_tier(src).filter(|_| ctx.depth >= 2 || src.bool()) {
        ctx.note(format!("recheck in {tier:?}"));
        let prove = || honest::prove(&case.program, &case.witness, case.public_input, 1);
        let again = catch(|| dispatch::__with_tier(tier, prove));
        if !matches!(&again, Ok(Ok((again, _))) if *again == proof) {
            return Err(fail(
                format!("{what}: determinism: another tier proves a large run differently"),
                format!("{tier:?} against {}", crate::pick::case_env()),
            ));
        }
    }
    Ok(())
}

/// The guest's range check of an exponent, `v < bound`: the complement `g^(bound - 1 - v)` is back-solved by a `MUL`
/// and a `DEREF` through it touches cell `bound - 1 - v`, at both ends of the range and at bounds either side of the
/// executor's tables' strides. The cell and the local one stay linked and unwritten, or take a word later.
fn range_check(src: &mut Source, ctx: &Ctx) -> Case {
    let mut a = Asm::new();
    let mut given = Vec::new();
    for _ in 0..src.range(1, 6) {
        let bound = far(src, max_far(ctx).min(20)) + 1;
        let v = match src.below(4) {
            0 => 0,
            1 => bound - 1,
            2 => bound - 1 - src.below(130.min(bound as usize)) as u32,
            _ => src.below(bound as usize) as u32,
        };
        let (value, top) = (a.constant(gpow(v.into())), a.constant(gpow((bound - 1).into())));
        let (complement, local) = (a.cells(1), a.cells(1));
        a.ops.push(mul(value, complement, top));
        a.ops.push(deref(complement, 0, local));
        // Past main's cells, now and then the local cell gives the touched one a word, once.
        let touched = bound - 1 - v;
        if touched >= 1 << 12 && !given.contains(&touched) && src.bool() {
            given.push(touched);
            a.ops.push(set(local, special(src)));
        }
    }
    a.case(0, src.public_input())
}

/// A `DEREF` whose pointer is no address of the run, `g^(-d)` for a `d` up to `2^32`, and whose offset `o2` brings the
/// product back onto a cell: the address is the product, in the executor as on the bus.
fn deref_wraps(src: &mut Source) -> Case {
    let mut a = Asm::new();
    for _ in 0..src.range(1, 6) {
        let target = a.constant(special(src));
        let d = match src.below(3) {
            0 => src.range(1, 64) as u32,
            1 => u32::MAX - target - src.below(4) as u32,
            _ => src.u32() % (u32::MAX - target),
        }
        .max(1);
        let pointer = a.constant(F192::from(F64::G.pow(d.into()).inv()));
        let local = a.cells(1);
        // Now and then the local cell is written first, to the same word: the `DEREF` then checks.
        if src.bool() {
            a.ops.push(xor(target, ZERO, local));
        }
        a.ops.push(deref(pointer, d + target, local));
        a.ops.push(xor(local, target, ZERO));
    }
    a.case(0, src.public_input())
}

/// A frame pointer at, or either side of, a multiple of the executor's tables' strides, up to `2^max_log`.
fn far(src: &mut Source, max_log: usize) -> u32 {
    let base = match src.below(4) {
        0 => 1 << src.range(7, max_log),
        1 => (1 << 17) * src.range(1, 1 << (max_log - 17)),
        2 => 64 * src.range(2, 1 << (max_log - 6)),
        _ => src.range(128, 1 << max_log),
    };
    (base + src.below(3)).saturating_sub(1).clamp(128, (1 << max_log) - 64) as u32
}

fn max_far(ctx: &Ctx) -> usize {
    match ctx.depth {
        0 => 18,
        1 => 21,
        _ => 23,
    }
}

/// A call into a frame that no allocation announced, past every cell main's frame covers: the executor finds the frame
/// pointer by a discrete logarithm, and the frame's cells grow the memory.
fn far_frame(src: &mut Source, ctx: &Ctx) -> Case {
    let mut a = Asm::new();
    let frame = far(src, max_far(ctx));
    let (target, fp) = (a.cells(1), a.constant(gpow(frame.into())));
    let call = a.ops.len();
    a.ops.push(set(target, F192::ZERO));
    a.ops.push(jump(ONE, target, fp));
    // The callee, in its own cells: a word, its square, and the way back to main's frame.
    let callee = a.pc();
    let word = special(src);
    a.ops.push(set(0, word));
    a.ops.push(mul(0, 0, 1));
    a.ops.push(set(2, F192::ONE));
    let back = a.pc() + 2;
    a.ops.push(set(3, gpow(back.into())));
    a.ops.push(jump(2, 3, 2));
    a.ops[call] = set(target, gpow(callee.into()));
    a.case(0, src.public_input())
}

/// `DEREF`s of cells far past main's frame through pointers `SET` as immediates: each address is found by a discrete
/// logarithm, stores then reads.
fn far_cell(src: &mut Source, ctx: &Ctx) -> Case {
    let mut a = Asm::new();
    let mut seen = Vec::new();
    for _ in 0..src.range(1, 4) {
        let cell = far(src, max_far(ctx));
        if seen.contains(&cell) {
            continue;
        }
        seen.push(cell);
        let split = src.below(cell as usize + 1) as u32;
        let pointer = a.constant(gpow((cell - split).into()));
        let word = a.constant(special(src));
        a.ops.push(deref(pointer, split, word));
        let back = a.cells(1);
        a.ops.push(deref(pointer, split, back));
        a.ops.push(xor(back, word, ZERO));
    }
    a.case(0, src.public_input())
}

/// A loop of `n` frames, each reading one cell of main `reads` times: that cell's count, and each loop pc's, is far
/// past the cells and the bytecode, so the `g`-powers the fills look up are as many as the counts. With a stream
/// popped once an iteration the executor may run it as segments.
fn counts(src: &mut Source, ctx: &Ctx) -> Case {
    const STRIDE: u32 = 16;
    let max = if ctx.depth == 0 { 200 } else { 6000 };
    let n = match src.below(if ctx.depth >= 2 { 4 } else { 3 }) {
        0 => src.range(1, 40),
        // Past the isa group's caps: a bytecode of a few dozen instructions under tables of millions of rows.
        3 => src.range(max, 120_000),
        _ => src.range(1, max),
    } as u32;
    let reads = src.range(1, if n as usize > max { 4 } else { 24 }) as u32;
    let streamed = src.bool();
    let mut a = Asm::new();
    let read = a.constant(special(src));
    let (target, first) = (a.cells(1), a.cells(1));
    let base = 64 + src.below(3) as u32 * 65_536;
    a.ops.push(set(first, gpow(base.into())));
    // Frame 0's own address and its index `g^0`.
    a.ops.push(deref(first, 0, first));
    a.ops.push(deref(first, 1, ONE));
    let enter = a.ops.len();
    a.ops.push(set(target, F192::ZERO));
    a.ops.push(jump(ONE, target, first));
    // An iteration, in its frame: 0 its address, 1 its index, 2 and 3 the next frame's, 4 the condition.
    let top = a.pc();
    a.ops[enter] = set(target, gpow(top.into()));
    if streamed {
        a.hint(RHint::WitnessStack {
            name: "loop".into(),
            base: 8,
            len: 1,
        });
        a.witness
            .push(("loop".into(), (0..n).map(|_| vec![special(src)]).collect()));
    }
    a.ops.push(set(6, gpow(read.into())));
    for _ in 0..reads {
        a.ops.push(deref(6, 0, 5));
    }
    a.ops.extend([
        set(9, gpow(STRIDE.into())),
        mul(0, 9, 2),
        set(10, gpow(1)),
        mul(1, 10, 3),
        set(11, gpow(n.into())),
        xor(3, 11, 4),
        deref(2, 0, 2),
        deref(2, 1, 3),
        set(7, gpow(top.into())),
        jump(4, 7, 2),
        set(13, F192::ONE),
    ]);
    let back = a.pc() + 2;
    a.ops.push(set(12, gpow(back.into())));
    a.ops.push(jump(0, 12, 13));
    // All the frames inside main's, as reserved ones are, or past it.
    let main_frame = if src.bool() { base + (n + 1) * STRIDE } else { 0 };
    a.case(main_frame, src.public_input())
}

/// Special words under `XOR`, `MUL`, the back-solve of a `MUL` and the `Inverse` hint, each result checked.
fn words(src: &mut Source) -> Case {
    let mut a = Asm::new();
    for _ in 0..src.range(1, 12) {
        let (x, y) = (special(src), special(src));
        let (cx, cy) = (a.constant(x), a.constant(y));
        let out = a.cells(1);
        match src.below(4) {
            0 => {
                a.ops.push(xor(cx, cy, out));
                a.expect(out, x + y);
            }
            1 => {
                a.ops.push(mul(cx, cy, out));
                a.expect(out, x * y);
            }
            2 => {
                // `out` is the quotient `y / x`, back-solved.
                if !x.is_zero() {
                    a.ops.push(if src.bool() { mul(cx, out, cy) } else { mul(out, cx, cy) });
                    a.expect(out, y * x.inv());
                }
            }
            _ => {
                a.hint(RHint::Inverse { value: cx, dst: out });
                a.ops.push(mul(cx, out, a.next));
                let product = a.cells(1);
                a.expect(product, if x.is_zero() { F192::ZERO } else { F192::ONE });
                a.expect(out, x.inv());
            }
        }
    }
    a.case(0, src.public_input())
}

/// `JUMP` rows whose conditions are zero or special words of `K` in drawn runs, each taken one landing on the next
/// instruction: the table inverts the nonzero conditions of a run of rows at once.
fn jump_conditions(src: &mut Source) -> Case {
    let mut a = Asm::new();
    let n = src.range(1, 200);
    let period = src.range(1, 40);
    let kind = src.below(4);
    let nonzero = a.constant(k(match src.below(4) {
        0 => 1,
        1 => u64::MAX,
        2 => 1 << 63,
        _ => src.edgy_u64().max(1),
    }));
    let target = a.cells(n as u32);
    for j in 0..n {
        let taken = match kind {
            0 => true,
            1 => j % period == 0,
            2 => j % period != 0,
            _ => src.bool(),
        };
        let t = target + j as u32;
        a.ops.push(set(t, gpow(u128::from(a.pc()) + 2)));
        a.ops.push(jump(if taken { nonzero } else { ZERO }, t, ONE));
    }
    a.case(0, src.public_input())
}

/// Every word zero but the ones an address needs: zero immediates, sums, products, conditions and public input, so
/// each value column is zero on every row.
fn zero(src: &mut Source) -> Case {
    let mut a = Asm::new();
    let pointer = a.constant(gpow(ZERO.into()));
    for _ in 0..src.range(0, 300) {
        let out = a.cells(1);
        let op = match src.below(5) {
            0 => set(out, F192::ZERO),
            1 => xor(ZERO, ZERO, out),
            2 => mul(ZERO, ZERO, out),
            3 => deref(pointer, 0, out),
            _ => jump(ZERO, ZERO, ZERO),
        };
        a.ops.push(op);
    }
    a.case(0, [F192::ZERO; 2])
}

/// Tables whose value columns hold runs of zero and runs of edge words, of lengths at and around the lane kernels'
/// eight and sixteen rows: the leaves skip a product whose factor is zero on a whole group of rows, the `JUMP` table
/// inverts a run's nonzero conditions at once, and each tier's lanes see every edge word.
fn runs(src: &mut Source, ctx: &Ctx) -> Case {
    let mut a = Asm::new();
    let rows = src.range(64, if ctx.depth == 0 { 600 } else { 6000 });
    let zero_odds = src.range(1, 4) as u32;
    while a.ops.len() < rows {
        let run = *src.pick(&[1, 7, 8, 9, 15, 16, 17, 33, 64]);
        let word = |src: &mut Source| {
            if src.chance(zero_odds, 4) {
                F192::ZERO
            } else {
                special(src)
            }
        };
        let (x, y) = (word(src), word(src));
        let (cx, cy) = (a.constant(x), a.constant(y));
        // A condition in `K`, and the way to the next instruction when it is taken.
        let condition = a.constant(k(x.c0));
        match src.below(4) {
            0 => {
                for _ in 0..run {
                    let out = a.cells(1);
                    a.ops.push(xor(cx, cy, out));
                }
            }
            1 => {
                for _ in 0..run {
                    let out = a.cells(1);
                    a.ops.push(mul(cx, cy, out));
                }
            }
            2 => {
                let pointer = a.constant(gpow(cx.into()));
                for _ in 0..run {
                    let out = a.cells(1);
                    a.ops.push(deref(pointer, 0, out));
                }
            }
            _ => {
                for _ in 0..run {
                    let target = a.constant(gpow(u128::from(a.pc()) + 2));
                    a.ops.push(jump(condition, target, ONE));
                }
            }
        }
    }
    a.case(0, src.public_input())
}

/// A public input half past 128 bits has no statement bytes: the executor runs on it, and the prover has to refuse it
/// with an error.
fn inputs(src: &mut Source, _: &Ctx) -> Outcome {
    let mut a = Asm::new();
    a.constant(special(src));
    let top = src.edgy_u64().max(1);
    let case = a.case(0, [F192::new(src.u64(), src.u64(), top), k(1)]);
    match catch(|| honest::prove(&case.program, &case.witness, case.public_input, 1)) {
        Ok(Err(_)) => Ok(()),
        Ok(Ok(_)) => Err(Finding::high(
            "a public input past 128 bits is proven",
            format!("{:?}", case.public_input),
        )),
        Err(f) => Err(f.in_context("prove on a public input past 128 bits, which the executor runs")),
    }
}

/// The words of `K` a carry-less product or its reduction can treat apart: zero, one, `g`, the reduction's `0x1B` and
/// its neighbours, the top bit, each half's edges, runs of ones from either end, alternating bits.
fn edge_words() -> Vec<u64> {
    let mut words = vec![
        0,
        1,
        2,
        3,
        0x1B,
        0x1A,
        0x36,
        0x0D,
        1 << 31,
        1 << 32,
        1 << 59,
        1 << 60,
        1 << 62,
        1 << 63,
        (1 << 63) | 1,
        (1 << 63) | 0x1B,
        u64::MAX,
        u64::MAX - 1,
        u64::MAX >> 1,
        u64::MAX << 32,
        u64::MAX >> 32,
        u64::MAX << 60,
        0xAAAA_AAAA_AAAA_AAAA,
        0x5555_5555_5555_5555,
        0x0123_4567_89AB_CDEF,
    ];
    // `g^64 = 0x1B` and `g^-1`, which fold once.
    words.extend([F64::G.pow(64).0, F64::G.inv().0, F64::G.pow(u128::from(u64::MAX) - 2).0]);
    words
}

/// The elements of `E` whose limbs are each one of eight edge words.
fn edge_elements() -> Vec<F192> {
    let limbs = [
        0,
        1,
        0x1B,
        1 << 63,
        u64::MAX,
        u64::MAX << 60,
        0xAAAA_AAAA_AAAA_AAAA,
        F64::G.inv().0,
    ];
    let mut out = Vec::with_capacity(512);
    for c2 in limbs {
        for c1 in limbs {
            out.extend(limbs.map(|c0| F192::new(c0, c1, c2)));
        }
    }
    out
}

/// The carry-less product, a bit at a time.
fn clmul_ref(a: u64, b: u64) -> u128 {
    (0..64)
        .filter(|i| a >> i & 1 == 1)
        .fold(0, |acc, i| acc ^ u128::from(b) << i)
}

/// Long division by `x^64 + x^4 + x^3 + x + 1`, a bit at a time.
fn reduce_ref(mut p: u128) -> u64 {
    for i in (64..128).rev() {
        if p >> i & 1 == 1 {
            p ^= (0x1B << (i - 64)) | (1 << i);
        }
    }
    p as u64
}

fn mul_k_ref(a: u64, b: u64) -> u64 {
    reduce_ref(clmul_ref(a, b))
}

/// The schoolbook product in `E`, then `y^3 = y + 1` and `y^4 = y^2 + y`.
fn mul_e_ref(a: F192, b: F192) -> F192 {
    let (a, b) = (a.to_limbs(), b.to_limbs());
    let mut p = [0u128; 5];
    for i in 0..3 {
        for j in 0..3 {
            p[i + j] ^= clmul_ref(a[i], b[j]);
        }
    }
    F192::new(
        reduce_ref(p[0] ^ p[3]),
        reduce_ref(p[1] ^ p[3] ^ p[4]),
        reduce_ref(p[2] ^ p[4]),
    )
}

/// One element of `E` and one word of `K`, drawn among the edges, against every other: the scalars against the bit
/// loops, then every lane kernel against the scalars, each operand in each lane.
fn kernels(src: &mut Source, _: &Ctx) -> Outcome {
    use primitives::field::gf2_64::{mul_wide, reduce, square_wide};
    use primitives::field::{
        Acc8, F64x8, F192Unreduced, F192x8, Prod8, Weights8, dot_base, fold_pairs8_ext, msg_lone8_ext, msg_terms8_ext,
        mul_base_splat8, mul_unreduced4, mul2, mul4, xor_into8,
    };
    if src.chance(1, 8) {
        return multilinears(src);
    }
    let (words, elements) = (edge_words(), edge_elements());
    let (ka, a) = (*src.pick(&words), *src.pick(&elements));
    let check = |kernel: &str, ok: bool, detail: &dyn Fn() -> String| match ok {
        true => Ok(()),
        false => Err(Finding::high(
            format!("deep-numeric kernels: {kernel} disagrees with its reference"),
            detail(),
        )),
    };
    let ve = |x: F192| verifier::E::new(x.c0, x.c1, x.c2);

    // `K`, the prover's and the verifier's.
    for &kb in &words {
        let want = mul_k_ref(ka, kb);
        let detail = || format!("a {ka:#x} b {kb:#x}");
        check("F64 *", (F64(ka) * F64(kb)).0 == want, &detail)?;
        check("verifier K *", (verifier::K(ka) * verifier::K(kb)).0 == want, &detail)?;
        check("gf2_64::mul_wide", mul_wide(ka, kb) == clmul_ref(ka, kb), &detail)?;
        let wide = u128::from(ka) << 64 | u128::from(kb);
        check("gf2_64::reduce", reduce(wide) == reduce_ref(wide), &detail)?;
    }
    let detail = || format!("a {ka:#x}");
    let inv = F64(ka).inv().0;
    check("F64::square", F64(ka).square().0 == mul_k_ref(ka, ka), &detail)?;
    check("gf2_64::square_wide", square_wide(ka) == clmul_ref(ka, ka), &detail)?;
    check("F64::inv", mul_k_ref(ka, inv) == u64::from(ka != 0), &detail)?;
    check("verifier K::inv", verifier::K(ka).inv().0 == inv, &detail)?;
    check("F64::mul_by_g", F64(ka).mul_by_g().0 == mul_k_ref(ka, 2), &detail)?;
    check("F64::div_by_g", F64(ka).div_by_g().mul_by_g().0 == ka, &detail)?;
    // `a^(2^64 - 1)` is one unless `a` is zero, and the exponent past the order wraps.
    let order = u128::from(u64::MAX);
    check("F64::pow", F64(ka).pow(order).0 == u64::from(ka != 0), &detail)?;
    check(
        "F64::pow",
        F64(ka).pow(order + 1).0 == ka && F64(ka).pow(0).0 == 1,
        &detail,
    )?;

    // `E` against every edge element and word.
    for &b in &elements {
        let want = mul_e_ref(a, b);
        let detail = || format!("a {a:x?} b {b:x?}");
        check("F192 *", a * b == want, &detail)?;
        check("F192::mul_unreduced", a.mul_unreduced(b).reduce() == want, &detail)?;
        check("verifier E *", ve(a) * ve(b) == ve(want), &detail)?;
    }
    for &kb in &words {
        let want = mul_e_ref(a, F192::new(kb, 0, 0));
        let detail = || format!("a {a:x?} k {kb:#x}");
        check("F192::mul_base", a.mul_base(F64(kb)) == want, &detail)?;
        check(
            "F192::mul_base_unreduced",
            a.mul_base_unreduced(F64(kb)).reduce() == want,
            &detail,
        )?;
        check("verifier E * K", ve(a) * verifier::K(kb) == ve(want), &detail)?;
    }
    let detail = || format!("a {a:x?}");
    let (square, inv) = (mul_e_ref(a, a), a.inv());
    check("F192::square", a.square() == square, &detail)?;
    check("verifier E::square", ve(a).square() == ve(square), &detail)?;
    let one = if a.is_zero() { F192::ZERO } else { F192::ONE };
    check("F192::inv", mul_e_ref(a, inv) == one, &detail)?;
    check("verifier E::inv", ve(a).inv() == ve(inv), &detail)?;
    let frobenius = (0..64).fold(a, |x, _| mul_e_ref(x, x));
    check("F192::frobenius", a.frobenius() == frobenius, &detail)?;
    let base = (a.c1 == 0 && a.c2 == 0).then_some(F64(a.c0));
    check("F192::as_base", a.as_base() == base, &detail)?;

    // The lanes: `x` holds `a` in one lane, which moves, and edge elements in the others; `y`, `z0` and `z1` slide
    // over the elements, `ks` over the words.
    let element = |i: usize| elements[i % elements.len()];
    let stride = src.range(1, elements.len() - 1);
    for (t, start) in (0..elements.len()).step_by(5).enumerate() {
        let x: [F192; 8] = std::array::from_fn(|l| if l == t % 8 { a } else { element(start * 7 + l * stride) });
        let y: [F192; 8] = std::array::from_fn(|l| element(start + l));
        let z0: [F192; 8] = std::array::from_fn(|l| element(start + 3 * l + 1));
        let z1: [F192; 8] = std::array::from_fn(|l| element(start * 3 + 11 * l));
        let ks: [F64; 8] = std::array::from_fn(|l| {
            F64(if l == (t + 3) % 8 {
                ka
            } else {
                words[(start + l) % words.len()]
            })
        });
        let r = element(start * 13 + 5);
        let detail = || format!("x {x:x?} y {y:x?} z {z0:x?} {z1:x?} k {ks:x?} r {r:x?}");
        let each = |f: &dyn Fn(usize) -> F192| -> [F192; 8] { std::array::from_fn(f) };
        let sum = |f: &dyn Fn(usize) -> F192| (0..8).fold(F192::ZERO, |acc, l| acc + f(l));
        let products = each(&|l| x[l] * y[l]);
        let mixed = each(&|l| x[l].mul_base(ks[l]));

        let (vx, vy) = (F192x8::from_array(&x), F192x8::from_array(&y));
        check("F192x8 *", (vx * vy).to_array() == products, &detail)?;
        check("F192x8 +", (vx + vy).to_array() == each(&|l| x[l] + y[l]), &detail)?;
        check("F192x8::splat", F192x8::splat(a).to_array() == [a; 8], &detail)?;
        let mut acc: Prod8 = vx.mul_unreduced(vy);
        check(
            "Prod8::reduce_lanes",
            acc.reduce_lanes().to_array() == products,
            &detail,
        )?;
        check("Prod8::reduce", acc.reduce() == sum(&|l| products[l]), &detail)?;
        acc ^= vx.mul_base_unreduced(F64x8::from_array(&ks));
        check(
            "F192x8::mul_base_unreduced",
            acc.reduce_lanes().to_array() == each(&|l| products[l] + mixed[l]),
            &detail,
        )?;
        let (even, odd) = F192x8::even_odd(vx, vy);
        let pick = |par: usize| each(&|l| if l < 4 { x[2 * l + par] } else { y[2 * l - 8 + par] });
        check(
            "F192x8::even_odd",
            even.to_array() == pick(0) && odd.to_array() == pick(1),
            &detail,
        )?;
        check(
            "fold_pairs8_ext",
            fold_pairs8_ext(&x, &y, r) == each(&|l| x[l] + r * (x[l] + y[l])),
            &detail,
        )?;
        let (lo, hi) = msg_terms8_ext(&x, &y, &z0, &z1);
        let want_hi = sum(&|l| (x[l] + y[l]) * (z0[l] + z1[l]));
        check(
            "msg_terms8_ext",
            lo.reduce() == sum(&|l| x[l] * z0[l]) && hi.reduce() == want_hi,
            &detail,
        )?;
        let mut lone: Acc8 = msg_lone8_ext(&x, &z0);
        lone ^= msg_lone8_ext(&y, &z1);
        check(
            "msg_lone8_ext",
            lone.reduce() == sum(&|l| x[l] * z0[l] + y[l] * z1[l]),
            &detail,
        )?;
        check(
            "mul_base_splat8",
            mul_base_splat8(r, &ks).reduce_lanes().to_array() == each(&|l| r.mul_base(ks[l])),
            &detail,
        )?;
        let mut xored = x;
        xor_into8(&mut xored, &y);
        check("xor_into8", xored == each(&|l| x[l] + y[l]), &detail)?;
        let four = |v: &[F192; 8]| [v[0], v[1], v[2], v[3]];
        check("mul2", mul2([x[0], x[1]], [y[0], y[1]]) == products[..2], &detail)?;
        check("mul4", mul4(four(&x), four(&y)) == products[..4], &detail)?;
        let unreduced = mul_unreduced4(four(&x), four(&y)).map(F192Unreduced::reduce);
        check("mul_unreduced4", unreduced == products[..4], &detail)?;
        let packed = [Weights8::new(&x), Weights8::new(&y)];
        check("Weights8::get", each(&|l| packed[0].get(l)) == x, &detail)?;
        let ks2: [F64; 16] = std::array::from_fn(|l| ks[(l + l / 8) % 8]);
        let dot = sum(&|l| x[l].mul_base(ks2[l]) + y[l].mul_base(ks2[8 + l]));
        check("dot_base", dot_base(&packed, &ks2).reduce() == dot, &detail)?;
        wide_lanes(&x, &y, &ks, &check, &detail)?;
    }
    Ok(())
}

type Check<'a> = &'a dyn Fn(&str, bool, &dyn Fn() -> String) -> Outcome;

/// The AVX-512 lane types, which the bus leaves and the GKR's vertical kernels run on.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
fn wide_lanes(x: &[F192; 8], y: &[F192; 8], ks: &[F64; 8], check: Check, detail: &dyn Fn() -> String) -> Outcome {
    use primitives::field::x8::{F64x8, F192x8, Mixed8};
    use std::mem::MaybeUninit;
    let each = |f: &dyn Fn(usize) -> F192| -> [F192; 8] { std::array::from_fn(f) };
    let (vx, vy) = (F192x8::load(x), F192x8::from_array(y));
    check("x8::F192x8 *", (vx * vy).to_array() == each(&|l| x[l] * y[l]), detail)?;
    check("x8::F192x8 +", (vx + vy).to_array() == each(&|l| x[l] + y[l]), detail)?;
    let sum = (0..8).fold(F192::ZERO, |acc, l| acc + x[l] * y[l]);
    check("x8::F192x8::mul_sum", vx.mul_sum(vy).reduce() == sum, detail)?;
    check(
        "x8::F192x8::mul_y",
        vx.mul_y().to_array() == each(&|l| x[l] * F192::Y),
        detail,
    )?;
    let (low, high) = F192x8::low_high(vx, vy);
    let half = |from: usize| each(&|l| if l < 4 { x[from + l] } else { y[from + l - 4] });
    check(
        "x8::F192x8::low_high",
        low.to_array() == half(0) && high.to_array() == half(4),
        detail,
    )?;
    let (even, odd) = F192x8::even_odd(vx, vy);
    let pick = |par: usize| each(&|l| if l < 4 { x[2 * l + par] } else { y[2 * l - 8 + par] });
    check(
        "x8::F192x8::even_odd",
        even.to_array() == pick(0) && odd.to_array() == pick(1),
        detail,
    )?;
    let mut interleaved = [MaybeUninit::new(F192::ZERO); 16];
    F192x8::store_interleaved(vx, vy, &mut interleaved);
    // SAFETY: the array was written whole before the store, which writes it whole again.
    let interleaved = interleaved.map(|v| unsafe { v.assume_init() });
    let want: [F192; 16] = std::array::from_fn(|l| if l % 2 == 0 { x[l / 2] } else { y[l / 2] });
    check("x8::F192x8::store_interleaved", interleaved == want, detail)?;
    let run: [F192; 64] = std::array::from_fn(|l| if l % 3 == 0 { x[l % 8] } else { y[(l / 8 + l) % 8] });
    let runs = F192x8::load_runs(&run);
    let transposed = (0..8).all(|j| runs[j].to_array() == each(&|p| run[8 * p + j]));
    check("x8::F192x8::load_runs", transposed, detail)?;
    let block: [F192; 128] = std::array::from_fn(|l| run[(l * 5 + l / 64) % 64]);
    let mut blocks = [F192x8::splat(F192::ZERO); 16];
    F192x8::load_blocks(&block, &mut blocks);
    let transposed = (0..16).all(|e| blocks[e].to_array() == each(&|l| block[16 * l + e]));
    check("x8::F192x8::load_blocks", transposed, detail)?;
    let (k, k2) = (F64x8::new(*ks), F64x8::load(&std::array::from_fn(|l| ks[7 - l])));
    let products: [F64; 8] = std::array::from_fn(|l| ks[l] * ks[7 - l]);
    check("x8::F64x8 *", (k * k2).to_array() == products, detail)?;
    check(
        "x8::F64x8::is_zero",
        k.is_zero() == ks.iter().all(|k| k.is_zero()),
        detail,
    )?;
    check("x8::F64x8::splat", F64x8::splat(ks[0]).to_array() == [ks[0]; 8], detail)?;
    let mut mixed = Mixed8::ZERO;
    mixed.add(vx, k);
    mixed.add(vy, k2);
    let want = each(&|l| x[l].mul_base(ks[l]) + y[l].mul_base(ks[7 - l]));
    check("x8::Mixed8", mixed.reduce().to_array() == want, detail)
}

/// The AVX2 lane types, four lanes at a time.
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "vpclmulqdq",
    not(target_feature = "avx512f")
))]
fn wide_lanes(x: &[F192; 8], y: &[F192; 8], ks: &[F64; 8], check: Check, detail: &dyn Fn() -> String) -> Outcome {
    use primitives::field::x4::{F64x4, F192x4, Mixed4};
    for h in [0, 4] {
        let four = |v: &[F192; 8]| -> [F192; 4] { std::array::from_fn(|l| v[h + l]) };
        let (x, y) = (four(x), four(y));
        let (ka, kb): ([F64; 4], [F64; 4]) = (
            std::array::from_fn(|l| ks[h + l]),
            std::array::from_fn(|l| ks[7 - h - l]),
        );
        let each = |f: &dyn Fn(usize) -> F192| -> [F192; 4] { std::array::from_fn(f) };
        let (vx, vy) = (F192x4::load(&x), F192x4::load(&y));
        let products = each(&|l| x[l] * y[l]);
        let sum = (0..4).fold(F192::ZERO, |acc, l| acc + products[l]);
        check("x4::F192x4 *", (vx * vy).to_array() == products, detail)?;
        check("x4::F192x4 +", (vx + vy).to_array() == each(&|l| x[l] + y[l]), detail)?;
        check("x4::F192x4::splat", F192x4::splat(x[0]).to_array() == [x[0]; 4], detail)?;
        check("x4::F192x4::mul_sum", vx.mul_sum(vy).reduce() == sum, detail)?;
        check(
            "x4::Mixed4::reduce",
            vx.mul_unreduced(vy).reduce().to_array() == products,
            detail,
        )?;
        check("x4::Mixed4::sum", vx.mul_unreduced(vy).sum() == sum, detail)?;
        let (k, k2) = (F64x4::new(ka), F64x4::load(&kb));
        let k_products: [F64; 4] = std::array::from_fn(|l| ka[l] * kb[l]);
        check("x4::F64x4 *", (k * k2).to_array() == k_products, detail)?;
        let k_sums: [F64; 4] = std::array::from_fn(|l| ka[l] + kb[l]);
        check("x4::F64x4 +", (k + k2).to_array() == k_sums, detail)?;
        check(
            "x4::F64x4::is_zero",
            k.is_zero() == ka.iter().all(|k| k.is_zero()),
            detail,
        )?;
        check("x4::F64x4::splat", F64x4::splat(ka[0]).to_array() == [ka[0]; 4], detail)?;
        check(
            "x4::F192x4 from",
            F192x4::from(k).to_array() == each(&|l| F192::from(ka[l])),
            detail,
        )?;
        let mut mixed = Mixed4::ZERO;
        mixed.add(vx, k);
        mixed.add(vy, k2);
        let want = each(&|l| x[l].mul_base(ka[l]) + y[l].mul_base(kb[l]));
        check("x4::Mixed4::add", mixed.reduce().to_array() == want, detail)?;
    }
    Ok(())
}

/// No wide lane types on this target.
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "vpclmulqdq")))]
fn wide_lanes(_: &[F192; 8], _: &[F192; 8], _: &[F64; 8], _: Check, _: &dyn Fn() -> String) -> Outcome {
    Ok(())
}

/// The `eq` table and the multilinear evaluations at points whose coordinates are zero, one, `y` or edge elements,
/// where the table is one-hot or sparse, at sizes either side of the kernels' serial, packed and pooled paths; and
/// the `g`-powers across their chunks.
fn multilinears(src: &mut Source) -> Outcome {
    use primitives::multilinear::{eq_eval, eq_table, eq_table_serial, mle_eval, mle_eval_par, shrink_eq_high};
    let elements = edge_elements();
    let n = match src.below(8) {
        0 => *src.pick(&[15, 16, 17]),
        1 => *src.pick(&[11, 12, 13]),
        _ => src.range(0, 10),
    };
    let kind = src.below(4);
    let point: Vec<F192> = (0..n)
        .map(|_| match (kind, src.below(4)) {
            (0, _) | (1, 0) => F192::ZERO,
            (1, _) | (2, 0) => F192::ONE,
            (2, 1) => F192::ZERO,
            (2, 2) => F192::Y,
            _ => *src.pick(&elements),
        })
        .collect();
    let fail = |kernel: &str| {
        Finding::high(
            format!("deep-numeric kernels: {kernel} disagrees with its reference"),
            format!("point {point:x?}"),
        )
    };
    // The table by its definition, one variable at a time.
    let mut want = vec![F192::ONE];
    for &r in &point {
        let high: Vec<F192> = want.iter().map(|&v| v * r).collect();
        want.iter_mut().zip(&high).for_each(|(low, &h)| *low += h);
        want.extend(high);
    }
    let table = eq_table(&point);
    if table != want || eq_table_serial(&point) != want {
        return Err(fail("eq_table"));
    }
    let at = src.below(1 << n);
    let bits: Vec<F192> = (0..n).map(|b| F192::new((at >> b & 1) as u64, 0, 0)).collect();
    if eq_eval(&point, &bits) != want[at] {
        return Err(fail("eq_eval"));
    }
    if n > 0 {
        let mut shrunk = table.clone();
        shrink_eq_high(&mut shrunk);
        let lower: Vec<F192> = (0..1 << (n - 1)).map(|i| want[i] + want[i + (1 << (n - 1))]).collect();
        if shrunk != lower {
            return Err(fail("shrink_eq_high"));
        }
    }
    // A table of edge words, zero on drawn runs, against the `eq` table.
    let words = edge_words();
    let zero_from = src.below((1 << n) + 1);
    let column: Vec<F64> = (0..1usize << n)
        .map(|i| {
            F64(if i >= zero_from {
                0
            } else {
                words[(i * 7 + i / 5) % words.len()]
            })
        })
        .collect();
    let value = column
        .iter()
        .zip(&want)
        .fold(F192::ZERO, |acc, (&w, &e)| acc + e.mul_base(w));
    if mle_eval(&column, &point) != value {
        return Err(fail("mle_eval"));
    }
    if mle_eval_par(&column, &point) != value {
        return Err(fail("mle_eval_par"));
    }
    // A table cut to whole rows is zero past its end.
    if n >= 10 {
        let rows = zero_from.div_ceil(1 << 10) << 10;
        if mle_eval_par(&column[..rows], &point) != value {
            return Err(fail("mle_eval_par of a shorter table"));
        }
    }
    let len = *src.pick(&[0, 1, 4095, 4096, 4097, 8191, 8193, 70_000]);
    let powers = primitives::field::g_powers(len);
    let mut power = F64::ONE;
    for (i, &p) in powers.iter().enumerate() {
        if p != power || (i % 997 == 0 && primitives::field::g_pow(i) != power) {
            return Err(fail("g_powers"));
        }
        power = power.mul_by_g();
    }
    if powers.len() != len {
        return Err(fail("g_powers"));
    }
    Ok(())
}
