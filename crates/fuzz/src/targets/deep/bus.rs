//! `deep-bus`: runs whose bus has a drawn shape, each table's rows at, beside or far from a power of two, with a
//! bytecode and a memory far smaller or larger than them. Two builders:
//!
//! - a loop whose frames a witness stream fills, then a tail: every table's rows exactly the drawn ones, in a bytecode
//!   of a few slots, so tables of one height and row count, all six at once, a table exactly as tall as the memory or
//!   the bytecode (their blocks then share the leaf builder's groups), a pc run far more often than there are slots, a
//!   cell of the public input read from every frame, taken and untaken `JUMP`s, `KECCAK` rows of two output layouts;
//! - a straight line on the public input's two cells alone, or four, in a memory of at most 32: the least memories
//!   under tables of any height, and cells read far more often than there are cells.
//!
//! Each run has the rows its builder counted, proves, verifies, in the verifier's allocation-free port too, which only
//! the test programs' layouts reach otherwise, and now and then proves alike in another tier or memory mode. A few
//! cases are every worker's, which must all prove them to the same bytes, whatever their tier and thread count.

use crate::honest::{self, Witness, fault_kind, program};
use crate::pick::other_tier;
use crate::{Cost, Ctx, Finding, Outcome, Rng, Source, Target, catch};
use dispatch::TieredProver;
use isa::{KECCAK_WORDS, KeccakFlags, Op, RHint};
use lean_vm_core::cpu::layout_of;
use primitives::field::F192;
use std::collections::HashMap;
use verifier::layout::{KECCAK_INPUT_LAYOUTS, KECCAK_OUTPUT_LAYOUTS};

pub static TARGETS: &[&Target] = &[&Target {
    name: "deep-bus",
    about: "loops and tails giving each table a drawn row count (equal tables, a table as tall as the memory or the bytecode, powers of two and their neighbours, a memory of two cells, counts past the cells): the run has those rows, proves, verifies, in the verifier's port too, and proves alike in another tier or memory mode and at every thread count",
    cost: Cost::Heavy,
    run,
}];

// The tables, in `Stats::TABLES` order.
const XOR: usize = 0;
const MUL: usize = 1;
const SET: usize = 2;
const DEREF: usize = 3;
const JUMP: usize = 4;
const KECCAK: usize = 5;

/// The longest bytecode built, as a log.
const MAX_LOG_CODE: usize = 16;

fn addr(i: u32) -> F192 {
    F192::new(isa::g_pow(i), 0, 0)
}

fn set(o: u32, v: F192) -> Op {
    Op::Set { o, k: v.into() }
}

/// Instructions, and the rows each table gets from them: `times` per instruction pushed.
struct Code {
    ops: Vec<Op>,
    rows: [usize; 6],
    times: usize,
}

impl Code {
    fn new() -> Self {
        Self {
            ops: Vec::new(),
            rows: [0; 6],
            times: 1,
        }
    }

    fn push(&mut self, op: Op) {
        let table = match op {
            Op::Xor { .. } => XOR,
            Op::Mul { .. } => MUL,
            Op::Set { .. } => SET,
            Op::Deref { .. } => DEREF,
            Op::Jump { .. } => JUMP,
            Op::Keccak { .. } => KECCAK,
        };
        self.rows[table] += self.times;
        self.ops.push(op);
    }

    fn pc(&self) -> u32 {
        self.ops.len() as u32
    }
}

/// A program and what its run must be.
struct Case {
    ops: Vec<Op>,
    hints: HashMap<u32, Vec<RHint>>,
    witness: Witness,
    public_input: [F192; 2],
    rows: [usize; 6],
    /// The cells it touches, and a main frame to take instead of a drawn one.
    cells: u32,
    main_frame: Option<u32>,
    shape: String,
}

/// A row count at or beside the anchor `2^k`, or anywhere below it.
fn count(src: &mut Source, k: usize, max: usize) -> usize {
    match src.below(9) {
        0 => 0,
        1..=3 => 1 << k,
        4 => (1 << k) - 1,
        5 => (1 << k) + 1,
        6 => ((1usize << src.range(0, max)) + src.below(3)).saturating_sub(1),
        7 => 16 * src.below((1 << k) / 16 + 1) + src.below(3),
        _ => src.below((1 << k) + 1),
    }
}

/// The rows to aim at, each table's, and the frames of the loop that gives them.
fn wanted(src: &mut Source, max: usize) -> ([usize; 6], usize) {
    let k = src.range(0, max);
    let mut want = [0; 6];
    if src.chance(1, 8) {
        // Every table alike, `KECCAK` too when it stays small.
        want = [count(src, k, max); 6];
        if want[KECCAK] > 1 << 11 {
            want[KECCAK] = 0;
        }
    } else {
        for rows in &mut want[..KECCAK] {
            *rows = count(src, k, max);
        }
        if src.chance(1, 3) {
            let steps = src.range(0, k.min(11));
            want[KECCAK] = count(src, steps, k.min(11));
        }
    }
    let frames = match src.below(6) {
        0 => 0,
        1 => 1 + src.below(3),
        _ => ((1usize << src.range(0, k.saturating_sub(2).min(13))) + src.below(3)).saturating_sub(1),
    };
    (want, frames)
}

/// The heights of the tables of 16 rows or more.
fn heights(rows: &[usize; 6]) -> Vec<usize> {
    (rows.iter().filter(|&&r| r >= 16))
        .map(|r| r.next_power_of_two().trailing_zeros() as usize)
        .collect()
}

/// One of `candidates` from `least` to `most`, or `least` or a little more.
fn log_size(src: &mut Source, least: usize, most: usize, candidates: &[usize]) -> usize {
    let fit: Vec<usize> = (candidates.iter().copied())
        .filter(|k| (least..=most).contains(k))
        .collect();
    if !fit.is_empty() && src.chance(2, 3) {
        *src.pick(&fit)
    } else {
        (least + src.below(3)).min(most.max(least))
    }
}

/// The length to pad `ops` instructions and the halt slot to: a table's height, where they reach it.
fn code_len(src: &mut Source, ops: usize, rows: &[usize; 6]) -> usize {
    let least = (ops + 1).next_power_of_two().trailing_zeros() as usize;
    1 << log_size(src, least, MAX_LOG_CODE, &heights(rows))
}

// The loop's frame, from its base: the three cells of its `JUMP`, two words, a zero, the frame's address and that of
// a cell of the public input, which every frame reads, a state, then what its instructions write, a `KECCAK`'s words
// last, a run for each of its two output layouts.
const H_COND: u32 = 0;
const H_X: u32 = 3;
const H_ZERO: u32 = 5;
const H_PTR: u32 = 6;
const H_STATE: u32 = 8;
const H_OUT: u32 = H_STATE + KECCAK_WORDS as u32;
const H_KECCAK: u32 = H_OUT + 5;
const H_FRAME: u32 = H_KECCAK + 2 * KECCAK_WORDS as u32;

/// `counts` rows of each table on the cells of the frame at `b`, a stream's entry: `JUMP`s not taken, then one taken.
/// Every other row of a table is its second instruction: a `XOR` of a word with itself onto the zero, a `MUL` by the
/// zero onto it, a `DEREF` of the public input's cell, a `KECCAK` in the second of `outputs`.
fn frame_rows(code: &mut Code, b: u32, counts: [usize; 6], input: usize, outputs: [usize; 2]) {
    let (x, y, zero, out) = (b + H_X, b + H_X + 1, b + H_ZERO, b + H_OUT);
    let (oc, od, of) = (b + H_COND, b + H_COND + 1, b + H_COND + 2);
    let store = set(out + 2, F192::new(7, 5, 3));
    let keccak = |i: usize| Op::Keccak {
        o: std::array::from_fn(|k| b + H_STATE + k as u32),
        out: b + H_KECCAK + (KECCAK_WORDS * i) as u32,
        flags: KeccakFlags {
            input,
            output: outputs[i],
        },
    };
    let ops = [
        [Op::Xor { a: x, b: y, c: out }, Op::Xor { a: x, b: x, c: zero }],
        [Op::Mul { a: x, b: y, c: out + 1 }, Op::Mul { a: zero, b: x, c: zero }],
        [store; 2],
        // The frame's first word through the frame's address, and the public input's cell through its own.
        [(b + H_PTR, H_X, out + 3), (b + H_PTR + 1, 0, out + 4)].map(|(o1, o2, o3)| Op::Deref { o1, o2, o3 }),
        [Op::Jump { oc: zero, od, of }; 2],
        [keccak(0), keccak(1)],
    ];
    for (op, count) in ops.into_iter().zip(counts) {
        for i in 0..count {
            code.push(op[i % 2]);
        }
    }
    code.push(Op::Jump { oc, od, of });
}

/// A frame's entry: a taken `JUMP` to `pc` in the frame at `fp`, then what the frame at `own` reads.
fn entry(rng: &mut Rng, limbs: usize, layout: usize, own: u32, pc: u32, fp: u32) -> Vec<F192> {
    let mut word = || F192::from_limbs(std::array::from_fn(|i| if i < limbs { rng.next_u64() } else { 0 }));
    let (x, y) = (word(), word());
    let cond = F192::new(rng.next_u64() | 1, 0, 0);
    let shared = addr(rng.next_u64() as u32 % 2);
    let mut entry = vec![cond, addr(pc), addr(fp), x, y, F192::ZERO, addr(own), shared];
    let lanes: [u64; 25] = std::array::from_fn(|_| rng.next_u64());
    entry.extend(isa::state_words(&KECCAK_INPUT_LAYOUTS[layout], &lanes).map(F192::from_limbs));
    entry
}

/// A loop of `frames` frames, the first main's, each filled by an entry of a stream, then a tail in one more: every
/// table's rows are the drawn ones, but `JUMP`'s where the loop's own are more.
fn looped(src: &mut Source, max: usize) -> Option<Case> {
    let (want, frames) = wanted(src, max);
    let (mut per, mut rest) = ([0usize; 6], want);
    if frames > 0 {
        let free = [0, 0, 0, 0, frames, 0];
        per = std::array::from_fn(|t| want[t].saturating_sub(free[t]) / frames);
        rest = std::array::from_fn(|t| want[t].saturating_sub(free[t]) % frames);
    }
    // The tail ends on a taken `JUMP`: one of its own, or one more.
    let tail = frames == 0 || rest.iter().any(|&r| r > 0);
    if tail && rest[JUMP] == 0 && per[JUMP] > 0 {
        (per[JUMP], rest[JUMP]) = (per[JUMP] - 1, frames);
    }
    rest[JUMP] = rest[JUMP].saturating_sub(1);
    if per.iter().chain(&rest).sum::<usize>() + 8 > 1 << MAX_LOG_CODE {
        return None;
    }
    let stride = H_FRAME + src.below(3) as u32;
    // The loop's `KECCAK` layouts, then the tail's.
    let inputs = [(); 2].map(|_| src.below(KECCAK_INPUT_LAYOUTS.len()));
    let outputs = [(); 2].map(|_| [(); 2].map(|_| src.below(KECCAK_OUTPUT_LAYOUTS.len())));
    let mut code = Code::new();
    let mut hints = HashMap::new();
    let stream = |name: &str| RHint::WitnessStack {
        name: name.into(),
        base: 2,
        len: H_OUT,
    };
    if frames > 0 {
        hints.insert(0, vec![stream("frames")]);
        code.times = frames;
        frame_rows(&mut code, 2, per, inputs[0], outputs[0]);
        code.times = 1;
    }
    let tail_pc = code.pc();
    if tail {
        hints.insert(tail_pc, vec![stream("tail")]);
        frame_rows(&mut code, 2, rest, inputs[1], outputs[1]);
    }
    let len = code_len(src, code.ops.len(), &code.rows);
    // The last frame jumps to the tail in a frame of its own, or halts; the tail halts.
    let mut rng = src.rng();
    let limbs = 1 + src.below(3);
    let base = |i: usize| i as u32 * stride;
    let halt = (len as u32 - 1, 0);
    let mut witness = Vec::new();
    if frames > 0 {
        let entries = (0..frames).map(|i| {
            let next = match (i + 1 < frames, tail) {
                (true, _) => (0, base(i + 1)),
                (false, true) => (tail_pc, base(frames)),
                (false, false) => halt,
            };
            entry(&mut rng, limbs, inputs[0], base(i) + 2, next.0, next.1)
        });
        witness.push(("frames".to_string(), entries.collect()));
    }
    if tail {
        let entry = entry(&mut rng, limbs, inputs[1], base(frames) + 2, halt.0, halt.1);
        witness.push(("tail".to_string(), vec![entry]));
    }
    let mut ops = code.ops;
    ops.resize(len, set(0, F192::ONE));
    Some(Case {
        ops,
        hints,
        witness,
        public_input: src.public_input(),
        rows: code.rows,
        cells: base(frames) + 2 + stride,
        main_frame: None,
        shape: format!("a loop of {frames} frames, words of {limbs} limbs, rows drawn {want:?}"),
    })
}

/// A straight line on cells 0 and 1, the public input `(1, 0)`, and with `KECCAK` rows, which read zeros and write
/// cell 3, on cells 2 and 3, in a main frame of at most 32 cells: the bytecode is all of it, and the two cells take
/// every access.
fn tiny(src: &mut Source, max: usize) -> Case {
    let log_len = src.range(1, max.min(14));
    let keccak = src.chance(1, 3) && log_len >= 2;
    let mut weights: [u32; 6] = std::array::from_fn(|_| (src.below(4) * src.below(3)) as u32);
    weights[KECCAK] = if keccak { weights[KECCAK].min(1) } else { 0 };
    if weights == [0; 6] {
        weights[SET] = 1;
    }
    let flags = KeccakFlags {
        input: src.below(KECCAK_INPUT_LAYOUTS.len()),
        output: 8,
    };
    let mut o = [1; 10];
    o[9] = 0;
    let choices: [&[Op]; 6] = [
        &[
            Op::Xor { a: 1, b: 1, c: 1 },
            Op::Xor { a: 0, b: 1, c: 0 },
            Op::Xor { a: 1, b: 0, c: 0 },
        ],
        &[
            Op::Mul { a: 0, b: 0, c: 0 },
            Op::Mul { a: 0, b: 1, c: 1 },
            Op::Mul { a: 1, b: 1, c: 1 },
        ],
        &[set(0, F192::ONE), set(1, F192::ZERO)],
        &[Op::Deref { o1: 0, o2: 0, o3: 0 }, Op::Deref { o1: 0, o2: 1, o3: 1 }],
        &[Op::Jump { oc: 1, od: 0, of: 0 }],
        &[Op::Keccak { o, out: 3, flags }],
    ];
    let mut code = Code::new();
    if keccak {
        code.push(set(2, F192::ZERO));
    }
    while code.ops.len() + 1 < 1 << log_len {
        let table = src.weighted(&weights);
        code.push(*src.pick(choices[table]));
    }
    let mut ops = code.ops;
    ops.push(set(0, F192::ONE));
    let cells = if keccak { 4 } else { 2 };
    let most = if src.bool() { cells } else { 32 };
    let main_frame = src.below(most + 1) as u32;
    Case {
        ops,
        hints: HashMap::new(),
        witness: Vec::new(),
        public_input: [F192::ONE, F192::ZERO],
        rows: code.rows,
        cells: main_frame.max(cells as u32),
        main_frame: Some(main_frame),
        shape: "a straight line on the least memory".into(),
    }
}

/// The verdict of the verifier's allocation-free port (`formal/Bridge/rustc_vm/vm`), whose pinned assembly the Linux
/// bindings run, on `proof` of `prog`.
#[cfg(feature = "diff")]
fn port_accepts(prog: &isa::Program, public_input: [F192; 2], proof: &[u8]) -> bool {
    thread_local! {
        static WORK: std::cell::RefCell<Vec<u64>> = std::cell::RefCell::new(vec![0; native_vm::WORK_WORDS]);
    }
    let words = native_vm::prepare(prog.stacked_bytecode());
    let statement = lean_vm_core::cpu::public_input_bytes(&public_input);
    WORK.with_borrow_mut(|work| {
        let mut ctx = [0u64; 10];
        (ctx[0], ctx[1]) = (proof.as_ptr() as u64, proof.len() as u64);
        (ctx[2], ctx[3]) = (words.as_ptr() as u64, words.len() as u64);
        for (word, bytes) in ctx[4..8].iter_mut().zip(statement.as_chunks::<8>().0) {
            *word = u64::from_le_bytes(*bytes);
        }
        (ctx[8], ctx[9]) = (work.as_mut_ptr() as u64, work.len() as u64);
        // SAFETY: the context `leanvm_verify` documents: the proof and the prepared words are borrowed and unchanged
        // for the call, the working area is this thread's, initialized over its `WORK_WORDS` words, and the three are
        // distinct allocations.
        unsafe { native_vm::leanvm_verify(ctx.as_mut_ptr()) == 1 }
    })
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let max = [12, 17, 21][ctx.depth.min(2) as usize];
    // How this process proves the case, and again: the proof's bytes depend on neither.
    let low_memory = src.chance(1, 4);
    let again = (ctx.depth >= 2 || src.chance(1, 4)).then(|| (other_tier(src), src.bool()));
    // One case in eight is one of a few that every worker draws, in its own tier and thread count.
    let shared = src.chance(1, 8).then(|| src.below(64) as u64);
    let mut common = shared.map(|seed| Source::from_seed(seed ^ ((ctx.depth as u64) << 32)));
    let src = common.as_mut().unwrap_or(src);
    let built = if src.chance(1, 6) {
        Some(tiny(src, max))
    } else {
        looped(src, max)
    };
    let Some(case) = built else {
        ctx.note("bytecode past the cap");
        return Ok(());
    };
    let rows = case.rows;
    let log_code = case.ops.len().trailing_zeros() as usize;
    let least = (case.cells as usize).next_power_of_two().trailing_zeros() as usize;
    let (log_mem, main_frame) = match case.main_frame {
        Some(main_frame) => (least, main_frame),
        None => {
            // The memory at a table's height, where it reaches it.
            let log_mem = log_size(src, least, (max + 1).max(least), &heights(&rows));
            let main_frame = match src.below(3) {
                0 => 1 << log_mem,
                1 => (1 << (log_mem - 1)) + 1,
                _ => src.range((1 << (log_mem - 1)) + 1, 1 << log_mem),
            };
            (log_mem, main_frame.max(case.cells as usize) as u32)
        }
    };
    let rate = src.log_inv_rate();
    let public_input = case.public_input;
    let detail = |extra: &str| {
        format!(
            "{}, rows {rows:?}, bytecode 2^{log_code}, main frame {main_frame}, rate {rate}, low memory {low_memory}, {}: {extra}",
            case.shape,
            crate::pick::case_env()
        )
    };
    for (what, log) in [("bytecode", log_code), ("memory", log_mem)] {
        if log >= 4 && rows.contains(&(1 << log)) {
            ctx.note(format!("a table as tall as the {what} and full"));
        }
    }
    let twins = (rows.iter().filter(|&&r| r >= 16))
        .map(|r| rows.iter().filter(|&s| s == r).count())
        .max();
    ctx.note(format!("{} tables of one shape", twins.unwrap_or(0)));
    ctx.note(case.shape.split(" of ").next().unwrap_or_default());

    let prog = program(case.ops, case.hints, main_frame);
    let exec = match honest::execute(&prog, &case.witness, public_input)? {
        Ok(exec) => exec,
        Err(e) => {
            return Err(Finding::high(
                format!(
                    "deep-bus: a program valid by construction faults: {}",
                    fault_kind(&e.fault)
                ),
                detail(&e.to_string()),
            ));
        }
    };
    if !exec.unconstrained_reads.is_empty() || exec.rows() != rows || exec.mem.len() != 1 << log_mem {
        return Err(Finding::high(
            "deep-bus: the run is not the one built",
            detail(&format!(
                "rows {:?}, memory {}, unwritten reads {:?}",
                exec.rows(),
                exec.mem.len(),
                &exec.unconstrained_reads[..exec.unconstrained_reads.len().min(8)]
            )),
        ));
    }
    drop(exec);
    let mu = layout_of(log_code, log_mem, rows).shape.mu;
    if !crate::fits_memory((256 << 20) + ((20usize << rate) << mu)) {
        ctx.note("past the memory limit");
        return Ok(());
    }
    ctx.note(format!("stack 2^{mu}, memory 2^{log_mem}, bytecode 2^{log_code}"));
    TieredProver::set_low_memory(low_memory);
    let proved = catch(|| honest::prove(&prog, &case.witness, public_input, rate));
    TieredProver::set_low_memory(false);
    let proof = match proved {
        Ok(Ok((proof, _))) => proof,
        Ok(Err(e)) => {
            return Err(Finding::high(
                format!(
                    "deep-bus: prove refuses a valid run: {}",
                    crate::findings::normalize(&e)
                ),
                detail(&e),
            ));
        }
        Err(f) => {
            let f = f.in_context("deep-bus: prove panics on a valid run");
            return Err(Finding::high(f.key, detail(&f.detail)));
        }
    };
    if let Err(e) = honest::verify(&prog, public_input, &proof) {
        return Err(Finding::high(
            format!("deep-bus: an honest proof is rejected: {e}"),
            detail(""),
        ));
    }
    #[cfg(feature = "diff")]
    if !port_accepts(&prog, public_input, &proof) {
        return Err(Finding::high(
            "deep-bus: the verifier's port rejects an honest proof",
            detail(""),
        ));
    }
    if let Some(seed) = shared {
        let scenario = format!("depth {}, seed {seed}", ctx.depth);
        honest::same_everywhere(ctx, "deep-bus", &scenario, &proof)?;
    }
    if let Some((tier, flip)) = again {
        // Another tier, or this one in the other memory mode.
        let tier = tier.unwrap_or_else(dispatch::tier);
        let flip = tier == dispatch::tier() || flip;
        TieredProver::set_low_memory(low_memory ^ flip);
        let again = catch(|| dispatch::__with_tier(tier, || honest::prove(&prog, &case.witness, public_input, rate)));
        TieredProver::set_low_memory(false);
        if !matches!(&again, Ok(Ok((p, _))) if *p == proof) {
            return Err(Finding::high(
                "deep-bus: a run proves differently in another tier or memory mode",
                detail(&format!(
                    "{tier:?}, low memory {}: {:?}",
                    low_memory ^ flip,
                    again.as_ref().map(|r| r.as_ref().err())
                )),
            ));
        }
    }
    Ok(())
}
