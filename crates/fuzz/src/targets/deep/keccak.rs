//! Deep liveness hunts on `KECCAK`, all honest.
//!
//! `deep-keccak-rows`: straight-line programs whose `KECCAK` rows number anything up to a few blocks of 512, at and
//! either side of each block, so that the reduction's batch holds any count of written blocks its size allows. A row
//! reads a fresh state, the state an earlier row wrote (a chain), that state with message words added (a sponge),
//! cells other words of the row read too, cells the row itself writes (a word of no bytes, a zero word, or a word of
//! two bytes whose value the permutation returns), writes a cell a `DEREF` linked, or is an earlier row again. Now and
//! then another table takes rows and a far cell stretches the memory, which move `q_keccak` in the stack. Each run
//! proves, verifies and proves alike in the other tiers.
//!
//! `deep-keccak-loop`: a loop whose iterations each run a chain of `KECCAK` rows in a frame of their own, below,
//! across or above the cells the executor's segments own, so that the loop runs as parallel segments whose rows,
//! counts and Keccak steps are merged, a row writing into the next iteration's frame included: the run is the serial
//! one, and proves to the same bytes.
//!
//! `deep-keccak-batch`: the reduction alone (`verifier::verify_keccak_batch`) on any count of instances, at every depth
//! that divides the rounds, of zero, equal and random states.

use crate::honest::{self, same_everywhere};
use crate::pick::{name, recheck_tiers};
use crate::targets::isa::{Case, check_run, with_repro};
use crate::{Cost, Ctx, Finding, Outcome, Source, Target, catch};
use fiat_shamir_prover::{GrindFailed, ProverState};
use isa::{KECCAK_O9, KECCAK_WORDS, KeccakFlags, Op, Program, RHint};
use keccak_gkr::{OutputClaim, Shape, Witness};
use lean_vm_core::cpu::to_scalar;
use primitives::field::{F64, F192, g_pow};
use primitives::hash::STATE_LANES;
use std::collections::HashMap;
use verifier::layout::{KECCAK_INPUT_LAYOUTS, KECCAK_MIN_STEPS_LOG, KECCAK_OUTPUT_LAYOUTS, OP_KECCAK};

pub static TARGETS: &[&Target] = &[
    &Target {
        name: ROWS,
        about: "straight-line programs of any count of KECCAK rows around the reduction's blocks of 512: chains, sponges, rows that read a cell twice, write a cell they read or a linked one, every flag word: each proves, verifies, and proves alike in every tier",
        cost: Cost::Heavy,
        run: rows,
    },
    &Target {
        name: LOOP,
        about: "a loop of chains of KECCAK rows, a frame an iteration, below, across or above the segments' own cells, states constant, popped, or written by the iteration before: the run and its proof are the serial ones, and like iterations run as segments",
        cost: Cost::Heavy,
        run: looped,
    },
    &Target {
        name: BATCH,
        about: "the Keccak reduction alone on any count of instances at every depth that divides the rounds, of zero, equal and random states: the proof verifies, with the same bytes at every thread count",
        cost: Cost::Heavy,
        run: batch,
    },
];

const ROWS: &str = "deep-keccak-rows";
const LOOP: &str = "deep-keccak-loop";
const BATCH: &str = "deep-keccak-batch";

/// The stream a row's state is popped from.
const STREAM: &str = "state";

/// The cells of `main`'s frame that hold one and zero.
const ONE: u32 = 2;
const ZERO: u32 = 3;

type Lanes = [u64; STATE_LANES];

fn set(o: u32, v: F192) -> Op {
    Op::Set { o, k: to_scalar(&v) }
}

/// The bits of limb `i` of a word of `size` bytes.
fn limb_mask(size: usize, i: usize) -> u64 {
    match size.saturating_sub(8 * i).min(8) {
        8 => u64::MAX,
        bytes => (1 << (8 * bytes)) - 1,
    }
}

/// Whether `word` holds no byte past its first `size`: what a `KECCAK` accepts of a word its layout gives `size`.
fn fits(word: F192, size: usize) -> bool {
    let limbs = word.to_limbs();
    (0..3).all(|i| limbs[i] & !limb_mask(size, i) == 0)
}

/// A word of `size` bytes: zero, all ones or random.
fn word(src: &mut Source, size: usize) -> F192 {
    let limbs = match src.below(4) {
        0 => [0; 3],
        1 => [u64::MAX; 3],
        _ => [src.u64(), src.u64(), src.u64()],
    };
    F192::from_limbs(std::array::from_fn(|i| limbs[i] & limb_mask(size, i)))
}

/// A state: zero (a padding row's), all ones, one bit, or random.
fn lanes(src: &mut Source) -> Lanes {
    match src.below(6) {
        0 => [0; STATE_LANES],
        1 => [u64::MAX; STATE_LANES],
        2 => {
            let mut lanes = [0; STATE_LANES];
            lanes[src.below(STATE_LANES)] = 1 << src.below(64);
            lanes
        }
        _ => {
            let mut rng = src.rng();
            std::array::from_fn(|_| rng.next_u64())
        }
    }
}

/// A straight-line program in `main`'s frame, as it is written: each written cell's word, so that a row is added only
/// if it runs.
struct Asm {
    ops: Vec<Op>,
    mem: HashMap<u32, F192>,
    /// The first cell no instruction names.
    next: u32,
    /// The `KECCAK` rows so far.
    rows: Vec<Op>,
    /// The last whole state a row wrote: its first cell and its layout.
    last: Option<(u32, usize)>,
    /// The states hints pop, one entry each, and the hints by pc.
    popped: Vec<Vec<F192>>,
    hints: HashMap<u32, Vec<RHint>>,
}

impl Asm {
    fn new(public_input: [F192; 2]) -> Self {
        let mut asm = Self {
            ops: Vec::new(),
            // The public input's cells are written as the run starts.
            mem: HashMap::from([(0, public_input[0]), (1, public_input[1])]),
            next: ZERO + 1,
            rows: Vec::new(),
            last: None,
            popped: Vec::new(),
            hints: HashMap::new(),
        };
        asm.set(ONE, F192::ONE);
        asm.set(ZERO, F192::ZERO);
        asm
    }

    fn fresh(&mut self, n: usize) -> u32 {
        let at = self.next;
        self.next += n as u32;
        at
    }

    fn set(&mut self, o: u32, v: F192) {
        self.ops.push(set(o, v));
        self.mem.insert(o, v);
    }

    /// A fresh cell holding `v`.
    fn put(&mut self, v: F192) -> u32 {
        let o = self.fresh(1);
        self.set(o, v);
        o
    }

    /// The offsets `o_0` to `o_9` of twelve fresh cells holding `words`.
    fn words(&mut self, words: impl IntoIterator<Item = F192>) -> [u32; KECCAK_O9 + 1] {
        let base = self.fresh(KECCAK_WORDS);
        for (o, word) in (base..).zip(words) {
            self.set(o, word);
        }
        std::array::from_fn(|c| base + c as u32)
    }

    /// Fresh cells for the words of output layout `output`.
    fn out(&mut self, output: usize) -> u32 {
        self.fresh(KECCAK_OUTPUT_LAYOUTS[output].len())
    }

    /// The row, if it runs: every word it reads is written and fits its layout, and every word it writes is new or
    /// the one its cell holds.
    fn keccak(&mut self, o: [u32; KECCAK_O9 + 1], out: u32, flags: KeccakFlags) -> bool {
        let cell = |c: usize| o[c.min(KECCAK_O9)] + (c - c.min(KECCAK_O9)) as u32;
        let mut reads = [[0; 3]; KECCAK_WORDS];
        for (c, read) in reads.iter_mut().enumerate() {
            match self.mem.get(&cell(c)) {
                Some(word) => *read = word.to_limbs(),
                None => return false,
            }
        }
        let Ok(mut state) = isa::keccak_input(flags.input, &reads) else {
            return false;
        };
        keccak256::keccak_f(&mut state);
        let writes: Vec<(u32, F192)> = (out..)
            .zip(isa::keccak_writes(flags.output, &state).map(F192::from_limbs))
            .collect();
        if writes.iter().any(|(c, w)| self.mem.get(c).is_some_and(|had| had != w)) {
            return false;
        }
        self.next = self.next.max(out + writes.len() as u32);
        self.mem.extend(writes);
        let op = Op::Keccak { o, out, flags };
        self.ops.push(op);
        self.rows.push(op);
        if flags.output < KECCAK_INPUT_LAYOUTS.len() - 1 {
            self.last = Some((out, flags.output));
        }
        true
    }

    /// A row of a fresh state.
    fn fresh_row(&mut self, src: &mut Source, flags: KeccakFlags) {
        let state = lanes(src);
        let words = isa::state_words(&KECCAK_INPUT_LAYOUTS[flags.input], &state).map(F192::from_limbs);
        let o = self.words(words);
        let out = self.out(flags.output);
        assert!(self.keccak(o, out, flags), "a fresh state in fresh cells runs");
    }

    /// A row of a fresh state, one of whose output cells a `DEREF` linked to a fresh cell beforehand: the row's word
    /// reaches that cell too.
    fn linked(&mut self, src: &mut Source, flags: KeccakFlags) -> bool {
        let out = self.out(flags.output);
        let to = out + src.below(KECCAK_OUTPUT_LAYOUTS[flags.output].len()) as u32;
        let x = self.fresh(1);
        let pointer = self.put(addr(x));
        self.ops.push(Op::Deref {
            o1: pointer,
            o2: 0,
            o3: to,
        });
        let state = lanes(src);
        let o = self.words(isa::state_words(&KECCAK_INPUT_LAYOUTS[flags.input], &state).map(F192::from_limbs));
        assert!(self.keccak(o, out, flags), "a fresh state in fresh cells runs");
        self.mem.insert(x, self.mem[&to]);
        true
    }

    /// A row of a fresh state that a hint pops from a stream as the row starts: no `SET` writes it.
    fn pops(&mut self, src: &mut Source, flags: KeccakFlags) -> bool {
        let words: Vec<F192> = isa::state_words(&KECCAK_INPUT_LAYOUTS[flags.input], &lanes(src))
            .map(F192::from_limbs)
            .collect();
        let base = self.fresh(KECCAK_WORDS);
        self.hints.insert(
            self.ops.len() as u32,
            vec![RHint::WitnessStack {
                name: STREAM.into(),
                base,
                len: KECCAK_WORDS as u32,
            }],
        );
        self.mem.extend((base..).zip(words.iter().copied()));
        self.popped.push(words);
        let out = self.out(flags.output);
        assert!(
            self.keccak(std::array::from_fn(|c| base + c as u32), out, flags),
            "a fresh state in fresh cells runs"
        );
        true
    }

    /// The state the last whole output is, read again.
    fn chain(&mut self, flags: KeccakFlags) -> bool {
        let Some((base, input)) = self.last else {
            return false;
        };
        let out = self.out(flags.output);
        self.keccak(
            std::array::from_fn(|c| base + c as u32),
            out,
            KeccakFlags { input, ..flags },
        )
    }

    /// The last whole output with message words added to some of its first nine: a sponge's next block.
    fn absorb(&mut self, src: &mut Source, flags: KeccakFlags) -> bool {
        let Some((base, input)) = self.last else {
            return false;
        };
        let mut o: [u32; KECCAK_O9 + 1] = std::array::from_fn(|c| base + c as u32);
        for (c, o) in o.iter_mut().enumerate().take(KECCAK_O9) {
            let size = KECCAK_INPUT_LAYOUTS[input][c];
            if size > 0 && src.bool() {
                let message = word(src, size);
                let (b, x) = (self.put(message), self.fresh(1));
                self.ops.push(Op::Xor { a: *o, b, c: x });
                self.mem.insert(x, self.mem[o] + message);
                *o = x;
            }
        }
        let out = self.out(flags.output);
        self.keccak(o, out, KeccakFlags { input, ..flags })
    }

    /// A row whose words are cells written before where one fits, the cell of another word of the row included.
    fn alias(&mut self, src: &mut Source, flags: KeccakFlags) -> bool {
        let sizes = KECCAK_INPUT_LAYOUTS[flags.input];
        let mut o = [0; KECCAK_O9 + 1];
        let held = |asm: &Self, x: u32, size: usize| asm.mem.get(&x).is_some_and(|&w| fits(w, size));
        let tail = (0..8)
            .map(|_| src.below(self.next as usize) as u32)
            .find(|&x| (0..3).all(|k| held(self, x + k as u32, sizes[KECCAK_O9 + k])));
        o[KECCAK_O9] = match tail {
            Some(x) => x,
            None => {
                let x = self.fresh(3);
                for k in 0..3 {
                    let w = word(src, sizes[KECCAK_O9 + k]);
                    self.set(x + k as u32, w);
                }
                x
            }
        };
        for c in 0..KECCAK_O9 {
            let near = o[KECCAK_O9] + src.below(3) as u32;
            let tries = [near, ZERO, src.below(self.next as usize) as u32, o[src.below(c + 1)]];
            let from = src.below(tries.len());
            o[c] = match tries[from..].iter().find(|&&x| held(self, x, sizes[c])) {
                Some(&x) => x,
                None => self.put(word(src, sizes[c])),
            };
        }
        let out = self.out(flags.output);
        self.keccak(o, out, flags)
    }

    /// A row that writes words of no bytes to the cells it reads its own words of no bytes from, and other zero words.
    fn in_place(&mut self, src: &mut Source) -> bool {
        let flags = KeccakFlags {
            input: src.range(2, 7),
            output: src.range(2, 6),
        };
        let out = self.out(flags.output);
        let zeros: Vec<u32> = (out..)
            .zip(KECCAK_OUTPUT_LAYOUTS[flags.output])
            .filter(|&(_, &size)| size == 0)
            .map(|(cell, _)| cell)
            .collect();
        for &cell in &zeros {
            self.set(cell, F192::ZERO);
        }
        let sizes = KECCAK_INPUT_LAYOUTS[flags.input];
        let words: Vec<F192> = isa::state_words(&sizes, &lanes(src)).map(F192::from_limbs).collect();
        let mut o = self.words(words.iter().copied());
        // A word that is zero may be read there too, whatever its size.
        for c in 0..KECCAK_O9 {
            if sizes[c] == 0 || (words[c] == F192::ZERO && src.bool()) {
                o[c] = *src.pick(&zeros);
            }
        }
        self.keccak(o, out, flags)
    }

    /// A row that writes a word of two bytes to the cell it reads a word of two bytes from: a state, found by search,
    /// whose permutation returns those bytes there.
    fn returns(&mut self, src: &mut Source) -> bool {
        // The word of two bytes: word 0 of input layout 2 and word 7 of input layout 5, word 0 of output layout 9 and
        // word 1 of output layout 13.
        let (input, read) = *src.pick(&[(2, 0), (5, 7)]);
        let (output, written) = *src.pick(&[(9, 0), (13, 1)]);
        let sizes = KECCAK_INPUT_LAYOUTS[input];
        let mut words: Vec<F192> = isa::state_words(&sizes, &lanes(src)).map(F192::from_limbs).collect();
        let salt = src.u64();
        let found = (0..1 << 21).any(|i| {
            // Word 1 holds twenty bytes in both layouts.
            words[1] = F192::new(i, salt, 0);
            let reads = std::array::from_fn(|c| words[c].to_limbs());
            let mut state = isa::keccak_input(input, &reads).expect("words of their sizes");
            keccak256::keccak_f(&mut state);
            isa::keccak_writes(output, &state).nth(written) == Some(words[read].to_limbs())
        });
        if !found {
            return false;
        }
        let out = self.out(output);
        let tail = self.fresh(3);
        let mut o = [tail; KECCAK_O9 + 1];
        for (c, &word) in words.iter().enumerate() {
            if c >= KECCAK_O9 {
                self.set(tail + (c - KECCAK_O9) as u32, word);
            } else if c == read {
                o[c] = out + written as u32;
                self.set(o[c], word);
            } else {
                o[c] = self.put(word);
            }
        }
        self.keccak(o, out, KeccakFlags { input, output })
    }

    /// One more row. A `cheap` one is mostly a chain or an earlier row again, which cost no `SET`.
    fn row(&mut self, src: &mut Source, ctx: &Ctx, cheap: bool) {
        let flags = KeccakFlags {
            input: src.below(KECCAK_INPUT_LAYOUTS.len()),
            output: src.below(KECCAK_OUTPUT_LAYOUTS.len()),
        };
        let kind = if cheap && !src.chance(1, 64) {
            src.below(2)
        } else {
            src.below(10)
        };
        let (what, done) = match kind {
            0 => ("chain", self.chain(flags)),
            1 => {
                let again = (!self.rows.is_empty()).then(|| *src.pick(&self.rows));
                self.ops.extend(again);
                self.rows.extend(again);
                ("again", again.is_some())
            }
            2 => ("absorb", self.absorb(src, flags)),
            3 => ("alias", self.alias(src, flags)),
            4 => ("in place", self.in_place(src)),
            5 => ("returns", self.returns(src)),
            6 => ("linked", self.linked(src, flags)),
            7 => ("pops", self.pops(src, flags)),
            _ => ("fresh", false),
        };
        if done {
            ctx.note(what);
        } else {
            self.fresh_row(src, flags);
        }
    }

    /// The program, padded to a power of two with its halt slot. Now and then another table takes rows of its own
    /// and a far cell stretches the memory, which move `q_keccak` in the stack.
    fn finish(mut self, src: &mut Source, ctx: &Ctx, public_input: [F192; 2]) -> Case {
        if src.chance(1, 3) {
            let filler = [
                Op::Xor {
                    a: ZERO,
                    b: ONE,
                    c: ONE,
                },
                Op::Mul { a: ONE, b: ONE, c: ONE },
                Op::Jump {
                    oc: ZERO,
                    od: ONE,
                    of: ONE,
                },
            ][src.below(3)];
            let count = ((1usize << src.range(0, 16)) + src.below(3)).saturating_sub(1);
            if self.ops.len() + count < honest::PROVE_MAX_CYCLES {
                self.ops.extend(std::iter::repeat_n(filler, count));
                ctx.note("filler");
            }
        }
        if src.chance(1, 3) {
            let far = ((1u32 << src.range(8, honest::PROVE_MAX_LOG_MEM)) + src.below(3) as u32).saturating_sub(2);
            if far >= self.next {
                self.set(far, F192::ONE);
                self.next = far + 1;
                ctx.note("far cell");
            }
        }
        let len = (self.ops.len() + 1).next_power_of_two();
        self.ops.resize(len, set(ONE, F192::ONE));
        Case {
            program: honest::program(self.ops, self.hints, self.next),
            witness: match self.popped.is_empty() {
                true => Vec::new(),
                false => vec![(STREAM.to_string(), self.popped)],
            },
            public_input,
            valid: true,
        }
    }
}

/// A program of `count` `KECCAK` rows.
pub fn rows_case(src: &mut Source, ctx: &Ctx, count: usize) -> Case {
    let public_input = src.public_input();
    let mut asm = Asm::new(public_input);
    // Past this many rows a fresh state a row, twelve `SET`s, would pass the proving caps.
    let cheap = count > 1 << 10;
    while asm.rows.len() < count {
        asm.row(src, ctx, cheap);
    }
    asm.finish(src, ctx, public_input)
}

/// The run of `case` has `count` `KECCAK` rows, proves, verifies, and proves alike in every other tier.
pub fn prove_case(src: &mut Source, ctx: &Ctx, case: &Case, count: usize) -> Outcome {
    let (w, pi) = (&case.witness, case.public_input);
    let run = honest::execute(&case.program, w, pi).map_err(|f| with_repro(f, case, ROWS))?;
    if let Ok(exec) = &run
        && exec.rows()[OP_KECCAK] != count
    {
        return Err(Finding::high(
            "deep-keccak-rows: the run's KECCAK rows are not the program's",
            format!("{} rows, {count} in the program", exec.rows()[OP_KECCAK]),
        ));
    }
    let Some(proven) = check_run(src, ctx, case, ROWS, run)? else {
        ctx.note("not proven");
        return Ok(());
    };
    if ctx.depth >= 2 || src.chance(1, 4) {
        for tier in recheck_tiers() {
            let again =
                catch(|| dispatch::__with_tier(tier, || honest::prove(&case.program, w, pi, proven.log_inv_rate)));
            if !matches!(&again, Ok(Ok((proof, _))) if *proof == proven.proof) {
                let detail = format!(
                    "{count} rows, rate {}, tier {} against {}: {:?}",
                    proven.log_inv_rate,
                    name(tier),
                    crate::pick::case_env(),
                    again.map(|r| r.map(|(proof, _)| proof.len()))
                );
                let f = Finding::high("determinism: deep-keccak-rows: a tier proves differently", detail);
                return Err(with_repro(f, case, ROWS));
            }
        }
        ctx.note("every tier alike");
    }
    Ok(())
}

/// A count up to `2^max_log`: a few, or at or either side of a whole number of blocks, or any.
fn drawn_count(src: &mut Source, max_log: usize) -> usize {
    let block = 1 << KECCAK_MIN_STEPS_LOG;
    match src.below(8) {
        0 => src.below(4),
        1 => src.range(4, block + 1),
        2..5 => (block * src.range(1, (1 << max_log) / block) + src.below(3)).saturating_sub(1),
        _ => src.range(1, 1 << max_log),
    }
}

fn rows(src: &mut Source, ctx: &Ctx) -> Outcome {
    let count = drawn_count(src, [11, 14, 16][ctx.depth.min(2) as usize]);
    ctx.note(format!("blocks {}", count.div_ceil(1 << KECCAK_MIN_STEPS_LOG)));
    let case = rows_case(src, ctx, count);
    prove_case(src, ctx, &case, count)
}

/// The cells the executor's segments own start here (`lean_vm_core`'s `segments::LOW`).
const LOW: u32 = 1 << 16;

/// The word `g^i`: an address or a pc.
fn addr(i: u32) -> F192 {
    F192::from(g_pow(i as usize))
}

/// Where an iteration's state comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum States {
    /// `SET`s of one state.
    Constant,
    /// The iteration's entry of a stream.
    Popped,
    /// The last row of the iteration before, which writes it into this frame.
    Ahead,
    /// A row of the iteration before, which permutes a constant state of its own frame and writes the output into
    /// this one: the same words in every frame.
    Relay,
}

/// A loop of `n` iterations, each a chain of `chain` `KECCAK` rows in its own frame, the frames below (`place` 0),
/// across or above `LOW`: the program and its `KECCAK` rows.
fn loop_case(src: &mut Source, n: usize, chain: usize, states: States, place: usize) -> (Case, usize) {
    // An iteration's frame: its pointer, the next frame's, whether there is a next iteration, then constants.
    const SELF: u32 = 1;
    const MORE: u32 = 3;
    const C_ONE: u32 = 4;
    const C_HEAD: u32 = 5;
    const C_EXIT: u32 = 6;
    const STATE: u32 = 8;
    let words = KECCAK_WORDS as u32;
    // The layouts: row `i` reads layout `layouts[i]` and writes `layouts[i + 1]`, a whole state but for the last row's.
    let mut layouts: Vec<usize> = (0..chain).map(|_| src.below(KECCAK_INPUT_LAYOUTS.len() - 1)).collect();
    layouts[0] = src.below(KECCAK_INPUT_LAYOUTS.len());
    let last = match states {
        // The next iteration reads what the last row writes.
        States::Ahead => {
            layouts[0] = src.below(KECCAK_INPUT_LAYOUTS.len() - 1);
            layouts[0]
        }
        _ => src.below(KECCAK_OUTPUT_LAYOUTS.len()),
    };
    // The relayed state is read in the layout it is written in.
    if states == States::Relay {
        layouts[0] = src.below(KECCAK_INPUT_LAYOUTS.len() - 1);
    }
    // The relaying row's own state, past the chain's.
    let relay = STATE + words * (chain as u32 + 1);
    let relay_layout = src.below(KECCAK_INPUT_LAYOUTS.len());
    let relay_words: Vec<F192> = isa::state_words(&KECCAK_INPUT_LAYOUTS[relay_layout], &lanes(src))
        .map(F192::from_limbs)
        .collect();
    let stride = relay + words * u32::from(states == States::Relay) + src.below(8) as u32;
    let frame0 = match place {
        0 => 64,
        // `LOW` at a frame's first cell, or inside a frame.
        1 => LOW
            .saturating_sub(stride * src.range(1, n) as u32 + src.below(2) as u32 * src.below(stride as usize) as u32)
            .max(64),
        _ => LOW + src.below(1 << 10) as u32,
    };
    let state = |src: &mut Source| -> Vec<F192> {
        isa::state_words(&KECCAK_INPUT_LAYOUTS[layouts[0]], &lanes(src))
            .map(F192::from_limbs)
            .collect()
    };

    // `main`: the first frame's pointer and the loop's pc, then the jump into the first iteration.
    let mut ops = vec![set(ONE, F192::ONE), set(ZERO, F192::ZERO), set(4, addr(frame0))];
    if states == States::Ahead {
        ops.extend((frame0 + STATE..).zip(state(src)).map(|(o, w)| set(o, w)));
    }
    if states == States::Relay {
        // The first frame holds what every iteration writes into the next.
        let reads = std::array::from_fn(|c| relay_words[c].to_limbs());
        let mut permuted = isa::keccak_input(relay_layout, &reads).expect("words of their sizes");
        keccak256::keccak_f(&mut permuted);
        let relayed = isa::keccak_writes(layouts[0], &permuted).map(F192::from_limbs);
        ops.extend((frame0 + STATE..).zip(relayed).map(|(o, w)| set(o, w)));
    }
    let head = ops.len() as u32 + 2;
    ops.extend([set(5, addr(head)), Op::Jump { oc: ONE, od: 5, of: 4 }]);

    // The body.
    let mut body = vec![set(C_ONE, F192::ONE), set(C_HEAD, addr(head))];
    let exit_at = body.len();
    body.push(set(C_EXIT, F192::ZERO));
    if states == States::Constant {
        body.extend((STATE..).zip(state(src)).map(|(o, w)| set(o, w)));
    }
    let mut rows = 0;
    if states == States::Relay {
        body.extend((relay..).zip(relay_words).map(|(o, w)| set(o, w)));
        body.push(Op::Keccak {
            o: std::array::from_fn(|c| relay + c as u32),
            out: stride + STATE,
            flags: KeccakFlags {
                input: relay_layout,
                output: layouts[0],
            },
        });
        rows += 1;
    }
    for i in 0..chain {
        let (at, is_last) = (STATE + words * i as u32, i + 1 == chain);
        let flags = KeccakFlags {
            input: layouts[i],
            output: if is_last { last } else { layouts[i + 1] },
        };
        let out = match states {
            States::Ahead if is_last => stride + STATE,
            _ => at + words,
        };
        let row = Op::Keccak {
            o: std::array::from_fn(|c| at + c as u32),
            out,
            flags,
        };
        // Now and then the row again: the same cells, read and written once more.
        let times = 1 + usize::from(src.chance(1, 4));
        body.extend(std::iter::repeat_n(row, times));
        rows += times;
    }
    body.push(Op::Jump {
        oc: MORE,
        od: C_HEAD,
        of: SELF + 1,
    });
    body.push(Op::Jump {
        oc: C_ONE,
        od: C_EXIT,
        of: C_ONE,
    });
    let exit = head + body.len() as u32;
    body[exit_at] = set(C_EXIT, addr(exit));
    ops.extend(body);
    let len = (ops.len() + 1).next_power_of_two();
    ops.resize(len, set(ONE, F192::ONE));

    let fp = |k: usize| frame0 + k as u32 * stride;
    let mut hints = vec![RHint::WitnessStack {
        name: "loop".into(),
        base: SELF,
        len: 3,
    }];
    let entries = (0..n).map(|k| vec![addr(fp(k)), addr(fp(k + 1)), F192::from(F64(u64::from(k + 1 < n)))]);
    let mut witness = vec![("loop".to_string(), entries.collect())];
    if states == States::Popped {
        hints.push(RHint::WitnessStack {
            name: "state".into(),
            base: STATE,
            len: words,
        });
        witness.push(("state".to_string(), (0..n).map(|_| state(src)).collect()));
    }
    let main_frame = fp(n + 1) + 1;
    let case = Case {
        program: honest::program(ops, HashMap::from([(head, hints)]), main_frame),
        witness,
        public_input: src.public_input(),
        valid: true,
    };
    (case, n * rows)
}

/// The program with a `Print` hint on its halt pc: it never runs, and a printing program runs no segment.
fn serial(program: &Program) -> Program {
    let mut compiled = (**program).clone();
    let halt = compiled.prog.len() as u32 - 1;
    compiled.hints.entry(halt).or_default().push(RHint::Print {
        label: "serial".into(),
        cell: 0,
    });
    Program::from(compiled)
}

fn looped(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = match src.below(3) {
        0 => src.range(22, 40),
        1 => src.range(40, 400),
        _ => src.range(400, [600, 1500, 3000][ctx.depth.min(2) as usize]),
    };
    let chain = src.range(1, if n > 1000 { 4 } else { 12 });
    let states = *src.pick(&[States::Constant, States::Popped, States::Ahead, States::Relay]);
    let place = src.below(3);
    let (case, count) = loop_case(src, n, chain, states, place);
    ctx.note(format!("{states:?}, frames {}", ["below", "across", "above"][place]));
    let (w, pi) = (&case.witness, case.public_input);
    lean_vm_core::cpu::__take_segment_loops();
    let run = honest::execute(&case.program, w, pi).map_err(|f| with_repro(f, &case, LOOP))?;
    let (dispatched, merged, _) = lean_vm_core::cpu::__take_segment_loops();
    ctx.note(format!("segments: {merged} merged of {dispatched}"));
    let differ = |what: String| {
        let f = Finding::high("deep-keccak-loop: segments: the run differs from the serial one", what);
        Err(with_repro(f, &case, LOOP))
    };
    // Iterations that find the same words in their frames are alike: with two threads their loop runs as segments.
    if states != States::Ahead && crate::pick::threads() > 1 && (dispatched, merged) != (1, 1) {
        return Err(with_repro(
            Finding::low(
                "deep-keccak-loop: a loop of like iterations does not run as segments",
                format!(
                    "{n} iterations, {merged} merged of {dispatched}, {}",
                    crate::pick::case_env()
                ),
            ),
            &case,
            LOOP,
        ));
    }
    let serial_program = serial(&case.program);
    let serial_run = honest::execute(&serial_program, w, pi).map_err(|f| with_repro(f, &case, LOOP))?;
    match (&run, &serial_run) {
        (Ok(a), Ok(b)) => {
            if (a.cycles, a.mem_used, a.mem.len(), a.rows()) != (b.cycles, b.mem_used, b.mem.len(), b.rows())
                || a.rows()[OP_KECCAK] != count
            {
                return differ(format!("rows {:?} / {:?}, {count} KECCAK rows", a.rows(), b.rows()));
            }
            if let Some(i) = (0..a.mem_used).find(|&i| a.mem.word(i) != b.mem.word(i)) {
                return differ(format!("cell {i}: {:?} / {:?}", a.mem.word(i), b.mem.word(i)));
            }
        }
        _ => return differ("a run faults".into()),
    }
    drop(serial_run);
    let Some(proven) = check_run(src, ctx, &case, LOOP, run)? else {
        ctx.note("not proven");
        return Ok(());
    };
    let again = honest::prove(&serial_program, w, pi, proven.log_inv_rate).map(|p| p.0);
    if again.as_ref() != Ok(&proven.proof) {
        return differ(format!(
            "rate {}: the proofs differ ({:?})",
            proven.log_inv_rate,
            again.map(|p| p.len())
        ));
    }
    Ok(())
}

const LABEL: &[u8] = b"leanvm-fuzz-deep-keccak-batch";
const DEPTHS: [usize; 8] = [1, 2, 3, 4, 6, 8, 12, 24];

/// The proof of the batch of `inputs` alone, as `keccak_gkr`'s bench makes it.
pub fn batch_proof(shape: Shape, inputs: &[Lanes], log_inv_rate: usize) -> Result<Vec<u8>, GrindFailed> {
    let mu = shape.stack_log();
    let mut committed = primitives::uninit_vec::<F64>(1 << mu);
    let witness = Witness::generate(shape, inputs, &mut committed);
    // SAFETY: the witness generator writes every word.
    let mut committed = unsafe { primitives::assume_init_vec(committed) };
    let iv = verifier::Digest(primitives::hash::hash(LABEL)).words();
    let statement = [shape.n_log(), shape.depth(), log_inv_rate, 0].map(|w| w as u64);
    let mut ps = ProverState::new(iv, statement);
    let held = shape.committed_len();
    let (commitment, prover_data) = ::pcs::whir::commit(&committed[..held], mu, log_inv_rate);
    ps.add_root(&commitment.root);
    let ood = ::pcs::ood::ood_sample(&mut ps, &committed[..held], mu);
    let instance = ps.sample_vec(shape.n_log());
    let lane_point = ps.sample_vec(verifier::keccak::LANE_BITS);
    let output = OutputClaim::of_inputs(shape, inputs, instance, &lane_point);
    ps.add_scalar(output.value);
    let opening = witness.prove(&mut ps, &committed, &output);
    let ring = opening.into_pcs_claims(0);
    committed.truncate(held);
    let config = verifier::derive_config(mu, log_inv_rate).expect("a WHIR configuration");
    ::pcs::stack_open::open_batch_mixed_whir_stacked(&mut ps, committed, prover_data, &config, &[ood], &ring)?;
    Ok(ps.into_proof())
}

/// The batch of `inputs` at `depth` proves, and its proof verifies: the proof.
pub fn batch_case(inputs: &[Lanes], depth: usize, log_inv_rate: usize) -> Result<Vec<u8>, Finding> {
    let shape = Shape::new(inputs.len(), depth);
    let context = format!(
        "{} instances of 2^{}, depth {depth}, rate {log_inv_rate}, {} threads",
        inputs.len(),
        shape.n_log(),
        crate::pick::threads()
    );
    let proof = catch(|| batch_proof(shape, inputs, log_inv_rate))
        .map_err(|f| f.in_context("deep-keccak-batch").with_severity(crate::Severity::High))?
        .map_err(|_| Finding::high("deep-keccak-batch: the honest prover finds no nonce", context.clone()))?;
    let iv = primitives::hash::hash(LABEL);
    match catch(|| verifier::verify_keccak_batch(&iv, shape.n_log(), depth, log_inv_rate, &proof))? {
        Ok(()) => Ok(proof),
        Err(e) => Err(Finding::high(
            format!("deep-keccak-batch: an honest proof is rejected: {e:?}"),
            context,
        )),
    }
}

fn batch(src: &mut Source, ctx: &Ctx) -> Outcome {
    let depth = *src.pick(&DEPTHS);
    // The least batch whose stack the verifier accepts.
    let min_log = verifier::MIN_STACKED_LOG
        .saturating_sub(Shape::new(0, depth).slot_log())
        .max(KECCAK_MIN_STEPS_LOG);
    let n_log = src.range(min_log, [11, 13, 15][ctx.depth.min(2) as usize].max(min_log));
    // The counts whose batch is `2^n_log`.
    let (lo, hi) = (
        if n_log == KECCAK_MIN_STEPS_LOG {
            0
        } else {
            (1 << (n_log - 1)) + 1
        },
        1 << n_log,
    );
    let n = drawn_count(src, n_log).clamp(lo, hi);
    let seed = src.below(4) as u64;
    let kind = src.below(4);
    let mut rng = crate::Rng::new(seed);
    let state: Lanes = std::array::from_fn(|_| rng.next_u64());
    let inputs: Vec<Lanes> = (0..n)
        .map(|i| match kind {
            0 => [0; STATE_LANES],
            1 => state,
            // Zero states among the others: a written block equal to the padding block, now and then.
            2 if (i >> 9) % 2 == 1 => [0; STATE_LANES],
            _ => std::array::from_fn(|_| rng.next_u64()),
        })
        .collect();
    let rate = src.log_inv_rate();
    ctx.note(format!("depth {depth}"));
    ctx.note(format!("2^{n_log}, {} blocks", n.div_ceil(1 << KECCAK_MIN_STEPS_LOG)));
    let proof = batch_case(&inputs, depth, rate)?;
    same_everywhere(ctx, BATCH, &format!("{n} {depth} {rate} {kind} {seed}"), &proof)
}
