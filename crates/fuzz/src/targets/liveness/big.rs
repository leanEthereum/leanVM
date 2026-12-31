//! `liveness-big`: straight-line programs of `SET`, `XOR`, `MUL`, `DEREF`, untaken `JUMP` and chained `KECCAK` rows,
//! each table's height and the memory at or either side of a power of two, up to sizes past the isa targets' caps. Each
//! run proves, verifies, and proves alike in another tier or memory mode and in every other process that draws the same
//! scenario.

use super::{on_time, other_tier, program};
use crate::honest::{self, fault_kind, same_everywhere};
use crate::{Ctx, Finding, Outcome, Severity, Source, catch};
use dispatch::TieredProver;
use isa::{KeccakFlags, Op, Stats};
use primitives::field::F192;
use std::time::Instant;

/// The largest scale, as a log of rows and cells, at each depth.
fn max_log(depth: u8) -> usize {
    match depth {
        0 => 14,
        1 => 22,
        _ => 24,
    }
}

/// At or either side of `2^k`.
fn near_pow2(g: &mut Source, k: usize) -> usize {
    ((1usize << k) + g.below(3)).saturating_sub(1)
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let max = max_log(ctx.depth);
    let log = src.range(max.saturating_sub(6).max(10), max);
    let shared = src.bool();
    let seed = if shared { src.below(4) as u64 } else { src.u64() };
    let scenario = format!("scale 2^{log}, seed {seed}");
    let mut g = Source::from_seed(seed ^ (log as u64) << 32);

    // Each table at a power of two of its own, one of them at the scale; `KECCAK` at its floor's multiples.
    let top = g.below(5);
    let mut counts = [0usize; 6];
    for (t, count) in counts.iter_mut().enumerate().take(5) {
        let k = if t == top { log } else { g.range(0, log) };
        *count = if g.chance(1, 6) { 0 } else { near_pow2(&mut g, k) };
    }
    counts[5] = if g.chance(1, 3) {
        0
    } else {
        let k = 9 + g.range(0, log.saturating_sub(10).min(6));
        near_pow2(&mut g, k)
    };
    let cells = 22 + counts.iter().sum::<usize>() + 12 * counts[5];
    let k_mem = (cells.next_power_of_two().trailing_zeros() as usize).max(g.range(log.saturating_sub(2), log + 1));
    let main_frame = near_pow2(&mut g, k_mem).max(cells) as u32;
    let (prog, public_input) = straight_line(&mut g, counts, main_frame);
    let rate = g.log_inv_rate();
    let low_memory = src.bool();
    TieredProver::set_low_memory(low_memory);
    let detail = |extra: &str| {
        format!(
            "{scenario}: SET, XOR, MUL, DEREF, JUMP, KECCAK {counts:?}, main frame {main_frame}, rate {rate}, low memory {low_memory}, {}: {extra}",
            crate::pick::case_env()
        )
    };

    let exec = match honest::execute(&prog, &Vec::new(), public_input)? {
        Ok(exec) => exec,
        Err(e) => {
            ctx.note(format!("run fails: {}", fault_kind(&e.fault)));
            return Err(Finding::high(
                format!("big: a program valid by construction faults: {}", fault_kind(&e.fault)),
                detail(&e.to_string()),
            ));
        }
    };
    if !exec.unconstrained_reads.is_empty() {
        return Err(Finding::high(
            "big: a program valid by construction reads unwritten cells",
            detail(""),
        ));
    }
    let (mem, cycles) = (exec.mem.len(), exec.cycles);
    drop(exec);
    ctx.note(format!("memory 2^{}", mem.trailing_zeros()));
    ctx.note(format!("cycles 2^{}", cycles.next_power_of_two().trailing_zeros()));

    let start = Instant::now();
    let (proof, stats) = match catch(|| honest::prove(&prog, &Vec::new(), public_input, rate)) {
        Ok(Ok(proved)) => proved,
        Ok(Err(e)) => {
            return Err(Finding::high(
                format!(
                    "liveness: prove refuses a large valid run: {}",
                    crate::findings::normalize(&e)
                ),
                detail(&e),
            ));
        }
        Err((message, location)) => {
            let f = Finding::panic(&message, &location).in_context("liveness: prove panics on a large valid run");
            return Err(Finding::new(Severity::High, f.key, detail(&f.detail)));
        }
    };
    let elapsed = start.elapsed();
    if let Err(e) = honest::verify(&prog, public_input, &proof) {
        return Err(Finding::high(
            format!("completeness: a large honest proof is rejected: {e}"),
            detail(""),
        ));
    }
    for (table, &rows) in Stats::TABLES.iter().zip(&stats.table_heights) {
        ctx.note(format!("{table} rows 2^{}", rows.next_power_of_two().trailing_zeros()));
    }
    let shape = format!(
        "memory 2^{}, cycles 2^{}, rate {rate}",
        mem.trailing_zeros(),
        cycles.next_power_of_two().trailing_zeros()
    );
    on_time(ctx, "a large program", &shape, elapsed)?;
    if shared {
        same_everywhere(ctx, "liveness-big", &scenario, &proof)?;
    }
    if ctx.depth >= 2 || src.chance(1, 3) {
        // Another tier, or this one in the other memory mode.
        let tier = other_tier(src).unwrap_or_else(dispatch::tier);
        let flip = tier == dispatch::tier() || src.bool();
        ctx.note(format!(
            "recheck in {tier:?}{}",
            if flip { ", memory mode flipped" } else { "" }
        ));
        TieredProver::set_low_memory(low_memory ^ flip);
        let again = catch(|| dispatch::__with_tier(tier, || honest::prove(&prog, &Vec::new(), public_input, rate)));
        TieredProver::set_low_memory(low_memory);
        if !matches!(&again, Ok(Ok((p, _))) if *p == proof) {
            return Err(Finding::high(
                "determinism: a large program proves differently in another tier or memory mode",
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

/// `counts` rows of `SET`, `XOR`, `MUL`, `DEREF`, `JUMP` and `KECCAK`, interleaved: each of the first four writes a fresh
/// cell from cells written before, a `JUMP` is not taken, a `KECCAK` permutes the state the last one wrote into 13
/// fresh cells. Then a `SET` of the frame's last cell, and `SET`s of cell 2 to the program's power of two.
fn straight_line(g: &mut Source, counts: [usize; 6], main_frame: u32) -> (isa::Program, [F192; 2]) {
    let set = |o: u32, v: F192| Op::Set { o, k: v.into() };
    let word = |g: &mut Source| match g.below(4) {
        0 => F192::new(g.below(4) as u64, 0, 0),
        1 => F192::new(g.edgy_u64(), 0, 0),
        _ => g.f192(),
    };
    // Cell 2 holds 1, the address `g^0` of cell 0, so a `DEREF` through it reads a cell of the frame. Cells 4 to 7 hold
    // zero: a `JUMP`'s condition and `KECCAK`'s value slots. Cells 8 to 20 hold the first `KECCAK` state.
    let mut ops = vec![set(2, F192::ONE), set(3, word(g)), set(main_frame - 1, word(g))];
    ops.extend((4..8).map(|c| set(c, F192::ZERO)));
    ops.extend((8..21).map(|c| set(c, F192::new(g.u64(), g.u64(), 0))));
    let mut written: Vec<u32> = vec![2, 3];
    let mut state = 8u32;
    let mut left = counts;
    let mut fresh = 21u32;
    while left.iter().any(|&n| n > 0) {
        let t = g.weighted(&left.map(|n| n.min(1 << 20) as u32));
        left[t] -= 1;
        let (a, b) = (*g.pick(&written), *g.pick(&written));
        ops.push(match t {
            0 => set(fresh, word(g)),
            1 => Op::Xor { a, b, c: fresh },
            2 => Op::Mul { a, b, c: fresh },
            3 => Op::Deref {
                o1: 2,
                o2: a,
                o3: fresh,
            },
            4 => {
                ops.push(Op::Jump { oc: 4, od: a, of: b });
                continue;
            }
            _ => {
                let s = state;
                state = fresh;
                fresh += 13;
                ops.push(Op::Keccak {
                    m: [s, s + 1, s + 2, s + 3],
                    tail: s + 4,
                    b8: s + 8,
                    cap: s + 9,
                    out: state,
                    x: [4, 6],
                    flags: KeccakFlags {
                        state: true,
                        ..KeccakFlags::default()
                    },
                });
                continue;
            }
        });
        written.push(fresh);
        fresh += 1;
    }
    let len = (ops.len() + 1).next_power_of_two();
    ops.resize(len, set(2, F192::ONE));
    (program(ops, main_frame), g.public_input())
}
