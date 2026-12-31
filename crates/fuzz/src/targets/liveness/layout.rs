//! `liveness-layout`: the prover's layout (`cpu::layout_of`) at drawn sizes up to the caps, against the verifier's
//! (`verifier::build_layout`). On every size the prover proves, the verifier builds the same stack and accepts its size;
//! past the largest stack the prover refuses, and never panics.

use super::program;
use crate::{Ctx, Finding, Outcome, Severity, Source, catch};
use isa::Op;
use lean_vm_core::cpu::layout_of;
use lean_vm_core::tables::N_TABLES;
use primitives::field::F192;
use std::sync::OnceLock;
use verifier::layout::build_layout;
use verifier::{MAX_LOG_MEMORY, MAX_STACKED_LOG, MAX_TABLE_LOG, MIN_LOG_MEMORY, MIN_STACKED_LOG};

/// Programs of `2^k` instructions, for `k` up to this: the bytecode's size is the only part of it a layout reads.
const MAX_LOG_BYTECODE: usize = 14;

/// A size at or either side of `2^k`, often on an edge, up to `2^max`.
fn edgy_size(src: &mut Source, max: usize) -> usize {
    match src.below(6) {
        0 => src.below(3),
        1 => 1 << max,
        2 => (1 << max) - 1 - src.below(2),
        _ => ((1usize << src.range(0, max)) + src.below(3))
            .saturating_sub(1)
            .min(1 << max),
    }
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    static PROGRAMS: OnceLock<Vec<isa::Program>> = OnceLock::new();
    let programs = PROGRAMS.get_or_init(|| {
        (0..=MAX_LOG_BYTECODE)
            .map(|k| {
                let set = Op::Set {
                    o: 2,
                    k: F192::ONE.into(),
                };
                program(vec![set; 1 << k], 3)
            })
            .collect()
    });
    let log_bytecode = src.range(0, MAX_LOG_BYTECODE);
    // Now and then one size past what a proof may announce, which only the stack's bound refuses.
    let past = src.chance(1, 8);
    let log_mem = match src.below(4) {
        0 => MAX_LOG_MEMORY + past as usize,
        1 => MIN_LOG_MEMORY,
        _ => src.range(MIN_LOG_MEMORY, MAX_LOG_MEMORY),
    };
    // Mostly every table small but one or two, the shapes a real run has.
    let mut rows = [0usize; N_TABLES];
    let big = src.below(4);
    for (t, r) in rows.iter_mut().enumerate() {
        let max = if big == 0 || src.below(N_TABLES) == t {
            MAX_TABLE_LOG + past as usize
        } else {
            20
        };
        *r = edgy_size(src, max);
    }
    let shape = format!("bytecode 2^{log_bytecode}, memory 2^{log_mem}, rows {rows:?}");
    let prover = catch(|| layout_of(log_bytecode, log_mem, rows)).map_err(|(message, location)| {
        let f = Finding::panic(&message, &location).in_context("layout: layout_of panics");
        Finding::new(Severity::Medium, f.key, format!("{shape}\n{}", f.detail))
    })?;
    let bytecode = programs[log_bytecode].bytecode();
    let table_rows = rows.map(|r| r as u64);
    let verifier = build_layout(bytecode, log_mem as u64, &table_rows);
    let mu = prover.shape.mu;
    if mu > MAX_STACKED_LOG {
        ctx.note("past the largest stack: the prover refuses");
        return Ok(());
    }
    ctx.note(format!("stack 2^{mu}"));
    let verifier = verifier.map_err(|e| {
        Finding::high(
            format!(
                "layout: the verifier refuses a layout the prover proves{}: {e:?}",
                if past { ", past the announced caps" } else { "" }
            ),
            shape.clone(),
        )
    })?;
    if mu < MIN_STACKED_LOG || verifier.stack_log < MIN_STACKED_LOG {
        return Err(Finding::high(
            "layout: the prover proves a stack below the least the verifier accepts",
            format!("{shape}: prover 2^{mu}, verifier 2^{}", verifier.stack_log),
        ));
    }
    // The verifier places `q_keccak`'s slots too, which the prover reads through `keccak_column`: compare the rest.
    let same = verifier.stack_log == mu
        && verifier.stack_lanes == prover.shape.n_lanes
        && verifier.placements.len() == prover.placements.len()
        && (prover.placements.iter().zip(&verifier.placements)).all(|(p, v)| match (p, v) {
            (Some(p), Some(v)) => (p.index, p.variables) == (v.index, v.variables),
            (Some(_), None) => false,
            (None, _) => true,
        });
    if !same {
        return Err(Finding::high(
            "layout: the prover and the verifier build different stacks",
            format!(
                "{shape}: prover 2^{mu} with {} lanes, verifier 2^{} with {} lanes",
                prover.shape.n_lanes, verifier.stack_log, verifier.stack_lanes
            ),
        ));
    }
    if mu == MAX_STACKED_LOG {
        ctx.note("the largest stack");
    }
    Ok(())
}
