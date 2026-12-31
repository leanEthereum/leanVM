//! The `liveness` group: honest inputs past the other groups' caps must prove and verify, with the same bytes in every
//! tier, at every thread count and in low-memory mode, in a time near the fastest seen for their shape.
//!
//! A scenario drawn from a small space is proven by many workers, each in its own tier and thread count, and all must
//! write the same digest ([`crate::honest::same_everywhere`]). Each shape keeps the fastest time its process has seen,
//! which a case more than [`SLOWDOWN`] times slower flags ([`on_time`]).

use crate::{Cost, Finding, Outcome, Target};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::time::Duration;

mod big;
mod budget;
mod layout;
mod lean_pcs;
mod recursion;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "liveness-lean-pcs",
        about: "leanPCS commit and open at every variable count the memory allows, of zero, constant, sparse and random words: the value is the polynomial's, the proof verifies, and every tier, thread count and memory mode gives the same bytes",
        cost: Cost::Heavy,
        run: lean_pcs::run,
    },
    &Target {
        name: "liveness-recursion",
        about: "recursion trees of depth 2 to 4 and fan-in 1 to 32 over leaves of both schemes, blobs and leanPCS openings, every rate per node, low memory on or off: each node aggregates and verifies, and the root's bytes are the same in every tier and thread count",
        cost: Cost::Heavy,
        run: recursion::run,
    },
    &Target {
        name: "liveness-layout",
        about: "the prover's layout at every table height and memory size up to the caps: the verifier's on what the prover proves, never below the least stack, and a refusal, never a panic, past the largest",
        cost: Cost::Cheap,
        run: layout::run,
    },
    &Target {
        name: "liveness-budget",
        about: "a node at or just below the size budget (leanPCS openings, 32 children, 32 blobs, leanXMSS signers): its run succeeds and its stack is one the prover accepts; at depth 2 it proves and verifies",
        cost: Cost::Heavy,
        run: budget::run,
    },
    &Target {
        name: "liveness-big",
        about: "straight-line programs past the isa caps, every table (KECCAK chains, untaken JUMPs) and the memory at and either side of powers of two: each proves, verifies, and proves alike in another tier or memory mode and at every thread count",
        cost: Cost::Heavy,
        run: big::run,
    },
];

/// How many times slower than the fastest of its shape a case may be before it is a hang suspect.
const SLOWDOWN: u32 = 5;
/// A case slower than its shape's fastest by less than this is noise on a shared machine, whatever the ratio.
const SLACK: Duration = Duration::from_secs(10);

/// `elapsed` for a case of `shape` must be within [`SLOWDOWN`] times the fastest this process has seen for it, or
/// [`SLACK`] above it. The baseline is the process's own, in its tier and thread count, and a machine whose load
/// average is past three quarters of its threads judges nothing: a shared machine's load is not a hang. `what` names the
/// class of shapes in the finding's key.
pub fn on_time(what: &str, shape: &str, elapsed: Duration) -> Outcome {
    static FASTEST: Mutex<BTreeMap<String, Duration>> = Mutex::new(BTreeMap::new());
    let key = format!("{what} {shape}");
    let best = {
        let mut fastest = FASTEST.lock().unwrap_or_else(|e| e.into_inner());
        let best = fastest.get(&key).copied();
        if best.is_none_or(|best| elapsed < best) {
            fastest.insert(key.clone(), elapsed);
        }
        best
    };
    let load = std::fs::read_to_string("/proc/loadavg")
        .ok()
        .and_then(|s| s.split(' ').next()?.parse::<f64>().ok());
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()) as f64;
    match best {
        Some(best)
            if elapsed > best * SLOWDOWN && elapsed > best + SLACK && load.is_none_or(|l| l < 0.75 * threads) =>
        {
            Err(Finding::medium(
                format!("timing: {what} over {SLOWDOWN}x the fastest of its shape"),
                format!(
                    "{key}, {}: {elapsed:?}, fastest {best:?}, load average {load:?} on {threads} threads",
                    crate::pick::case_env()
                ),
            ))
        }
        _ => Ok(()),
    }
}

/// A tier this build runs here other than this process's, if any.
pub fn other_tier(src: &mut crate::Source) -> Option<dispatch::Tier> {
    let here = dispatch::tier();
    let others: Vec<_> = dispatch::__tiers_here().into_iter().filter(|&t| t != here).collect();
    (!others.is_empty()).then(|| *src.pick(&others))
}

/// The program of `ops` with a main frame of `main_frame` cells.
pub fn program(ops: Vec<isa::Op>, main_frame: u32) -> isa::Program {
    isa::Program::from(isa::CompiledProgram {
        prog: ops,
        hints: Default::default(),
        main_frame,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
        src_files: Vec::new(),
    })
}
