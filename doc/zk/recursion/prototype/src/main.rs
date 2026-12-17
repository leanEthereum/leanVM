//! A research driver that specializes the existing verifier's field equations
//! to an ordinary guest. The only proof verdict comes from crates/verifier.

use bytecode::Bytecode;
use experimental_dispatch::ExperimentalProver as P;
use field::{E, K};
use hash::Digest;
use isa::{CompiledProgram, Op, Program, Prover, RHint};
use std::collections::HashMap;
use std::ops::Range;
use verifier::{E as Value, VerifierError};

#[allow(dead_code)]
#[path = "../../../../../crates/verifier/src/bytecode.rs"]
mod bytecode;
mod emit;
mod field;
mod files;
mod filter;
mod fixed;
mod form;
#[allow(dead_code)]
#[path = "../../../../../crates/verifier/src/hash.rs"]
mod hash;
#[allow(dead_code)]
#[path = "../../../../../crates/verifier/src/layout.rs"]
mod layout;
#[path = "../../protocol/src/list.rs"]
mod list;
mod memory;
#[allow(dead_code)]
#[path = "../../../../../crates/verifier/src/multilinear.rs"]
mod multilinear;
mod opening;
mod pad;
mod pairs;
mod plan;
mod profiles;
mod retain;
#[path = "../../../../../crates/verifier/src/ring_switch.rs"]
mod ring_switch;
mod splits;
mod tape;
mod transcript;
mod weights;
mod wide;
#[allow(dead_code)]
mod keccak {
    include!(concat!(env!("OUT_DIR"), "/keccak.rs"));
}
// The verifier walk uses a single expression type for both fields.
#[allow(dead_code, clippy::useless_conversion)]
mod whir {
    include!(concat!(env!("OUT_DIR"), "/whir.rs"));
}
#[allow(dead_code, clippy::too_many_arguments)]
mod bus {
    include!(concat!(env!("OUT_DIR"), "/bus.rs"));
}
use bus::{n_xi_powers, xi_form_base};
use layout::{MAX_STACKED_LOG, MIN_STACKED_LOG};
use transcript::Transcript;
use whir::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, verify_whir};

const MAX_STACKED_CLAIMS: usize = verifier::MAX_STACKED_CLAIMS;

fn require(ok: bool, err: VerifierError) -> Result<(), VerifierError> {
    ok.then_some(()).ok_or(err)
}

struct Read {
    scalars: usize,
    levels: usize,
}

#[allow(dead_code)]
struct Summary {
    log_memory: usize,
    table_rows: Vec<u64>,
    log_inv_rate: usize,
    bytecode_point: Vec<E>,
    keccak_scalars: Range<usize>,
    read: Read,
}

include!(concat!(env!("OUT_DIR"), "/walk.rs"));

fn bit_child() -> Program {
    CompiledProgram {
        prog: vec![Op::Mul { a: 2, b: 2, c: 2 }, Op::Set { o: 0, k: Value::ZERO }],
        hints: HashMap::from([(
            0,
            vec![RHint::WitnessStack {
                name: "bit".into(),
                base: 2,
                len: 1,
            }],
        )]),
        main_frame: 3,
        fn_ranges: vec![],
        src_lines: vec![],
    }
    .into()
}

fn main() {
    bench_harness::init_tracing_from_env();
    let mode = std::env::args().nth(1).unwrap_or_else(|| "--compact".into());
    let wide_rows = || std::env::args().nth(2).map_or(492, |x| x.parse().unwrap());
    if mode == "--wide-plan" {
        plan::Plan::for_rows(wide_rows());
        return;
    }
    if mode == "--wide-ranks" {
        retain::controls();
        profiles::exercise(&plan::Plan::for_rows(wide_rows()).tests);
        return;
    }
    if mode == "--high-ranks" {
        return weights::high_ranks();
    }
    if matches!(mode.as_str(), "--base-ranks" | "--grid-ranks" | "--early-ranks") {
        let trials = std::env::args().nth(2).map_or(1, |x| x.parse().unwrap());
        if mode == "--early-ranks" {
            return weights::early(trials);
        }
        return weights::run(mode == "--grid-ranks", trials);
    }
    assert!(matches!(
        mode.as_str(),
        "--compact"
            | "--example"
            | "--wrap"
            | "--check"
            | "--layout"
            | "--padded"
            | "--one"
            | "--trial"
            | "--wide-layout"
            | "--wide-execute"
            | "--wide-proof"
            | "--wide-both"
            | "--wide-filter"
            | "--wide-mean"
            | "--mixed-sample"
            | "--rank-signatures"
            | "--confirm-signatures"
            | "--query-bases"
            | "--larger-bases"
            | "--high-pairs"
            | "--low-cubes"
            | "--fixed-projection"
            | "--short-projection"
    ));
    let nt = std::env::var("THREADS").map_or(4, |v| v.parse().unwrap());
    P::set_num_threads(nt);
    P::init();
    if matches!(mode.as_str(), "--example" | "--wrap" | "--check") {
        return files::run();
    }
    if mode == "--mixed-sample" {
        return weights::mixed_sample();
    }
    if mode == "--rank-signatures" {
        return splits::run();
    }
    if mode == "--confirm-signatures" {
        return splits::confirm();
    }
    if mode == "--low-cubes" {
        return splits::low_cubes();
    }
    if mode == "--high-pairs" {
        return pairs::run(std::env::args().nth(2).map_or(2032, |s| s.parse().unwrap()));
    }
    if mode == "--larger-bases" {
        return splits::larger_bases();
    }
    if mode == "--query-bases" {
        return splits::bases();
    }
    if mode == "--fixed-projection" {
        return fixed::run();
    }
    if mode == "--short-projection" {
        return fixed::short();
    }
    let child = bit_child();
    let bytes = [0; 32];
    let pi = [Value::ZERO; 2];
    let child_bc = Bytecode::new(child.stacked_bytecode()).unwrap();
    let mut fingerprint = None;
    for bit in 0..2 {
        let input = [("bit".into(), vec![vec![Value::new(bit, 0, 0)]])];
        let (proof, _) = P::prove(&child, &input, pi, 4).unwrap();
        let r = verifier::verify_execution(child.bytecode(), &bytes, &proof).unwrap();
        let mut sizes = [0; 8];
        sizes[0] = r.log_memory as u64;
        sizes[1..7].copy_from_slice(&r.table_rows);
        sizes[7] = r.log_inv_rate as u64;
        emit::Builder::init(sizes, pi);
        let emitted = walk(&child_bc, &bytes, &[], true).unwrap().read;
        let g = emit::with(std::mem::take);
        assert!(g.pending.is_empty());
        assert_eq!(
            (emitted.scalars, emitted.levels),
            (r.read.scalars.len(), r.read.openings.len())
        );
        println!("child {bit}, shape {sizes:?}, rows {:?}, cells {}", g.counts(), g.next);
        let layout = verifier::layout::build_layout(child.bytecode(), sizes[0], &r.table_rows).unwrap();
        let mut hints = opening::witness(&r.read, layout.stack_lanes);
        if mode.starts_with("--wide-") {
            let mut stream = std::io::BufReader::with_capacity(1 << 20, std::fs::File::open("/dev/urandom").unwrap());
            let schedule = wide::place(g, wide_rows());
            let bc = schedule.program.bytecode();
            let check = verifier::layout::build_layout(bc, 27, &wide::ROWS.map(|n| n as u64)).unwrap();
            assert_eq!((check.stack_log, check.stack_lanes), (30, 61));
            let iv = hash::Digest(bc.fiat_shamir_iv());
            if let Some(old) = fingerprint {
                assert_eq!(old, iv);
            }
            fingerprint = Some(iv);
            println!("large layout for bit {bit}, 61 lanes, stack log 30");
            if mode == "--wide-layout" {
                filter::exercise_large(&check, &schedule.arithmetic);
            } else if mode == "--wide-execute" {
                schedule.randomize(&mut hints, &mut stream);
                schedule.execute(hints, pi);
            } else {
                P::set_low_memory(true);
                if mode == "--wide-mean" {
                    assert_eq!(wide_rows(), 376);
                    let runs: usize = std::env::args().nth(3).map_or(1, |s| s.parse().unwrap());
                    assert!(runs > 0);
                    for rep in 0..runs {
                        println!("large timing, witness {bit}, repetition {rep}");
                        let outer = retain::sample(&schedule, &check, &hints, pi, bytes, &mut stream)
                            .expect("wrapper exhausted all attempts");
                        println!("verified retained proof of {} bytes", outer.len());
                    }
                    continue;
                }
                let cap = if mode == "--wide-filter" { 6 } else { 1 };
                for attempt in 1..=cap {
                    let mut trial = hints.clone();
                    schedule.randomize(&mut trial, &mut stream);
                    let (outer, stats) = P::prove(&schedule.program, &trial, pi, 4).unwrap();
                    drop(trial);
                    let result = tracing::info_span!("large_verify")
                        .in_scope(|| verifier::verify_execution(bc, &bytes, &outer).unwrap());
                    assert_eq!(stats.table_heights, wide::ROWS);
                    assert_eq!(stats.memory_used, 1 << 27);
                    assert_eq!(result.log_memory, 27);
                    println!("verified large diagnostic proof of {} bytes, {stats:?}", outer.len());
                    let c = tape::read(&check, bytes, &result);
                    let passed =
                        profiles::check(&c, &schedule.tests) && filter::large(&c, &check, &schedule.arithmetic);
                    println!("large attempt {attempt}, implemented public tests pass {passed}");
                    if passed || cap == 1 {
                        break;
                    }
                    assert!(attempt < cap, "large diagnostic retry limit");
                }
                if mode == "--wide-proof" {
                    break;
                }
            }
        } else if mode == "--compact" {
            let guest = g.compact();
            let (outer, stats) = P::prove(&guest, &hints, pi, 4).unwrap();
            verifier::verify_execution(guest.bytecode(), &bytes, &outer).unwrap();
            println!("verified {} bytes, {stats:?}", outer.len());
        } else {
            let pad = pad::place(g);
            let iv = Bytecode::new(pad.guest.stacked_bytecode()).unwrap().fiat_shamir_iv;
            if let Some(old) = fingerprint {
                assert_eq!(old, iv);
            }
            fingerprint = Some(iv);
            let check = verifier::layout::build_layout(pad.guest.bytecode(), 26, &pad::ROWS.map(|n| n as u64)).unwrap();
            assert_eq!((check.stack_log, check.stack_lanes), (29, 33));
            if mode == "--layout" {
                filter::exercise(&pad.checks, &check);
                continue;
            }
            let attempts = if mode == "--trial" { 1 } else { 1024 };
            let mut success = false;
            for attempt in 1..=attempts {
                let _trial = tracing::info_span!("wrapper_trial").entered();
                tracing::info_span!("random_hints").in_scope(|| pad.randomize(&mut hints).unwrap());
                let (outer, stats) = P::prove(&pad.guest, &hints, pi, 4).unwrap();
                hints.pop().unwrap();
                let verified = tracing::info_span!("verify")
                    .in_scope(|| verifier::verify_execution(pad.guest.bytecode(), &bytes, &outer).unwrap());
                assert_eq!(stats.table_heights, pad::ROWS);
                assert_eq!(stats.memory_used, 1 << 26);
                let accept = tracing::info_span!("filter").in_scope(|| {
                    let c = tape::read(&check, bytes, &verified);
                    filter::accept(&c, &pad.checks, &check)
                });
                if accept {
                    println!("accepted trial {attempt}, verified {} bytes, {stats:?}", outer.len());
                    success = true;
                    break;
                }
                println!("trial {attempt} discarded");
            }
            assert!(success || mode == "--trial", "no accepted tape");
        }
        if mode == "--one" || mode == "--trial" {
            break;
        }
    }
}
