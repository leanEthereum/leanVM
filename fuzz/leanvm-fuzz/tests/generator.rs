//! Every generated block compiles and runs without unconstrained reads, the compiler keeps a loop's work, and the
//! feedback edges are distinct functions.

use ::isa::{Program, Prover};
use leanvm_fuzz::generate::program::render;
use leanvm_fuzz::recipe::*;
use leanvm_fuzz::seeds::{count_for, every_block};
use stable_lean_vm_core::StableProver;
use stable_lean_vm_core::cpu::{execute, from_scalar};

const VALUES: [Value; 6] = [
    Value::Zero,
    Value::One,
    Value::Gen,
    Value::GenPow(1 << 29),
    Value::Small(200),
    Value::Full(0x1234_5678_9abc_def0_0fed_cba9_8765_4321),
];

fn with_value(block: Block, v: &Value) -> Block {
    match block {
        Block::XorLoop { n, .. } => Block::XorLoop {
            n,
            init: v.clone(),
            step: v.clone(),
        },
        Block::MulLoop { n, .. } => Block::MulLoop { n, init: v.clone() },
        Block::KeccakChain { n, .. } => Block::KeccakChain {
            n,
            a: v.clone(),
            b: v.clone(),
        },
        Block::SetUnroll { n, .. } => Block::SetUnroll { n, v: v.clone() },
        Block::HintLoop { n, .. } => Block::HintLoop {
            n,
            values: vec![v.clone(); 3],
        },
        Block::DynAlloc { log_m, .. } => Block::DynAlloc {
            log_m,
            values: vec![v.clone(); 8],
        },
        other => other,
    }
}

#[test]
fn every_block_runs() {
    for n in [1, 8, 64] {
        for kind in 0..8 {
            for v in &VALUES {
                let block = with_value(every_block(count_for(n)).swap_remove(kind), v);
                let program = GenProgram {
                    blocks: vec![block.clone()],
                    publish: [v.clone(), Value::Gen],
                };
                let (src, witness, public_input) = render(&program);
                let ast = zkdsl_parse(&src);
                let compiled = Program::from(zkdsl_compiler::compile(&ast));
                let witness: Vec<_> = witness
                    .into_iter()
                    .map(|(name, entries)| {
                        let entries = entries
                            .into_iter()
                            .map(|e| e.into_iter().map(from_scalar).collect())
                            .collect();
                        (name, entries)
                    })
                    .collect();
                let run = execute(&compiled, &witness, public_input.map(from_scalar))
                    .unwrap_or_else(|e| panic!("{block:?}: {e:?}\n{src}"));
                assert!(
                    run.unconstrained_reads.is_empty(),
                    "{block:?}: unconstrained reads\n{src}"
                );
            }
        }
    }
}

fn zkdsl_parse(src: &str) -> zkdsl_compiler::Ast {
    zkdsl_compiler::parse(src).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

#[test]
fn a_loop_keeps_its_work() {
    let program = GenProgram {
        blocks: vec![Block::XorLoop {
            n: count_for(1024),
            init: Value::One,
            step: Value::Gen,
        }],
        publish: [Value::Zero, Value::Zero],
    };
    let (src, witness, public_input) = render(&program);
    let compiled = Program::from(zkdsl_compiler::compile(&zkdsl_parse(&src)));
    StableProver::init();
    let (_, stats) = StableProver::prove(&compiled, &witness, public_input, 1).expect("proves");
    assert!(stats.table_heights[0] >= 1024, "{:?}", stats.table_heights);
}

#[test]
fn feedback_edges_are_distinct() {
    let mut pointers: Vec<usize> = leanvm_fuzz::feedback::EDGES.iter().map(|&f| f as usize).collect();
    pointers.sort_unstable();
    pointers.dedup();
    assert_eq!(pointers.len(), leanvm_fuzz::feedback::EDGE_COUNT);
}
