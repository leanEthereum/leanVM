//! `leanvm-export-rust <leanVM checkout> fixtures|traces <output dir> [--corpus]`: small guest programs proved by
//! leanVM's Rust prover, each proof written to the files the verifiers read (`scripts/export-rust.sh`, which
//! documents them and runs it).

// The chain program and the test programs' inputs reader, from the tests that define them.
#[allow(dead_code)]
#[path = "../../../../../../crates/prover/lean_vm_core/tests/suite/fixture.rs"]
mod fixture;
#[allow(dead_code, unused_imports)]
#[path = "../../../../../../crates/prover/lean_vm_core/tests/suite/inputs.rs"]
mod inputs;
use fixture::chain;
use isa::{Op, Program};
use lean_vm_core::cpu::{execute, prove, public_input_bytes, to_scalar, verify};
use primitives::field::F192;
use std::path::Path;
use verifier::layout::KECCAK_FLAGS;

/// A program, its witness streams and its public input.
type Case = (Program, Vec<(String, Vec<Vec<F192>>)>, [F192; 2]);

// A test program as the Lean back end compiled it, with its inputs (`crates/prover/lean_vm_core/tests/compiled/<name>.txt` and
// `<name>.inputs`, `lake exe guest-backend export programs`).
fn suite_program(checkout: &Path, name: &str) -> Case {
    let directory = checkout.join("crates/prover/lean_vm_core/tests/compiled");
    let read = |ext: &str| {
        std::fs::read_to_string(directory.join(format!("{name}.{ext}"))).expect("read the compiled test program")
    };
    let program = Program::__from_text(&read("txt")).expect("load the compiled test program");
    let (public_input, witness) = inputs::parse_inputs(&read("inputs"));
    (program, witness, public_input)
}

// The chain program at `steps` loop steps, with no witness.
fn chain_case(steps: usize) -> Case {
    let (program, public_input) = chain(steps);
    (program, Vec::new(), public_input)
}

// The corpus: every test program with its inputs, and the chain at three sizes, each at the four rates.
fn corpus(checkout: &Path) -> Vec<(String, Case, usize)> {
    let mut programs: Vec<(String, Box<dyn Fn() -> Case>)> = Vec::new();
    let mut names: Vec<String> = std::fs::read_dir(checkout.join("crates/prover/lean_vm_core/tests/compiled"))
        .expect("compiled test programs")
        .map(|entry| entry.expect("directory entry").path())
        .filter(|path| path.extension().is_some_and(|x| x == "inputs"))
        .map(|path| path.file_stem().unwrap().to_string_lossy().into_owned())
        .collect();
    names.sort();
    for name in names {
        let checkout = checkout.to_path_buf();
        programs.push((name.replace('_', "-"), Box::new(move || suite_program(&checkout, &name))));
    }
    for steps in [16usize, 1000, 5000] {
        programs.push((format!("chain{steps}"), Box::new(move || chain_case(steps))));
    }
    let mut fixtures = Vec::new();
    for (name, make) in &programs {
        for rate in 1..=4usize {
            fixtures.push((format!("{name}-rate{rate}"), make(), rate));
        }
    }
    fixtures
}

// The fixed cases, at the four rates: the chain at three loop counts and suite programs that hash (`hash_*`, `keccak_*`,
// `wots_walk`), branch (`conditionals`, `match_arms`), read hints (`hint`), allocate (`heapbuf_dyn`) and loop to a runtime
// bound (`runtime_loop`). Every layout of a `KECCAK` is in one: the terms of a flag that no row sets are zero, so two
// verifiers that differ there agree on the proof.
fn fixed(checkout: &Path) -> Vec<(String, Case, usize)> {
    let suite = |name: &str| suite_program(checkout, name);
    let fixtures = vec![
        ("chain4-rate1".to_string(), chain_case(4), 1usize),
        ("wots-walk-rate1".to_string(), suite("wots_walk"), 1),
        ("hash-slices-rate1".to_string(), suite("hash_slices"), 1),
        ("chain300-rate2".to_string(), chain_case(300), 2),
        ("conditionals-rate2".to_string(), suite("conditionals"), 2),
        ("heapbuf-dyn-rate2".to_string(), suite("heapbuf_dyn"), 2),
        ("keccak-layouts-rate2".to_string(), suite("keccak_layouts"), 2),
        ("hash-heap-chain-rate3".to_string(), suite("hash_heap_chain"), 3),
        ("match-arms-rate3".to_string(), suite("match_arms"), 3),
        ("chain1000-rate3".to_string(), chain_case(1000), 3),
        ("keccak-stream-rate3".to_string(), suite("keccak_stream"), 3),
        ("fibonacci-rate4".to_string(), suite("fibonacci"), 4),
        ("hint-rate4".to_string(), suite("hint"), 4),
        ("runtime-loop-rate4".to_string(), suite("runtime_loop"), 4),
        ("keccak-shared-cells-rate4".to_string(), suite("keccak_shared_cells"), 4),
    ];
    let flags = (fixtures.iter().flat_map(|(_, (program, ..), _)| &program.prog)).fold(0, |flags, op| match op {
        Op::Keccak { flags: f, .. } => flags | f.word().expect("a KECCAK's flags"),
        _ => flags,
    });
    assert_eq!(flags, (1 << KECCAK_FLAGS) - 1, "a KECCAK layout is in no fixed case");
    fixtures
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let checkout = Path::new(&args[1]);
    let traces = args[2] == "traces";
    let out = Path::new(&args[3]);
    let fixtures = if args.get(4).is_some_and(|flag| flag == "--corpus") {
        corpus(checkout)
    } else {
        fixed(checkout)
    };
    for (name, (program, witness, public_input), log_inv_rate) in fixtures {
        let directory = out.join(&name);
        std::fs::create_dir_all(&directory).expect("create case directory");
        let exec = if traces {
            match execute(&program, &witness, public_input) {
                Ok(exec) => Some(exec),
                Err(_) => {
                    println!("{name}: no execution, skipped");
                    continue;
                }
            }
        } else {
            None
        };
        let start = std::time::Instant::now();
        let (proof, stats) = match prove(&program, &witness, public_input, log_inv_rate) {
            Ok(r) => r,
            Err(_) if traces => {
                println!("{name}: the Rust prover refuses it, skipped");
                continue;
            }
            Err(e) => panic!("prove: {e:?}"),
        };
        let seconds = start.elapsed().as_secs_f64();
        let read = verify(&program, &public_input, &proof).expect("honest proof verifies").read;
        let table: Vec<u8> = program
            .stacked_bytecode()
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect();
        std::fs::write(directory.join("bytecode.bin"), &table).expect("write bytecode");
        std::fs::write(directory.join("public_input.bin"), public_input_bytes(&public_input))
            .expect("write public input");
        std::fs::write(directory.join("proof.bin"), &proof).expect("write the proof");
        let Some(exec) = exec else {
            println!(
                "{name}: {} instructions, {} cycles, {} scalars, {} openings of {} paths, {} proof bytes",
                program.prog.len(),
                stats.cycles,
                read.scalars.len(),
                read.openings.len(),
                read.openings.iter().map(Vec::len).sum::<usize>(),
                proof.len(),
            );
            continue;
        };
        let memory: Vec<u8> = (0..exec.mem.len())
            .map(|i| exec.mem.word(i))
            .flat_map(|w| [w.c0, w.c1, w.c2])
            .flat_map(u64::to_le_bytes)
            .collect();
        std::fs::write(directory.join("memory.bin"), memory).expect("write memory");
        let scalar_witness: Vec<(String, Vec<Vec<verifier::E>>)> = (witness.iter())
            .map(|(name, entries)| {
                (
                    name.clone(),
                    entries.iter().map(|e| e.iter().map(to_scalar).collect()).collect(),
                )
            })
            .collect();
        std::fs::write(directory.join("advice.txt"), program.export_hints(&scalar_witness)).expect("write advice");
        let log_mem = exec.mem.len().trailing_zeros();
        std::fs::write(
            directory.join("trace.txt"),
            format!("{log_mem} {} {log_inv_rate}\n", exec.cycles),
        )
        .expect("write trace");
        std::fs::write(directory.join("rust.txt"), format!("{seconds}\n")).expect("write time");
        println!(
            "{name}: {} instructions, 2^{log_mem} cells, {} cycles, Rust prover {seconds:.3} s",
            program.prog.len(),
            stats.cycles,
        );
    }
}
