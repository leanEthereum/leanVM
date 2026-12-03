//! `leanvm-export-rust <leanVM checkout> fixtures|traces <output dir> [--corpus]`: small guest programs proved by
//! leanVM's Rust prover, each proof written in the formats the verifiers read (`scripts/export-rust.sh`, which
//! documents them and runs it).

// The chain program and the suite's header readers, from the tests that define them.
#[allow(dead_code)]
#[path = "../../../../../../crates/stable_prover/lean_vm_core/tests/verifiers/fixture.rs"]
mod fixture;
#[allow(dead_code, unused_imports)]
#[path = "../../../../../../crates/zkdsl_compiler/tests/suite/py_source.rs"]
mod py_source;
use fixture::chain;
use isa::Program;
use lean_vm_core::cpu::{execute, prove, public_input_bytes, to_scalar, verify};
use primitives::field::F128;
use std::path::Path;
use zkdsl_compiler::{compile, parse};

/// A program, its witness streams and its public input.
type Case = (Program, Vec<(String, Vec<Vec<F128>>)>, [F128; 2]);

// A program of crates/zkdsl_compiler/tests/programs with its `# public_input:` and `# witness`
// annotations; `None` for a program without a declared public input.
fn suite_program(path: &Path) -> Option<Case> {
    let source = std::fs::read_to_string(path).expect("read suite program");
    let public_input = py_source::public_input(&source)?;
    let program = Program::from(compile(&parse(&source).expect("parse suite program")));
    Some((program, py_source::witness(&source), public_input))
}

// The chain program at `steps` loop steps, with no witness.
fn chain_case(steps: usize) -> Case {
    let (program, public_input) = chain(steps);
    (program, Vec::new(), public_input)
}

// The corpus: every suite program with a declared public input, and the chain at three sizes, each
// at the four rates.
fn corpus(checkout: &Path) -> Vec<(String, Case, usize)> {
    let mut programs: Vec<(String, Box<dyn Fn() -> Case>)> = Vec::new();
    let directory = checkout.join("crates/zkdsl_compiler/tests/programs");
    let mut paths: Vec<_> = std::fs::read_dir(&directory)
        .expect("suite programs")
        .map(|entry| entry.expect("directory entry").path())
        .filter(|path| path.extension().is_some_and(|x| x == "py"))
        .collect();
    paths.sort();
    for path in paths {
        if suite_program(&path).is_some() {
            let name = path.file_stem().unwrap().to_string_lossy().replace('_', "-");
            programs.push((name, Box::new(move || suite_program(&path).unwrap())));
        }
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

// The fixed cases: three per rate, the chain at three loop counts and suite programs that hash
// (`hash_*`, `wots_walk`), branch (`conditionals`, `match_arms`), read hints (`hint`), allocate
// (`heapbuf_dyn`) and unroll (`unroll`).
fn fixed(checkout: &Path) -> Vec<(String, Case, usize)> {
    let suite = |name: &str| {
        suite_program(&checkout.join(format!("crates/zkdsl_compiler/tests/programs/{name}.py")))
            .expect("a suite program with a declared public input")
    };
    vec![
        ("chain4-rate1".to_string(), chain_case(4), 1usize),
        ("wots-walk-rate1".to_string(), suite("wots_walk"), 1),
        ("hash-slices-rate1".to_string(), suite("hash_slices"), 1),
        ("chain300-rate2".to_string(), chain_case(300), 2),
        ("conditionals-rate2".to_string(), suite("conditionals"), 2),
        ("heapbuf-dyn-rate2".to_string(), suite("heapbuf_dyn"), 2),
        ("hash-heap-chain-rate3".to_string(), suite("hash_heap_chain"), 3),
        ("match-arms-rate3".to_string(), suite("match_arms"), 3),
        ("chain1000-rate3".to_string(), chain_case(1000), 3),
        ("fibonacci-rate4".to_string(), suite("fibonacci"), 4),
        ("hint-rate4".to_string(), suite("hint"), 4),
        ("unroll-rate4".to_string(), suite("unroll"), 4),
    ]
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
        verify(&program, &public_input, &proof).expect("honest proof verifies");
        let wire = proof.to_bytes();
        assert!(
            verifier::Proof::from_bytes(&wire) == Some(proof.clone()),
            "the wire round trip"
        );
        let table: Vec<u8> = program
            .stacked_bytecode()
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect();
        std::fs::write(directory.join("bytecode.bin"), &table).expect("write bytecode");
        std::fs::write(directory.join("public_input.bin"), public_input_bytes(&public_input))
            .expect("write public input");
        // The stream as 16-byte little-endian elements, two limbs each.
        let stream: Vec<u8> = proof
            .stream
            .iter()
            .flat_map(|scalar| [scalar.c0, scalar.c1])
            .flat_map(u64::to_le_bytes)
            .collect();
        let u32_bytes = |n: usize| u32::try_from(n).expect("a count fits in u32").to_le_bytes();
        let mut phases = Vec::new();
        phases.extend(u32_bytes(proof.merkle_openings.len()));
        for phase in &proof.merkle_openings {
            phases.extend(u32_bytes(phase.len()));
            for path in phase {
                phases.extend(path.leaf_index.to_le_bytes());
                phases.extend(u32_bytes(path.leaf.len()));
                phases.extend(path.leaf.iter().flat_map(|word| word.to_bytes()));
                phases.extend(u32_bytes(path.siblings.len()));
                phases.extend(path.siblings.iter().flatten());
            }
        }
        std::fs::write(directory.join("stream.bin"), stream).expect("write scalar stream");
        std::fs::write(directory.join("merkle_phases.bin"), phases).expect("write Merkle phases");
        std::fs::write(directory.join("proof.wire"), &wire).expect("write the wire proof");
        let Some(exec) = exec else {
            println!(
                "{name}: {} instructions, {} cycles, {} scalars, {} phases, {} openings, {} wire bytes",
                program.prog.len(),
                stats.cycles,
                proof.stream.len(),
                proof.merkle_openings.len(),
                proof.merkle_openings.iter().map(Vec::len).sum::<usize>(),
                wire.len(),
            );
            continue;
        };
        let memory: Vec<u8> = (0..exec.mem.len())
            .map(|i| exec.mem.word(i))
            .flat_map(|w| [w.c0, w.c1])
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
