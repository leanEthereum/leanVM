//! A chain of signature hashes, one `KECCAK` row each: `v' = Keccak-256(header | v)[..20]`, a 42-byte header and one
//! 20-byte value, the row reading the value its predecessor wrote. It isolates the prover's cost of a `KECCAK` row.

use bench_harness::Plan;
use dispatch::TieredProver;
use isa::{CompiledProgram, KeccakFlags, Op, Program, RateLayout, WriteMode, pretty_f64, pretty_integer};
use verifier::{E, K};

/// The header every hash of the chain starts with, and the chain's first value.
const HEADER: [u8; 42] = {
    let mut header = [0; 42];
    let mut i = 0;
    while i < 42 {
        header[i] = (i * 13 + 7) as u8;
        i += 1;
    }
    header
};
const FIRST: [u8; 20] = [0x5a; 20];

/// The word holding `bytes`, at most 24, from its byte 0.
fn word(bytes: &[u8]) -> E {
    let mut b = [0u8; 24];
    b[..bytes.len()].copy_from_slice(bytes);
    let limb = |i: usize| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap());
    E::new(limb(0), limb(1), limb(2))
}

/// The chain of `rows` hashes: each row reads the header's three words, the value its predecessor wrote, the padding's
/// word and the closing word in the head layout, and writes its value as one word. Returns the program and the cell of
/// the last value.
fn program(rows: usize) -> (Program, u32) {
    let mut close = [0u8; 14];
    close[13] = 0x80;
    // Cells 2 to 11: the header, the padding's first byte, a zero word, the closing word, the zero capacity; then the
    // jump's cells, and the values from cell 14 on.
    let constants = [
        word(&HEADER[..16]),
        word(&HEADER[16..32]),
        word(&HEADER[32..]),
        word(&[1]),
        E::ZERO,
        word(&close),
        E::ZERO,
        E::ZERO,
        E::ZERO,
        E::ZERO,
    ];
    let (head, one, zero, close, cap, jump, values) = (2, 5, 6, 7, 8, 12, 14);
    let mut prog: Vec<Op> = (constants.iter().zip(head..)).map(|(&k, o)| Op::Set { o, k }).collect();
    prog.push(Op::Set {
        o: values,
        k: word(&FIRST),
    });
    for r in 0..rows as u32 {
        prog.push(Op::Keccak {
            m: [head, head + 1, head + 2, values + r, one, zero, zero, close, zero],
            cap,
            out: values + r + 1,
            flags: KeccakFlags {
                read: RateLayout::Head,
                write: WriteMode::Value,
            },
        });
    }
    // To the last slot, in this frame: the run halts there.
    let size = (prog.len() + 4).next_power_of_two();
    prog.push(Op::Set { o: jump, k: E::ONE });
    prog.push(Op::Set {
        o: jump + 1,
        k: E::from(K(isa::g_pow(size as u32 - 1))),
    });
    prog.push(Op::Jump {
        oc: jump,
        od: jump + 1,
        of: jump,
    });
    prog.resize(size, Op::Set { o: 0, k: E::ZERO });
    let program = Program::from(CompiledProgram {
        prog,
        hints: Default::default(),
        main_frame: values + rows as u32 + 1,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
        src_files: Vec::new(),
    });
    (program, values + rows as u32)
}

/// Prove and verify the chain of `rows` hashes, and print the benchmark report.
pub fn run_keccak_rows(rows: usize, log_inv_rate: usize, plan: Plan) {
    let trace_span = tracing::info_span!("Keccak rows", rows, log_inv_rate).entered();
    let pi = [E::new(7, 0, 0), E::new(11, 0, 0)];
    let (program, last) = program(rows);
    let public_input = lean_vm_core::cpu::public_input_bytes(&pi.map(Into::into));
    // The chain's last value, hashed natively.
    let mut value = FIRST;
    for _ in 0..rows {
        let digest = verifier::keccak_hash(&[&HEADER[..], &value].concat()).0;
        value.copy_from_slice(&digest[..20]);
    }
    let exec = lean_vm_core::cpu::execute(&program, &[], pi.map(Into::into)).expect("the chain runs");
    let want = word(&value);
    assert_eq!(
        exec.mem.word(last as usize).to_limbs(),
        [want.c0, want.c1, want.c2],
        "the chain's last value"
    );
    drop(exec);

    let ((proof, stats), prove_time) = plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        TieredProver::prove(&program, &[], pi, log_inv_rate).expect("the chain proves")
    });
    let (_, verify_time) = Plan::new(plan.repeat, 0).measure_quiet(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        verifier::verify_execution(program.bytecode(), &public_input, &proof).unwrap()
    });
    drop(trace_span);

    println!("KECCAK rows, a chain of {} hashes of one value", pretty_integer(rows));
    println!("  cycles (VM steps)           : {}", pretty_integer(stats.cycles));
    println!(
        "    details                   : {}",
        crate::report::details(&stats, program.code_len())
    );
    println!(
        "  committed words             : {}",
        pretty_integer(stats.total_committed)
    );
    crate::report::print_proof_size(proof.len());
    println!(
        "  proving                     : {} ms{}   samples {:?}   peak memory {} GiB",
        pretty_f64(prove_time.mean() * 1000.0),
        prove_time.spread(),
        prove_time
            .samples()
            .iter()
            .map(|s| (s * 1e4).round() / 10.0)
            .collect::<Vec<_>>(),
        crate::report::peak_gib()
    );
    println!(
        "  verifying                   : {} ms",
        pretty_f64(verify_time.mean() * 1000.0)
    );
}
