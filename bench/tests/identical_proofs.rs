//! The stable prover and the experimental one, in every CPU tier this machine runs, give the same proof of the same
//! statement, byte for byte: three leaves (leanXMSS signatures and blobs, leanSPHINCS signatures, both schemes and
//! blobs, with enough signatures of each that experimental runs both signature loops as parallel segments), a recursion
//! node over them, at the four rates, and a second-level node over that node, a leaf and a raw signature; the same
//! refusal of a forged signature the native pre-check misses; every compiler test program, or the same refusal; a
//! hand-assembled `DEREF` past the cells its run used; the same refusal of a `KECCAK` token's misuse; and the same
//! proof or the same fault of hand-assembled `KECCAK` rows.
//! Both trees' thread pools live in this one process, and libtest may run the tests at once: both pools can then be
//! busy together, and either can take dispatches from several tests, which its dispatch lock serializes.

use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims, signers_cache};
use experimental_dispatch::{__tiers_here, __with_tier, ExperimentalProver};
use isa::{CompiledProgram, DerefMode, KeccakFlags, Op, Program, Prover, RHint};
use stable_lean_vm_core::StableProver;
use verifier::E;

/// The proofs `P` gives, the three leaves', the node's and the second-level node's, then why it refuses a
/// forged signature.
fn proofs<P: Prover>() -> ([Vec<u8>; 5], Option<AggregateError>) {
    P::init();
    let aggregate = |children: &[(AggregateClaims, AggregateProof)], xmss, sphincs, blobs, rate| {
        aggregation::aggregate::<P>(children, xmss, sphincs, blobs, OutputClaims::All, rate).map(|(c, p, _)| (c, p))
    };
    let symbols: Vec<u128> = (0..2 * lean_da::BLOB_SYMBOLS as u128)
        .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .collect();
    let blobs = lean_da::BlobMatrix::build(symbols.as_chunks().0).unwrap();
    let (xmss, sphincs) = (
        signers_cache::get_signers::<P>(23),
        signers_cache::get_lean_sphincs_signers::<P>(20),
    );
    let left = aggregate(&[], xmss[..3].to_vec(), vec![], Some(&blobs), 1).unwrap();
    let right = aggregate(&[], vec![], sphincs[..1].to_vec(), None, 2).unwrap();
    let mixed = aggregate(&[], xmss[3..22].to_vec(), sphincs[1..].to_vec(), Some(&blobs), 3).unwrap();
    let children = [left.clone(), right.clone(), mixed.clone()];
    let node = aggregate(&children, vec![], vec![], None, 4).unwrap();
    // The node's carried deferred claim is at a non-zero point, unlike a leaf's.
    let children = [node.clone(), right.clone()];
    let top = aggregate(&children, xmss[22..].to_vec(), vec![], None, 1).unwrap();
    // A leanXMSS signature with its last path node changed: the native pre-check passes, the guest fails.
    let (pk, message, signature) = &xmss[0];
    let mut bytes = signature.to_bytes();
    bytes[lean_xmss::SIG_SIZE - 1] ^= 1;
    let forged = vec![(*pk, *message, lean_xmss::LeanXmssSignature::from_bytes(&bytes))];
    let refusal = aggregate(&[], forged, vec![], None, 1).err();
    (
        [left, right, mixed, node, top].map(|(_, proof)| proof.to_bytes()),
        refusal,
    )
}

#[test]
fn stable_and_experimental_proofs_are_identical() {
    let (stable, stable_refusal) = proofs::<StableProver>();
    assert_eq!(stable_refusal, Some(AggregateError::ProvingFailed));
    for tier in __tiers_here() {
        let (experimental, experimental_refusal) = __with_tier(tier, proofs::<ExperimentalProver>);
        for (name, (e, s)) in ["left leaf", "right leaf", "mixed leaf", "node", "second-level node"]
            .iter()
            .zip(experimental.iter().zip(&stable))
        {
            assert!(
                e == s,
                "{tier:?}: the {name}'s proofs differ ({} and {} bytes)",
                e.len(),
                s.len()
            );
        }
        assert_eq!(experimental_refusal, stable_refusal, "{tier:?}");
    }
}

/// `program`'s proof at rate `2^-log_inv_rate` on `public_input`, or why there is none.
fn prove<P: Prover>(
    program: &Program,
    public_input: [E; 2],
    witness: &[(String, Vec<Vec<E>>)],
    log_inv_rate: usize,
) -> Result<Vec<u8>, String> {
    P::init();
    P::prove(program, witness, public_input, log_inv_rate).map(|(proof, _)| proof)
}

/// The compiler suite runs on stable alone; this runs its programs, with their annotated inputs (`# public_input:`,
/// `# witness name:`) and with a wrong public input, through experimental's interpreter and hints too, at every rate.
#[test]
fn compiler_programs_prove_identically() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../crates/zkdsl_compiler/tests/programs");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.retain(|path| path.extension().is_some_and(|ext| ext == "py"));
    paths.sort();
    assert!(!paths.is_empty());
    let constants = |values: &str| -> Vec<E> {
        values
            .split(',')
            .map(|v| zkdsl_compiler::parse_const(v).unwrap())
            .collect()
    };
    for path in paths {
        let src = std::fs::read_to_string(&path).unwrap();
        let program = Program::from(zkdsl_compiler::compile(&zkdsl_compiler::parse(&src).unwrap()));
        let annotation = |tag: &'static str| src.lines().filter_map(move |line| line.trim().strip_prefix(tag));
        let public_input = annotation("# public_input:")
            .next()
            .map_or([E::new(0, 0); 2], |v| constants(v).try_into().unwrap());
        // Each line is the next entry of its stream.
        let mut witness: Vec<(String, Vec<Vec<E>>)> = Vec::new();
        for (name, values) in annotation("# witness ").map(|rest| rest.split_once(':').unwrap()) {
            match witness.iter_mut().find(|(stream, _)| stream == name.trim()) {
                Some((_, entries)) => entries.push(constants(values)),
                None => witness.push((name.trim().to_string(), vec![constants(values)])),
            }
        }
        let wrong = [public_input[0] + E::new(1, 0), public_input[1]];
        let runs = (1..=4).map(|rate| (public_input, rate)).chain([(wrong, 1)]);
        for (input, rate) in runs {
            let annotated = input == public_input;
            let stable = prove::<StableProver>(&program, input, &witness, rate);
            for tier in __tiers_here() {
                let experimental = __with_tier(tier, || prove::<ExperimentalProver>(&program, input, &witness, rate));
                let path = path.display();
                assert!(
                    experimental == stable,
                    "{tier:?}: {path} at rate {rate}: the provers disagree"
                );
            }
            assert!(!annotated || stable.is_ok(), "{}: {:?}", path.display(), stable.err());
        }
    }
}

/// A `DEREF` whose `o2` exceeds every cell the run used: its pointer `g^-o2` is no address, so it reads the cell at the
/// product, `g^0`. Both provers prove it, and the proof verifies.
#[test]
fn deref_offset_past_the_used_cells_proves_identically() {
    let o2 = 100_000;
    let set = Op::Set {
        o: 2,
        k: E::new(isa::g_pow(o2), 0).inv(),
    };
    let deref = Op::Deref {
        o1: 2,
        o2,
        o3: 3,
        mode: DerefMode::Cell,
    };
    let program = Program::from(CompiledProgram {
        prog: vec![set, deref, set, set],
        hints: Default::default(),
        main_frame: 4,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    });
    let public_input = [E::new(7, 0), E::new(9, 0)];
    let stable = prove::<StableProver>(&program, public_input, &[], 1);
    let statement = verifier::Digest::from_halves(public_input[0], public_input[1]).0;
    verifier::verify_execution(program.bytecode(), &statement, stable.as_ref().unwrap()).unwrap();
    for tier in __tiers_here() {
        let experimental = __with_tier(tier, || prove::<ExperimentalProver>(&program, public_input, &[], 1));
        assert!(experimental == stable, "{tier:?}: the provers disagree");
    }
}

/// A `KECCAK` token is only copied or continued: a token written to a written cell, or used as data, is refused, by
/// both provers alike.
#[test]
fn token_misuse_is_refused_identically() {
    let first = "st = StackBuf(3)\n    keccak_cells([1, 2], st, final=0)";
    let cases = [
        ("keccak_cells([1, 2], st, final=0)", "no token goes there"),
        ("d = StackBuf(2)\n    keccak([st[2], 0], [0, 0], d)", "used as data"),
        ("y = StackBuf(1)\n    y[0] = st[2] + 1", "used as data"),
        ("y = StackBuf(1)\n    y[0] = st[2] * GEN", "used as data"),
        ("p = GEN ** 0\n    p[1] = st[2]", "used as data"),
    ];
    let public_input = [E::new(0, 0); 2];
    for (misuse, fault) in cases {
        let src = format!("def main():\n    {first}\n    {misuse}\n    return\n");
        let program = Program::from(zkdsl_compiler::compile(&zkdsl_compiler::parse(&src).unwrap()));
        let stable = prove::<StableProver>(&program, public_input, &[], 1);
        assert!(
            stable.as_ref().is_err_and(|e| e.contains(fault)),
            "{misuse}: {:?}",
            stable.map(drop)
        );
        for tier in __tiers_here() {
            let experimental = __with_tier(tier, || prove::<ExperimentalProver>(&program, public_input, &[], 1));
            assert!(experimental == stable, "{tier:?}: {misuse}: the provers disagree");
        }
    }
}

/// A program of one `KECCAK` with `flags` at pc 8 reading cells `m`, 8, 9 and 10 and writing from cell 11, after `SET`s
/// of cells 3 to 10 (cell 3 to `cell3`), its hints at pc 8 `hints`.
fn keccak_program(
    m: [u32; 6],
    flags: KeccakFlags,
    cell3: E,
    hints: Vec<RHint>,
) -> Result<Program, verifier::VerifierError> {
    let mut prog: Vec<Op> = (3..11)
        .map(|o| Op::Set {
            o,
            k: if o == 3 { cell3 } else { E::new(u64::from(o), 0) },
        })
        .collect();
    let (run, b8, tok, out, imm) = (8, 10, 0, 11, 0);
    prog.push(Op::Keccak {
        m,
        run,
        b8,
        tok,
        out,
        imm,
        flags,
    });
    while prog.len() < 16 {
        prog.push(Op::Set {
            o: 4 + prog.len() as u32,
            k: E::new(1, 0),
        });
    }
    Program::new(CompiledProgram {
        prog,
        hints: [(8, hints)].into(),
        main_frame: 32,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    })
}

/// A `KECCAK` row both provers run alike: a message digest, which reads no port 0, so its address may lie past any
/// memory, proves and verifies; one with a set bit its form pins, with no hinted value, or with a hinted value that
/// sets bits past its 18 bytes faults, with the same text. A `KECCAK` whose flag word no verifier accepts, the key
/// pair word with the odd layout's continuation, is no program.
#[test]
fn keccak_rows_run_identically() {
    let dig = KeccakFlags {
        dig: true,
        w0: true,
        ..Default::default()
    };
    let m = [1 << 31, 3, 4, 5, 6, 7];
    let hint = || vec![RHint::KeccakFree { name: "v".into() }];
    let entry = |tail: E| vec![("v".to_string(), vec![vec![E::new(1, 2), tail]])];
    let cases = [
        (E::new(1 << 16, 5), hint(), entry(E::new(3, 0)), None),
        (
            E::new(1, 5),
            hint(),
            entry(E::new(3, 0)),
            Some("KECCAK: cell 3 holds bits its form pins otherwise"),
        ),
        (
            E::new(1 << 16, 5),
            vec![],
            vec![],
            Some("a KECCAK with no hinted value"),
        ),
        (
            E::new(1 << 16, 5),
            hint(),
            entry(E::new(1 << 16, 0)),
            Some("sets a bit past its 18 bytes"),
        ),
        (
            E::new(1 << 16, 5),
            hint(),
            entry(E::new(3, 1)),
            Some("sets a bit past its 18 bytes"),
        ),
    ];
    let public_input = [E::new(7, 0), E::new(9, 0)];
    for (cell3, hints, witness, fault) in cases {
        let program = keccak_program(m, dig, cell3, hints).unwrap();
        let stable = prove::<StableProver>(&program, public_input, &witness, 1);
        match fault {
            None => {
                let statement = verifier::Digest::from_halves(public_input[0], public_input[1]).0;
                verifier::verify_execution(program.bytecode(), &statement, stable.as_ref().unwrap()).unwrap();
            }
            Some(fault) => assert!(
                stable.as_ref().is_err_and(|e| e.contains(fault)),
                "{fault}: {:?}",
                stable.as_ref().map(Vec::len)
            ),
        }
        for tier in __tiers_here() {
            let experimental = __with_tier(tier, || {
                prove::<ExperimentalProver>(&program, public_input, &witness, 1)
            });
            assert!(experimental == stable, "{tier:?}: {fault:?}: the provers disagree");
        }
    }
    let kp_cont = KeccakFlags {
        in_odd: true,
        cont: true,
        kp: true,
        ..Default::default()
    };
    assert_eq!(kp_cont.word(), None);
    assert!(keccak_program([3, 4, 5, 6, 7, 8], kp_cont, E::new(0, 0), vec![]).is_err());
}

/// A `KECCAK`'s hinted value popped by a `KeccakFree` hint on an earlier instruction, with a long stream popped in
/// between, where experimental's walk may stop: both provers carry the value to the `KECCAK` and prove alike.
#[test]
fn a_hinted_value_crosses_a_walk_stop() {
    let mut prog: Vec<Op> = (2..14)
        .map(|o| Op::Set {
            o,
            k: E::new(if o == 3 { 1 << 16 } else { u64::from(o) }, 0),
        })
        .collect();
    let dig = KeccakFlags {
        dig: true,
        w0: true,
        ..Default::default()
    };
    prog.push(Op::Keccak {
        m: [2, 3, 4, 5, 6, 7],
        run: 8,
        b8: 10,
        tok: 0,
        out: 20,
        imm: 0,
        flags: dig,
    });
    while prog.len() < 16 {
        prog.push(Op::Set { o: 12, k: E::new(12, 0) });
    }
    let hints = [
        (10, vec![RHint::KeccakFree { name: "v".into() }]),
        (
            11,
            vec![RHint::WitnessStack {
                name: "w".into(),
                base: 14,
                len: 1,
            }],
        ),
    ];
    let program = Program::new(CompiledProgram {
        prog,
        hints: hints.into(),
        main_frame: 32,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    })
    .unwrap();
    let witness = vec![
        ("v".to_string(), vec![vec![E::new(1, 2), E::new(3, 0)]]),
        ("w".to_string(), (0..40).map(|i| vec![E::new(i, 0)]).collect()),
    ];
    let public_input = [E::new(7, 0), E::new(9, 0)];
    let stable = prove::<StableProver>(&program, public_input, &witness, 1);
    let statement = verifier::Digest::from_halves(public_input[0], public_input[1]).0;
    verifier::verify_execution(program.bytecode(), &statement, stable.as_ref().unwrap()).unwrap();
    for tier in __tiers_here() {
        let experimental = __with_tier(tier, || prove::<ExperimentalProver>(&program, public_input, &witness, 1));
        assert!(experimental == stable, "{tier:?}: the provers disagree");
    }
}
