//! The stable prover and the experimental one, in every CPU tier this machine runs, give the same proof of the same
//! statement, byte for byte: three leaves (leanXMSS signatures and blobs, leanSPHINCS signatures, both schemes and
//! blobs), a recursion node over them, at the four rates, a second-level node over that node, a leaf and a raw
//! signature, and a node over leaves of 1, 1 and 3 leanXMSS signatures at one rate, which pop alike and differ in
//! shape; the same refusal of a forged signature the native pre-check misses; every compiler test program, or the same
//! refusal; a hand-assembled `DEREF` past the cells its run used; and the same proof or the same fault of
//! hand-assembled `KECCAK` rows, every valid flag word's among them. Given two or more workers, experimental runs the
//! leanXMSS leaf's signature loop and the other leaf's leanSPHINCS loop as parallel segments that all merge, and the
//! loop over each node's children's proofs as segments that all merge once the node's first run learned their shapes.
//! Both trees' thread pools live in this one process, and libtest may run the tests at once: both pools can then be
//! busy together, and either can take dispatches from several tests, which its dispatch lock serializes.

use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims, signers_cache};
use experimental_dispatch::{__segments, __tiers_here, __with_tier, ExperimentalProver};
use isa::{CompiledProgram, DerefMode, KeccakFlags, Op, Program, Prover, RHint};
use stable_lean_vm_core::StableProver;
use verifier::E;

// The verifier's layout tests read the flags this file does not.
#[allow(dead_code)]
#[path = "../../crates/verifier/tests/support/keccak_model.rs"]
mod keccak_model;
use keccak_model::{Flags, Rng, cell_lanes, message_limb, slot_cells, writes};

/// What a prover gives in [`proofs`].
struct Proofs {
    /// The three leaves', the node's, the second-level node's and the node over leaves that pop alike's.
    proofs: [Vec<u8>; 6],
    /// Why it refuses a forged signature.
    refusal: Option<AggregateError>,
    /// The segments dispatched and merged in the leanXMSS leaf and in the leaf of both schemes, each with one signature
    /// loop long enough to dispatch, in the node's second run, its children of three shapes, and in the second run of
    /// the node over leaves that pop alike.
    segments: [(usize, usize); 4],
}

/// What `P` gives, the segments counted by `segments`.
fn proofs<P: Prover>(segments: fn() -> (usize, usize)) -> Proofs {
    P::init();
    let aggregate = |children: &[(AggregateClaims, AggregateProof)], xmss, sphincs, blobs, rate| {
        aggregation::aggregate::<P>(children, xmss, sphincs, blobs, OutputClaims::All, rate).map(|(c, p, _)| (c, p))
    };
    let symbols: Vec<u128> = (0..2 * lean_da::BLOB_SYMBOLS as u128)
        .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .collect();
    let blobs = lean_da::BlobMatrix::build(symbols.as_chunks().0).unwrap();
    let (xmss, sphincs) = (
        signers_cache::get_signers::<P>(148),
        signers_cache::get_lean_sphincs_signers::<P>(23),
    );
    let ran = |f: &dyn Fn() -> (AggregateClaims, AggregateProof)| {
        let before = segments();
        let out = f();
        let after = segments();
        (out, (after.0 - before.0, after.1 - before.1))
    };
    let (left, xmss_loop) = ran(&|| aggregate(&[], xmss[..120].to_vec(), vec![], Some(&blobs), 1).unwrap());
    let right = aggregate(&[], vec![], sphincs[..1].to_vec(), None, 2).unwrap();
    let (mixed, sphincs_loop) =
        ran(&|| aggregate(&[], xmss[120..142].to_vec(), sphincs[1..].to_vec(), Some(&blobs), 3).unwrap());
    let children = [left.clone(), right.clone(), mixed.clone()];
    let node = aggregate(&children, vec![], vec![], None, 4).unwrap();
    let (again, second) = ran(&|| aggregate(&children, vec![], vec![], None, 4).unwrap());
    assert!(
        again.1.to_bytes() == node.1.to_bytes(),
        "a node's second proof is its first"
    );
    // The node's carried deferred claim is at a non-zero point, unlike a leaf's.
    let children = [node.clone(), right.clone()];
    let top = aggregate(&children, xmss[142..143].to_vec(), vec![], None, 1).unwrap();
    // Children whose checks pop alike, told apart by their shapes alone: the second of one shape is not the last, so
    // the merge checks that it allocated as the first.
    let alike: Vec<_> = [143..144, 144..145, 145..148]
        .into_iter()
        .map(|r| aggregate(&[], xmss[r].to_vec(), vec![], None, 1).unwrap())
        .collect();
    let (shapes, _) = ran(&|| aggregate(&alike, vec![], vec![], None, 1).unwrap());
    let (segmented, alike_segments) = ran(&|| aggregate(&alike, vec![], vec![], None, 1).unwrap());
    assert!(
        segmented.1.to_bytes() == shapes.1.to_bytes(),
        "a node's second proof is its first"
    );
    // A leanXMSS signature with its last path node changed: the native pre-check passes, the guest fails.
    let (pk, message, signature) = &xmss[0];
    let mut bytes = signature.to_bytes();
    bytes[lean_xmss::SIG_SIZE - 1] ^= 1;
    let forged = vec![(*pk, *message, lean_xmss::LeanXmssSignature::from_bytes(&bytes))];
    let refusal = aggregate(&[], forged, vec![], None, 1).err();
    Proofs {
        proofs: [left, right, mixed, node, top, segmented].map(|(_, proof)| proof.to_bytes()),
        refusal,
        segments: [xmss_loop, sphincs_loop, second, alike_segments],
    }
}

#[test]
fn stable_and_experimental_proofs_are_identical() {
    let Proofs {
        proofs: stable,
        refusal: stable_refusal,
        ..
    } = proofs::<StableProver>(|| (0, 0));
    assert_eq!(stable_refusal, Some(AggregateError::ProvingFailed));
    for tier in __tiers_here() {
        let Proofs {
            proofs: experimental,
            refusal: experimental_refusal,
            segments,
        } = __with_tier(tier, || proofs::<ExperimentalProver>(|| __segments().0));
        let workers = __segments().1;
        if workers > 1 {
            let [xmss_loop, sphincs_loop, second, alike] = segments;
            for (what, run) in [("leanXMSS", xmss_loop), ("leanSPHINCS", sphincs_loop)] {
                assert!(
                    run.0 >= 2 && run.1 == run.0,
                    "{tier:?}: the {what} signature loop runs as segments that all merge: {run:?}"
                );
            }
            // Their first runs learned each shape. Their second runs every child at once.
            for (what, run) in [("the node", second), ("the node over leaves that pop alike", alike)] {
                assert_eq!(
                    run,
                    (workers.min(3), workers.min(3)),
                    "{tier:?}: {what}'s second run merges a segment a child"
                );
            }
        }
        let names = [
            "left leaf",
            "right leaf",
            "mixed leaf",
            "node",
            "second-level node",
            "node over leaves that pop alike",
        ];
        for (name, (e, s)) in names.iter().zip(experimental.iter().zip(&stable)) {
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
    P::prove(program, witness, &[], public_input, log_inv_rate).map(|(proof, _)| proof)
}

/// `program`'s proof by stable, or why there is none, experimental's being the same in every tier.
fn prove_identically(
    program: &Program,
    public_input: [E; 2],
    witness: &[(String, Vec<Vec<E>>)],
    rate: usize,
    what: &str,
) -> Result<Vec<u8>, String> {
    let stable = prove::<StableProver>(program, public_input, witness, rate);
    for tier in __tiers_here() {
        let experimental = __with_tier(tier, || {
            prove::<ExperimentalProver>(program, public_input, witness, rate)
        });
        assert!(experimental == stable, "{tier:?}: {what}: the provers disagree");
    }
    stable
}

/// Stable proves `program` at each rate, the verifier accepts, and experimental gives the same bytes in every tier.
fn assert_proves_identically(program: &Program, witness: &[(String, Vec<Vec<E>>)], rates: &[usize], what: &str) {
    let public_input = [E::new(3, 0, 0), E::new(5, 0, 0)];
    let statement = stable_lean_vm_core::cpu::public_input_bytes(&public_input.map(Into::into));
    for &rate in rates {
        let stable = prove_identically(program, public_input, witness, rate, &format!("{what}, rate {rate}"));
        let proof = stable.unwrap_or_else(|e| panic!("{what}, rate {rate}: {e}"));
        verifier::verify_execution(program.bytecode(), &statement, &proof).unwrap();
    }
}

/// A program of `prog`, its hints `hints`, padded to a power of two with `SET`s of cell `main_frame - 2`, at least
/// one: the last slot is where the run halts, so every instruction of `prog` runs.
fn program(
    mut prog: Vec<Op>,
    hints: impl IntoIterator<Item = (u32, Vec<RHint>)>,
    main_frame: u32,
) -> Result<Program, verifier::VerifierError> {
    let pad = Op::Set {
        o: main_frame - 2,
        k: E::new(1, 0, 0),
    };
    prog.push(pad);
    while !prog.len().is_power_of_two() {
        prog.push(pad);
    }
    Program::new(CompiledProgram {
        prog,
        hints: hints.into_iter().collect(),
        main_frame,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
        loops: Vec::new(),
    })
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
            .map_or([E::ZERO; 2], |v| constants(v).try_into().unwrap());
        // Each line is the next entry of its stream.
        let mut witness: Vec<(String, Vec<Vec<E>>)> = Vec::new();
        for (name, values) in annotation("# witness ").map(|rest| rest.split_once(':').unwrap()) {
            match witness.iter_mut().find(|(stream, _)| stream == name.trim()) {
                Some((_, entries)) => entries.push(constants(values)),
                None => witness.push((name.trim().to_string(), vec![constants(values)])),
            }
        }
        let wrong = [public_input[0] + E::ONE, public_input[1]];
        let runs = (1..=4).map(|rate| (public_input, rate)).chain([(wrong, 1)]);
        for (input, rate) in runs {
            let annotated = input == public_input;
            let what = format!("{} at rate {rate}", path.display());
            let stable = prove_identically(&program, input, &witness, rate, &what);
            assert!(!annotated || stable.is_ok(), "{what}: {:?}", stable.err());
        }
    }
}

/// A `DEREF` whose `o2` exceeds every cell the run used: its pointer `g^-o2` is no address, so it reads the cell at the
/// product, `g^0`. Both provers prove it alike, and the proof verifies.
#[test]
fn deref_offset_past_the_used_cells_proves_identically() {
    let o2 = 100_000;
    let set = Op::Set {
        o: 2,
        k: E::new(isa::g_pow(o2), 0, 0).inv(),
    };
    let deref = Op::Deref {
        o1: 2,
        o2,
        o3: 3,
        mode: DerefMode::Cell,
    };
    let program = program(vec![set, deref, set], [], 4).unwrap();
    assert_proves_identically(&program, &[], &[1], "DEREF");
}

// ---- KECCAK rows against the row model ----
//
// Rows built from the row model (`keccak_model`), independently of both executors: their expected output cells are set
// before the row runs, so an executor computing anything else faults on a written cell.

/// One `KECCAK` row and the cells around it, as the row model gives them.
struct Case {
    flags: KeccakFlags,
    /// The message cells.
    cells: [(u64, u64); 9],
    /// The capacity cells.
    cap: [(u64, u64); 4],
    /// The value slots' four cells.
    slots: [(u64, u64); 4],
    /// The cells from `out` after the row, `None` for one it does not write.
    out: [Option<(u64, u64)>; 13],
}

/// A random row of `fl` from the row model. A placed write's cells hold random bytes around the value.
fn case(rng: &mut Rng, fl: KeccakFlags) -> Case {
    let model = Flags::of(fl.word().expect("a valid flag word"));
    let a: [u64; 25] = std::array::from_fn(|_| rng.next());
    let fill = rng.next();
    let cells = std::array::from_fn(|c| {
        let limb = |lane| message_limb(model, &a, lane, fill);
        let (lo, hi) = cell_lanes(fl.in_odd, c);
        (limb(lo), limb(hi))
    });
    let cap = std::array::from_fn(|k| (a[17 + 2 * k], a[18 + 2 * k]));
    let slots = slot_cells(model, &a).map(|[lo, hi]| (lo, hi));
    let mut h = a;
    keccak256::keccak_f(&mut h);
    let prior = std::array::from_fn(|_| rng.next());
    let mut out = [None; 13];
    for (k, [lo, hi]) in writes(model, &h, prior) {
        out[k as usize] = Some((lo, hi));
    }
    Case {
        flags: fl,
        cells,
        cap,
        slots,
        out,
    }
}

/// Every `KECCAK` flag combination a bytecode word encodes.
fn valid_flags() -> Vec<KeccakFlags> {
    let words = (0..1u64 << verifier::layout::KECCAK_FLAGS).filter(|&w| verifier::keccak_flags_are_valid(w));
    words
        .map(|word| {
            let f = Flags::of(word);
            let flags = KeccakFlags {
                in_odd: f.odd,
                out_odd: f.out_odd,
                out_two: f.out_two,
                out_all: f.out_all,
                val: f.val,
                place: f.place.map(|o| o as u8),
            };
            assert_eq!(flags.word(), Some(word), "{f:?}");
            flags
        })
        .collect()
}

/// A program running `cases`, case `i`'s cells from `64 + 32 i`: its nine message cells, four capacity cells, the
/// value slots' four cells and thirteen output cells.
fn model_program(cases: &[Case]) -> Program {
    let mut prog = Vec::new();
    let base = |i: usize| 64 + 32 * i as u32;
    let set = |o: u32, (lo, hi): (u64, u64)| Op::Set {
        o,
        k: E::new(lo, hi, 0),
    };
    for (i, c) in cases.iter().enumerate() {
        let b = base(i);
        let read = c.cells.iter().chain(&c.cap).chain(&c.slots).map(|&v| Some(v));
        let cells = read.chain(c.out.iter().copied()).enumerate();
        prog.extend(cells.filter_map(|(k, v)| Some(set(b + k as u32, v?))));
    }
    for (i, c) in cases.iter().enumerate() {
        let b = base(i);
        prog.push(Op::Keccak {
            m: std::array::from_fn(|k| b + k as u32),
            tail: b + 4,
            b8: b + 8,
            cap: b + 9,
            out: b + 17,
            x: [b + 13, b + 15],
            flags: c.flags,
        });
    }
    program(prog, [], base(cases.len()) + 64).unwrap()
}

/// A row of every valid flag word, after random cells, computes what the row model says: both provers prove it, and
/// the proof verifies.
#[test]
fn keccak_rows_of_every_flag_word_follow_the_model() {
    let flags = valid_flags();
    assert_eq!(flags.len(), 42, "the valid flag words");
    let mut rng = Rng(0x1234_5678_9abc_def1);
    let cases: Vec<Case> = flags.iter().map(|&f| case(&mut rng, f)).collect();
    assert_proves_identically(&model_program(&cases), &[], &[1], "every flag word");
}

/// A row whose cells hold bits their reads pin otherwise is refused by both provers alike: under `val` a message cell
/// with a value byte set (lane 5, lane 9's low half) or a slot with a byte from 18 on set, without `val` a slot set. A
/// flag word no verifier accepts, `val` on an odd row, is no program.
/// A `KECCAK` row with two faults, a set top limb in a read cell and a capacity cell past the address space, is refused
/// with the same fault by both provers: every address before any read.
#[test]
fn keccak_faults_are_reported_in_one_order() {
    let ops = vec![
        Op::Set {
            o: 2,
            k: E::new(1, 1, 1),
        },
        Op::Keccak {
            m: [2, 2, 2, 2],
            tail: 2,
            b8: 2,
            cap: (1 << 28) - 1,
            out: 40,
            x: [2, 2],
            flags: KeccakFlags::default(),
        },
        Op::Set { o: 3, k: E::ZERO },
        Op::Xor { a: 0, b: 0, c: 0 },
    ];
    let refused = prove_identically(
        &program(ops, [], 64).unwrap(),
        [E::new(3, 7, 0), E::new(5, 0, 0)],
        &[],
        1,
        "two faults",
    );
    assert!(refused.is_err());
}

#[test]
fn keccak_rows_breaking_a_read_are_refused_identically() {
    /// A message cell's limb, or a slot cell's.
    enum At {
        Cell(usize, bool),
        Slot(usize, bool),
    }
    let flags = valid_flags();
    let val = *flags.iter().find(|f| f.val).unwrap();
    let none = *flags.iter().find(|f| !f.val).unwrap();
    let forgeries = [
        (val, At::Cell(2, true), 0),
        (val, At::Cell(4, true), 31),
        (val, At::Slot(1, false), 16),
        (val, At::Slot(3, true), 63),
        (none, At::Slot(0, false), 0),
        (none, At::Slot(3, true), 63),
    ];
    let mut rng = Rng(0x0f0f_1234_5678_9abc);
    for (f, at, bit) in forgeries {
        let mut row = case(&mut rng, f);
        let limb = |(lo, hi): &mut (u64, u64), high: bool| if high { *hi ^= 1 << bit } else { *lo ^= 1 << bit };
        match at {
            At::Cell(c, high) => limb(&mut row.cells[c], high),
            At::Slot(k, high) => limb(&mut row.slots[k], high),
        }
        let public_input = [E::new(3, 0, 0), E::new(5, 0, 0)];
        let refused = prove_identically(&model_program(&[row]), public_input, &[], 1, &format!("{f:?}"));
        assert!(
            refused
                .as_ref()
                .is_err_and(|e| e.contains("holds bits its form pins otherwise")),
            "{f:?}: {:?}",
            refused.map(drop)
        );
    }
    let val_odd = KeccakFlags {
        in_odd: true,
        val: true,
        ..Default::default()
    };
    assert_eq!(val_odd.word(), None);
    let keccak = Op::Keccak {
        m: [3, 4, 5, 6],
        tail: 7,
        b8: 11,
        cap: 12,
        out: 20,
        x: [16, 18],
        flags: val_odd,
    };
    assert!(program(vec![keccak], [], 32).is_err());
}

/// Tables of `KECCAK` rows below, at and past the reduction's least block, and past twice it, at every rate, prove
/// identically.
#[test]
fn keccak_tables_at_height_boundaries_prove_identically() {
    let flags = valid_flags();
    let mut rng = Rng(0x0123_4567_89ab_cdef);
    let heights = [1, 511, 512, 513, 1025];
    for (i, rows) in heights.into_iter().enumerate() {
        let cases: Vec<Case> = (0..rows)
            .map(|_| {
                let f = flags[(rng.next() % flags.len() as u64) as usize];
                case(&mut rng, f)
            })
            .collect();
        assert_proves_identically(&model_program(&cases), &[], &[1 + i % 4], &format!("{rows} rows"));
    }
}
