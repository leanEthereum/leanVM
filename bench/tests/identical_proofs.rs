//! The stable prover and the experimental one, in every CPU tier this machine runs, give the same proof of the same
//! statement, byte for byte: three leaves (leanXMSS signatures and blobs, leanSPHINCS signatures, both schemes and
//! blobs, with enough signatures of each that experimental runs both signature loops as parallel segments), a recursion
//! node over them, at the four rates, and a second-level node over that node, a leaf and a raw signature; the same
//! refusal of a forged signature the native pre-check misses; every compiler test program, or the same refusal; a
//! hand-assembled `DEREF` past the cells its run used; and the same proof or the same fault of hand-assembled `KECCAK`
//! rows, every valid flag word's among them.
//! Both trees' thread pools live in this one process, and libtest may run the tests at once: both pools can then be
//! busy together, and either can take dispatches from several tests, which its dispatch lock serializes.

use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims, signers_cache};
use experimental_dispatch::{__tiers_here, __with_tier, ExperimentalProver};
use isa::{CompiledProgram, DerefMode, KeccakFlags, Op, Program, Prover, RHint};
use stable_lean_vm_core::StableProver;
use verifier::E;

// The verifier's layout tests read the flags this file does not.
#[allow(dead_code)]
#[path = "../../crates/verifier/tests/support/keccak_model.rs"]
mod keccak_model;
use keccak_model::{Flags, Rng, cell_lanes, input, le, message_limb, unread, value};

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
    let public_input = [E::new(3, 0), E::new(5, 0)];
    let statement = verifier::Digest::from_halves(public_input[0], public_input[1]).0;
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
        k: E::new(1, 0),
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
        k: E::new(isa::g_pow(o2), 0).inv(),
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

/// A program of one `KECCAK` with `flags` at pc 12 reading cells `m`, 8, 9, 10 and the capacity from cell 11 and
/// writing from cell 16, after `SET`s of cells 3 to 14 (cell 3 to `cell3`), its hints at pc 12 `hints`.
fn keccak_program(
    m: [u32; 6],
    flags: KeccakFlags,
    cell3: E,
    hints: Vec<RHint>,
) -> Result<Program, verifier::VerifierError> {
    let mut prog: Vec<Op> = (3..15)
        .map(|o| Op::Set {
            o,
            k: if o == 3 { cell3 } else { E::new(u64::from(o), 0) },
        })
        .collect();
    let (run, b8, cap, out, imm) = (8, 10, 11, 16, 0);
    let pc = prog.len() as u32;
    prog.push(Op::Keccak {
        m,
        run,
        b8,
        cap,
        out,
        imm,
        flags,
    });
    program(prog, [(pc, hints)], 32)
}

/// A `KECCAK` row both provers run alike: a message digest, which reads no port 0, so its address may lie past any
/// memory, proves and verifies; one with a set bit its form pins, with no hinted value, or with a hinted value that
/// sets bits past its 18 bytes faults, with the same text. A `KECCAK` whose flag word no verifier accepts, the key
/// pair word on an even row, is no program.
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
        match fault {
            None => assert_proves_identically(&program, &witness, &[1], "a digest row"),
            Some(fault) => {
                let stable = prove_identically(&program, public_input, &witness, 1, fault);
                assert!(
                    stable.as_ref().is_err_and(|e| e.contains(fault)),
                    "{fault}: {:?}",
                    stable.as_ref().map(Vec::len)
                );
            }
        }
    }
    let kp_even = KeccakFlags {
        kp: true,
        ..Default::default()
    };
    assert_eq!(kp_even.word(), None);
    assert!(keccak_program([3, 4, 5, 6, 7, 8], kp_even, E::new(0, 0), vec![]).is_err());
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
        cap: 10,
        out: 20,
        imm: 0,
        flags: dig,
    });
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
    let program = program(prog, hints, 32).unwrap();
    let witness = vec![
        ("v".to_string(), vec![vec![E::new(1, 2), E::new(3, 0)]]),
        ("w".to_string(), (0..40).map(|i| vec![E::new(i, 0)]).collect()),
    ];
    assert_proves_identically(&program, &witness, &[1], "a hinted value across a walk stop");
}

// ---- KECCAK rows against the specification ----
//
// Rows built from `doc/leanvm/body/02-vm-specification.tex`, read independently of both executors: their expected
// output cells are set before the row runs, so an executor computing anything else faults on a written cell.

/// One `KECCAK` row and the cells around it, as the specification gives them.
struct Case {
    flags: KeccakFlags,
    /// The message cells, `None` for one the row does not read.
    cells: [Option<(u64, u64)>; 9],
    /// The capacity cells.
    cap: [(u64, u64); 4],
    imm: u64,
    /// The hinted value's entry, if the row takes one.
    hint: Option<[(u64, u64); 2]>,
    /// The cells from `out` after the row, `None` for one it does not write.
    out: [Option<(u64, u64)>; 13],
}

/// A random row of `fl`, from the specification.
fn case(rng: &mut Rng, fl: KeccakFlags) -> Case {
    let model = Flags::of(fl.word().expect("a valid flag word"));
    let (a, hinted, _) = input(rng, model);
    let imm = rng.next();
    let mut cells = [None; 9];
    for (c, cell) in cells.iter_mut().enumerate().filter(|(c, _)| !unread(model, *c)) {
        let mut limb = |lane, high| message_limb(model, &a, imm, c, lane, high, rng.next());
        let (lo, hi) = cell_lanes(fl.in_odd, c);
        *cell = Some((limb(lo, false), limb(hi, true)));
    }
    let cap = std::array::from_fn(|k| (a[17 + 2 * k], a[18 + 2 * k]));
    let mut h = a;
    keccak256::keccak_f(&mut h);
    let mut out = [None; 13];
    if fl.st {
        // The state's rate in the layout `out_odd` names, a limb with no lane zero, then its capacity.
        for (k, out) in out.iter_mut().enumerate() {
            let (lo, hi) = if k < 9 {
                cell_lanes(fl.out_odd, k)
            } else {
                (Some(2 * k - 1), Some(2 * k))
            };
            let lane = |l: Option<usize>| l.map_or(0, |l| h[l]);
            *out = Some((lane(lo), lane(hi)));
        }
    } else if let Some(c) = fl.sw {
        // The value at bytes `2c..2c + 18` of cells already holding random bytes.
        let mut bytes: Vec<u8> = (0..32).map(|_| rng.next() as u8).collect();
        bytes[2 * c as usize..][..18].copy_from_slice(&value(&h));
        for (out, at) in out.iter_mut().zip([0, 16]) {
            *out = Some((le(&bytes[at..at + 8]), le(&bytes[at + 8..at + 16])));
        }
    } else {
        out[0] = fl.w0.then_some((h[0], h[1]));
        out[1] = fl
            .w1
            .then_some(if fl.trunc { (h[2] & 0xffff, 0) } else { (h[2], h[3]) });
    }
    let hint = model
        .free()
        .then(|| [(le(&hinted[..8]), le(&hinted[8..16])), (le(&hinted[16..]), 0)]);
    Case {
        flags: fl,
        cells,
        cap,
        imm,
        hint,
        out,
    }
}

/// Every `KECCAK` flag combination a bytecode word encodes.
fn valid_flags() -> Vec<KeccakFlags> {
    let mut out = Vec::new();
    for bits in 0u32..1 << 13 {
        let b = |k: u32| bits >> k & 1 == 1;
        for shift in std::iter::once(None).chain((0..8).map(Some)) {
            for sw in std::iter::once(None).chain((0..8).map(Some)) {
                let flags = KeccakFlags {
                    in_odd: b(0),
                    w0: b(1),
                    w1: b(2),
                    trunc: b(3),
                    st: b(4),
                    out_odd: b(5),
                    kp: b(6),
                    start: b(7),
                    chain: b(8),
                    node_l: b(9),
                    node_r: b(10),
                    dig: b(11),
                    enc: b(12),
                    shift,
                    sw,
                };
                if flags.word().is_some() {
                    out.push(flags);
                }
            }
        }
    }
    out
}

/// A program's witness streams, by name.
type Witness = Vec<(String, Vec<Vec<E>>)>;

/// An offset past any memory: a port the row does not read sits there, so reading it would fault.
const WILD: u32 = 1 << 31;

/// A program running `cases`, case `i`'s cells from `64 + 32 i`: its nine message cells, four capacity cells and
/// thirteen output cells. Then the witness of their hinted values.
fn spec_program(cases: &[Case]) -> (Program, Witness) {
    let mut prog = Vec::new();
    let mut hints: std::collections::BTreeMap<u32, Vec<RHint>> = Default::default();
    let mut entries = Vec::new();
    let base = |i: usize| 64 + 32 * i as u32;
    let set = |o: u32, (lo, hi): (u64, u64)| Op::Set { o, k: E::new(lo, hi) };
    for (i, c) in cases.iter().enumerate() {
        let b = base(i);
        let message = c.cells.iter().copied();
        let cap = c.cap.iter().map(|&v| Some(v));
        let out = c.out.iter().copied();
        let cells = message.chain(cap).chain(out).enumerate();
        prog.extend(cells.filter_map(|(k, v)| Some(set(b + k as u32, v?))));
    }
    for (i, c) in cases.iter().enumerate() {
        let b = base(i);
        let port = |k: usize| if c.cells[k].is_some() { b + k as u32 } else { WILD };
        if let Some(h) = c.hint {
            hints.insert(prog.len() as u32, vec![RHint::KeccakFree { name: "v".into() }]);
            entries.push(h.map(|(lo, hi)| E::new(lo, hi)).to_vec());
        }
        prog.push(Op::Keccak {
            m: std::array::from_fn(port),
            run: b + 6,
            b8: b + 8,
            cap: b + 9,
            out: b + 13,
            imm: c.imm,
            flags: c.flags,
        });
    }
    let program = program(prog, hints, base(cases.len()) + 64).unwrap();
    (program, vec![("v".to_string(), entries)])
}

/// A row of every valid flag word, after random cells, computes what the specification says: both provers prove it,
/// and the proof verifies.
#[test]
fn keccak_rows_of_every_flag_word_follow_the_specification() {
    let flags = valid_flags();
    assert_eq!(flags.len(), 976, "the valid flag words");
    let mut rng = Rng(0x1234_5678_9abc_def1);
    let cases: Vec<Case> = flags.iter().map(|&f| case(&mut rng, f)).collect();
    for (k, chunk) in cases.chunks(400).enumerate() {
        let (program, witness) = spec_program(chunk);
        assert_proves_identically(&program, &witness, &[1], &format!("chunk {k}"));
    }
}

/// A row whose form pins bits of a message cell to zero, one of them set, is refused by both provers alike: a chain
/// start's, a right or left parent's, an encoding's, a digest's and a stream write's.
#[test]
fn keccak_rows_with_pinned_bits_set_are_refused_identically() {
    // Per flag, the message cell whose low limb holds bits the row pins to zero, and one of those bits.
    type Flag = fn(&KeccakFlags) -> bool;
    let pinned: [(Flag, usize, u32); 8] = [
        (|f| f.start, 4, 0),
        (|f| f.node_r, 4, 16),
        (|f| f.node_r, 5, 0),
        (|f| f.node_l, 4, 16),
        (|f| f.node_l, 5, 0),
        (|f| f.enc, 4, 16),
        (|f| f.dig, 1, 0),
        (|f| f.sw.is_some(), 0, 0),
    ];
    let flags = valid_flags();
    let mut rng = Rng(0x0f0f_1234_5678_9abc);
    for (has, at, bit) in pinned {
        let f = *flags.iter().find(|f| has(f)).unwrap();
        let mut row = case(&mut rng, f);
        let (lo, hi) = row.cells[at].expect("the row reads the cell");
        row.cells[at] = Some((lo ^ 1 << bit, hi));
        let (program, witness) = spec_program(&[row]);
        let public_input = [E::new(3, 0), E::new(5, 0)];
        let refused = prove_identically(&program, public_input, &witness, 1, &format!("{f:?}"));
        assert!(
            refused
                .as_ref()
                .is_err_and(|e| e.contains("holds bits its form pins otherwise")),
            "{f:?}: {:?}",
            refused.map(drop)
        );
    }
}

/// Tables of `KECCAK` rows on both sides of each power of two, at every rate, prove identically.
#[test]
fn keccak_tables_at_height_boundaries_prove_identically() {
    let flags = valid_flags();
    let mut rng = Rng(0x0123_4567_89ab_cdef);
    let heights = [1, 2]
        .into_iter()
        .chain((2..12).flat_map(|k| [(1 << k) - 1, 1 << k, (1 << k) + 1]));
    for (i, rows) in heights.enumerate() {
        let cases: Vec<Case> = (0..rows)
            .map(|_| {
                let f = flags[(rng.next() % flags.len() as u64) as usize];
                case(&mut rng, f)
            })
            .collect();
        let (program, witness) = spec_program(&cases);
        assert_proves_identically(&program, &witness, &[1 + i % 4], &format!("{rows} rows"));
    }
}

/// A block's nine message cells.
type Block = [(u64, u64); 9];

/// Chains of one to five blocks, in either layout, interleaved in run order: each block but the first adds its message
/// to the rate of the state the block before wrote, in its layout, and reads that state's capacity. Both provers prove
/// them, the proof verifies, and each chain's digest is the reference sponge's.
#[test]
fn interleaved_keccak_chains_prove_identically() {
    let mut rng = Rng(0x5555_aaaa_1234_9876);
    for round in 0..6 {
        let n_chains = 3 + round * 7;
        // Each chain's blocks: the layout, odd or not, and the message.
        let chains: Vec<Vec<(bool, Block)>> = (0..n_chains)
            .map(|_| {
                let blocks = 1 + rng.next() % 5;
                (0..blocks)
                    .map(|_| (rng.next() & 1 == 1, std::array::from_fn(|_| (rng.next(), rng.next()))))
                    .collect()
            })
            .collect();
        // Block `j` of chain `k`: its nine message cells, the nine it reads, then the thirteen it writes.
        let block = |k: usize, j: usize| 64 + 160 * k as u32 + 32 * j as u32;
        let (read, written) = (9, 18);
        // Four zero cells, a fresh hash's capacity.
        let zero = 8;
        let mut prog: Vec<Op> = (zero..zero + 4).map(|o| Op::Set { o, k: E::ZERO }).collect();
        for (k, chain) in chains.iter().enumerate() {
            let mut state = [0u64; 25];
            for (j, (odd, message)) in chain.iter().enumerate() {
                for (c, &(lo, hi)) in message.iter().enumerate() {
                    prog.push(Op::Set {
                        o: block(k, j) + c as u32,
                        k: E::new(lo, hi),
                    });
                    let (l, h) = cell_lanes(*odd, c);
                    if let Some(l) = l {
                        state[l] ^= lo;
                    }
                    if let Some(h) = h {
                        state[h] ^= hi;
                    }
                }
                keccak256::keccak_f(&mut state);
            }
            // The digest the last block must write.
            let last = block(k, chain.len() - 1) + written;
            prog.push(Op::Set {
                o: last,
                k: E::new(state[0], state[1]),
            });
            prog.push(Op::Set {
                o: last + 1,
                k: E::new(state[2], state[3]),
            });
        }
        let mut next = vec![0; n_chains];
        let mut left: Vec<usize> = (0..n_chains).collect();
        while !left.is_empty() {
            let i = (rng.next() % left.len() as u64) as usize;
            let (k, j) = (left[i], next[left[i]]);
            let (b, last) = (block(k, j), j + 1 == chains[k].len());
            let (m, cap) = match j {
                0 => (b, zero),
                _ => {
                    // The message added to the state the block before wrote, in this block's layout.
                    let state = block(k, j - 1) + written;
                    prog.extend((0..9).map(|c| Op::Xor {
                        a: b + c,
                        b: state + c,
                        c: b + read + c,
                    }));
                    (b + read, state + 9)
                }
            };
            prog.push(Op::Keccak {
                m: [m, m + 1, m + 2, m + 3, m + 4, m + 5],
                run: m + 6,
                b8: m + 8,
                cap,
                out: b + written,
                imm: 0,
                flags: KeccakFlags {
                    in_odd: chains[k][j].0,
                    st: !last,
                    out_odd: !last && chains[k][j + 1].0,
                    w0: last,
                    w1: last,
                    ..Default::default()
                },
            });
            next[k] += 1;
            if last {
                left.remove(i);
            }
        }
        let program = program(prog, [], block(n_chains, 0) + 64).unwrap();
        assert_proves_identically(&program, &[], &[1], &format!("{n_chains} chains"));
    }
}
