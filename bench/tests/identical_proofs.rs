//! Every CPU tier this machine runs gives the build's own tier's proof of the same statement, byte for byte: three
//! leaves (leanXMSS signatures and blobs, leanSPHINCS signatures, both schemes and blobs, with 22 signatures of each,
//! the fewest iterations a loop needs to run as parallel segments, which
//! `loops_of_22_iterations_may_run_as_segments` pins), a recursion node over them, at the four rates, and a
//! second-level node over that node, a leaf and a raw signature; the same refusal of a node child with a flipped proof
//! byte, which the replay walks and the guest refuses; every compiler test program, or the same refusal; a
//! hand-assembled `DEREF` past the cells its run used; the same proof or the same fault of hand-assembled `KECCAK`
//! rows, every valid flag word's among them; and the same leanPCS commitment and opening proof.

use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims, signers_cache};
use dispatch::{__tiers_here, __with_tier, Tier, TieredProver as P};
use isa::{CompiledProgram, DerefMode, KeccakFlags, Op, Program, RHint};
use verifier::E;

// The verifier's layout tests read the flags this file does not.
#[allow(dead_code)]
#[path = "../../crates/verifier/tests/support/keccak_model.rs"]
mod keccak_model;
use keccak_model::{Flags, Rng, cell_lanes, message_limb, slot_cells, writes};

/// The proofs, the three leaves', the node's and the second-level node's, then why the prover refuses a forged child.
fn proofs() -> ([Vec<u8>; 5], Option<AggregateError>) {
    P::init();
    let aggregate = |children: &[(AggregateClaims, AggregateProof)], xmss, sphincs, blobs, rate| {
        aggregation::aggregate(children, xmss, sphincs, vec![], None, blobs, OutputClaims::All, rate)
            .map(|(c, p, _)| (c, p))
    };
    let symbols: Vec<u128> = (0..2 * lean_da::BLOB_SYMBOLS as u128)
        .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .collect();
    let blobs = lean_da::BlobMatrix::build(symbols.as_chunks().0).unwrap();
    let (xmss, sphincs) = (
        signers_cache::get_signers(26),
        signers_cache::get_lean_sphincs_signers(23),
    );
    let left = aggregate(&[], xmss[..3].to_vec(), vec![], Some(&blobs), 1).unwrap();
    let right = aggregate(&[], vec![], sphincs[..1].to_vec(), None, 2).unwrap();
    let mixed = aggregate(&[], xmss[3..25].to_vec(), sphincs[1..].to_vec(), Some(&blobs), 3).unwrap();
    let children = [left.clone(), right.clone(), mixed.clone()];
    let node = aggregate(&children, vec![], vec![], None, 4).unwrap();
    // The node's carried deferred claim is at a non-zero point, unlike a leaf's.
    let children = [node.clone(), right.clone()];
    let top = aggregate(&children, xmss[25..].to_vec(), vec![], None, 1).unwrap();
    // The node with a byte in the middle of its proof flipped: the replay walks it, the guest's run refuses it.
    let mut bytes = node.1.to_bytes();
    let at = bytes.len() / 2;
    bytes[at] ^= 1;
    let forged = (node.0.clone(), AggregateProof::from_bytes(&bytes).unwrap());
    let refusal = aggregate(&[forged, right.clone()], vec![], vec![], None, 1).err();
    (
        [left, right, mixed, node, top].map(|(_, proof)| proof.to_bytes()),
        refusal,
    )
}

/// The CPU tiers this machine runs besides the build's own.
fn other_tiers() -> impl Iterator<Item = Tier> {
    __tiers_here().into_iter().filter(|&tier| tier != Tier::base)
}

#[test]
fn every_tier_gives_identical_proofs() {
    let tier_wrapper = option_env!("RUSTC_WRAPPER").is_some_and(|w| w.ends_with("tier-rustc"));
    assert!(
        !tier_wrapper || other_tiers().next().is_some(),
        "built by the tier wrapper, yet no tier above the build's runs here: build at a lower target-cpu"
    );
    let (base, base_refusal) = __with_tier(Tier::base, proofs);
    assert_eq!(base_refusal, Some(AggregateError::ProvingFailed));
    for tier in other_tiers() {
        let (tiered, tiered_refusal) = __with_tier(tier, proofs);
        for (name, (t, b)) in ["left leaf", "right leaf", "mixed leaf", "node", "second-level node"]
            .iter()
            .zip(tiered.iter().zip(&base))
        {
            assert!(
                t == b,
                "{tier:?}: the {name}'s proofs differ ({} and {} bytes)",
                t.len(),
                b.len()
            );
        }
        assert_eq!(tiered_refusal, base_refusal, "{tier:?}");
    }
}

/// Every tier gives the build's own claim, commitment included, and opening proof of `2^n` words in leanPCS, which the
/// verifier accepts.
#[test]
fn every_tier_gives_identical_lean_pcs_opening_proofs() {
    for n in [16, 20] {
        let opening_proof = || {
            P::init();
            let words = (0..1u64 << n).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect();
            let point: Vec<E> = (0..n).map(|i| E::new(i, i + 1, i + 2)).collect();
            lean_pcs::open(lean_pcs::commit(words), &point)
        };
        let base = __with_tier(Tier::base, opening_proof);
        assert!(lean_pcs::verify(&base.0, &base.1), "n = {n}");
        for tier in other_tiers() {
            assert!(
                __with_tier(tier, opening_proof) == base,
                "{tier:?}: the opening proofs of 2^{n} words differ"
            );
        }
    }
}

/// `program`'s proof at rate `2^-log_inv_rate` on `public_input`, or why there is none.
fn prove(
    program: &Program,
    public_input: [E; 2],
    witness: &[(String, Vec<Vec<E>>)],
    log_inv_rate: usize,
) -> Result<Vec<u8>, String> {
    P::init();
    P::prove(program, witness, public_input, log_inv_rate).map(|(proof, _)| proof)
}

/// `program`'s proof in the build's own tier, or why there is none, every other tier's being the same.
fn prove_identically(
    program: &Program,
    public_input: [E; 2],
    witness: &[(String, Vec<Vec<E>>)],
    rate: usize,
    what: &str,
) -> Result<Vec<u8>, String> {
    let base = __with_tier(Tier::base, || prove(program, public_input, witness, rate));
    for tier in other_tiers() {
        let tiered = __with_tier(tier, || prove(program, public_input, witness, rate));
        assert!(tiered == base, "{tier:?}: {what}: the tiers disagree");
    }
    base
}

/// The build's own tier proves `program` at each rate, the verifier accepts, and every tier gives the same bytes.
fn assert_proves_identically(program: &Program, witness: &[(String, Vec<Vec<E>>)], rates: &[usize], what: &str) {
    let public_input = [E::new(3, 0, 0), E::new(5, 0, 0)];
    let statement = lean_vm_core::cpu::public_input_bytes(&public_input.map(Into::into));
    for &rate in rates {
        let proof = prove_identically(program, public_input, witness, rate, &format!("{what}, rate {rate}"));
        let proof = proof.unwrap_or_else(|e| panic!("{what}, rate {rate}: {e}"));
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
        src_files: Vec::new(),
    })
}

/// The compiler's test programs, as the Lean back end compiled them (`crates/prover/lean_vm_core/tests/compiled/<name>.txt`), with
/// the inputs they declare (`<name>.inputs`: `public A B`, then `witness NAME W…` per stream entry, each word the decimal
/// integer of its three limbs) and with a wrong public input, in every tier, at every rate.
#[test]
fn compiler_programs_prove_identically() {
    let dir = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../crates/prover/lean_vm_core/tests/compiled"
    );
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.retain(|path| path.extension().is_some_and(|ext| ext == "inputs"));
    paths.sort();
    assert!(!paths.is_empty());
    let word = |v: &str| -> E {
        let mut limbs = [0u64; 3];
        for digit in v.bytes() {
            let mut carry = u128::from(digit - b'0');
            for limb in &mut limbs {
                let next = u128::from(*limb) * 10 + carry;
                (*limb, carry) = (next as u64, next >> 64);
            }
        }
        E::new(limbs[0], limbs[1], limbs[2])
    };
    for path in paths {
        let inputs = std::fs::read_to_string(&path).unwrap();
        let program = Program::__from_text(&std::fs::read_to_string(path.with_extension("txt")).unwrap()).unwrap();
        let mut public_input = [E::ZERO; 2];
        // Each line is the next entry of its stream.
        let mut witness: Vec<(String, Vec<Vec<E>>)> = Vec::new();
        for line in inputs.lines() {
            let mut parts = line.split_whitespace();
            match parts.next() {
                Some("public") => public_input = parts.map(word).collect::<Vec<_>>().try_into().unwrap(),
                Some("witness") => {
                    let name = parts.next().unwrap().to_string();
                    let entry = parts.map(word).collect();
                    match witness.iter_mut().find(|(stream, _)| *stream == name) {
                        Some((_, entries)) => entries.push(entry),
                        None => witness.push((name, vec![entry])),
                    }
                }
                _ => panic!("bad inputs line `{line}`"),
            }
        }
        let wrong = [public_input[0] + E::ONE, public_input[1]];
        let runs = (1..=4).map(|rate| (public_input, rate)).chain([(wrong, 1)]);
        for (input, rate) in runs {
            let annotated = input == public_input;
            let what = format!("{} at rate {rate}", path.display());
            let proof = prove_identically(&program, input, &witness, rate, &what);
            assert!(!annotated || proof.is_ok(), "{what}: {:?}", proof.err());
        }
    }
}

/// A `DEREF` whose `o2` exceeds every cell the run used: its pointer `g^-o2` is no address, so it reads the cell at the
/// product, `g^0`. Every tier proves it alike, and the proof verifies.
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
// Rows built from the row model (`keccak_model`), independently of the executor: their expected output cells are set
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
                val: f.val,
                state: f.state,
                two: f.two,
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

/// A row of every valid flag word, after random cells, computes what the row model says: every tier proves it, and
/// the proof verifies.
#[test]
fn keccak_rows_of_every_flag_word_follow_the_model() {
    let flags = valid_flags();
    assert_eq!(flags.len(), 33, "the valid flag words");
    let mut rng = Rng(0x1234_5678_9abc_def1);
    let cases: Vec<Case> = flags.iter().map(|&f| case(&mut rng, f)).collect();
    assert_proves_identically(&model_program(&cases), &[], &[1], "every flag word");
}

/// An even row placing its value at byte 8 of the cells from `b8`, the message cell it reads: the cell's low limb is
/// lane 16, kept, and its high limb, the read limb with no lane, is the value's bytes 0 to 8, which the row also
/// writes. Every tier proves the row that reads and writes one cell alike, and the proof verifies.
#[test]
fn keccak_row_reading_and_writing_one_cell_proves_identically() {
    let mut rng = Rng(0x5eed_0b8b_8b8b_0001);
    // The state: the message's rate lanes 0..17 in the even layout, then the capacity's.
    let a: [u64; 25] = std::array::from_fn(|_| rng.next());
    let mut h = a;
    keccak256::keccak_f(&mut h);
    let kept = rng.next();
    // Cells 2..10 the message, 10 also the first cell written, 11 the second, 12..16 the capacity, 16..20 the
    // slots.
    let mut cells: Vec<(u32, (u64, u64))> = (0..8)
        .map(|c| (2 + c, (a[2 * c as usize], a[2 * c as usize + 1])))
        .collect();
    cells.push((10, (a[16], h[0])));
    cells.push((11, (h[1], h[2] & 0xffff_ffff | kept << 32)));
    cells.extend((0..4).map(|k| (12 + k, (a[17 + 2 * k as usize], a[18 + 2 * k as usize]))));
    cells.extend((16..20).map(|c| (c, (0, 0))));
    let mut prog: Vec<Op> = (cells.iter())
        .map(|&(o, (lo, hi))| Op::Set {
            o,
            k: E::new(lo, hi, 0),
        })
        .collect();
    prog.push(Op::Keccak {
        m: [2, 3, 4, 5],
        tail: 6,
        b8: 10,
        cap: 12,
        out: 10,
        x: [16, 18],
        flags: KeccakFlags {
            place: Some(8),
            ..KeccakFlags::default()
        },
    });
    assert_proves_identically(&program(prog, [], 64).unwrap(), &[], &[1], "out = b8, place = 8");
}

/// A `KECCAK` row with two faults, a set top limb in a read cell and a capacity cell past the address space, is refused
/// with the same fault in every tier: every address before any read.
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
            flags: KeccakFlags {
                state: true,
                ..KeccakFlags::default()
            },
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

/// A row whose cells hold bits their reads pin otherwise is refused alike in every tier: under `val` a message cell
/// with a value byte set (lane 5's byte 42, lane 9, lane 10's bytes 80 and 81) or a slot with a byte from 20 on set,
/// without `val` a slot set. A flag word no verifier accepts, `val` on an odd row, is no program.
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
        (val, At::Cell(2, true), 16),
        (val, At::Cell(4, true), 31),
        (val, At::Cell(5, false), 0),
        (val, At::Cell(5, false), 15),
        (val, At::Slot(1, false), 32),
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
        state: true,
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
