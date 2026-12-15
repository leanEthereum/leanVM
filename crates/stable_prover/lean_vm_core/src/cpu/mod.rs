//! The whole program: its run ([`execute`]), its public layout ([`layout_of`]), and [`prove`], which binds the
//! instruction tables to one commitment through the state, memory and bytecode buses (`doc/leanvm/main.tex`).
//! [`verify`] wraps the `verifier` crate.

use crate::constraints;
use crate::leaf::{self, Block, ColumnClaim, Coord};
use crate::pcs;
use crate::tables::{self, FillCtx, FlushBuilder, SEP_BYTECODE, SEP_MEM, SEP_STATE};
use crate::witness;
use primitives::field::{F64, F192, g_pow};
use primitives::transcript::ProverState;
use verifier::layout::{
    BYTECODE_FINAL_COUNTERS, GLOBAL_COLUMN_BASES, KeccakColumn, MEMORY_0, MEMORY_1, MEMORY_2, MEMORY_FINAL_COUNTERS,
    NUM_GLOBAL_COLUMNS, TABLE_WIDTHS, keccak_column,
};
use verifier::{n_xi_powers, xi_form_base, xi_offsets};

mod execute;
mod hints;
mod layout;
mod trace;
pub use execute::{ExecError, Execution, Fault, Memory, execute};

use isa::Program;
pub use isa::{DerefMode, Op, Stats};
pub use layout::*;
pub(crate) use trace::{Drow, Jrow, Krow, Srow, Trace, Xrow};

/// Announce the prover's sizes (`log_mem`, every table's row count, the PCS rate) in the proof, from which the
/// verifier rebuilds the layout. The statement, the program and the public input, is not announced: it seeds the
/// transcript.
fn announce_public(ps: &mut ProverState, log_mem: usize, rows: [usize; tables::N_TABLES], log_inv_rate: usize) {
    ps.add_scalar(F192::new(log_mem as u64, 0, 0));
    for n in rows {
        ps.add_scalar(F192::new(n as u64, 0, 0));
    }
    ps.add_scalar(F192::new(log_inv_rate as u64, 0, 0));
}

/// Why [`prove`] produced no proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// `log_inv_rate` is outside the range the WHIR configuration accepts (1, 2, 3 or 4).
    InvalidRate { log_inv_rate: usize },
    /// The program has no execution on this input and advice: a failed `assert`,
    /// a wild pointer, advice that does not fit, ...
    Execution(ExecError),
    /// The run read these cells before anything wrote them, so their values would be
    /// the prover's ([`Execution::unconstrained_reads`]). A placed `KECCAK` write's kept bytes are not checked
    /// here: the program must pin them itself (see [`Execution::unconstrained_reads`]).
    UnconstrainedReads(Vec<u32>),
    /// The committed witness is `2^log_committed` words, outside the
    /// `2^MIN_STACKED_LOG..=2^MAX_STACKED_LOG` every verifier accepts
    WitnessOutOfRange { log_committed: usize },
}

impl std::fmt::Display for ProveError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidRate { log_inv_rate } => write!(f, "log_inv_rate {log_inv_rate} is not supported"),
            Self::Execution(e) => write!(f, "{e}"),
            Self::UnconstrainedReads(cells) => write!(
                f,
                "the program read {} cell(s) before anything wrote them, first at {:?}: a source read \
                 of a cell nothing stores, or a store the lowering dropped or misplaced",
                cells.len(),
                &cells[..cells.len().min(8)]
            ),
            Self::WitnessOutOfRange { log_committed } => write!(
                f,
                "the committed witness would be 2^{log_committed} words, outside the verifiable 2^{}..=2^{}",
                pcs::MIN_STACKED_LOG,
                pcs::MAX_STACKED_LOG
            ),
        }
    }
}

impl std::error::Error for ProveError {}

/// The tables' entries in the table sumcheck, in table order: each table's committed columns and its summand (its
/// identities weighted by its own range of `ξ`-powers, each tree's bus form by the tree's power at
/// [`xi_form_base`]), as the verifier's `tables` lay the powers out.
fn airs<'a>(
    taus: &[usize; tables::N_TABLES],
    bus: &leaf::BusProof,
    cols: &'a [&'a [F64]],
    verifier_tables: &[verifier::layout::Table],
    xi: F192,
) -> Vec<constraints::Air<'a>> {
    let base = xi_form_base(verifier_tables);
    let pows = primitives::field::powers(xi, n_xi_powers(verifier_tables));
    let offsets = xi_offsets(verifier_tables);
    tables::tables()
        .iter()
        .zip(taus)
        .enumerate()
        .map(|(t, (&table, &tau))| {
            let identities = table.constraint(&pows[offsets[t]..][..verifier_tables[t].n_constraints()]);
            let bus_forms = (0..verifier::N_BUS_TREES).map(|s| bus.forms[s][t].scaled(pows[base + s]));
            constraints::Air {
                tau,
                cols: &cols[GLOBAL_COLUMN_BASES[t]..][..TABLE_WIDTHS[t]],
                form: constraints::Form::sum(bus_forms.chain([identities])),
            }
        })
        .collect()
}

/// Prove the program on `public_input` and `witness` ([`execute`]) at the PCS rate `2^-log_inv_rate`: run it, commit
/// its witness, and prove, in transcript order, the bus, the table sumcheck, the public input's binding, the Keccak
/// reduction and the opening. Returns the proof and the run's [`Stats`], or why no proof was made.
#[tracing::instrument(name = "Prove", skip_all, fields(log_inv_rate))]
pub fn prove(
    program: &Program,
    witness: &[(String, Vec<Vec<F192>>)],
    public_input: [F192; 2],
    log_inv_rate: usize,
) -> Result<(Vec<u8>, Stats), ProveError> {
    if !(pcs::MIN_LOG_INV_RATE..=pcs::MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(ProveError::InvalidRate { log_inv_rate });
    }
    let exec =
        crate::stage!("Execute program", || execute(program, witness, public_input)).map_err(ProveError::Execution)?;
    prove_execution(program, exec, public_input, log_inv_rate)
}

/// [`prove`], from the program's run.
fn prove_execution(
    program: &Program,
    exec: Execution,
    public_input: [F192; 2],
    log_inv_rate: usize,
) -> Result<(Vec<u8>, Stats), ProveError> {
    // A value read before anything wrote it is the prover's to choose: the proof would be of a weaker statement than
    // the program's.
    if !exec.unconstrained_reads.is_empty() {
        return Err(ProveError::UnconstrainedReads(exec.unconstrained_reads));
    }
    // The layout follows from the run's sizes alone, so a run too large to commit is refused before its witness.
    let log_mem = crate::log2_strict_usize(exec.mem.len());
    let layout = layout_of(
        crate::log2_strict_usize(program.prog.len()),
        log_mem,
        exec.trace.row_counts(),
    );
    if layout.shape.mu > pcs::MAX_STACKED_LOG {
        return Err(ProveError::WitnessOutOfRange {
            log_committed: layout.shape.mu,
        });
    }
    let stats = Stats {
        cycles: exec.cycles,
        table_heights: layout.rows,
        total_committed: layout.committed_size(),
        memory_used: exec.mem_used,
    };
    let mut w = crate::stage!("Build witness", || build(program, &exec, layout));
    drop(exec);

    // The statement, the program's IV and the public input, seeds the transcript; the sizes and the commitment come
    // before any challenge.
    let mut ps = ProverState::new(
        verifier::Digest(program.bytecode().fiat_shamir_iv()).words(),
        verifier::Digest(public_input_bytes(&public_input)).words(),
    );
    announce_public(&mut ps, log_mem, w.layout.rows, log_inv_rate);
    let committed = crate::stage!("Commit", || pcs::commit(&mut ps, &w.q, w.layout.shape.mu, log_inv_rate));

    let (bus, table_claims) = {
        let l = &w.layout;
        let cols = w.columns();
        let bus = crate::stage!("Prove bus", || {
            leaf::prove_balance([&l.push, &l.pull, &l.count], &cols, program.stacked_bytecode(), &mut ps)
        });
        let table_claims = crate::stage!("Prove constraints", || {
            let verifier_tables = verifier::layout::tables();
            let xi = ps.sample();
            constraints::prove(&airs(&l.taus, &bus, &cols, &verifier_tables, xi), &bus.point, &mut ps)
        });
        (bus, table_claims)
    };
    // The virtual columns' last reader was the table sumcheck.
    drop(std::mem::take(&mut w.virt));
    // The public input's binding (§sec:e2e-pi) sends nothing: its claims are lines in `r_pi` the verifier evaluates
    // itself.
    let r_pi = ps.sample();
    let output = crate::keccak::claims(&mut ps, &table_claims[verifier::layout::OP_KECCAK].chi);
    let slots = finish_claims(&w.layout, bus.claims, &table_claims, r_pi);

    // The Keccak reduction ends on a ring-switched claim on `q_keccak`, which joins the one opening.
    let (offset, n_vars) = w.layout.window(QKECCAK);
    let opening = crate::stage!("Keccak reduction", || {
        w.keccak_reduction
            .prove(&mut ps, &w.q[offset..][..1 << n_vars], &output)
    });
    let ring = opening.into_pcs_claims(offset);
    crate::stage!("PCS open", || pcs::open(&mut ps, committed, w.q, &slots, &ring));
    Ok((ps.into_proof(), stats))
}

/// Everything the PCS has to open, in the order that feeds the batch's weights:
/// the bus's framework claims, then the table sumcheck's per-table column claims (less the
/// virtual `KECCAK` columns', which go to the Keccak reduction), then the three public-input limb
/// claims, each located in its committed slot. Every verifier assembles the same list in
/// the same order. The opening needs only each claim's column and point: the values were
/// sent with the claims, or are the verifier's own.
fn finish_claims(
    l: &Layout,
    bus_claims: Vec<ColumnClaim>,
    table_claims: &[constraints::Claims],
    r_pi: F192,
) -> Vec<pcs::StackClaim> {
    let bus = bus_claims.into_iter().map(|c| (c.col, c.point));
    let tables = (0..tables::N_TABLES).flat_map(|t| {
        (GLOBAL_COLUMN_BASES[t]..GLOBAL_COLUMN_BASES[t] + TABLE_WIDTHS[t])
            // the Keccak reduction's (`keccak::claims`)
            .filter(|&col| !keccak_column(col).is_some_and(KeccakColumn::is_virtual))
            .map(move |col| (col, table_claims[t].chi.clone()))
    });
    let pi = pi_point(r_pi, l);
    let pi = [MEMORY_0, MEMORY_1, MEMORY_2].map(|col| (col, pi.clone()));
    (bus.chain(tables).chain(pi))
        .map(|(col, point)| slot_claim(l, col, point))
        .collect()
}

/// The point of the public-input binding (§sec:e2e-pi): each committed `MEM` limb at
/// `(r, 0,…,0)` must equal the line through that limb of `pi[0]` and `pi[1]`, zero for the top one.
/// The public input is the statement, so the verifier evaluates the lines itself;
/// the prover sends nothing.
fn pi_point(r: F192, l: &Layout) -> Vec<F192> {
    let mut point = vec![F192::ZERO; l.window(MEMORY_0).1];
    point[0] = r;
    point
}

/// A field element in the `verifier` crate's type, and back: the same limbs, no arithmetic.
pub fn to_scalar(value: &F192) -> verifier::E {
    (*value).into()
}

pub fn from_scalar(value: verifier::E) -> F192 {
    value.into()
}

/// The statement as the 32 bytes the `verifier` crate takes: the two low limbs of each half, whose top limb is zero.
pub fn public_input_bytes(public_input: &[F192; 2]) -> [u8; 32] {
    assert!(
        public_input.iter().all(|half| half.c2 == 0),
        "a public input half is 128 bits"
    );
    let mut bytes = [0; 32];
    let limbs = public_input.iter().flat_map(|half| [half.c0, half.c1]);
    for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(limbs) {
        *chunk = limb.to_le_bytes();
    }
    bytes
}

/// Verify a proof against the public statement (program + public input). The `verifier` crate does it: this only
/// builds its inputs.
#[tracing::instrument(name = "Verify", skip_all)]
pub fn verify(
    program: &Program,
    public_input: &[F192; 2],
    proof: &[u8],
) -> Result<verifier::Summary, verifier::VerifierError> {
    verifier::verify_execution(program.bytecode(), &public_input_bytes(public_input), proof)
}

/// Locate a claim on column `col` at `point`: it lives in the slot at the column's offset,
/// with the claim's point as the low point.
///
/// The columns `q_keccak` carries are virtual: they have no committed placement. A claim
/// `col(r) = v` on one, at the instance point `r`, is the claim on its slot's `2^|r|` words of
/// `q_keccak`, which folds into the one opening like every other point claim.
fn slot_claim(l: &Layout, col: usize, point: Vec<F192>) -> pcs::StackClaim {
    let offset = match keccak_column(col) {
        Some(KeccakColumn::Slot(slot)) => l.window(QKECCAK).0 + (slot << point.len()),
        _ => l.window(col).0,
    };
    pcs::StackClaim {
        offset,
        low_point: point,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `SET` of a prover word.
    fn set(o: u32, k: F192) -> Op {
        Op::Set { o, k: to_scalar(&k) }
    }

    /// A K-embedded immediate (extension limbs zero).
    fn w(x: u64) -> F192 {
        F192::new(x, 0, 0)
    }

    /// A hand-assembled program: no hints, no debug information, started at `(pc, fp) = (0, 0)`. Straight-line
    /// programs that never change the frame pointer and touch only the first `main_frame` cells need no
    /// allocation. It halts on reaching the final state `(g^{len-1}, g^0)`, the last slot in main's frame
    /// (§sec:state).
    fn from_bytecode(prog: Vec<Op>, main_frame: u32) -> Program {
        Program::from(isa::CompiledProgram {
            prog,
            hints: Default::default(),
            main_frame,
            fn_ranges: Vec::new(),
            src_lines: Vec::new(),
        })
    }

    /// A `KECCAK` with no values, its slots cells 19 and 21, zero cells.
    fn keccak(m: [u32; 4], tail: u32, b8: u32, cap: u32, out: u32, flags: isa::KeccakFlags) -> Op {
        Op::Keccak {
            m,
            tail,
            b8,
            cap,
            out,
            x: [19, 21],
            flags,
        }
    }

    /// A two-block hash through the state in memory, then a duplex step from that state. The message is 200 bytes in
    /// cells 2..19, padded, and cells 19..23 are a zero run. The first block (even, capacity the zero run) writes its
    /// state at 30..43 in the odd layout, nine `XOR`s add the second block's cells to its rate (cells 50..59), and the
    /// second block (odd, capacity cells 39..43) writes the digest at 60 and 61. The duplex step reads cells 2..10 and
    /// 38 as its rate, 39..43 as its capacity, and writes its state at 62..75.
    fn sponge_program() -> (Program, Vec<u8>) {
        use primitives::hash::{PAD_FIRST, PAD_LAST};
        let msg: Vec<u8> = (0..200u32).map(|i| (i * 7 + 3) as u8).collect();
        let mut padded = msg.clone();
        padded.resize(272, 0);
        padded[200] ^= PAD_FIRST;
        padded[271] ^= PAD_LAST;
        let cells = cells_of(&padded);
        let mut prog: Vec<Op> = cells
            .into_iter()
            .enumerate()
            .map(|(i, c)| set(2 + i as u32, c))
            .collect();
        prog.extend((19..23).map(|c| set(c, F192::ZERO)));
        let flags = isa::KeccakFlags::default();
        let first = isa::KeccakFlags {
            state: true,
            out_odd: true,
            ..flags
        };
        prog.push(keccak([2, 3, 4, 5], 6, 10, 19, 30, first));
        prog.extend((0..9).map(|c| Op::Xor {
            a: 30 + c,
            b: 10 + c,
            c: 50 + c,
        }));
        let second = isa::KeccakFlags {
            in_odd: true,
            two: true,
            ..flags
        };
        prog.push(keccak([50, 51, 52, 53], 54, 58, 39, 60, second));
        let duplex = isa::KeccakFlags { state: true, ..flags };
        prog.push(keccak([2, 3, 4, 5], 6, 38, 39, 62, duplex));
        while prog.len() < 63 {
            prog.push(set(100 + prog.len() as u32, F192::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        (from_bytecode(prog, 200), msg)
    }

    /// A placed write into fresh cells keeps their bytes past its value, which a proof leaves to the prover:
    /// `free_byte_reads` names the cell holding them when an instruction reads it or a copy of it, and not when nothing
    /// does or a `val` row reads it or a copy of it as a value slot, which holds those bytes zero.
    #[test]
    fn free_byte_reads_name_kept_bytes_read_unpinned() {
        let pi = [w(7), w(11)];
        let run = |readers: &[Op]| {
            let mut prog: Vec<Op> = (2..23).map(|c| set(c, F192::ZERO)).collect();
            prog.push(set(23, F192::ONE));
            let placed = |val| isa::KeccakFlags {
                val,
                place: Some(0),
                ..Default::default()
            };
            // Cells 30 and 31 hold the value at their bytes 0..20, cell 31's bytes 4..16 kept.
            prog.push(keccak([2, 3, 4, 5], 6, 10, 19, 30, placed(false)));
            prog.extend(readers);
            while prog.len() < 63 {
                prog.push(set(100 + prog.len() as u32, F192::ONE));
            }
            prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
            let exec = execute(&from_bytecode(prog, 200), &[], pi).unwrap();
            assert!(exec.unconstrained_reads.is_empty());
            exec.free_byte_reads
        };
        // A `val` row reading the value at `x0` as a slot.
        let slot = |x0| Op::Keccak {
            m: [2, 3, 4, 5],
            tail: 6,
            b8: 10,
            cap: 19,
            out: 50,
            x: [x0, 19],
            flags: isa::KeccakFlags {
                val: true,
                place: Some(0),
                ..Default::default()
            },
        };
        let read = Op::Xor { a: 31, b: 31, c: 40 };
        let copy = [Op::Mul { a: 30, b: 23, c: 44 }, Op::Mul { a: 31, b: 23, c: 45 }];
        assert_eq!(run(&[read]), [31], "read");
        assert_eq!(
            run(&[copy[0], copy[1], Op::Xor { a: 45, b: 45, c: 40 }]),
            [31],
            "a copy read"
        );
        assert_eq!(run(&[]), [], "never read");
        assert_eq!(run(&[slot(30)]), [], "read as a value slot");
        assert_eq!(
            run(&[copy[0], copy[1], slot(44), read]),
            [],
            "a copy read as a value slot"
        );
    }

    /// A message hashed over two blocks through the state in memory is its Keccak-256, the duplex step writes the
    /// permutation of the state its cells give, and the proof verifies. A row whose capacity is not its cells' is
    /// refused.
    #[test]
    fn keccak_rows_hash_through_memory() {
        let pi = [w(7), w(11)];
        let (program, msg) = sponge_program();
        let exec = execute(&program, &[], pi).unwrap();
        let digest: Vec<u8> = [exec.mem.word(60), exec.mem.word(61)]
            .iter()
            .flat_map(|c| [c.c0, c.c1])
            .flat_map(u64::to_le_bytes)
            .collect();
        assert_eq!(digest, primitives::hash::hash(&msg).to_vec());
        // The duplex step's state, from its cells in the even layout: cells 2..10, 38, then 39..43.
        let even = verifier::layout::keccak_cell_lanes(false);
        let mut state = [0u64; primitives::hash::STATE_LANES];
        for (c, &(lo, hi)) in even.iter().enumerate() {
            let word = exec.mem.word(match c {
                0..8 => 2 + c,
                8 => 38,
                _ => 30 + c,
            });
            state[lo.unwrap()] = word.c0;
            if let Some(hi) = hi {
                state[hi] = word.c1;
            }
        }
        primitives::hash::keccak_f(&mut state);
        for (c, &(lo, hi)) in even.iter().enumerate() {
            let limb = |lane: Option<usize>| lane.map_or(0, |l| state[l]);
            assert_eq!(
                exec.mem.word(62 + c),
                F192::new(limb(lo), limb(hi), 0),
                "state cell {c}"
            );
        }
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("a two-block hash verifies");
        // The second block's input with a capacity bit flipped, its digest that input's.
        let mut exec = execute(&program, &[], pi).unwrap();
        exec.trace.keccak_inputs[1][20] ^= 1;
        let mut out = exec.trace.keccak_inputs[1];
        primitives::hash::keccak_f(&mut out);
        exec.mem.cell_mut(60).word = F192::new(out[0], out[1], 0);
        exec.mem.cell_mut(61).word = F192::new(out[2], out[3], 0);
        let (proof, _) = prove_execution(&program, exec, pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect_err("a capacity off its cells verifies");
    }

    /// A `KECCAK` cell is two lanes in its low limbs: a read cell with a nonzero top limb is refused.
    #[test]
    fn keccak_refuses_a_top_limb() {
        let mut prog = sponge_program().0.prog.clone();
        let Op::Set { o, k } = prog[0] else {
            unreachable!("the program opens with the message's first cell")
        };
        prog[0] = Op::Set {
            o,
            k: verifier::E::new(k.c0, k.c1, 1),
        };
        let err = execute(&from_bytecode(prog, 200), &[], [w(7), w(11)])
            .err()
            .expect("the run must fail");
        assert_eq!(err.fault, Fault::KeccakInput { cell: o }, "{err}");
    }

    /// Keccak-256 of `input`, its first 20 bytes.
    fn th(input: &[u8]) -> [u8; 20] {
        primitives::hash::hash(input)[..20].try_into().unwrap()
    }

    /// `msg` padded to one block, then eight zero bytes.
    fn padded(msg: &[u8]) -> [u8; 144] {
        let mut b = [0u8; 144];
        b[..msg.len()].copy_from_slice(msg);
        b[msg.len()] ^= primitives::hash::PAD_FIRST;
        b[primitives::hash::RATE - 1] ^= primitives::hash::PAD_LAST;
        b
    }

    /// Eight bytes from `at`, little endian.
    fn limb(b: &[u8], at: usize) -> u64 {
        u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
    }

    /// The nine message cells holding the block `block` in the even layout, cell `c` its bytes `16c..16c + 16`, the
    /// limb with no lane `fill`.
    fn message_cells(block: &[u8; 144], fill: u64) -> [F192; 9] {
        std::array::from_fn(|c| match c {
            8 => F192::new(limb(block, 128), fill, 0),
            c => F192::new(limb(block, 16 * c), limb(block, 16 * c + 8), 0),
        })
    }

    /// The message cells of a row under `val`: `block`'s, zero at the values' bytes 42..82.
    fn val_message_cells(block: &[u8; 144], fill: u64) -> [F192; 9] {
        let mut b = *block;
        b[42..82].fill(0);
        message_cells(&b, fill)
    }

    /// Cells holding `bytes`, 16 to a cell.
    fn cells_of(bytes: &[u8]) -> Vec<F192> {
        bytes.chunks(16).map(|c| F192::new(limb(c, 0), limb(c, 8), 0)).collect()
    }

    /// A value slot holding `v`: its bytes at 0.., zeros to byte 32.
    fn slot(v: &[u8]) -> Vec<F192> {
        let mut b = [0u8; 32];
        b[..v.len()].copy_from_slice(v);
        cells_of(&b)
    }

    /// Rows reading values: two chain steps, each reading its value from a slot and byte 62's padding from a second,
    /// the first's value hinted and the second's the first's output, each placing its value at byte 0 of a fresh slot;
    /// a node reading a sibling and the second step's output, placing its value at byte 6 of two fresh cells; and an
    /// even row without values placing its value at byte 14 of three cells holding other bytes. Each writes its
    /// Keccak-256, and the proof verifies. An input bit a slot's read pins, flipped, does not verify.
    #[test]
    fn value_and_placed_rows_prove() {
        let pi = [w(7), w(11)];
        let bytes = |n: usize, seed: u32| -> Vec<u8> { (0..n as u32).map(|i| (i * seed + 5) as u8).collect() };
        // `P`, then the address fields.
        let prefix = |tag: u8| [&bytes(41, 13)[..], &[tag]].concat();
        let (x0, sib, around) = (bytes(20, 29), bytes(20, 31), bytes(48, 37));
        let s1 = th(&[&prefix(1)[..], &x0].concat());
        let s2 = th(&[&prefix(2)[..], &s1].concat());
        let node = th(&[&prefix(3)[..], &sib, &s2].concat());
        let even_msg = bytes(120, 41);
        let even = th(&even_msg);
        let step = |tag: u8, x: &[u8]| val_message_cells(&padded(&[&prefix(tag)[..], x].concat()), 0x5a5a);
        let (c1, c2) = (step(1, &x0), step(2, &s1));
        let c3 = val_message_cells(&padded(&[&prefix(3)[..], &sib, &s2].concat()), 0x5a5a);
        let c4 = message_cells(&padded(&even_msg), 0xdead);
        // A step's message cells hold no value byte and no padding there, byte 62's in its second slot; a node's tail
        // holds byte 82's padding.
        assert!(c1[3..8].iter().all(|c| c.is_zero()) && c1[2].c1 == limb(&[&prefix(1)[40..], &[0; 6]].concat(), 0));
        assert_eq!(c3[5], F192::new(1 << 16, 0, 0));
        let mut at6 = vec![0; 32];
        at6[6..26].copy_from_slice(&node);
        let mut at14 = around.clone();
        at14[14..34].copy_from_slice(&even);
        // Rows at message cells 120, 140, 160 and 180; the capacity and the even row's slots zero cells from 12.
        let mut prog: Vec<Op> = (12..20).map(|c| set(c, F192::ZERO)).collect();
        for (cells, at) in [(&c1, 120), (&c2, 140), (&c3, 160), (&c4, 180)] {
            prog.extend(cells.iter().zip(at..).map(|(&c, o)| set(o, c)));
        }
        let slots = [
            (slot(&x0), 40),
            (slot(&[0x01]), 42),
            (slot(&sib), 50),
            (cells_of(&at14), 100),
        ];
        for (cells, at) in slots {
            prog.extend(cells.into_iter().zip(at..).map(|(c, o)| set(o, c)));
        }
        let row = |at: u32, x: [u32; 2], out, flags| Op::Keccak {
            m: [at, at + 1, at + 2, at + 3],
            tail: at + 4,
            b8: at + 8,
            cap: 12,
            out,
            x,
            flags,
        };
        let placed = |val, place| isa::KeccakFlags {
            val,
            place: Some(place),
            ..Default::default()
        };
        prog.extend([
            row(120, [40, 42], 46, placed(true, 0)),
            row(140, [46, 42], 60, placed(true, 0)),
            row(160, [50, 60], 82, placed(true, 6)),
            row(180, [16, 18], 100, placed(false, 14)),
        ]);
        while prog.len() < 63 {
            prog.push(set(200 + prog.len() as u32, F192::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        let program = from_bytecode(prog, 400);
        let exec = execute(&program, &[], pi).unwrap();
        let cells = |at: usize, n: usize| (at..at + n).map(|c| exec.mem.word(c)).collect::<Vec<_>>();
        assert_eq!(cells(46, 2), slot(&s1), "a chain step's value into a fresh slot");
        assert_eq!(cells(60, 2), slot(&s2), "the next step's value from the first's");
        assert_eq!(cells(82, 2), cells_of(&at6), "a node at byte 6");
        assert_eq!(
            cells(100, 3),
            cells_of(&at14),
            "an even row at byte 14, over three cells"
        );
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("the rows verify");
        // The node's input with bit 0 of lane 9 flipped, its write that input's output: the slot `x1`'s read pins it.
        let mut exec = execute(&program, &[], pi).unwrap();
        exec.trace.keccak_inputs[2][9] ^= 1;
        let mut out = exec.trace.keccak_inputs[2];
        primitives::hash::keccak_f(&mut out);
        let value: Vec<u8> = out[..3].iter().flat_map(|l| l.to_le_bytes()).collect();
        at6[6..26].copy_from_slice(&value[..20]);
        for (k, c) in cells_of(&at6).into_iter().enumerate() {
            exec.mem.cell_mut(82 + k).word = c;
        }
        let (proof, _) = prove_execution(&program, exec, pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect_err("a node off its slot verifies");
    }

    /// The last slot in a frame other than main's is an ordinary slot: the machine halts in the
    /// final STATE, so this program reaches the last slot at `fp = g`, executes the JUMP there,
    /// and halts on landing back in main's frame. Its five rows are exactly the walk the state
    /// bus balances (§sec:state), so the verifier accepts the run the prover proves.
    #[test]
    fn halts_in_the_final_state() {
        let pi = [w(7), w(11)];
        let (last_pc, other_fp) = (F192::from(g_pow(7)), F192::from(g_pow(1)));
        let fill = Op::Xor { a: 0, b: 0, c: 0 };
        // The last slot is reached at `fp = g`, which is not main's, so it runs like any other.
        let program = |last| {
            let code = vec![
                set(2, F192::ONE),                // the jump condition, and main's fp
                set(3, last_pc),                  // the last slot's pc
                set(4, other_fp),                 // a frame pointer other than main's
                Op::Jump { oc: 2, od: 3, of: 4 }, // -> (g^7, g)
                fill,
                fill,
                fill,
                last, // at fp = g it reads cells 2, 3, 2, so -> (g^7, g^0): the final state
            ];
            from_bytecode(code, 8)
        };

        let jumping = program(Op::Jump { oc: 1, od: 2, of: 1 });
        let exec = execute(&jumping, &[], pi).expect("the run halts in the final state");
        assert_eq!(exec.cycles, 5, "three SETs and both JUMPs, the last slot's included");
        assert_eq!(exec.rows(), [0, 0, 3, 0, 2, 0], "XOR, MUL, SET, DEREF, JUMP, KECCAK");
        let (proof, _) = prove(&jumping, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&jumping, &pi, &proof).expect("the verifier accepts the run");

        // With the compiler's SET in the last slot the run has nowhere to go from there, its
        // successor g^8 being no bytecode address.
        let err = execute(&program(set(5, F192::ONE)), &[], pi)
            .err()
            .expect("the run must fail");
        assert!(matches!(err.fault, Fault::HaltOutsideMain { fp: 1 }), "{err}");
    }
}
