//! The whole program: its run ([`execute`]), its public layout ([`layout_of`]), and [`prove`], which binds the six
//! instruction tables to one commitment through the state, memory and bytecode buses (`doc/leanvm/main.tex`).
//! [`verify`] wraps the `verifier` crate.

use crate::constraints;
use crate::leaf::{self, Block, ColumnClaim, Coord};
use crate::pcs;
use crate::tables::{self, FillCtx, FlushBuilder, SEP_BYTECODE, SEP_MEM, SEP_RANGE, SEP_STATE};
use crate::witness;
use primitives::field::{F64, F128, g_pow};
use primitives::transcript::ProverState;
use verifier::layout::{
    BYTECODE_FINAL_COUNTERS, GLOBAL_COLUMN_BASES, MEMORY_0, MEMORY_1, MEMORY_FINAL_COUNTERS, NUM_GLOBAL_COLUMNS,
    RANGE_FINAL_COUNTERS, RANGE_LOG, TABLE_WIDTHS,
};

mod execute;
mod hints;
mod layout;
mod trace;
pub use execute::{ExecError, Execution, Fault, Memory, execute};

/// Whether a test's cheating prover runs (`execute::cheat`): the prover then proves what does not balance.
#[cfg(test)]
pub(crate) fn cheating() -> bool {
    execute::cheat::REUSE.with(std::cell::Cell::get) || execute::cheat::ORDER.with(|o| o.borrow().is_some())
}
use isa::Program;
pub use isa::{DerefMode, Op, Stats};
pub use layout::*;
pub(crate) use trace::{Drow, Jrow, Krow, Rrow, Srow, Trace, Xrow};

/// Announce the prover's sizes (`log_mem`, every table's row count, the PCS rate) in the proof, from which the
/// verifier rebuilds the layout ([`layout::table_logs`]). The statement, the program and the public input, is not
/// announced: it seeds the transcript.
fn announce_public(ps: &mut ProverState, log_mem: usize, rows: [usize; tables::N_TABLES], log_inv_rate: usize) {
    ps.add_scalar(F128::new(log_mem as u64, 0));
    for n in rows {
        ps.add_scalar(F128::new(n as u64, 0));
    }
    ps.add_scalar(F128::new(log_inv_rate as u64, 0));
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
    /// the prover's ([`Execution::unconstrained_reads`]).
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
/// [`xi_form_base`]).
fn airs<'a>(
    taus: &[usize; tables::N_TABLES],
    bus: &leaf::BusProof,
    cols: &'a [&'a [F64]],
    xi: F128,
) -> Vec<constraints::Air<'a>> {
    let base = xi_form_base();
    let pows = primitives::field::powers(xi, n_xi_powers());
    let offsets = constraints::xi_offsets(tables::tables().iter().map(|t| t.n_constraints()));
    tables::tables()
        .iter()
        .zip(taus)
        .enumerate()
        .map(|(t, (&table, &tau))| {
            let identities = table.constraint(&pows[offsets[t]..][..table.n_constraints()]);
            let bus_forms = (0..verifier::N_BUS_TREES).map(|s| bus.forms[s][t].scaled(pows[base + s]));
            constraints::Air {
                tau,
                cols: &cols[GLOBAL_COLUMN_BASES[t]..][..TABLE_WIDTHS[t]],
                form: constraints::Form::sum(bus_forms.chain([identities])),
            }
        })
        .collect()
}

/// Where the bus forms' `ξ`-powers start: after every table's identities, one power per tree, shared by every table.
/// Shared, the batch's claim is `Σ_s ξ^{base + s}·rem_s`, which the verifier derives from the leaf claims; a power
/// per table would not factor through the trees' totals, and nothing would pin the tables' share of the bus.
pub fn xi_form_base() -> usize {
    tables::tables().iter().map(|t| t.n_constraints()).sum()
}

/// The batch's `ξ`-powers: one per identity, then one per bus tree. Its error is their count less one over `|E|`.
pub fn n_xi_powers() -> usize {
    xi_form_base() + verifier::N_BUS_TREES
}

/// The KECCAK table's claims on its output lanes, which are the Keccak reduction's claim on the permutation's
/// output: the table sumcheck claims every column of the table at one point.
fn keccak_output_claim(
    ps: &mut ProverState,
    table_claims: &[constraints::Claims],
    columns: &[&[F64]],
) -> keccak_gkr::OutputClaim {
    let claims = &table_claims[verifier::layout::OP_KECCAK];
    let base = GLOBAL_COLUMN_BASES[verifier::layout::OP_KECCAK] + tables::keccakt::V_OUT;
    let out: Vec<&[F64]> = (0..verifier::keccak::OUTPUT_WORDS).map(|w| columns[base + w]).collect();
    let (instance, lanes) = crate::shift::prove_shift(ps, &claims.chi, &out);
    keccak_gkr::OutputClaim { instance, lanes }
}

/// Prove the program on `public_input` and `witness` ([`execute`]) at the PCS rate `2^-log_inv_rate`: run it, commit
/// its witness, and prove, in transcript order, the bus, the table sumcheck, the public input's binding, the Keccak
/// reduction and the opening. Returns the proof and the run's [`Stats`], or why no proof was made.
#[tracing::instrument(name = "Prove", skip_all, fields(log_inv_rate))]
pub fn prove(
    program: &Program,
    witness: &[(String, Vec<Vec<F128>>)],
    public_input: [F128; 2],
    log_inv_rate: usize,
) -> Result<(Vec<u8>, Stats), ProveError> {
    if !(pcs::MIN_LOG_INV_RATE..=pcs::MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(ProveError::InvalidRate { log_inv_rate });
    }
    let exec =
        crate::stage!("Execute program", || execute(program, witness, public_input)).map_err(ProveError::Execution)?;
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
            ps.grind(verifier::grinding_bits(n_xi_powers() as u128 - 1));
            let xi = ps.sample();
            constraints::prove(&airs(&l.taus, &bus, &cols, xi), &bus.point, &mut ps)
        });
        (bus, table_claims)
    };
    // The public input's binding (§sec:e2e-pi) sends nothing: its claims are lines in `r_pi` the verifier evaluates
    // itself, numerator one, so no grind.
    let r_pi = ps.sample();
    let output = crate::stage!("Keccak shift", || {
        keccak_output_claim(&mut ps, &table_claims, &w.columns())
    });
    // The output words' last reader was the shift sumcheck.
    drop(std::mem::take(&mut w.virt));
    let mut slots = finish_claims(&w.layout, bus.claims, &table_claims, r_pi);

    // The Keccak reduction ends on two claims on `q_keccak`, which join the one opening: one ring-switched, one a
    // point claim.
    let witness::Placement { offset, n_vars } = w.layout.placements[QKECCAK];
    let openings = crate::stage!("Keccak reduction", || {
        w.keccak_reduction
            .prove(&mut ps, &w.q[offset..][..1 << n_vars], &output)
    });
    let (ring, outputs) = openings.into_pcs_claims(offset);
    slots.extend(outputs);
    crate::stage!("PCS open", || pcs::open(&mut ps, committed, w.q, &slots, &ring));
    Ok((ps.into_proof(), stats))
}

/// Everything the PCS has to open, in the order that feeds the batch's weights:
/// the bus's framework claims, then the table sumcheck's per-table column claims (less the
/// `KECCAK` output lanes', which go to the reduction), then the two public-input limb
/// claims, each located in its committed slot. Every verifier assembles the same list in
/// the same order. The opening needs only each claim's column and point: the values were
/// sent with the claims, or are the verifier's own.
fn finish_claims(
    l: &Layout,
    bus_claims: Vec<ColumnClaim>,
    table_claims: &[constraints::Claims],
    r_pi: F128,
) -> Vec<pcs::StackClaim> {
    let bus = bus_claims.into_iter().map(|c| (c.col, c.point));
    let tables = (0..tables::N_TABLES).flat_map(|t| {
        (GLOBAL_COLUMN_BASES[t]..GLOBAL_COLUMN_BASES[t] + TABLE_WIDTHS[t])
            // the Keccak reduction's claim on the output (`keccak_output_claim`)
            .filter(|&col| {
                !matches!(
                    keccak_value(col),
                    Some(KeccakLane::Output(_) | KeccakLane::Prev(_) | KeccakLane::Index)
                )
            })
            .map(move |col| (col, table_claims[t].chi.clone()))
    });
    let pi = pi_point(r_pi, l);
    let pi = [MEMORY_0, MEMORY_1].map(|col| (col, pi.clone()));
    (bus.chain(tables).chain(pi))
        .map(|(col, point)| slot_claim(l, col, point))
        .collect()
}

/// The point of the public-input binding (§sec:e2e-pi): each committed `MEM` limb at
/// `(r, 0,…,0)` must equal the line through that limb of `pi[0]` and `pi[1]`.
/// The public input is the statement, so the verifier evaluates the lines itself;
/// the prover sends nothing.
fn pi_point(r: F128, l: &Layout) -> Vec<F128> {
    let mut point = vec![F128::ZERO; l.placements[MEMORY_0].n_vars];
    point[0] = r;
    point
}

/// A field element in the `verifier` crate's type, and back: the same limbs, no arithmetic.
pub fn to_scalar(value: &F128) -> verifier::E {
    (*value).into()
}

pub fn from_scalar(value: verifier::E) -> F128 {
    value.into()
}

/// The statement as the 32 bytes the `verifier` crate takes: the two limbs of each half.
pub fn public_input_bytes(public_input: &[F128; 2]) -> [u8; 32] {
    verifier::Digest::from_halves(to_scalar(&public_input[0]), to_scalar(&public_input[1])).0
}

/// Verify a proof against the public statement (program + public input). The `verifier` crate does it: this only
/// builds its inputs.
#[tracing::instrument(name = "Verify", skip_all)]
pub fn verify(
    program: &Program,
    public_input: &[F128; 2],
    proof: &[u8],
) -> Result<verifier::Summary, verifier::VerifierError> {
    verifier::verify_execution(program.bytecode(), &public_input_bytes(public_input), proof)
}

/// Locate a claim on column `col` at `point`: it lives in the slot at `placements[col].offset`,
/// with the claim's point as the low point.
///
/// The columns `q_keccak` carries are virtual: they have no committed placement. A claim
/// `col(r) = v` on one, at the instance point `r`, is the claim on its slot's `2^|r|` words of
/// `q_keccak`, which folds into the one opening like every other point claim.
fn slot_claim(l: &Layout, col: usize, point: Vec<F128>) -> pcs::StackClaim {
    let offset = match keccak_value(col) {
        Some(KeccakLane::Slot(slot)) => l.placements[QKECCAK].offset + (slot << point.len()),
        _ => l.placements[col].offset,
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
    fn set(o: u32, k: F128) -> Op {
        Op::Set { o, k: to_scalar(&k) }
    }

    /// A K-embedded immediate (extension limb zero).
    fn w(x: u64) -> F128 {
        F128::new(x, 0)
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

    /// A two-block hash continued through a token, then the transcript's overwrite step continuing it, a `RANGE` row,
    /// and, with `reuse`, a third row continuing the first state again. The message is 200 bytes in cells 2..19,
    /// padded; the first block (fresh) writes its token at 22, an unrelated hash runs, the second block (odd,
    /// continued) writes the digest at 23 and 24 and
    /// a token at 25, the overwrite step reads cells 2..10 as its rate and writes 26..29.
    fn chained_keccak_program(reuse: bool) -> (Program, Vec<u8>) {
        use primitives::hash::{PAD_FIRST, PAD_LAST};
        let msg: Vec<u8> = (0..200u32).map(|i| (i * 7 + 3) as u8).collect();
        let mut padded = msg.clone();
        padded.resize(272, 0);
        padded[200] ^= PAD_FIRST;
        padded[271] ^= PAD_LAST;
        let cells: Vec<F128> = padded
            .as_chunks::<16>()
            .0
            .iter()
            .map(|c| {
                let w = |k: usize| u64::from_le_bytes(c[8 * k..8 * k + 8].try_into().unwrap());
                F128::new(w(0), w(1))
            })
            .collect();
        let mut prog: Vec<Op> = cells.iter().enumerate().map(|(i, &c)| set(2 + i as u32, c)).collect();
        prog.push(set(19, F128::ZERO));
        let keccak = |m: [u32; 6], run, b8, tok, out, flags| Op::Keccak {
            m,
            run,
            b8,
            tok,
            out,
            imm: 0,
            flags,
        };
        let flags = isa::KeccakFlags::default();
        prog.push(keccak(
            [2, 3, 4, 5, 6, 7],
            8,
            10,
            0,
            20,
            isa::KeccakFlags { more: true, ..flags },
        ));
        // An unrelated hash between the two blocks: the table moves it after the chain.
        prog.push(keccak(
            [3, 3, 3, 3, 3, 3],
            8,
            10,
            0,
            34,
            isa::KeccakFlags { w0: true, ..flags },
        ));
        let second = isa::KeccakFlags {
            in_odd: true,
            cont: true,
            w0: true,
            w1: true,
            more: true,
            ..flags
        };
        prog.push(keccak([10, 11, 12, 13, 14, 15], 16, 18, 22, 23, flags_with(second)));
        let over = isa::KeccakFlags {
            over: true,
            w0: true,
            w1: true,
            more: true,
            ..flags
        };
        prog.push(keccak([2, 3, 4, 5, 6, 7], 8, 19, 25, 26, over));
        prog.push(set(30, w(0xFFFF)));
        prog.push(set(31, w(7)));
        prog.push(Op::Range { o: [30, 31, 19, 30] });
        if reuse {
            prog.push(keccak(
                [2, 3, 4, 5, 6, 7],
                8,
                10,
                22,
                32,
                isa::KeccakFlags {
                    cont: true,
                    w0: true,
                    ..flags
                },
            ));
        }
        while prog.len() < 31 {
            prog.push(set(40 + prog.len() as u32, F128::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        (from_bytecode(prog, 80), msg)
    }

    fn flags_with(flags: isa::KeccakFlags) -> isa::KeccakFlags {
        flags
    }

    /// A message hashed over two blocks through a token is its Keccak-256, the transcript's overwrite step continues the
    /// state, and the proof verifies. A token continued twice is refused.
    #[test]
    fn keccak_chains_through_tokens() {
        let pi = [w(7), w(11)];
        let (program, msg) = chained_keccak_program(false);
        let exec = execute(&program, &[], pi).unwrap();
        let digest: Vec<u8> = [exec.mem.word(23), exec.mem.word(24)]
            .iter()
            .flat_map(|c| [c.c0, c.c1])
            .flat_map(u64::to_le_bytes)
            .collect();
        assert_eq!(digest, primitives::hash::hash(&msg).to_vec());
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("a chained hash verifies");
        let refused = prove(&chained_keccak_program(true).0, &[], pi, crate::pcs::TEST_LOG_INV_RATE);
        assert!(
            matches!(refused, Err(ProveError::Execution(ref e)) if matches!(e.fault, Fault::NotAToken { .. })),
            "{:?}",
            refused.map(drop)
        );
    }

    /// Two hashes of two blocks each, A of the 200-byte message in cells 2..19 and B of the same first block and
    /// another second one (cells 50..59): A's first block writes its token at 22, B's at 42, A's second block its
    /// digest at 23 and 24, B's at 43 and 44.
    fn two_chains_program() -> Program {
        let (prefix, _) = chained_keccak_program(false);
        let mut prog: Vec<Op> = prefix.prog.iter().take(18).copied().collect();
        for c in 0..10u32 {
            prog.push(set(50 + c, w(u64::from(c) * 0x1234_5678_9abc + 1)));
        }
        let keccak = |m: [u32; 6], run, b8, tok, out, flags| Op::Keccak {
            m,
            run,
            b8,
            tok,
            out,
            imm: 0,
            flags,
        };
        let fresh = isa::KeccakFlags {
            more: true,
            ..Default::default()
        };
        let second = isa::KeccakFlags {
            in_odd: true,
            cont: true,
            w0: true,
            w1: true,
            ..Default::default()
        };
        prog.push(keccak([2, 3, 4, 5, 6, 7], 8, 10, 0, 20, fresh));
        prog.push(keccak([2, 3, 4, 5, 6, 7], 8, 10, 0, 40, fresh));
        prog.push(keccak([10, 11, 12, 13, 14, 15], 16, 18, 22, 23, second));
        prog.push(keccak([50, 51, 52, 53, 54, 55], 56, 58, 42, 43, second));
        while prog.len() < 63 {
            prog.push(set(70 + prog.len() as u32, F128::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        from_bytecode(prog, 160)
    }

    /// A prover that lays the rows out in an order of its own, each continued row's input its message on its
    /// predecessor's output there and every digest that row's output, is refused: B's second block spliced after A's
    /// first, continuing A's state, and A's second after B's first. The same prover in the chains' own order is not.
    #[test]
    fn a_spliced_continuation_is_refused() {
        let pi = [w(7), w(11)];
        let program = two_chains_program();
        let prove_in = |order: Vec<usize>| {
            execute::cheat::ORDER.with(|o| *o.borrow_mut() = Some(order));
            let proof = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).map(|(proof, _)| proof);
            execute::cheat::ORDER.with(|o| *o.borrow_mut() = None);
            proof
        };
        let honest = prove_in(vec![0, 2, 1, 3]).expect("the chains' order proves");
        verify(&program, &pi, &honest).expect("the chains' order verifies");
        let spliced = prove_in(vec![0, 3, 1, 2]).expect("a spliced order proves");
        let refused = verify(&program, &pi, &spliced).expect_err("a spliced continuation verifies");
        eprintln!("a spliced continuation: {refused}");
    }

    /// A prover that continues a state twice, the second row right after the first, is refused.
    #[test]
    fn a_token_continued_twice_is_refused() {
        let pi = [w(7), w(11)];
        let (program, _) = chained_keccak_program(true);
        execute::cheat::REUSE.with(|r| r.set(true));
        // The rows: A's first block, the unrelated hash, A's second block, the overwrite step, then a row continuing
        // A's first block's state again, laid out after the overwrite step.
        execute::cheat::ORDER.with(|o| *o.borrow_mut() = Some(vec![0, 2, 3, 4, 1]));
        let proof = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).map(|(proof, _)| proof);
        execute::cheat::ORDER.with(|o| *o.borrow_mut() = None);
        execute::cheat::REUSE.with(|r| r.set(false));
        let proof = proof.expect("a state continued twice proves");
        let refused = verify(&program, &pi, &proof).expect_err("a state continued twice verifies");
        eprintln!("a state continued twice: {refused}");
    }

    /// The last slot in a frame other than main's is an ordinary slot: the machine halts in the
    /// final STATE, so this program reaches the last slot at `fp = g`, executes the JUMP there,
    /// and halts on landing back in main's frame. Its five rows are exactly the walk the state
    /// bus balances (§sec:state), so the verifier accepts the run the prover proves.
    #[test]
    fn halts_in_the_final_state() {
        let pi = [w(7), w(11)];
        let (last_pc, other_fp) = (F128::from(g_pow(7)), F128::from(g_pow(1)));
        let fill = Op::Xor { a: 0, b: 0, c: 0 };
        // The last slot is reached at `fp = g`, which is not main's, so it runs like any other.
        let program = |last| {
            let code = vec![
                set(2, F128::ONE),                // the jump condition, and main's fp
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
        assert_eq!(
            exec.rows(),
            [0, 0, 3, 0, 2, 0, 0],
            "XOR, MUL, SET, DEREF, JUMP, KECCAK, RANGE"
        );
        let (proof, _) = prove(&jumping, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&jumping, &pi, &proof).expect("the verifier accepts the run");

        // With the compiler's SET in the last slot the run has nowhere to go from there, its
        // successor g^8 being no bytecode address.
        let err = execute(&program(set(5, F128::ONE)), &[], pi)
            .err()
            .expect("the run must fail");
        assert!(matches!(err.fault, Fault::HaltOutsideMain { fp: 1 }), "{err}");
    }
}
