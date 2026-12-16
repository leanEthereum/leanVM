//! Whole-program assembly over GF(2^64) (`doc/leanvm/main.tex`): the instruction tables
//! sharing the state / memory / bytecode buses, bound to one field-valued
//! commitment and verified oracle-free. Addresses, the program counter, and read
//! counts are g-powers, so every increment is a free ×g. Machine-word arithmetic
//! is over `E = F192 = K[y]/(y³+y+1)` (XOR degree 1, MUL_NATIVE degree 2),
//! with each word carried by three committed `K = F64` limbs. `KECCAK` adds the
//! memory/state/bytecode plumbing for one Keccak-f sponge step whose relation
//! is discharged by the Keccak reduction (see [`crate::keccak`]). All
//! challenges and transcript scalars live in the same tower E.

use crate::constraints;
use crate::leaf::{self, Block, ColumnClaim, Coord};
use crate::pcs;
use crate::tables::{self, FillCtx, SEP_BYTECODE, SEP_MEM, SEP_STATE};
use crate::transcript::ProverState;
use crate::witness;
use primitives::field::{F64, F192, g_pow};
use verifier::layout::{
    BYTECODE_FINAL_COUNTERS, GLOBAL_COLUMN_BASES, KeccakColumn, MEMORY_0, MEMORY_1, MEMORY_2, MEMORY_COLUMNS,
    MEMORY_FINAL_COUNTERS, N_COLUMNS, NUM_GLOBAL_COLUMNS, TABLE_WIDTHS, block_kappa_sources, keccak_column,
};
use verifier::{n_xi_powers, xi_form_base, xi_offsets};

mod execute;
pub mod hints;
mod layout;
mod segments;
mod trace;
pub(crate) use execute::Cell;
pub use execute::{ExecError, Execution, Fault, Memory, execute};
use isa::Program;
pub use isa::{DerefMode, Op, Stats};
pub use layout::*;
pub(crate) use trace::{Drow, Jrow, Krow, Rows, Srow, Trace, Xrow};

/// Announce the prover's sizes (the memory's cells, every table's row count, the PCS rate) by
/// writing them onto the scalar stream, which binds them into the state and lets the
/// verifier reconstruct the layout, every table's height following from its rows. The
/// public statement (program + input) is not announced here; it seeds the transcript at
/// construction (the program's Fiat-Shamir IV). The boundary states are derived from the
/// program, so they need no binding.
fn announce_public(ps: &mut ProverState, memory_cells: usize, rows: [usize; tables::N_TABLES], log_inv_rate: usize) {
    ps.add_scalar(F192::new(memory_cells as u64, 0, 0));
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
    /// the prover's. A placed `KECCAK` write's kept bytes escape this check:
    /// [`Execution::unconstrained_reads`] says how the program pins them.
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

/// Per side, which table (if any) owns each bus block, as `(table, column base)`.
type BlockOwners = [Vec<Option<(usize, usize)>>; 3];
/// Each table's `(column base, committed column count)` in the global schema.
type TableSpans = Vec<(usize, usize)>;

/// Blocks sourced from a table's height belong to it; the boundary, memory and
/// bytecode blocks belong to none and keep their own column claims at ζ.
fn block_owners(log_bytecode: usize, sides: [usize; 3]) -> BlockOwners {
    let src = block_kappa_sources(log_bytecode);
    let mut it = src
        .into_iter()
        .map(|(source, _)| source.checked_sub(2).map(|t| (t, GLOBAL_COLUMN_BASES[t])));
    sides.map(|n| it.by_ref().take(n).collect())
}

/// The bus's public wiring: per side which table owns each block, and each table's
/// column span. Derived from the program and the announced layout alone, so a
/// verifier builds the same one.
fn bus_wiring(program: &Program, l: &Layout) -> (BlockOwners, TableSpans) {
    let owners = block_owners(
        crate::log2_strict_usize(program.prog.len()),
        [l.push.len(), l.pull.len(), l.count.len()],
    );
    (owners, table_spans())
}

/// The table sumcheck carries every committed column of a table, because its bus
/// forms reference the flushed ones and its constraint the rest.
fn table_spans() -> TableSpans {
    GLOBAL_COLUMN_BASES.into_iter().zip(TABLE_WIDTHS).collect()
}

/// The per-table inputs to the table sumcheck (§constraints), in schema order: each
/// table's committed columns and its summand as one form over them (its identities
/// weighted by its own `ξ`-range, its bus forms, one per tree, by the shared powers at
/// [`xi_form_base`]), as the verifier's `tables` lay the powers out.
fn airs<'a>(
    taus: &[usize; tables::N_TABLES],
    bus: &leaf::BusProof,
    cols: &'a [&'a [F64]],
    spans: &[(usize, usize)],
    verifier_tables: &[verifier::layout::Table],
    xi: F192,
) -> Vec<constraints::Air<'a>> {
    let base = xi_form_base(verifier_tables);
    let pows = primitives::field::powers(xi, n_xi_powers(verifier_tables));
    let offsets = xi_offsets(verifier_tables);
    tables::tables()
        .iter()
        .zip(taus.iter().zip(spans))
        .enumerate()
        .map(|(t, (&table, (&tau, &(start, n))))| {
            let identities = table.constraint(&pows[offsets[t]..][..verifier_tables[t].n_constraints()]);
            let bus_forms = (0..verifier::N_BUS_TREES).map(|s| bus.forms[s][t].scaled(pows[base + s]));
            constraints::Air {
                tau,
                cols: &cols[start..start + n],
                form: leaf::BusForm::sum(bus_forms.chain([identities])),
            }
        })
        .collect()
}

/// The KECCAK table's claims on its output and input words at its point, as the Keccak reduction's claims on the
/// permutation's output and on the committed block (`verifier`'s `keccak_claims`): an `eq` table over
/// [`verifier::KECCAK_WORD_BITS`] challenges weighs the words.
fn keccak_output_claim(ps: &mut ProverState, table_claims: &[constraints::Claims]) -> keccak_gkr::OutputClaim {
    use verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS};
    let claims = &table_claims[verifier::layout::OP_KECCAK];
    let weights = primitives::multilinear::eq_table(&ps.sample_vec(verifier::KECCAK_WORD_BITS));
    let (out, input) = (
        &weights[..OUTPUT_WORDS],
        &weights[verifier::KECCAK_INPUT_BASE..][..INPUT_WORDS],
    );
    let out_evals = &claims.evals[tables::keccakt::V_OUT..][..OUTPUT_WORDS];
    // A verifier helper's weights of the word weights `words`, in the prover's field.
    let scalars = |words: &[F192], weights: fn(&[verifier::E]) -> Vec<verifier::E>| -> Vec<F192> {
        let words: Vec<_> = words.iter().map(to_scalar).collect();
        weights(&words).into_iter().map(from_scalar).collect()
    };
    keccak_gkr::OutputClaim {
        instance: claims.chi.clone(),
        weights: scalars(out, verifier::keccak::output_weights),
        value: out.iter().zip(out_evals).map(|(&w, &v)| w * v).sum(),
        block_weights: scalars(input, verifier::keccak::input_weights),
    }
}

/// Prove the program on the given public input and witness ([`execute`]): run it (witness generation),
/// then write the proof's bytes, everything the verifier reads. Returns the proof and the
/// run [`Stats`], or why no proof was made ([`ProveError`]). `log_inv_rate`
/// selects the PCS rate and is announced in the Fiat-Shamir transcript before
/// the commitment.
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
    let (exec, keccak_blocks) = crate::stage!("Execute program", || {
        crate::keccak::while_executing(|step| execute::execute_with(program, witness, public_input, step))
    });
    let exec = exec.map_err(ProveError::Execution)?;
    // A live value that came from outside the constraint system would make the proof
    // about a weaker statement than the program text, so it is refused here, on the one
    // path every proof takes, rather than left to whichever test happens to look.
    if !exec.unconstrained_reads.is_empty() {
        return Err(ProveError::UnconstrainedReads(exec.unconstrained_reads));
    }
    // The layout follows from the run's sizes alone: a run past the window is refused
    // before its witness is built.
    let layout = layout_of(
        crate::log2_strict_usize(program.prog.len()),
        verifier::layout::memory_cells(exec.mem_used as u64) as usize,
        exec.trace.row_counts(),
        public_input,
    );
    if layout.shape.mu > pcs::MAX_STACKED_LOG {
        return Err(ProveError::WitnessOutOfRange {
            log_committed: layout.shape.mu,
        });
    }
    let cycles = exec.cycles;
    let mut w = crate::stage!("Build witness", || build(program, &exec, layout, keccak_blocks));
    let memory_used = exec.mem_used;
    drop(exec);
    let committed_size = w.committed_size();
    // The public statement (program digest + input) seeds the transcript, so
    // every challenge depends on the exact program and public input.
    let mut ps = ProverState::new(
        verifier::Digest(program.bytecode().fiat_shamir_iv()).words(),
        verifier::Digest(public_input_bytes(&public_input)).words(),
    );

    // Announce the prover's sizes, then commit and take the commitment's OOD sample, before any other challenge.
    announce_public(&mut ps, w.layout.memory_cells, w.layout.rows, log_inv_rate);
    let committed = crate::stage!("Commit", || {
        pcs::commit(&mut ps, &w.q, w.layout.shape, log_inv_rate)
    });

    // KECCAK (§keccak), single PCS: q_keccak is ALWAYS a column in `w.q` (the
    // KECCAK table is filled to the reduction's floor, so the proof shape is uniform
    // and there is no has/hasn't-KECCAK fork). The Keccak reduction's claims and
    // EVERY leanVM point claim are discharged together by ONE
    // WHIR over this commitment (below). Input lanes and output words bind through the
    // memory bus: their value columns route to q_keccak (inputs) and to the reduction's
    // output claim (outputs), so no separate pin claims are needed.
    let (owners, spans) = bus_wiring(program, &w.layout);
    // The columns are windows into `w.q`, so both stages read them in place: the
    // table sumcheck builds a table's few `E` state columns from them on the round
    // it joins and never writes the K-columns back.
    let (bus, table_claims) = {
        let l = &w.layout;
        let cols = w.columns();
        let memory = w.memory();
        let bus = crate::stage!("Prove bus", || {
            leaf::prove_balance(
                &l.push,
                &l.pull,
                &l.count,
                &cols,
                &memory,
                program.stacked_bytecode(),
                &owners,
                &spans,
                &mut ps,
            )
        });
        let table_claims = crate::stage!("Prove constraints", || {
            // One sumcheck for every table (§constraints).
            // The eq point is the bus GKR's ζ, not a fresh one: that is what lets the
            // batch settle the bus forms alongside the constraints.
            let verifier_tables = verifier::layout::tables();
            let xi = ps.sample();
            constraints::prove(
                &airs(&l.taus, &bus, &cols, &spans, &verifier_tables, xi),
                &bus.point,
                &mut ps,
            )
        });
        (bus, table_claims)
    };
    // The table sumcheck was the virtual columns' and the arena's last reader.
    drop(std::mem::take(&mut w.virt));
    drop(std::mem::take(&mut w.arena));

    // The PI binding (§sec:e2e-pi) transmits nothing: its claims are the public
    // input's limb lines at `r_pi`, which the verifier evaluates itself. `r_pi`
    // is still a challenge, squeezed after the commitment so the memory cannot
    // be chosen to fit it.
    let r_pi = ps.sample();
    let output = keccak_output_claim(&mut ps, &table_claims);
    let l = &w.layout;
    // Memory binds every step's input and output words. Their value columns have no
    // placement: the input lanes route to q_keccak through `slot_claims`, the virtual
    // columns' claims are the Keccak reduction's.
    let slots = finish_claims(l, bus.claims, &table_claims, r_pi);

    // Run the Keccak reduction over the witness rebuilt from q_keccak's input
    // states; it ends on a ring-switched claim on the committed `q_keccak`,
    // discharged by the PCS below in the SAME WHIR as every leanVM point claim.
    let keccak_reduction = w.keccak_reduction;
    let (offset, n_vars) = w.layout.window(QKECCAK);
    let q_keccak = &w.q[offset..][..1 << n_vars];
    let opening = crate::stage!("Keccak reduction", || {
        keccak_reduction.prove(&mut ps, q_keccak, &output)
    });
    let ring = opening.into_pcs_claims(offset);
    crate::stage!("PCS open", || { pcs::open(&mut ps, committed, w.q, &slots, &ring) });
    Ok((
        ps.into_proof(),
        Stats {
            cycles,
            table_heights: w.layout.rows,
            total_committed: committed_size,
            memory_used,
        },
    ))
}

/// Everything the PCS has to open, in the ORDER that feeds the batch's weights:
/// the bus's framework claims, then the table sumcheck's per-table column claims (less the
/// virtual `KECCAK` columns', which go to the Keccak reduction), then the three public-input limb
/// claims, each located in its committed slot. Every verifier assembles the same list in
/// the same order.
fn finish_claims(
    l: &Layout,
    bus_claims: Vec<ColumnClaim>,
    table_claims: &[constraints::Claims],
    r_pi: F192,
) -> Vec<pcs::StackClaim> {
    let mut claims = bus_claims;
    claims.reserve(N_COLUMNS - NUM_GLOBAL_COLUMNS);
    for (t, table) in tables::tables().iter().enumerate() {
        for c in 0..table.n_committed_columns() {
            let col = GLOBAL_COLUMN_BASES[t] + c;
            if keccak_column(col).is_some_and(KeccakColumn::is_virtual) {
                continue; // the Keccak reduction's (`keccak_output_claim`)
            }
            claims.push(ColumnClaim {
                col,
                point: table_claims[t].chi.clone(),
                value: table_claims[t].evals[c],
            });
        }
    }
    claims.extend(bind_pi_claim(r_pi, l));
    slot_claims(l, claims)
}

/// The public-input binding (§sec:e2e-pi): each committed `MEM` limb at
/// `(r, 0,…,0)` must equal the line through that limb of `pi[0]` and `pi[1]`.
/// The public input is the statement, so both sides evaluate the lines
/// themselves and build byte-identical claims from their layouts; the prover
/// sends nothing.
fn bind_pi_claim(r: F192, l: &Layout) -> [ColumnClaim; 3] {
    let [a, b] = l.pi;
    let limbs = [(a.c0, b.c0), (a.c1, b.c1), (a.c2, b.c2)];
    let mut point = vec![F192::ZERO; l.log_mem];
    point[0] = r;
    [MEMORY_0, MEMORY_1, MEMORY_2].map(|col| {
        let (x, y) = limbs[col - MEMORY_0];
        ColumnClaim {
            col,
            point: point.clone(),
            value: primitives::multilinear::interp_k(F64(x), F64(y), r),
        }
    })
}

/// A field element in the `verifier` crate's type, and back: the same limbs, no arithmetic.
pub fn to_scalar(value: &F192) -> verifier::E {
    verifier::E::new(value.c0, value.c1, value.c2)
}

pub fn from_scalar(value: verifier::E) -> F192 {
    F192::new(value.c0, value.c1, value.c2)
}

/// The statement as the 32 bytes the `verifier` crate takes: the two low limbs of each half, whose top limb is zero.
pub fn public_input_bytes(public_input: &[F192; 2]) -> [u8; 32] {
    assert!(
        public_input.iter().all(|half| half.c2 == 0),
        "a public input half is 128 bits"
    );
    let words = public_input.map(|half| [half.c0, half.c1]);
    let mut bytes = [0; 32];
    for (chunk, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words.as_flattened()) {
        *chunk = word.to_le_bytes();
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

/// Lift `ColumnClaim`s to located PCS claims: a claim on column `c` lives in
/// the slot at the column's offset, with the claim's point as the low point.
///
/// The columns `q_keccak` carries are virtual: they have no committed placement. A claim
/// `col(r) = v` on one (at the `n_log`-dim instance point `r`) is re-routed to the equal
/// `q_keccak` slot evaluation: an ordinary claim on the committed `QKECCAK` column at the
/// point whose low coords are `r` and whose next `SLOT_LOG` are the slot's bits. No
/// downstream special-casing: it folds into the one opening like every other point claim.
fn slot_claims(l: &Layout, claims: Vec<ColumnClaim>) -> Vec<pcs::StackClaim> {
    claims
        .into_iter()
        .map(|c| {
            // A KECCAK value column (always virtual): its bus claim at instance point
            // `c.point` is a claim on the slot's `2^n_log` words of QKECCAK.
            if let Some(KeccakColumn::Slot(slot)) = keccak_column(c.col) {
                return pcs::StackClaim::Point {
                    offset: l.window(QKECCAK).0 + (slot << c.point.len()),
                    low_point: c.point,
                    value: c.value,
                };
            }
            // A table column's claim, on the column zero past its runs: each run weighed by its selector.
            if let Some(runs) = &l.runs[c.col] {
                let pieces = (runs.iter())
                    .map(|&(first, p)| {
                        let selector = leaf::piece_selector(first as usize, p.variables, &c.point);
                        (p.index as usize, c.point[..p.variables].to_vec(), selector)
                    })
                    .collect();
                return pcs::StackClaim::Jagged { pieces, value: c.value };
            }
            // A memory column's claim, on the column zero past its cells: each piece weighed by its selector.
            if c.col < MEMORY_COLUMNS {
                let pieces = (l.memory.iter())
                    .map(|piece| {
                        let selector = leaf::piece_selector(piece.first as usize, piece.variables, &c.point);
                        (
                            piece.index[c.col] as usize,
                            c.point[..piece.variables].to_vec(),
                            selector,
                        )
                    })
                    .collect();
                return pcs::StackClaim::Jagged { pieces, value: c.value };
            }
            pcs::StackClaim::Point {
                offset: l.window(c.col).0,
                low_point: c.point,
                value: c.value,
            }
        })
        .collect()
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
        F192::from(F64(x))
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
        assert_eq!(
            exec.trace.row_counts(),
            [0, 0, 3, 0, 2, 0],
            "XOR, MUL, SET, DEREF, JUMP, KECCAK"
        );
        let (proof, _) = prove(&jumping, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&jumping, &pi, &proof).expect("the verifier accepts the run");

        // With the compiler's SET in the last slot the run has nowhere to go from there, its
        // successor g^8 being no bytecode address.
        let err = execute(&program(set(5, F192::ONE)), &[], pi)
            .err()
            .expect("the run must fail");
        assert!(matches!(err.fault, Fault::HaltOutsideMain { fp: 1 }), "{err}");
    }

    /// A memory of `2^13 + 2^11 + 2^10` cells, the least covering a write to cell `2^13 + 2^11`, is committed in three
    /// pieces, and the bus seeds and finalizes those cells alone: the verifier accepts the run.
    #[test]
    fn memory_in_three_pieces_verifies() {
        let pi = [w(7), w(11)];
        let far = (1 << 13) + (1 << 11);
        let (last_pc, other_fp) = (F192::from(g_pow(7)), F192::from(g_pow(1)));
        let fill = Op::Xor { a: 0, b: 0, c: 0 };
        let code = vec![
            set(2, F192::ONE),
            set(3, last_pc),
            set(4, other_fp),
            set(far, w(5)),
            Op::Jump { oc: 2, od: 3, of: 4 }, // -> (g^7, g)
            fill,
            fill,
            Op::Jump { oc: 1, od: 2, of: 1 }, // -> (g^7, g^0)
        ];
        let program = from_bytecode(code, far + 1);
        let exec = execute(&program, &[], pi).expect("the run halts in the final state");
        let cells = verifier::layout::memory_cells(exec.mem_used as u64);
        assert_eq!(cells, (1 << 13) + (1 << 11) + (1 << 10));
        let (proof, stats) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        assert_eq!(stats.memory_used, far as usize + 1);
        verify(&program, &pi, &proof).expect("the verifier accepts the run");
    }
}
