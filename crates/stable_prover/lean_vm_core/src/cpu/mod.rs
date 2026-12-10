//! The whole program: its run ([`execute`]), its public layout ([`layout_of`]), and [`prove`], which binds the
//! instruction tables to one commitment through the state, memory and bytecode buses (`doc/leanvm/main.tex`).
//! [`verify`] wraps the `verifier` crate.

use crate::constraints;
use crate::leaf::{self, Block, ColumnClaim, Coord};
use crate::pcs;
use crate::tables::{self, FillCtx, FlushBuilder, SEP_BYTECODE, SEP_MEM, SEP_STATE};
use crate::witness;
use primitives::field::{F64, F128, g_pow};
use primitives::transcript::ProverState;
use verifier::layout::{
    BYTECODE_FINAL_COUNTERS, GLOBAL_COLUMN_BASES, MEMORY_0, MEMORY_1, MEMORY_FINAL_COUNTERS, NUM_GLOBAL_COLUMNS,
    TABLE_WIDTHS,
};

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
    prove_execution(program, exec, public_input, log_inv_rate)
}

/// [`prove`], from the program's run.
fn prove_execution(
    program: &Program,
    exec: Execution,
    public_input: [F128; 2],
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
            ps.grind(verifier::grinding_bits(n_xi_powers() as u128 - 1));
            let xi = ps.sample();
            constraints::prove(&airs(&l.taus, &bus, &cols, xi), &bus.point, &mut ps)
        });
        (bus, table_claims)
    };
    // The virtual columns' last reader was the table sumcheck.
    drop(std::mem::take(&mut w.virt));
    // The public input's binding (§sec:e2e-pi) sends nothing: its claims are lines in `r_pi` the verifier evaluates
    // itself, numerator one, so no grind.
    let r_pi = ps.sample();
    let output = crate::keccak::claims(&mut ps, &table_claims[verifier::layout::OP_KECCAK].chi);
    let slots = finish_claims(&w.layout, bus.claims, &table_claims, r_pi);

    // The Keccak reduction ends on a ring-switched claim on `q_keccak`, which joins the one opening.
    let witness::Placement { offset, n_vars } = w.layout.placements[QKECCAK];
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
/// virtual `KECCAK` columns', which go to the Keccak reduction), then the two public-input limb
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
            // the Keccak reduction's (`keccak::claims`)
            .filter(|&col| !keccak_value(col).is_some_and(KeccakLane::is_virtual))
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

    /// A `KECCAK` without immediate.
    fn keccak(m: [u32; 6], run: u32, b8: u32, cap: u32, out: u32, flags: isa::KeccakFlags) -> Op {
        Op::Keccak {
            m,
            run,
            b8,
            cap,
            out,
            imm: 0,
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
        let cells = padded
            .as_chunks::<16>()
            .0
            .iter()
            .map(|c| u128::from_le_bytes(*c).into());
        let mut prog: Vec<Op> = cells.enumerate().map(|(i, c)| set(2 + i as u32, c)).collect();
        prog.extend((19..23).map(|c| set(c, F128::ZERO)));
        let flags = isa::KeccakFlags::default();
        let first = isa::KeccakFlags {
            st: true,
            out_odd: true,
            ..flags
        };
        prog.push(keccak([2, 3, 4, 5, 6, 7], 8, 10, 19, 30, first));
        prog.extend((0..9).map(|c| Op::Xor {
            a: 30 + c,
            b: 10 + c,
            c: 50 + c,
        }));
        let second = isa::KeccakFlags {
            in_odd: true,
            w0: true,
            w1: true,
            ..flags
        };
        prog.push(keccak([50, 51, 52, 53, 54, 55], 56, 58, 39, 60, second));
        let duplex = isa::KeccakFlags { st: true, ..flags };
        prog.push(keccak([2, 3, 4, 5, 6, 7], 8, 38, 39, 62, duplex));
        while prog.len() < 63 {
            prog.push(set(100 + prog.len() as u32, F128::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        (from_bytecode(prog, 200), msg)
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
        // The duplex step's state, from its cells in the even layout.
        let even = verifier::layout::keccak_cell_lanes(false);
        let mut state = [0u64; primitives::hash::STATE_LANES];
        for (c, &(lo, hi)) in even.iter().enumerate() {
            let word = exec.mem.word(if c < 8 { 2 + c } else { 38 });
            state[lo.unwrap()] = word.c0;
            if let Some(hi) = hi {
                state[hi] = word.c1;
            }
        }
        for c in 0..4 {
            let word = exec.mem.word(39 + c);
            (state[17 + 2 * c], state[18 + 2 * c]) = (word.c0, word.c1);
        }
        primitives::hash::keccak_f(&mut state);
        for (c, &(lo, hi)) in even.iter().enumerate() {
            let limb = |lane: Option<usize>| lane.map_or(0, |l| state[l]);
            assert_eq!(exec.mem.word(62 + c), F128::new(limb(lo), limb(hi)), "rate cell {c}");
        }
        for c in 0..4 {
            assert_eq!(
                exec.mem.word(71 + c),
                F128::new(state[17 + 2 * c], state[18 + 2 * c]),
                "capacity cell {c}"
            );
        }
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("a two-block hash verifies");
        // The second block's input with a capacity bit flipped, its digest that input's.
        let mut exec = execute(&program, &[], pi).unwrap();
        exec.trace.keccak_inputs[1][20] ^= 1;
        let mut out = exec.trace.keccak_inputs[1];
        primitives::hash::keccak_f(&mut out);
        exec.mem.cell_mut(60).word = F128::new(out[0], out[1]);
        exec.mem.cell_mut(61).word = F128::new(out[2], out[3]);
        let (proof, _) = prove_execution(&program, exec, pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect_err("a capacity off its cells verifies");
    }

    /// The cell of 16 bytes.
    fn cell_of(b: &[u8]) -> F128 {
        let mut c = [0u8; 16];
        c[..b.len()].copy_from_slice(b);
        u128::from_le_bytes(c).into()
    }

    fn bytes_of(c: F128) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[..8].copy_from_slice(&c.c0.to_le_bytes());
        out[8..].copy_from_slice(&c.c1.to_le_bytes());
        out
    }

    /// Keccak-256 of `input`, its first 18 bytes.
    fn th(input: &[u8]) -> [u8; 18] {
        primitives::hash::hash(input)[..18].try_into().unwrap()
    }

    /// `x^k v` in K.
    fn xk(v: u64, k: usize) -> u64 {
        (F64(v) * primitives::field::g_pow(k)).0
    }

    /// The flagged rows: a chain start (`start`, `kp`) and a step from its truncated output (`chain`), a right then a
    /// left Merkle parent of the previous truncated output (`node_r`, `node_l`, shifts), a digest (`dig`), and a stream
    /// write (`sw`), each its Keccak-256, and the proof verifies. A cell whose bits a row's form pins to zero is
    /// refused when they are not.
    #[test]
    fn flagged_keccak_rows_prove() {
        let pi = [w(7), w(11)];
        let p: Vec<u8> = (0..18u32).map(|i| (i * 13 + 5) as u8).collect();
        let v: Vec<u8> = (0..18u32).map(|i| (i * 29 + 1) as u8).collect();
        let sib1: Vec<u8> = (0..18u32).map(|i| (i * 31 + 7) as u8).collect();
        let sib2: Vec<u8> = (0..18u32).map(|i| (i * 37 + 11) as u8).collect();
        let r: Vec<u8> = (0..18u32).map(|i| (i * 41 + 3) as u8).collect();
        let (e, i, j) = (0x0102_0304u32, 5u32, 1u32);
        let adrs = |typ: u8, kp: u32, w2: u32, w3: u32| {
            let mut a = vec![0u8; 9];
            a.push(typ);
            a.extend(kp.to_be_bytes());
            a.extend(w2.to_be_bytes());
            a.extend(w3.to_be_bytes());
            a
        };
        let slot = |b: &[u8]| [cell_of(&b[..16]), cell_of(&b[16..])];
        let mut prog = vec![
            set(2, cell_of(&[&[0u8; 8][..], &p[..8]].concat())),
            set(3, cell_of(&p[8..])),
            set(4, w(u64::from(e))), // the key pair word: type 0, then e
            set(5, F128::ZERO),
            set(6, w(1 << 16)),
            set(7, F128::new(0, 0x80 << 56)),
            set(8, F128::ZERO),
            set(9, F128::ZERO),
            set(10, w(1 << 32)),
        ];
        // The capacity of every row, a zero run.
        prog.extend((12..16).map(|c| set(c, F128::ZERO)));
        let keccak = |m: [u32; 6], run, b8, out, imm, flags| Op::Keccak {
            m,
            run,
            b8,
            cap: 12,
            out,
            imm,
            flags,
        };
        let slot_out = isa::KeccakFlags {
            in_odd: true,
            w0: true,
            w1: true,
            trunc: true,
            ..Default::default()
        };
        let f = isa::KeccakFlags::default();
        let step_imm = |i: u32, j: u32| xk(u64::from(i), 24) ^ xk(u64::from(j), 56);
        let mut hints: std::collections::HashMap<u32, Vec<isa::RHint>> = Default::default();
        let free = |name: &str| vec![isa::RHint::KeccakFree { name: name.into() }];
        // A chain start, then a step from it.
        hints.insert(prog.len() as u32, free("start"));
        prog.push(keccak(
            [2, 3, 4, 5, 6, 5],
            8,
            7,
            20,
            step_imm(i, j),
            isa::KeccakFlags {
                kp: true,
                start: true,
                ..slot_out
            },
        ));
        prog.push(keccak(
            [2, 3, 4, 20, 21, 5],
            8,
            7,
            23,
            step_imm(i, j + 1),
            isa::KeccakFlags {
                kp: true,
                chain: true,
                ..slot_out
            },
        ));
        // A right parent at height 3 of the step's output, its left sibling hinted, then a left parent at height 4.
        let leaf = 0b1011_0100u32; // the node index bits
        let window = |z: usize| {
            let (wd, rr) = ((z - 1) / 8, (z - 1) % 8);
            let s = 7 - rr;
            let idx = leaf >> z;
            let big = leaf >> (8 * (wd + 1));
            let sub = idx & ((1 << s) - 1);
            let imm = xk((u64::from(z as u32) << 32) | u64::from(sub), 8 - s);
            (s as u8, idx, big, imm)
        };
        let (s3, i3, big3, imm3) = window(3);
        let (s4, i4, big4, imm4) = window(4);
        assert_eq!(big3, big4);
        prog.push(set(11, F128::new(1 << 25, xk(u64::from(big3), 8))));
        hints.insert(prog.len() as u32, free("sib"));
        prog.push(keccak(
            [2, 3, 11, 23, 24, 10],
            8,
            7,
            26,
            imm3,
            isa::KeccakFlags {
                node_r: true,
                shift: Some(s3),
                ..slot_out
            },
        ));
        hints.insert(prog.len() as u32, free("sib"));
        prog.push(keccak(
            [2, 3, 11, 26, 27, 10],
            8,
            7,
            29,
            imm4,
            isa::KeccakFlags {
                node_l: true,
                shift: Some(s4),
                ..slot_out
            },
        ));
        // A digest: R free, then 114 bytes from cells.
        let mut dig_in = r.clone();
        dig_in.extend((0..114u8).map(|i| i.wrapping_mul(3) ^ 0x5a));
        dig_in.extend([0x01, 0, 0, 0x80]);
        let lanes_from = |a: usize| cell_of(&dig_in[a..a + 16]);
        let d1 = {
            let mut b = dig_in[16..32].to_vec();
            b[0] = 0;
            b[1] = 0;
            cell_of(&b)
        };
        prog.extend([
            set(40, d1),
            set(41, lanes_from(32)),
            set(42, lanes_from(48)),
            set(43, lanes_from(64)),
            set(44, lanes_from(80)),
            set(45, lanes_from(96)),
            set(46, lanes_from(112)),
            set(47, cell_of(&dig_in[128..136])),
        ]);
        hints.insert(prog.len() as u32, free("r"));
        prog.push(keccak(
            [0, 40, 41, 42, 43, 44],
            45,
            47,
            50,
            0,
            isa::KeccakFlags {
                dig: true,
                w0: true,
                w1: true,
                trunc: true,
                ..f
            },
        ));
        // A stream write at byte 6 of two hinted cells, from a chain start.
        // The cells already hold the stream, the step's bytes included: the write pins them.
        let around: Vec<u8> = (0..32u8).map(|i| i * 5 + 9).collect();
        let s0 = th(&[&p[..], &adrs(0, e, i, 0), &v[..]].concat());
        let mut expect = around.clone();
        expect[6..24].copy_from_slice(&s0);
        prog.extend([set(60, cell_of(&expect[..16])), set(61, cell_of(&expect[16..]))]);
        hints.insert(prog.len() as u32, free("start"));
        prog.push(keccak(
            [2, 3, 4, 5, 6, 5],
            8,
            7,
            60,
            step_imm(i, 0),
            isa::KeccakFlags {
                in_odd: true,
                kp: true,
                start: true,
                w0: true,
                w1: true,
                sw: Some(3),
                ..f
            },
        ));
        while prog.len() < 63 {
            prog.push(set(70 + prog.len() as u32, F128::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        let program_of = |prog: Vec<Op>| {
            Program::from(isa::CompiledProgram {
                prog,
                hints: hints.clone(),
                main_frame: 140,
                fn_ranges: Vec::new(),
                src_lines: Vec::new(),
            })
        };
        let program = program_of(prog.clone());
        let witness = vec![
            ("start".to_string(), vec![slot(&v).to_vec(), slot(&v).to_vec()]),
            ("sib".to_string(), vec![slot(&sib1).to_vec(), slot(&sib2).to_vec()]),
            ("r".to_string(), vec![slot(&r).to_vec()]),
        ];
        let exec = execute(&program, &witness, pi).unwrap();
        let step = |jj: u32, x: &[u8]| th(&[&p[..], &adrs(0, e, i, jj), x].concat());
        let s1 = step(j, &v);
        let s2 = step(j + 1, &s1);
        let digest = |at: usize| -> Vec<u8> {
            [bytes_of(exec.mem.word(at)), bytes_of(exec.mem.word(at + 1))].concat()[..18].to_vec()
        };
        assert_eq!(digest(23), s2.to_vec(), "chain");
        let node = |z: u32, idx: u32, l: &[u8], rr: &[u8]| th(&[&p[..], &adrs(2, 0, z, idx), l, rr].concat());
        let n3 = node(3, i3, &sib1, &s2);
        let n4 = node(4, i4, &n3, &sib2);
        assert_eq!(digest(29), n4.to_vec(), "nodes");
        assert_eq!(digest(50), th(&dig_in[..132]).to_vec(), "digest");
        assert_eq!(step(0, &v), s0);
        assert_eq!(
            [bytes_of(exec.mem.word(60)), bytes_of(exec.mem.word(61))].concat(),
            expect,
            "stream write"
        );
        let (proof, _) = prove(&program, &witness, pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("the flagged rows verify");
        // A set bit where a row's form pins zeros: the start's free bytes of lane 7 (cell 6), a parent's sibling or
        // child bytes of lane 9 (cell 10), the digest's free bytes of lane 2 (cell 40), the stream write's unused limb
        // (cell 2).
        for (o, row) in [(6, "start"), (10, "node"), (40, "dig"), (2, "sw")] {
            let mut forged = prog.clone();
            let Some(Op::Set { k, .. }) = forged
                .iter_mut()
                .find(|op| matches!(op, Op::Set { o: at, .. } if *at == o))
            else {
                unreachable!()
            };
            k.c0 ^= 1;
            let refused = execute(&program_of(forged), &witness, pi).err().map(|e| e.fault);
            assert_eq!(refused, Some(Fault::KeccakInput { cell: o }), "{row}");
        }
        // The left parent's input with bit `b` of lane 7 flipped, its writes the outputs of that input: bit 16 is the
        // hinted sibling's, so the proof verifies; bit 0 is the child's, which its read of cell 27 pins, so the
        // verifier refuses it.
        let left = prog
            .iter()
            .position(|op| matches!(op, Op::Keccak { flags, .. } if flags.node_l));
        let flipped = |b: u32| {
            let mut exec = execute(&program, &witness, pi).unwrap();
            let row = exec
                .trace
                .keccak
                .iter()
                .position(|row| Some(row.pc as usize) == left)
                .unwrap();
            exec.trace.keccak_inputs[row][7] ^= 1 << b;
            let mut out = exec.trace.keccak_inputs[row];
            primitives::hash::keccak_f(&mut out);
            exec.mem.cell_mut(29).word = F128::new(out[0], out[1]);
            exec.mem.cell_mut(30).word = F128::new(out[verifier::keccak::PIECE_LANE] & 0xFFFF, 0);
            let (proof, _) = prove_execution(&program, exec, pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
            verify(&program, &pi, &proof)
        };
        flipped(16).expect("another sibling verifies");
        flipped(0).expect_err("a left parent off its child verifies");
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
        assert_eq!(exec.rows(), [0, 0, 3, 0, 2, 0], "XOR, MUL, SET, DEREF, JUMP, KECCAK");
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
