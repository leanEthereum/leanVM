//! The verifier of a circuit's proof: leanVM's walk of the protocol, over a circuit's tables.

use std::collections::BTreeMap;

use super::{Circuit, CircuitLayout, Column, Direction, Expr, Flush, Structure, Table};
use crate::bus::{N_TREES, bus_grinding_bits, verify_gkr_grand_products};
use crate::field::{E, ONE, ZERO, powers};
use crate::hash::{Digest, STATE_LANES};
use crate::keccak::verify_keccak;
use crate::layout::BUS_BITS;
use crate::multilinear::{Placement, dot, eq_eval, eq_kernel, stack_offsets};
use crate::ring_switch::ring_switch;
use crate::transcript::{Transcript, grinding_bits, sumcheck};
use crate::{
    MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, OOD_GRINDING_BITS, StackClaim, VerifierError, read_ood, require,
    verify_stacked_opening,
};

/// One flush of one table, as a block of a bus tree.
struct Block<'a> {
    table: usize,
    flush: &'a Flush,
    selector: E,
}

/// Each bus tree's blocks, as their table and flush.
type SideBlocks<'a> = [Vec<(usize, &'a Flush)>; 2];

/// The bus's blocks in the prover's order: the public tuple then each table's pushes on the push tree, each table's
/// pulls on the pull tree, nothing on the count tree.
/// Returns each tree's block sizes, then the tables' blocks.
fn bus_blocks(circuit: &Circuit) -> ([Vec<usize>; 2], SideBlocks<'_>) {
    let mut sizes = [vec![0], Vec::new()];
    let mut blocks: SideBlocks = [Vec::new(), Vec::new()];
    for (t, table) in circuit.tables.iter().enumerate() {
        for flush in &table.flushes {
            let side = usize::from(flush.direction == Direction::Pull);
            sizes[side].push(table.log_height);
            blocks[side].push((t, flush));
        }
    }
    (sizes, blocks)
}

/// The depth of the bus's trees: the deeper of the push and pull stacks.
pub fn bus_depth(circuit: &Circuit) -> usize {
    let (sizes, _) = bus_blocks(circuit);
    sizes.iter().map(|s| stack_offsets(s).1).max().unwrap_or(0)
}

/// A table row's leaf on a block: the fingerprint `beta + sum_x weights_x coord_x`, or `1 + gate (1 + fingerprint)`
/// for a gated flush.
fn leaf(flush: &Flush, weights: &[E], beta: E, column: impl Fn(usize) -> E + Copy) -> E {
    let fingerprint = beta + dot(&weights[..flush.coords.len()], &evals(&flush.coords, column));
    match flush.gate {
        None => fingerprint,
        Some(gate) => ONE + column(gate) * (ONE + fingerprint),
    }
}

fn evals(exprs: &[Expr], column: impl Fn(usize) -> E + Copy) -> Vec<E> {
    exprs.iter().map(|e| e.eval(column)).collect()
}

/// A polynomial in a table's structure columns, by the sorted structure columns of each monomial: the value of a
/// table's polynomial on its padding rows, where every other column holds its padding value.
type PaddingPoly = BTreeMap<Vec<usize>, E>;

fn padding_poly(table: &Table, e: &Expr) -> PaddingPoly {
    let mut out = PaddingPoly::new();
    for &(m, c) in e.terms() {
        let mut coeff = E::from(c);
        let mut structure = Vec::new();
        for column in m.columns() {
            match table.columns[column] {
                Column::Structure(_) => structure.push(column),
                _ => coeff = coeff * table.padding[column],
            }
        }
        structure.sort_unstable();
        *out.entry(structure).or_insert(ZERO) += coeff;
    }
    out
}

/// `sum_{z >= rows} eq(point, z) (leaf(z) + 1)` for a table's block: what its padding rows add to the sum its form
/// owes against the identity their leaves hold.
fn padding_correction(table: &Table, flush: &Flush, weights: &[E], beta: E, point: &[E]) -> E {
    let mut poly = PaddingPoly::from([(Vec::new(), beta + ONE)]);
    for (coord, &w) in flush.coords.iter().zip(weights) {
        for (monomial, c) in padding_poly(table, coord) {
            *poly.entry(monomial).or_insert(ZERO) += w * c;
        }
    }
    if let Some(gate) = flush.gate {
        // A gated leaf plus one is `gate (1 + fingerprint)`. A committed gate is zero on a padding row, whose leaf is
        // then the identity; a structure gate stays symbolic, and the fingerprint is linear, so the product is of
        // degree two in the structure columns.
        if table.columns[gate] == Column::Committed {
            return ZERO;
        }
        poly = poly
            .into_iter()
            .map(|(mut monomial, c)| {
                monomial.push(gate);
                monomial.sort_unstable();
                (monomial, c)
            })
            .collect();
    }
    let structure = |c: usize| match &table.columns[c] {
        Column::Structure(s) => s,
        _ => unreachable!("only structure columns stay symbolic"),
    };
    // A monomial with a registered column vanishes on the padding rows.
    poly.retain(|monomial, _| !monomial.iter().any(|&c| structure(c).vanishes_from(table.rows)));
    E::sum(poly.into_iter().map(|(monomial, coeff)| {
        let product = monomial
            .iter()
            .fold(Structure::constant(crate::field::K(1)), |acc, &c| {
                acc.times(structure(c))
            });
        coeff * product.suffix_sum(point, table.rows)
    }))
}

/// The claims of a circuit's one stacked opening: the ring-switched one, one per placed column, the Keccak
/// reduction's on the committed outputs, and the OOD sample.
pub fn stacked_claims(layout: &CircuitLayout) -> usize {
    let columns: usize = layout.placements.iter().flatten().filter(|p| p.is_some()).count();
    1 + columns + usize::from(layout.keccak.1.segments() > 1) + 1
}

/// Verify that `proof` shows `circuit` satisfied on the 32-byte `public_input`.
///
/// # Errors
///
/// The first check the proof fails, or a shape error if the circuit is not well formed.
pub fn verify_circuit(circuit: &Circuit, public_input: &[u8; 32], proof: &crate::Proof) -> Result<(), VerifierError> {
    verify_circuit_with_iv(circuit, circuit.fiat_shamir_iv(), public_input, proof)
}

/// A proof's table sumcheck point (LSB-first, as the recursion reads it) and every table's column evaluations at it,
/// read by replaying the transcript up to the table sumcheck's terminal, which this does not check: a prover's helper
/// to precompute what a recursion node reads, never a verdict.
///
/// # Errors
///
/// If the proof runs out of scalars or fails a grind, or the circuit is not well formed.
pub fn table_claims(
    circuit: &Circuit,
    iv: Digest,
    public_input: &[u8; 32],
    proof: &crate::Proof,
) -> Result<(Vec<E>, Vec<Vec<E>>), VerifierError> {
    let layout = CircuitLayout::new(circuit)?;
    let mut transcript = Transcript::new(proof, iv, Digest(*public_input), true);
    let _rate = transcript.next_scalar()?;
    let _root = transcript.next_scalars(2)?;
    let _ood = read_ood(&mut transcript, layout.stack_log, OOD_GRINDING_BITS)?;
    let depth = bus_depth(circuit);
    require(depth < 64, VerifierError::AnnouncedTableSizes)?;
    transcript.grind_check(bus_grinding_bits(depth))?;
    let _weights = transcript.samples(1 << BUS_BITS);
    let _beta = transcript.sample();
    let _ = verify_gkr_grand_products(depth, &mut transcript)?;
    let n_constraints: usize = circuit.tables.iter().map(|t| t.constraints.len()).sum();
    transcript.grind_check(grinding_bits((n_constraints + N_TREES) as u128 - 1))?;
    let _xi = transcript.sample();
    let n_rounds = circuit.tables.iter().map(|t| t.log_height).max().unwrap_or(0);
    let (challenges, _claim) = sumcheck(&mut transcript, ZERO, 4, &vec![None; n_rounds])?;
    let point: Vec<E> = challenges.into_iter().rev().collect();
    let mut evaluations = Vec::with_capacity(circuit.tables.len());
    for table in &circuit.tables {
        evaluations.push(transcript.next_scalars(table.width())?);
    }
    Ok((point, evaluations))
}

/// The verification of a circuit's proof with its Fiat-Shamir IV computed beforehand, once per circuit: its
/// verification key.
///
/// # Errors
///
/// The first check the proof fails, or a shape error if the circuit is not well formed.
/// An IV that is not the circuit's fails every honest proof.
pub fn verify_circuit_with_iv(
    circuit: &Circuit,
    iv: Digest,
    public_input: &[u8; 32],
    proof: &crate::Proof,
) -> Result<(), VerifierError> {
    require(circuit.validate().is_ok(), VerifierError::CircuitShape)?;
    let layout = CircuitLayout::new(circuit)?;
    let mut transcript = Transcript::new(proof, iv, Digest(*public_input), true);

    // 1] the PCS rate, then the commitment and its OOD sample.
    let rate = transcript.next_scalar()?;
    require(rate.c1 == 0, VerifierError::AnnouncedHighLimb)?;
    require(
        (MIN_LOG_INV_RATE as u64..=MAX_LOG_INV_RATE as u64).contains(&rate.c0),
        VerifierError::PcsInverseRate,
    )?;
    let halves = transcript.next_scalars(2)?;
    let root = Digest::from_halves(halves[0], halves[1]);
    let ood = read_ood(&mut transcript, layout.stack_log, OOD_GRINDING_BITS)?;

    // 2] the bus: the grind and the fingerprint, then the batched GKR over the push, pull and count trees.
    let (sizes, sides) = bus_blocks(circuit);
    let depth = bus_depth(circuit);
    require(depth < 64, VerifierError::AnnouncedTableSizes)?;
    transcript.grind_check(bus_grinding_bits(depth))?;
    let weights = transcript.samples(1 << BUS_BITS);
    let beta = transcript.sample();
    let (count_root, zeta, tree_values) = verify_gkr_grand_products(depth, &mut transcript)?;
    require(count_root != ZERO, VerifierError::BusCountZero)?;

    // What the tables owe each tree: its leaf claim, less the public tuple's leaf, the identity outside every block,
    // and the identity the padding rows hold where the tables' forms sum their padding rows.
    let mut blocks: [Vec<Block>; 2] = [Vec::new(), Vec::new()];
    let mut totals = Vec::with_capacity(N_TREES);
    for side in 0..2 {
        let (offsets, _) = stack_offsets(&sizes[side]);
        let selector = |b: usize| {
            Placement {
                variables: sizes[side][b],
                index: offsets[b],
            }
            .eq_above(&zeta)
        };
        let mut total = tree_values[side] + ONE;
        let framework = usize::from(side == 0);
        if side == 0 {
            let tuple = circuit.public_tuple(public_input).map(E::from);
            total += selector(0) * (ONE + beta + dot(&weights[..tuple.len()], &tuple));
        }
        for (b, &(t, flush)) in sides[side].iter().enumerate() {
            let table = &circuit.tables[t];
            let selector = selector(framework + b);
            total += selector * (ONE + padding_correction(table, flush, &weights, beta, &zeta[..table.log_height]));
            blocks[side].push(Block {
                table: t,
                flush,
                selector,
            });
        }
        totals.push(total);
    }
    // The count tree has no block: every leaf is the identity, and the tables owe it nothing.
    totals.push(tree_values[2] + ONE);

    // 3] the table sumcheck over every table at the bus point: each table's constraints by its own range of xi's
    // powers, then each tree's forms by the tree's power, which every table shares.
    let n_constraints: usize = circuit.tables.iter().map(|t| t.constraints.len()).sum();
    let n_powers = n_constraints + N_TREES;
    transcript.grind_check(grinding_bits(n_powers as u128 - 1))?;
    let xi = transcript.sample();
    let xi_powers = powers(xi, n_powers);
    let (constraint_powers, form_powers) = xi_powers.split_at(n_constraints);
    let heights: Vec<usize> = circuit.tables.iter().map(|t| t.log_height).collect();
    let n_rounds = heights.iter().copied().max().unwrap_or(0);
    let target = dot(form_powers, &totals);
    let (challenges, claim) = sumcheck(&mut transcript, target, 4, &vec![None; n_rounds])?;
    let point: Vec<E> = challenges.into_iter().rev().collect();
    let weights_of_tables = crate::bus::table_weights(&heights, &point, &zeta);
    let mut evaluations = Vec::with_capacity(circuit.tables.len());
    for table in &circuit.tables {
        evaluations.push(transcript.next_scalars(table.width())?);
    }
    let mut terminal = ZERO;
    let mut cursor = 0;
    for (t, table) in circuit.tables.iter().enumerate() {
        let values = &evaluations[t];
        let table_point = &point[..table.log_height];
        let registered = table
            .columns
            .iter()
            .any(|c| matches!(c, Column::Structure(s) if s.registered.is_some()));
        let kernel = if registered { eq_kernel(table_point) } else { Vec::new() };
        for (c, column) in table.columns.iter().enumerate() {
            if let Column::Structure(s) = column {
                require(
                    s.mle_with_kernel(table_point, &kernel) == values[c],
                    VerifierError::StructureEvaluation,
                )?;
            }
        }
        let column = |c: usize| values[c];
        let constraints = evals(&table.constraints, column);
        let mut summand = dot(&constraint_powers[cursor..cursor + constraints.len()], &constraints);
        cursor += constraints.len();
        for (side, blocks) in blocks.iter().enumerate() {
            let form = E::sum(
                blocks
                    .iter()
                    .filter(|b| b.table == t)
                    .map(|b| b.selector * leaf(b.flush, &weights, beta, column)),
            );
            summand += form_powers[side] * form;
        }
        terminal += weights_of_tables[t] * summand;
    }
    require(terminal == claim, VerifierError::TableSumcheckTerminal)?;

    // 4] the Keccak reduction from the output lanes at the Keccak table's point, then the ring switch, under the
    // grind the stacked opening's claim count needs.
    let k = circuit.keccak.table;
    let (q, shape) = layout.keccak;
    let table = &circuit.tables[k];
    let mut output = [ZERO; STATE_LANES];
    for (c, column) in table.columns.iter().enumerate() {
        if let Column::KeccakOut(l) = column {
            output[*l] = evaluations[k][c];
        }
    }
    let openings = verify_keccak(&mut transcript, shape, &point[..table.log_height], &output)?;
    let keccak_outputs = (openings.outputs).map(|(point, value)| (q.stack_point(&point, layout.stack_log), value));
    let (input_point, slices) = openings.inputs;
    let batch_bits = crate::batch_grinding_bits(stacked_claims(&layout));
    let (target, weight, grind) = ring_switch(input_point, &slices, batch_bits, &mut transcript)?;
    let mut stack_claims: Vec<StackClaim> =
        vec![(Box::new(move |x| q.eq_above(x) * weight(&x[..q.variables])), target)];

    // 5] every committed column at its table's point, the Keccak reduction's claim on the committed outputs, the OOD
    // sample, in one opening.
    for (t, table) in circuit.tables.iter().enumerate() {
        for (c, placement) in layout.placements[t].iter().enumerate() {
            if let Some(placement) = placement {
                let point = placement.stack_point(&point[..table.log_height], layout.stack_log);
                stack_claims.push((Box::new(move |x| eq_eval(&point, x)), evaluations[t][c]));
            }
        }
    }
    if let Some((point, value)) = keccak_outputs {
        stack_claims.push((Box::new(move |x| eq_eval(&point, x)), value));
    }
    stack_claims.push(ood);
    let rate = usize::try_from(rate.c0).map_err(|_| VerifierError::PcsInverseRate)?;
    verify_stacked_opening(&mut transcript, root, layout.stack_log, rate, grind, &stack_claims)?;
    transcript.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::Monomial;

    /// A monomial in two structure columns becomes their product's suffix sum.
    #[test]
    fn padding_poly_keeps_structure_symbolic() {
        let s = Structure::gpow_index(3, 1, 2);
        let table = Table {
            name: "t".into(),
            rows: 3,
            log_height: 2,
            columns: vec![Column::Committed, Column::Structure(s.clone())],
            names: vec!["a".into(), "s".into()],
            padding: vec![crate::field::K(7), crate::field::K(0)],
            constraints: Vec::new(),
            flushes: Vec::new(),
        };
        let e = Expr::from_terms([
            (Monomial::Quadratic(0, 1), crate::field::K(1)),
            (Monomial::Quadratic(1, 1), crate::field::K(1)),
        ]);
        let poly = padding_poly(&table, &e);
        assert_eq!(poly.len(), 2);
        assert_eq!(poly[&vec![1]], E::from(crate::field::K(7)));
        assert_eq!(poly[&vec![1, 1]], ONE);
    }
}
