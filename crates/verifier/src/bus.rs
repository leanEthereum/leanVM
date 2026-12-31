//! Bus balance and decomposition, then the table sumcheck.

use crate::field::{E, K};
use crate::hash::Digest;
use crate::layout::{
    BUS_BITS, BYTECODE_FINAL_COUNTERS, BusBlock, Form, KECCAK_MIN_STEPS_LOG, Layout, MEMORY_0, MEMORY_1, MEMORY_2,
    MEMORY_FINAL_COUNTERS, SEP_BYTECODE, SEP_MEM, SEP_STATE, Table, gpow,
};
use crate::multilinear::{
    Placement, dot, eq_eval, eq_kernel, index_mle, multilinear_eval, padding_weight, poly_eval, stack_offsets,
};
use crate::transcript::{Transcript, sumcheck};
use crate::{StackClaim, VerifierError, require};

/// The trees the bus GKR batches, in its order: push, pull, then the count tree, weighing the count alone at `beta = 0`.
pub const N_TREES: usize = 3;

/// The table sumcheck reads at least zeta's first two coordinates, the last layer's `y`.
const _: () = assert!(KECCAK_MIN_STEPS_LOG >= 2);

/// The batched GKR over the [`N_TREES`] trees. It reads the push and pull trees' one root, then the count root; then
/// each layer from the root down: the combiner, the sumcheck rounds (each its coefficients and its challenge), every
/// tree's children, and `y`. Returns the count root, the point zeta and the trees' leaf values there.
fn verify_gkr_grand_products(depth: usize, transcript: &mut Transcript) -> Result<(E, Vec<E>, Vec<E>), VerifierError> {
    let (shared, count) = (transcript.next_scalar()?, transcript.next_scalar()?);
    let mut values = vec![shared, shared, count];
    let mut point: Vec<E> = Vec::new();

    let mut layer = depth;
    while layer > 0 {
        // Two levels a step. An odd depth starts with one.
        let step = if layer % 2 == 1 { 1 } else { 2 };
        // The combiner batches the trees' claims.
        let combiner = transcript.sample();
        let claim = poly_eval(&values, combiner);
        // The product is degree 2^step, so one more coefficient than that per round.
        let equalities: Vec<Option<E>> = point.iter().copied().map(Some).collect();
        let (x, claim) = sumcheck(transcript, claim, (1 << step) + 1, &equalities)?;

        let children = (0..N_TREES)
            .map(|_| transcript.next_scalars(1 << step))
            .collect::<Result<Vec<_>, _>>()?;
        if transcript.checked() {
            let products: Vec<E> = children.iter().map(|child| child.iter().product()).collect();
            require(claim == poly_eval(&products, combiner), VerifierError::GkrLayer(layer))?;
        }

        // `y`: the last layer's are zeta's first coordinates, which the table sumcheck also reads.
        let y = transcript.samples(step);
        values = children
            .iter()
            .map(|child| multilinear_eval(child, &y))
            .collect::<Result<_, _>>()?;
        point = [y, x].concat();
        layer -= step;
    }

    Ok((count, point, values))
}

/// Where a side's blocks sit in the stacked leaf cube. Split by kind because framework coordinates are
/// public, so the verifier evaluates their fingerprints outright, while a table's stay symbolic until its sumcheck.
struct BusLayout {
    depth: usize,              // log2 of the padded cube, so how many layers the side's GKR walks
    framework: Vec<Placement>, // the blocks no table owns, stacked first: boundary state, public input, memory, bytecode (none on the count side)
    tables: Vec<Placement>,    // one per block a table owns, in the side's own block order
}

pub(crate) fn framework_log_rows(log_memory: usize, log_bytecode: usize) -> [usize; 4] {
    [0, 1, log_memory, log_bytecode] // state, public input, memory, bytecode
}

pub(crate) fn bus_block_sizes(framework_log_rows: &[usize], blocks: &[BusBlock]) -> Vec<usize> {
    framework_log_rows
        .iter()
        .copied()
        .chain(blocks.iter().map(|block| block.log_rows))
        .collect()
}

fn bus_layout(framework_log_rows: &[usize], blocks: &[BusBlock]) -> BusLayout {
    let sizes = bus_block_sizes(framework_log_rows, blocks);
    let (offsets, depth) = stack_offsets(&sizes);
    let mut framework: Vec<Placement> = sizes
        .iter()
        .zip(offsets)
        .map(|(&variables, index)| Placement { variables, index })
        .collect();
    let tables = framework.split_off(framework_log_rows.len());
    BusLayout {
        depth,
        framework,
        tables,
    }
}

pub struct ColumnClaim {
    pub column: usize,
    pub point: Vec<E>,
    pub value: E,
}

impl ColumnClaim {
    /// `None` for a column nothing commits, whose claim never reaches the stack.
    pub fn on_stack(&self, layout: &Layout) -> Option<StackClaim<'static>> {
        let point = layout.placements[self.column]?.stack_point(&self.point, layout.stack_log);
        Some((Box::new(move |x| eq_eval(&point, x)), self.value))
    }
}

/// One bus tree: its blocks, their layout, its framework fingerprints, its tuple weights and its beta.
type Side<'a, 'b> = (&'a [BusBlock], &'b BusLayout, Vec<E>, &'b [E], E);

/// A table's share of one bus tree, a form of degree 2 over its columns: `Σ selector · (beta + Σ_slot weights[slot] ·
/// coordinate_slot)` over its blocks, each a selector and the block's coordinates. It stays a list of the layout's
/// forms: nothing is merged, and only a checked verification evaluates it.
#[derive(Clone, Default)]
pub struct TreeForm<'a> {
    blocks: Vec<(E, &'a [Form])>,
    weights: Vec<E>,
    beta: E,
}

impl TreeForm<'_> {
    /// A block's fingerprint from its coordinates' values.
    fn fingerprint(&self, values: &[E]) -> E {
        self.beta + dot(&self.weights[..values.len()], values)
    }
}

/// The values on `row` of a table's forms, one a tree. A block's coordinate that is also its twin's in the first tree,
/// as a pull's are its push's but for the count, takes the value computed there.
fn evaluate_trees(trees: &[TreeForm], row: &[E]) -> Vec<E> {
    let mut first: Vec<Vec<E>> = Vec::new(); // the first tree's coordinate values, a block at a time
    let mut totals = Vec::with_capacity(trees.len());
    for (tree, form) in trees.iter().enumerate() {
        let mut total = E::ZERO;
        for (k, &(selector, coordinates)) in form.blocks.iter().enumerate() {
            let twin = trees[0].blocks.get(k).filter(|_| tree > 0);
            let value = |(slot, coordinate): (usize, &Form)| match twin {
                Some(&(_, theirs)) if theirs.get(slot) == Some(coordinate) => first[k][slot],
                _ => coordinate.evaluate(row),
            };
            let values: Vec<E> = coordinates.iter().enumerate().map(value).collect();
            total += selector * form.fingerprint(&values);
            if tree == 0 {
                first.push(values);
            }
        }
        totals.push(total);
    }
    totals
}

pub struct BusResult<'a> {
    pub claims: Vec<ColumnClaim>,
    pub bytecode_point: Vec<E>, // the stacked bytecode's point: zeta's low coordinates, then the slot point
    pub bytecode_value: E,      // the value the proof claims there, checked last
    pub point: Vec<E>,          // the GKR point zeta, which the table sumcheck reuses
    pub forms: Vec<Vec<TreeForm<'a>>>, // forms[table][tree]
    pub totals: Vec<E>,         // what the tables owe each tree, derived
}

/// The bus, in the proof's order: the fingerprint `(weights, beta)`, the weight of tuple slot `x` being
/// `eq(slot_point, x)`; the batched GKR; the framework blocks' committed columns at zeta; the bytecode's share.
pub fn verify_bus_balance<'a>(
    layout: &'a Layout,
    public_input: Digest,
    transcript: &mut Transcript,
) -> Result<BusResult<'a>, VerifierError> {
    let framework_log_rows = framework_log_rows(layout.log_memory, layout.log_bytecode);
    let push_layout = bus_layout(&framework_log_rows, &layout.push);
    let pull_layout = bus_layout(&framework_log_rows, &layout.pull);
    let count_layout = bus_layout(&[], &layout.count);
    // Each push block is the size of a committed column, so the tree is no deeper than the stack.
    debug_assert!(push_layout.depth <= layout.stack_log);

    let slot_point = transcript.samples(BUS_BITS);
    let weights = eq_kernel(&slot_point);
    let beta = transcript.sample();
    let (count_root, point, tree_values) = verify_gkr_grand_products(push_layout.depth, transcript)?;
    if transcript.checked() {
        require(count_root != E::ZERO, VerifierError::BusCountZero)?;
    }

    // The framework blocks' committed columns, in the order the trees first
    // name them: the memory image on push, then each array's final count on pull.
    let memory_low = &point[..layout.log_memory];
    let bytecode_low = &point[..layout.log_bytecode];
    let memory = transcript.next_scalars(3)?;
    let memory_final = transcript.next_scalar()?;
    let bytecode_final = transcript.next_scalar()?;
    let claim = |column: usize, point: &[E], value: E| ColumnClaim {
        column,
        point: point.to_vec(),
        value,
    };
    let mut claims: Vec<ColumnClaim> = [MEMORY_0, MEMORY_1, MEMORY_2]
        .map(|column| claim(column, memory_low, memory[column]))
        .into();
    claims.push(claim(MEMORY_FINAL_COUNTERS, memory_low, memory_final));
    claims.push(claim(BYTECODE_FINAL_COUNTERS, bytecode_low, bytecode_final));
    let memory_index = index_mle(memory_low);
    let bytecode_index = index_mle(bytecode_low);

    // The program's share of a bytecode leaf, `sum_x weights[x] P(bytecode_low, x)` over the stacked bytecode's slots,
    // is `P(bytecode_low, slot_point)`, the weights being `eq(slot_point, x)`: the claim an aggregate defers, checked
    // last.
    let bytecode_value = transcript.next_scalar()?;
    let bytecode_point = [bytecode_low, &slot_point].concat();

    // The public input's two reads, of cells g^0 and g^1 at count one (§sec:memchan): row x's value limbs are the
    // public input's half x, so at zeta they are the line through the two halves.
    let (first, second) = public_input.halves();
    let z = point[0];
    let input = [(first.c0, second.c0), (first.c1, second.c1), (first.c2, second.c2)]
        .map(|(low, high)| (E::ONE + z) * E::from(K(low)) + z * E::from(K(high)));
    let input_index = index_mle(&point[..1]);

    // The four framework tuples, each its coordinates weighted by the slots' weights; slots past the ones
    // named are zero. A side differs only here: push seeds each array at count one, pull finalizes it
    // with the committed final count and ends at the last pc; a read pulls its count and pushes g times it.
    // Both boundaries sit in frame 0.
    let framework = |pc: E, input_count: E, memory_count: E, bytecode_count: E| {
        vec![
            dot(&weights[..3], &[SEP_STATE, pc, gpow(0)]),
            dot(
                &weights[..6],
                &[SEP_MEM, input_index, input_count, input[0], input[1], input[2]],
            ),
            dot(
                &weights[..6],
                &[SEP_MEM, memory_index, memory_count, memory[0], memory[1], memory[2]],
            ),
            dot(&weights[..3], &[SEP_BYTECODE, bytecode_index, bytecode_count]) + bytecode_value,
        ]
    };

    let final_pc = gpow((1 << layout.log_bytecode) - 1); // the execution ends at the bytecode's last instruction
    let sides: [Side; N_TREES] = [
        (
            &layout.push,
            &push_layout,
            framework(gpow(0), gpow(1), E::ONE, E::ONE),
            &weights,
            beta,
        ),
        (
            &layout.pull,
            &pull_layout,
            framework(final_pc, E::ONE, memory_final, bytecode_final),
            &weights,
            beta,
        ),
        (&layout.count, &count_layout, vec![], &[E::ONE], E::ZERO), // The count channel owns no framework block and weighs its count alone, at beta = 0.
    ];

    let mut totals = Vec::new(); // what remains to be proven by the next table sumcheck
    let mut forms = vec![vec![TreeForm::default(); N_TREES]; layout.tables.len()];
    for (side, (blocks, side_layout, framework_fingerprints, side_weights, side_beta)) in sides.into_iter().enumerate()
    {
        let framework_selectors: Vec<E> = side_layout.framework.iter().map(|p| p.eq_above(&point)).collect();
        let table_selectors: Vec<E> = side_layout.tables.iter().map(|p| p.eq_above(&point)).collect();
        let shifted: Vec<E> = framework_fingerprints.iter().map(|&f| side_beta + f).collect();
        let known = dot(&framework_selectors, &shifted);
        // A table's blocks stay symbolic: they accumulate into the form its sumcheck settles over its own columns.
        // That form is summed over the padding rows too, whose leaves hold 1 instead: the difference is public.
        let mut padding_rows = E::ZERO;
        for form in forms.iter_mut().map(|table| &mut table[side]) {
            (form.weights, form.beta) = (side_weights.to_vec(), side_beta);
        }
        for (&selector, block) in table_selectors.iter().zip(blocks) {
            let form = &mut forms[block.owner][side];
            form.blocks.push((selector, &block.coordinates));
            let padding = &layout.tables[block.owner].padding;
            let values: Vec<E> = block.coordinates.iter().map(|c| c.evaluate(padding)).collect();
            let weight = padding_weight(&point[..block.log_rows], block.rows);
            padding_rows += selector * weight * (form.fingerprint(&values) + E::ONE);
        }
        // The leaves outside every block hold 1.
        let ones_padding = framework_selectors.into_iter().chain(table_selectors).sum::<E>() + E::ONE;
        totals.push(tree_values[side] + known + ones_padding + padding_rows); // what the forms owe: the GKR value, less framework and padding
    }

    Ok(BusResult {
        claims,
        bytecode_point,
        bytecode_value,
        point,
        forms,
        totals,
    })
}

/// A table's point, and its columns' evaluations there.
pub type TableEvaluations = (Vec<E>, Vec<E>);

pub fn table_sumcheck(
    tables: &[Table],
    table_log_heights: &[usize],
    bus_forms: &[Vec<TreeForm>],
    form_powers: &[E],
    equality_point: &[E],
    target: E,
    transcript: &mut Transcript,
) -> Result<Vec<TableEvaluations>, VerifierError> {
    let n_rounds = table_log_heights.iter().copied().max().unwrap_or(0);
    let (challenges, claim) = sumcheck(transcript, target, 4, &vec![None; n_rounds])?;
    let point: Vec<E> = challenges.into_iter().rev().collect();
    let mut weights = vec![E::ONE; tables.len()];
    for (variable, &challenge) in point.iter().enumerate() {
        let equality = E::ONE + equality_point[variable] + challenge;
        for (index, &height) in table_log_heights.iter().enumerate() {
            weights[index] *= if height > variable { equality } else { challenge };
        }
    }

    let mut rows = Vec::with_capacity(tables.len());
    for (table, &height) in tables.iter().zip(table_log_heights) {
        let point = point[..height].to_vec();
        let values = transcript.next_scalars(table.width())?;
        rows.push((point, values));
    }
    if transcript.checked() {
        let mut terminal = E::ZERO;
        for (((_, evaluations), forms), &weight) in rows.iter().zip(bus_forms).zip(&weights) {
            terminal += weight * dot(form_powers, &evaluate_trees(forms, evaluations));
        }
        require(terminal == claim, VerifierError::TableSumcheckTerminal)?;
    }
    Ok(rows)
}
