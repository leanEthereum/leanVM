//! LeanDA as a circuit: a blob matrix's commitment, its membership checks under the challenge the commitment
//! determines, and the statement that binds both.
//!
//! The blobs are encoded rows of `2^14` symbols of `E`, in cells of 128 symbols.
//! The commitment hashes the root of a Merkle tree over the cells' digests, a tree per blob under a tree over the blob
//! roots, with the blob count; a row belongs to the code iff `sum_i L(i) c_i = 0`, where
//! `L(i) = prod_(j < 13) (1 + z^(2^j) Vhat_j(x_i))`, `Vhat_j` the normalized subspace polynomials of the encoding's
//! domain and `z` the membership challenge.
//!
//! The verifier derives `z` from the commitment, as it does to rebuild the statement, so `z` is a constant of the
//! circuit.
//!
//! The circuit proves full matrices, of `DA_MAX_ROWS` blobs: the whole tree's leaves are then all cells, so its inner
//! nodes are one heap. A matrix of fewer blobs, whose last roots are the padding blob's constant root, would take the
//! count as a parameter and those roots as constant children, which this circuit does not do; the benchmark compares
//! the VM and the circuit on full matrices.
//! Its tables:
//! - `cells`, eight rows a cell (the sponge gadget): the cell's 2 KiB hashed two Keccak blocks a row, and each row's 17
//!   symbols weighed by the weights it pulls, their sum carried row to row along the blob, from 0 back to 0.
//! - `weights`, one row a position: `L(i)` as a running product of its 13 factors, each a structure column, since
//!   `Vhat_j(x_i)` is linear in the bits of `i`; it pushes `L(i)` once per blob.
//! - `merkle`, one row per inner node of the whole tree, whose 4096 leaves are the cells: node `k`'s children are
//!   `2k` and `2k + 1`, an affine map of the row index.
//! - `head`, one row: the root, the commitment `H(root | n)`, the DA digest `H(commitment | z)`, and each blob's sum's
//!   ends.

use lean_da::{BLOB_SYMBOLS, Blob, BlobMatrix, CELL_SYMBOLS, CELLS_PER_ROW, CODEWORD_SYMBOLS, DA_MAX_ROWS};
use pcs::ntt::AdditiveNttF64;
use verifier::circuit::{
    CallOutput, Channels, Circuit, Direction, Expr, Structure, TableBuilder, gpow, keccak_call, keccak_component,
    keccak_inputs, keccak_outputs,
};
use verifier::{E, K};

use super::common::{
    Part, Requests, SharedChannels, Statement, empty_list_digest, fill_lanes, lanes, one_block_expr, one_block_lanes,
    row_ids,
};
use super::fill::{Fragment, assemble};
use super::gadgets::{Sponge, SpongeShape};
use crate::witness::CircuitWitness;

/// `log2` of the codeword's symbols: the bits of a position.
const POSITION_BITS: usize = 14;
/// The factors of `L`: one per bit of a blob position.
const FACTORS: usize = 13;
/// Rows of a cell's sponge.
const CELL_ROWS: usize = 8;
/// Symbols a cell row weighs: its 34 lanes.
const ROW_SYMBOLS: usize = 17;
/// Cells of the whole tree's leaves.
const LEAVES: usize = DA_MAX_ROWS * CELLS_PER_ROW;

const _: () = assert!(CODEWORD_SYMBOLS == 1 << POSITION_BITS && BLOB_SYMBOLS == 1 << FACTORS);
const _: () = assert!(CELL_SYMBOLS == 128 && CELLS_PER_ROW == 128 && LEAVES == 4096);

/// An exponent of `g` from a signed integer, modulo the order of `g`.
fn exponent(e: i128) -> u64 {
    e.rem_euclid(i128::from(u64::MAX)) as u64
}

/// `Vhat_j(beta_k)`, the factor's value on each basis point: zero below `j`, one at `j`, the NTT's twiddles above.
fn vhat_basis(ntt: &AdditiveNttF64, j: usize) -> Vec<(usize, u64)> {
    let mut terms = vec![(j, 1)];
    for k in j + 1..POSITION_BITS {
        terms.push((k, ntt.twiddle(FACTORS - j, 1 << (k - j - 1)).0));
    }
    terms
}

/// `z^(2^j)` for each factor.
fn powers_of(z: E) -> [E; FACTORS] {
    let mut out = [z; FACTORS];
    for j in 1..FACTORS {
        out[j] = out[j - 1].square();
    }
    out
}

/// The lanes of `a^2` in `E = K[y] / (y^2 + x y + 1)`: `(a0^2 + a1^2, x a1^2)`.
fn square_lanes(a: &[Expr; 2]) -> [Expr; 2] {
    let high = &a[1] * &a[1];
    [&a[0] * &a[0] + high.clone(), high * K(2)]
}

/// The lanes of `a * b` in `E = K[y] / (y^2 + x y + 1)`, as polynomials: `(a0 b0 + a1 b1, a0 b1 + a1 b0 + x a1 b1)`.
fn mul_lanes(a: &[Expr; 2], b: &[Expr; 2]) -> [Expr; 2] {
    let high = &a[1] * &b[1];
    [
        &a[0] * &b[0] + high.clone(),
        &a[0] * &b[1] + &a[1] * &b[0] + high * K(2),
    ]
}

/// The columns of the cells table beyond the sponge's.
#[derive(Clone, Debug)]
struct CellColumns {
    weights: Vec<[Expr; 2]>,
    acc: [Expr; 2],
}

/// The leanDA circuit for a full matrix under challenge `z`, and what its witness needs to fill it.
#[derive(Clone, Debug)]
pub struct DaCircuit {
    /// The circuit.
    pub circuit: Circuit,
    z: E,
    cells: Sponge,
    cell_columns: CellColumns,
    weights_table: usize,
    products: Vec<[Expr; 2]>,
    merkle_table: usize,
    children: [[Expr; 16]; 2],
    merkle_requests: u64,
    head_table: usize,
    root: [Expr; 16],
    commitment: [Expr; 16],
    head_requests: u64,
    statement: Statement,
}

impl DaCircuit {
    /// The circuit of a matrix of `DA_MAX_ROWS` blobs under the membership challenge `z`.
    pub fn new(z: E) -> Self {
        let blobs = DA_MAX_ROWS as u64;
        let mut channels = Channels::default();
        let shared = SharedChannels::new(&mut channels);
        let [weight_ch, acc_ch] = std::array::from_fn(|_| channels.fresh());
        let mut requests = Requests::default();
        let merkle_requests = requests.take(LEAVES as u64 - 1);
        let head_requests = requests.take(2);
        let mut tables = Vec::new();
        let k = &shared.keccak;
        let ntt = AdditiveNttF64::standard(POSITION_BITS);
        let zs = powers_of(z);

        // The cells: the sponge, its rows weighing their symbols. A row of cell `h` of blob `b` is row
        // `8 (128 b + h) + r`; its slot `s` holds symbol `17 r + s` of the cell, position `128 h + 17 r + s`.
        let cell_columns = std::cell::RefCell::new(None);
        let extend = |t: &mut TableBuilder, message: &[Expr]| {
            let bits = t.log_height();
            let weights: Vec<[Expr; 2]> = (0..ROW_SYMBOLS)
                .map(|s| t.committed_array(&format!("weight {s}")))
                .collect();
            let acc: [Expr; 2] = t.committed_array("acc");
            let mut sum = [acc[0].clone(), acc[1].clone()];
            for (s, weight) in weights.iter().enumerate() {
                let valid: Vec<K> = (0..CELL_ROWS)
                    .map(|r| K(u64::from(ROW_SYMBOLS * r + s < CELL_SYMBOLS)))
                    .collect();
                let steps: Vec<u64> = (0..bits)
                    .map(|i| if i < 3 { 17 << i } else { 128 << (i - 3) })
                    .collect();
                let id = t.structure(format!("weight id {s}"), Structure::gpow_affine(s as u64, &steps));
                let tuple = vec![Expr::constant(weight_ch), id, weight[0].clone(), weight[1].clone()];
                if valid.iter().all(|&v| v == K(1)) {
                    t.flush(Direction::Pull, format!("da cells: weight {s}"), tuple, None);
                } else {
                    // Past the cell's symbols the lanes hold the padding, and the weight is zero.
                    let gate = t.structure(format!("weight gate {s}"), Structure::by_low_bits(&valid));
                    for lane in weight {
                        t.constrain(&(&(gate.clone() + K(1)) * lane));
                    }
                    t.flush(Direction::Pull, format!("da cells: weight {s}"), tuple, Some(&gate));
                }
                let symbol = [message[2 * s].clone(), message[2 * s + 1].clone()];
                let [p0, p1] = mul_lanes(weight, &symbol);
                sum = [sum[0].clone() + p0, sum[1].clone() + p1];
            }
            // The sum runs along a blob's 1024 rows; its identifiers skip one between blobs.
            let skip: Vec<u64> = (0..bits)
                .map(|i| (1 << i) + if i >= 10 { 1 << (i - 10) } else { 0 })
                .collect();
            let id = t.structure("sum id", Structure::gpow_affine(0, &skip));
            let next = t.structure("next sum id", Structure::gpow_affine(1, &skip));
            t.pull(
                "da cells: sum in",
                vec![Expr::constant(acc_ch), id, acc[0].clone(), acc[1].clone()],
            );
            let [s0, s1] = sum;
            t.push("da cells: sum out", vec![Expr::constant(acc_ch), next, s0, s1]);
            *cell_columns.borrow_mut() = Some(CellColumns { weights, acc });
        };
        let cells = Sponge::build(
            &mut tables,
            &shared,
            &mut channels,
            &mut requests,
            &SpongeShape {
                name: "da cells",
                groups: LEAVES as u64,
                header: &[],
                items: 0,
                item_channel: K(0),
                item_stride: 0,
                item_offset: &|_| 0,
                free: 2 * CELL_SYMBOLS,
                wide_digest: true,
                extend: Some(&extend),
            },
        );
        let cell_columns = cell_columns.into_inner().expect("the sponge extends its table");

        // The weights: L(i) as the running product of its factors, each a structure column of i's bits.
        let weights_table = tables.len();
        let mut t = TableBuilder::new("da weights", CODEWORD_SYMBOLS as u64);
        let factors: Vec<[Expr; 2]> = (0..FACTORS)
            .map(|j| {
                // 1 + z_j Vhat_j(x_i), Vhat_j(x_i) = sum_k i_k Vhat_j(beta_k): its two lanes.
                let mut lanes = [Structure::constant(K(1)), Structure::default()];
                for (bit, v) in vhat_basis(&ntt, j) {
                    let term = |c: K| bit_indicator(bit).scaled(c);
                    lanes[0] = std::mem::take(&mut lanes[0]) + term(K(zs[j].c0) * K(v));
                    lanes[1] = std::mem::take(&mut lanes[1]) + term(K(zs[j].c1) * K(v));
                }
                let [lo, hi] = lanes;
                [
                    t.structure(format!("factor {j} lo"), lo),
                    t.structure(format!("factor {j} hi"), hi),
                ]
            })
            .collect();
        let products: Vec<[Expr; 2]> = (1..FACTORS)
            .map(|j| t.committed_array(&format!("product {j}")))
            .collect();
        let mut previous = factors[0].clone();
        for (j, product) in products.iter().enumerate() {
            let [q0, q1] = mul_lanes(&previous, &factors[j + 1]);
            t.assert_eq(&product[0], &q0);
            t.assert_eq(&product[1], &q1);
            previous = product.clone();
        }
        let weight = previous;
        for b in 0..blobs {
            let id = t.structure(
                format!("weight id {b}"),
                row_ids((CODEWORD_SYMBOLS as u64) * b, 1, POSITION_BITS),
            );
            t.push(
                format!("da weights: blob {b}"),
                vec![Expr::constant(weight_ch), id, weight[0].clone(), weight[1].clone()],
            );
        }
        tables.push(t.build());

        // The tree: inner node k (row k - 1) hashes its children 2k and 2k + 1, nodes below 2048 or cells.
        let merkle_table = tables.len();
        let mut t = TableBuilder::new("da merkle", LEAVES as u64 - 1);
        let bits = t.log_height();
        let children: [[Expr; 16]; 2] = [t.committed_array("left"), t.committed_array("right")];
        let inner = Structure::less_than(LEAVES as u64 / 2 - 1, bits);
        let leaf = Structure::constant(K(1)) + inner.clone();
        let (cell_base, cell_stride) = cells.digest_requests();
        for (side, child) in children.iter().enumerate() {
            // Node child 2k + side is row 2z + 1 + side, or cell 2z + 2 + side - 4096.
            let node = Structure::gpow_affine(merkle_requests + 1 + side as u64, &steps(2, bits));
            let cell_exponent =
                exponent(i128::from(cell_base) + i128::from(cell_stride) * (2 + side as i128 - LEAVES as i128));
            let cell = Structure::gpow_affine(cell_exponent, &steps(2 * cell_stride, bits));
            let req = inner.times(&node) + leaf.times(&cell);
            let req = t.structure(format!("child req {side}"), req);
            let output = CallOutput::Wide(Box::new(child.clone()));
            keccak_outputs(&mut t, k, &format!("da merkle: child {side}"), &req, &output, None);
        }
        let req = t.structure("req", row_ids(merkle_requests, 1, bits));
        let message: Vec<Expr> = children.iter().flat_map(|c| c[..4].iter().cloned()).collect();
        keccak_inputs(&mut t, k, "da merkle: node", &req, &one_block_expr(&message), None);
        tables.push(t.build());

        // The head: the root, the commitment, the DA digest, and each blob's sum, from zero to zero.
        let head_table = tables.len();
        let mut t = TableBuilder::new("da head", 1);
        let root: [Expr; 16] = t.committed_array("root");
        let commitment: [Expr; 16] = t.committed_array("commitment");
        let root_req = Expr::constant(gpow(merkle_requests));
        keccak_outputs(
            &mut t,
            k,
            "da head: root",
            &root_req,
            &CallOutput::Wide(Box::new(root.clone())),
            None,
        );
        let count = [
            root[..4].to_vec(),
            vec![Expr::constant(K(blobs)), Expr::zero(), Expr::zero(), Expr::zero()],
        ];
        let req = Expr::constant(gpow(head_requests));
        let output = CallOutput::Wide(Box::new(commitment.clone()));
        keccak_call(
            &mut t,
            k,
            "da head: commitment",
            &req,
            &one_block_expr(&count.concat()),
            &output,
            None,
        );
        let digest_input = [
            commitment[..4].to_vec(),
            [z.c0, z.c1, 0, 0].map(|l| Expr::constant(K(l))).to_vec(),
        ];
        let req = Expr::constant(gpow(head_requests + 1));
        keccak_inputs(
            &mut t,
            k,
            "da head: digest",
            &req,
            &one_block_expr(&digest_input.concat()),
            None,
        );
        for b in 0..blobs {
            let blob_rows = (CELL_ROWS * CELLS_PER_ROW) as u64;
            let start = gpow(b * (blob_rows + 1));
            let end = gpow(b * (blob_rows + 1) + blob_rows);
            t.push(
                format!("da head: sum start {b}"),
                vec![
                    Expr::constant(acc_ch),
                    Expr::constant(start),
                    Expr::zero(),
                    Expr::zero(),
                ],
            );
            t.pull(
                format!("da head: sum end {b}"),
                vec![Expr::constant(acc_ch), Expr::constant(end), Expr::zero(), Expr::zero()],
            );
        }
        tables.push(t.build());

        let parts = [
            Part::Constant(empty_list_digest()),
            Part::Constant(empty_list_digest()),
            Part::List(head_requests + 1),
        ];
        let statement = Statement::build(&mut tables, &shared, &mut requests, parts);
        let calls = LEAVES as u64 * 2 * CELL_ROWS as u64 + (LEAVES as u64 - 1) + 2 + 1;
        let keccak = tables.len();
        tables.push(keccak_component(k, calls));
        Self {
            circuit: Circuit {
                name: format!("leanDA, {blobs} blobs, challenge {:016x}{:016x}", z.c1, z.c0),
                tables,
                keccak: verifier::circuit::KeccakSpec {
                    table: keccak,
                    channels: shared.keccak,
                },
                public_channel: shared.public,
            },
            z,
            cells,
            cell_columns,
            weights_table,
            products,
            merkle_table,
            children,
            merkle_requests,
            head_table,
            root,
            commitment,
            head_requests,
            statement,
        }
    }

    /// The witness of a full matrix of blobs, and the public input.
    ///
    /// # Panics
    ///
    /// If there are not `DA_MAX_ROWS` blobs, or a row is not a codeword under the challenge.
    pub fn witness(&self, blobs: &[Blob]) -> (CircuitWitness, [u8; 32]) {
        assert_eq!(blobs.len(), DA_MAX_ROWS, "a full matrix");
        let matrix = BlobMatrix::build(blobs).expect("a full matrix");
        let ntt = AdditiveNttF64::standard(POSITION_BITS);
        let zs = powers_of(self.z);
        let bases: Vec<Vec<(usize, u64)>> = (0..FACTORS).map(|j| vhat_basis(&ntt, j)).collect();
        // L(i), and each running product, by its definition.
        let weights: Vec<[E; FACTORS]> = parallel::map_collect(CODEWORD_SYMBOLS, |i| {
            let mut products = [E::new(0, 0); FACTORS];
            let mut acc = E::new(1, 0);
            for j in 0..FACTORS {
                let v = bases[j]
                    .iter()
                    .filter(|&&(bit, _)| i >> bit & 1 == 1)
                    .fold(0u64, |a, &(_, t)| a ^ t);
                acc *= E::new(1, 0) + zs[j] * K(v);
                products[j] = acc;
            }
            products
        });

        let mut w = CircuitWitness::zeros(&self.circuit);
        let slots = [self.cells.table];
        let widths = slots.map(|t| self.circuit.tables[t].width());
        let codewords: Vec<&[u128]> = (0..DA_MAX_ROWS).map(|b| &matrix.row(b).expect("a row")[..]).collect();
        let product = |b: usize, i: usize| {
            let symbol = codewords[b][i];
            weights[i][FACTORS - 1] * E::new(symbol as u64, (symbol >> 64) as u64)
        };
        // Each blob's running sum before each cell.
        let prefixes: Vec<Vec<E>> = parallel::map_collect(DA_MAX_ROWS, |b| {
            let mut sums = vec![E::new(0, 0); CELLS_PER_ROW + 1];
            for h in 0..CELLS_PER_ROW {
                let cell = (CELL_SYMBOLS * h..CELL_SYMBOLS * (h + 1)).fold(E::new(0, 0), |acc, i| acc + product(b, i));
                sums[h + 1] = sums[h] + cell;
            }
            sums
        });
        for (b, sums) in prefixes.iter().enumerate() {
            assert_eq!(
                sums[CELLS_PER_ROW],
                E::new(0, 0),
                "blob {b} is a codeword under the challenge"
            );
        }
        let fragments = crate::stage!("Cells", || {
            parallel::map_collect(LEAVES, |leaf| {
                let (b, h) = (leaf / CELLS_PER_ROW, leaf % CELLS_PER_ROW);
                let mut f = Fragment::new(&widths);
                let cell = &codewords[b][CELL_SYMBOLS * h..CELL_SYMBOLS * (h + 1)];
                let stream: Vec<u64> = cell.iter().flat_map(|&s| [s as u64, (s >> 64) as u64]).collect();
                let (digest, first) = self.cells.fill(&mut f, 0, leaf as u64, &stream);
                let mut acc = prefixes[b][h];
                for r in 0..CELL_ROWS {
                    let row = first + r;
                    f.set_all(0, row, &self.cell_columns.acc, &[acc.c0, acc.c1]);
                    for s in 0..ROW_SYMBOLS {
                        let t = ROW_SYMBOLS * r + s;
                        if t < CELL_SYMBOLS {
                            let weight = weights[CELL_SYMBOLS * h + t][FACTORS - 1];
                            f.set_all(0, row, &self.cell_columns.weights[s], &[weight.c0, weight.c1]);
                            acc += product(b, CELL_SYMBOLS * h + t);
                        }
                    }
                }
                (f, digest)
            })
        });
        let (fragments, digests): (Vec<Fragment>, Vec<[u64; 25]>) = fragments.into_iter().unzip();
        crate::stage!("Fill", || assemble(&mut w, &self.circuit, &slots, &fragments));
        // The weights' rows.
        let table = &mut w.tables[self.weights_table];
        for (i, products) in weights.iter().enumerate() {
            for (column, value) in self.products.iter().zip(&products[1..]) {
                fill_lanes(table, i, column, &[value.c0, value.c1]);
            }
        }

        // The tree, from the cells up: node k's digest at nodes[k], the cells' at nodes[4096 + c].
        let mut nodes = vec![[0u64; 25]; 2 * LEAVES];
        nodes[LEAVES..].copy_from_slice(&digests);
        let table = &mut w.tables[self.merkle_table];
        let mut merkle_calls = Vec::with_capacity(LEAVES);
        for node in (1..LEAVES).rev() {
            let (left, right) = (nodes[2 * node], nodes[2 * node + 1]);
            fill_lanes(table, node - 1, &self.children[0], &left[..16]);
            fill_lanes(table, node - 1, &self.children[1], &right[..16]);
            let input = one_block_lanes(&[&left[..4], &right[..4]].concat());
            let mut output = input;
            keccak256::keccak_f(&mut output);
            merkle_calls.push(crate::KeccakCall {
                req: gpow(self.merkle_requests + node as u64 - 1).0,
                input,
                wide: true,
                full: false,
                output,
            });
            nodes[node] = output;
        }
        w.keccak.extend(merkle_calls);
        let root = nodes[1];
        let commitment = matrix.commitment();
        let head = &mut w.tables[self.head_table];
        fill_lanes(head, 0, &self.root, &root[..16]);
        let input = one_block_lanes(&[root[0], root[1], root[2], root[3], DA_MAX_ROWS as u64, 0, 0, 0]);
        let out = w.keccak(gpow(self.head_requests).0, input, true, false);
        assert_eq!(lanes::<4>(&commitment), out[..4], "the commitment is leanDA's");
        fill_lanes(&mut w.tables[self.head_table], 0, &self.commitment, &out[..16]);
        let digest_input = one_block_lanes(&[out[0], out[1], out[2], out[3], self.z.c0, self.z.c1, 0, 0]);
        let digest = w.keccak(gpow(self.head_requests + 1).0, digest_input, true, false);
        let native = lanes::<4>(&verifier::da::digest(Some(commitment)));
        assert_eq!(native, digest[..4], "the DA digest is the statement's");
        let public = self
            .statement
            .fill(&mut w, [empty_list_digest(), empty_list_digest(), native]);
        w.finish_keccak(&self.circuit);
        (w, public)
    }
}

/// The indicator of the rows whose bit `bit` is set.
fn bit_indicator(bit: usize) -> Structure {
    let mut factors = vec![(K(1), K(1)); bit + 1];
    factors[bit] = (K(0), K(1));
    Structure::separable(vec![verifier::circuit::Separable { coeff: K(1), factors }])
}

/// The steps of `g^(stride z)` over `bits` bits.
fn steps(stride: u64, bits: usize) -> Vec<u64> {
    (0..bits).map(|i| stride << i).collect()
}

/// A fixed-key LeanDA circuit: one circuit (and one Fiat-Shamir IV) for any [`BlobMatrix`] of `1..=DA_MAX_ROWS`
/// blobs and any commitment/membership challenge `z`.
///
/// Unlike [`DaCircuit`], `z` and the blob count are committed in `da head` and bound into the statement via
/// `commitment = H(root || n_blobs)` and `da_digest = H(commitment || z)`, while `z` rides a wire chain through
/// `da weights` where `Vhat_j(x_i)` remains a separable structure column.
#[derive(Clone, Debug)]
pub struct FixedDaCircuit {
    /// The fixed circuit.
    pub circuit: Circuit,
    cells: Sponge,
    cell_columns: CellColumns,
    weights_table: usize,
    z_pows: Vec<[Expr; 2]>,
    factors: Vec<[Expr; 2]>,
    products: Vec<[Expr; 2]>,
    merkle_table: usize,
    children: [[Expr; 16]; 2],
    merkle_requests: u64,
    blobs_table: usize,
    blob_root: [Expr; 4],
    is_active: Expr,
    next_active: Expr,
    is_last_active: Expr,
    head_table: usize,
    root: [Expr; 16],
    n_blobs: Expr,
    commitment: [Expr; 16],
    z: [Expr; 2],
    head_requests: u64,
    statement: Statement,
}

impl FixedDaCircuit {
    /// Build the single fixed-key LeanDA circuit.
    pub fn new() -> Self {
        let blobs = DA_MAX_ROWS as u64;
        let mut channels = Channels::default();
        let shared = SharedChannels::new(&mut channels);
        let [weight_ch, acc_ch, z_ch, blob_root_ch, active_ch, count_ch] = std::array::from_fn(|_| channels.fresh());
        let mut requests = Requests::default();
        let merkle_requests = requests.take(LEAVES as u64 - 1);
        let head_requests = requests.take(2);
        let mut tables = Vec::new();
        let k = &shared.keccak;
        let ntt = AdditiveNttF64::standard(POSITION_BITS);

        let cell_columns = std::cell::RefCell::new(None);
        let extend = |t: &mut TableBuilder, message: &[Expr]| {
            let bits = t.log_height();
            let weights: Vec<[Expr; 2]> = (0..ROW_SYMBOLS)
                .map(|s| t.committed_array(&format!("weight {s}")))
                .collect();
            let acc: [Expr; 2] = t.committed_array("acc");
            let mut sum = [acc[0].clone(), acc[1].clone()];
            for (s, weight) in weights.iter().enumerate() {
                let valid: Vec<K> = (0..CELL_ROWS)
                    .map(|r| K(u64::from(ROW_SYMBOLS * r + s < CELL_SYMBOLS)))
                    .collect();
                let steps_s: Vec<u64> = (0..bits)
                    .map(|i| if i < 3 { 17 << i } else { 128 << (i - 3) })
                    .collect();
                let id = t.structure(format!("weight id {s}"), Structure::gpow_affine(s as u64, &steps_s));
                let tuple = vec![Expr::constant(weight_ch), id, weight[0].clone(), weight[1].clone()];
                if valid.iter().all(|&v| v == K(1)) {
                    t.flush(Direction::Pull, format!("da cells: weight {s}"), tuple, None);
                } else {
                    let gate = t.structure(format!("weight gate {s}"), Structure::by_low_bits(&valid));
                    for lane in weight {
                        t.constrain(&(&(gate.clone() + K(1)) * lane));
                    }
                    t.flush(Direction::Pull, format!("da cells: weight {s}"), tuple, Some(&gate));
                }
                let symbol = [message[2 * s].clone(), message[2 * s + 1].clone()];
                let [p0, p1] = mul_lanes(weight, &symbol);
                sum = [sum[0].clone() + p0, sum[1].clone() + p1];
            }
            let skip: Vec<u64> = (0..bits)
                .map(|i| (1 << i) + if i >= 10 { 1 << (i - 10) } else { 0 })
                .collect();
            let id = t.structure("sum id", Structure::gpow_affine(0, &skip));
            let next = t.structure("next sum id", Structure::gpow_affine(1, &skip));
            t.pull(
                "da cells: sum in",
                vec![Expr::constant(acc_ch), id, acc[0].clone(), acc[1].clone()],
            );
            let [s0, s1] = sum;
            t.push("da cells: sum out", vec![Expr::constant(acc_ch), next, s0, s1]);
            *cell_columns.borrow_mut() = Some(CellColumns { weights, acc });
        };
        let cells = Sponge::build(
            &mut tables,
            &shared,
            &mut channels,
            &mut requests,
            &SpongeShape {
                name: "da cells",
                groups: LEAVES as u64,
                header: &[],
                items: 0,
                item_channel: K(0),
                item_stride: 0,
                item_offset: &|_| 0,
                free: 2 * CELL_SYMBOLS,
                wide_digest: true,
                extend: Some(&extend),
            },
        );
        let cell_columns = cell_columns.into_inner().expect("the sponge extends its table");

        // `da weights`: `z` rides a wire chain across the 16,384 positions; `Vhat_j(x_i)` is separable in `K`.
        let weights_table = tables.len();
        let mut t = TableBuilder::new("da weights", CODEWORD_SYMBOLS as u64);
        let z_in_id = t.structure("z in id", row_ids(0, 1, POSITION_BITS));
        let z_out_id = t.structure("z out id", row_ids(1, 1, POSITION_BITS));
        let z_pows: Vec<[Expr; 2]> = (0..FACTORS).map(|j| t.committed_array(&format!("z {j}"))).collect();
        t.pull(
            "da weights: z in",
            vec![
                Expr::constant(z_ch),
                z_in_id,
                z_pows[0][0].clone(),
                z_pows[0][1].clone(),
            ],
        );
        t.push(
            "da weights: z out",
            vec![
                Expr::constant(z_ch),
                z_out_id,
                z_pows[0][0].clone(),
                z_pows[0][1].clone(),
            ],
        );
        for j in 1..FACTORS {
            let [sq0, sq1] = square_lanes(&z_pows[j - 1]);
            t.assert_eq(&z_pows[j][0], &sq0);
            t.assert_eq(&z_pows[j][1], &sq1);
        }
        let factors: Vec<[Expr; 2]> = (0..FACTORS)
            .map(|j| {
                let mut vhat = Structure::default();
                for (bit, v) in vhat_basis(&ntt, j) {
                    vhat = std::mem::take(&mut vhat) + bit_indicator(bit).scaled(K(v));
                }
                let vhat_col = t.structure(format!("vhat {j}"), vhat);
                let f: [Expr; 2] = t.committed_array(&format!("factor {j}"));
                // factor_j = 1 + z_j * vhat_j (degree 2: committed z_j times structure vhat_j).
                t.assert_eq(&f[0], &(&z_pows[j][0] * &vhat_col + K(1)));
                t.assert_eq(&f[1], &(&z_pows[j][1] * &vhat_col));
                f
            })
            .collect();
        let products: Vec<[Expr; 2]> = (1..FACTORS)
            .map(|j| t.committed_array(&format!("product {j}")))
            .collect();
        let mut previous = factors[0].clone();
        for (j, product) in products.iter().enumerate() {
            let [q0, q1] = mul_lanes(&previous, &factors[j + 1]);
            t.assert_eq(&product[0], &q0);
            t.assert_eq(&product[1], &q1);
            previous = product.clone();
        }
        let weight = previous;
        for b in 0..blobs {
            let id = t.structure(
                format!("weight id {b}"),
                row_ids((CODEWORD_SYMBOLS as u64) * b, 1, POSITION_BITS),
            );
            t.push(
                format!("da weights: blob {b}"),
                vec![Expr::constant(weight_ch), id, weight[0].clone(), weight[1].clone()],
            );
        }
        tables.push(t.build());

        // `da merkle`: identical to `DaCircuit`.
        let merkle_table = tables.len();
        let mut t = TableBuilder::new("da merkle", LEAVES as u64 - 1);
        let bits = t.log_height();
        let children: [[Expr; 16]; 2] = [t.committed_array("left"), t.committed_array("right")];
        let inner = Structure::less_than(LEAVES as u64 / 2 - 1, bits);
        let leaf = Structure::constant(K(1)) + inner.clone();
        let (cell_base, cell_stride) = cells.digest_requests();
        for (side, child) in children.iter().enumerate() {
            let node = Structure::gpow_affine(merkle_requests + 1 + side as u64, &steps(2, bits));
            let cell_exponent =
                exponent(i128::from(cell_base) + i128::from(cell_stride) * (2 + side as i128 - LEAVES as i128));
            let cell = Structure::gpow_affine(cell_exponent, &steps(2 * cell_stride, bits));
            let req = inner.times(&node) + leaf.times(&cell);
            let req = t.structure(format!("child req {side}"), req);
            let output = CallOutput::Wide(Box::new(child.clone()));
            keccak_outputs(&mut t, k, &format!("da merkle: child {side}"), &req, &output, None);
        }
        let req = t.structure("req", row_ids(merkle_requests, 1, bits));
        let message: Vec<Expr> = children.iter().flat_map(|c| c[..4].iter().cloned()).collect();
        keccak_inputs(&mut t, k, "da merkle: node", &req, &one_block_expr(&message), None);
        let is_blob_parent = t.structure(
            "is blob parent",
            Structure::less_than(31, bits) + Structure::less_than(15, bits),
        );
        let blob_id_left = t.structure("blob id left", Structure::gpow_affine(exponent(-30), &steps(2, bits)));
        let blob_id_right = t.structure("blob id right", Structure::gpow_affine(exponent(-29), &steps(2, bits)));
        let mut left_tuple = vec![Expr::constant(blob_root_ch), blob_id_left];
        left_tuple.extend_from_slice(&children[0][..4]);
        t.flush(
            Direction::Push,
            "da merkle: blob root left".to_string(),
            left_tuple,
            Some(&is_blob_parent),
        );
        let mut right_tuple = vec![Expr::constant(blob_root_ch), blob_id_right];
        right_tuple.extend_from_slice(&children[1][..4]);
        t.flush(
            Direction::Push,
            "da merkle: blob root right".to_string(),
            right_tuple,
            Some(&is_blob_parent),
        );
        tables.push(t.build());

        // `da blobs`: 32 rows enforcing `1 <= n_blobs <= 32` and pinning padding blob roots to
        // `lean_da::root_of_padding_blob()`.
        let blobs_table = tables.len();
        let mut t = TableBuilder::new("da blobs", blobs);
        let bits = t.log_height();
        let pad_root = lanes::<4>(&lean_da::root_of_padding_blob());
        let blob_root: [Expr; 4] = t.committed_array("blob root");
        let is_active = t.boolean("is active");
        let next_active = t.boolean("next active");
        let is_last_active = t.boolean("is last active");
        let id = t.structure("id", row_ids(0, 1, bits));
        let next_id = t.structure("next id", row_ids(1, 1, bits));
        let counts: Vec<K> = (0..DA_MAX_ROWS).map(|b| K((b + 1) as u64)).collect();
        let count = t.structure("count", Structure::by_low_bits(&counts));
        t.constrain(&(&next_active * &(is_active.clone() + K(1))));
        t.constrain(&(is_last_active.clone() + is_active.clone() + next_active.clone()));
        for (lane, &pad_lane) in blob_root.iter().zip(&pad_root) {
            t.constrain(&(&(is_active.clone() + K(1)) * &(lane.clone() + K(pad_lane))));
        }
        let mut root_tuple = vec![Expr::constant(blob_root_ch), id.clone()];
        root_tuple.extend_from_slice(&blob_root);
        t.pull("da blobs: blob root", root_tuple);
        t.pull(
            "da blobs: active in",
            vec![Expr::constant(active_ch), id, is_active.clone()],
        );
        t.push(
            "da blobs: active out",
            vec![Expr::constant(active_ch), next_id, next_active.clone()],
        );
        t.flush(
            Direction::Push,
            "da blobs: count".to_string(),
            vec![Expr::constant(count_ch), count],
            Some(&is_last_active),
        );
        tables.push(t.build());

        // `da head`: commits `n_blobs` and `z`, hashes `commitment = H(root || n_blobs)` and
        // `da_digest = H(commitment || z)`, and anchors the `z` chain, each blob's RS sum, and `n_blobs`.
        let head_table = tables.len();
        let mut t = TableBuilder::new("da head", 1);
        let root: [Expr; 16] = t.committed_array("root");
        let n_blobs = t.committed("n_blobs");
        let commitment: [Expr; 16] = t.committed_array("commitment");
        let z: [Expr; 2] = t.committed_array("z");
        let root_req = Expr::constant(gpow(merkle_requests));
        keccak_outputs(
            &mut t,
            k,
            "da head: root",
            &root_req,
            &CallOutput::Wide(Box::new(root.clone())),
            None,
        );
        let count = [
            root[..4].to_vec(),
            vec![n_blobs.clone(), Expr::zero(), Expr::zero(), Expr::zero()],
        ];
        let req = Expr::constant(gpow(head_requests));
        let output = CallOutput::Wide(Box::new(commitment.clone()));
        keccak_call(
            &mut t,
            k,
            "da head: commitment",
            &req,
            &one_block_expr(&count.concat()),
            &output,
            None,
        );
        let digest_input = [
            commitment[..4].to_vec(),
            vec![z[0].clone(), z[1].clone(), Expr::zero(), Expr::zero()],
        ];
        let req = Expr::constant(gpow(head_requests + 1));
        keccak_inputs(
            &mut t,
            k,
            "da head: digest",
            &req,
            &one_block_expr(&digest_input.concat()),
            None,
        );
        t.push(
            "da head: z start",
            vec![
                Expr::constant(z_ch),
                Expr::constant(gpow(0)),
                z[0].clone(),
                z[1].clone(),
            ],
        );
        t.pull(
            "da head: z end",
            vec![
                Expr::constant(z_ch),
                Expr::constant(gpow(CODEWORD_SYMBOLS as u64)),
                z[0].clone(),
                z[1].clone(),
            ],
        );
        for b in 0..blobs {
            let blob_rows = (CELL_ROWS * CELLS_PER_ROW) as u64;
            let start = gpow(b * (blob_rows + 1));
            let end = gpow(b * (blob_rows + 1) + blob_rows);
            t.push(
                format!("da head: sum start {b}"),
                vec![
                    Expr::constant(acc_ch),
                    Expr::constant(start),
                    Expr::zero(),
                    Expr::zero(),
                ],
            );
            t.pull(
                format!("da head: sum end {b}"),
                vec![Expr::constant(acc_ch), Expr::constant(end), Expr::zero(), Expr::zero()],
            );
        }
        t.push(
            "da head: active start",
            vec![Expr::constant(active_ch), Expr::constant(gpow(0)), Expr::constant(K(1))],
        );
        t.pull(
            "da head: active end",
            vec![Expr::constant(active_ch), Expr::constant(gpow(blobs)), Expr::zero()],
        );
        t.pull("da head: n_blobs", vec![Expr::constant(count_ch), n_blobs.clone()]);
        tables.push(t.build());

        let parts = [
            Part::Constant(empty_list_digest()),
            Part::Constant(empty_list_digest()),
            Part::List(head_requests + 1),
        ];
        let statement = Statement::build(&mut tables, &shared, &mut requests, parts);
        // The fixed-key LeanDA circuit comes directly from Lean 4 Clean (`fixed_da.lcir`).
        let circuit = crate::clean::fixed_da_circuit().clone();
        Self {
            circuit,
            cells,
            cell_columns,
            weights_table,
            z_pows,
            factors,
            products,
            merkle_table,
            children,
            merkle_requests,
            blobs_table,
            blob_root,
            is_active,
            next_active,
            is_last_active,
            head_table,
            root,
            n_blobs,
            commitment,
            z,
            head_requests,
            statement,
        }
    }

    /// Build the witness and 32-byte statement public input for any [`BlobMatrix`] (`1..=DA_MAX_ROWS` blobs).
    pub fn witness(&self, matrix: &BlobMatrix) -> (CircuitWitness, [u8; 32]) {
        let commitment = matrix.commitment();
        let z = verifier::da::membership_challenge(&commitment);
        let n_blobs = matrix.n_blobs();
        let ntt = AdditiveNttF64::standard(POSITION_BITS);
        let zs = powers_of(z);
        let bases: Vec<Vec<(usize, u64)>> = (0..FACTORS).map(|j| vhat_basis(&ntt, j)).collect();
        let weights: Vec<([E; FACTORS], [E; FACTORS])> = parallel::map_collect(CODEWORD_SYMBOLS, |i| {
            let mut factor_vals = [E::new(0, 0); FACTORS];
            let mut products = [E::new(0, 0); FACTORS];
            let mut acc = E::new(1, 0);
            for j in 0..FACTORS {
                let v = bases[j]
                    .iter()
                    .filter(|&&(bit, _)| i >> bit & 1 == 1)
                    .fold(0u64, |a, &(_, t)| a ^ t);
                let f = E::new(1, 0) + zs[j] * K(v);
                factor_vals[j] = f;
                acc *= f;
                products[j] = acc;
            }
            (factor_vals, products)
        });

        let zero_row = vec![0u128; CODEWORD_SYMBOLS];
        let codewords: Vec<&[u128]> = (0..DA_MAX_ROWS)
            .map(|b| matrix.row(b).map_or(&zero_row[..], |r| &r[..]))
            .collect();
        let product = |b: usize, i: usize| {
            let symbol = codewords[b][i];
            weights[i].1[FACTORS - 1] * E::new(symbol as u64, (symbol >> 64) as u64)
        };
        let prefixes: Vec<Vec<E>> = parallel::map_collect(DA_MAX_ROWS, |b| {
            let mut sums = vec![E::new(0, 0); CELLS_PER_ROW + 1];
            for h in 0..CELLS_PER_ROW {
                let cell = (CELL_SYMBOLS * h..CELL_SYMBOLS * (h + 1)).fold(E::new(0, 0), |acc, i| acc + product(b, i));
                sums[h + 1] = sums[h] + cell;
            }
            sums
        });
        for (b, sums) in prefixes.iter().enumerate() {
            assert_eq!(sums[CELLS_PER_ROW], E::new(0, 0), "blob {b} is a codeword");
        }

        let mut w = CircuitWitness::zeros(&self.circuit);
        let slots = [self.cells.table];
        let widths = slots.map(|t| self.circuit.tables[t].width());
        let fragments = crate::stage!("Cells", || {
            parallel::map_collect(LEAVES, |leaf| {
                let (b, h) = (leaf / CELLS_PER_ROW, leaf % CELLS_PER_ROW);
                let mut f = Fragment::new(&widths);
                let cell = &codewords[b][CELL_SYMBOLS * h..CELL_SYMBOLS * (h + 1)];
                let stream: Vec<u64> = cell.iter().flat_map(|&s| [s as u64, (s >> 64) as u64]).collect();
                let (digest, first) = self.cells.fill(&mut f, 0, leaf as u64, &stream);
                let mut acc = prefixes[b][h];
                for r in 0..CELL_ROWS {
                    let row = first + r;
                    f.set_all(0, row, &self.cell_columns.acc, &[acc.c0, acc.c1]);
                    for s in 0..ROW_SYMBOLS {
                        let t = ROW_SYMBOLS * r + s;
                        if t < CELL_SYMBOLS {
                            let weight = weights[CELL_SYMBOLS * h + t].1[FACTORS - 1];
                            f.set_all(0, row, &self.cell_columns.weights[s], &[weight.c0, weight.c1]);
                            acc += product(b, CELL_SYMBOLS * h + t);
                        }
                    }
                }
                (f, digest)
            })
        });
        let (fragments, digests): (Vec<Fragment>, Vec<[u64; 25]>) = fragments.into_iter().unzip();
        crate::stage!("Fill", || assemble(&mut w, &self.circuit, &slots, &fragments));

        let table = &mut w.tables[self.weights_table];
        for (i, (factor_vals, products)) in weights.iter().enumerate() {
            for (column, &zp) in self.z_pows.iter().zip(&zs) {
                fill_lanes(table, i, column, &[zp.c0, zp.c1]);
            }
            for (column, &fv) in self.factors.iter().zip(factor_vals) {
                fill_lanes(table, i, column, &[fv.c0, fv.c1]);
            }
            for (column, &pv) in self.products.iter().zip(&products[1..]) {
                fill_lanes(table, i, column, &[pv.c0, pv.c1]);
            }
        }

        let mut nodes = vec![[0u64; 25]; 2 * LEAVES];
        nodes[LEAVES..].copy_from_slice(&digests);
        let table = &mut w.tables[self.merkle_table];
        let mut merkle_calls = Vec::with_capacity(LEAVES);
        for node in (1..LEAVES).rev() {
            let (left, right) = (nodes[2 * node], nodes[2 * node + 1]);
            fill_lanes(table, node - 1, &self.children[0], &left[..16]);
            fill_lanes(table, node - 1, &self.children[1], &right[..16]);
            let input = one_block_lanes(&[&left[..4], &right[..4]].concat());
            let mut output = input;
            keccak256::keccak_f(&mut output);
            merkle_calls.push(crate::KeccakCall {
                req: gpow(self.merkle_requests + node as u64 - 1).0,
                input,
                wide: true,
                full: false,
                output,
            });
            nodes[node] = output;
        }
        w.keccak.extend(merkle_calls);
        let blobs_tbl = &mut w.tables[self.blobs_table];
        for b in 0..DA_MAX_ROWS {
            fill_lanes(blobs_tbl, b, &self.blob_root, &nodes[DA_MAX_ROWS + b][..4]);
            blobs_tbl.set(b, &self.is_active, u64::from(b < n_blobs));
            blobs_tbl.set(b, &self.next_active, u64::from(b + 1 < n_blobs));
            blobs_tbl.set(b, &self.is_last_active, u64::from(b + 1 == n_blobs));
        }
        let root = nodes[1];
        let head = &mut w.tables[self.head_table];
        fill_lanes(head, 0, &self.root, &root[..16]);
        head.set(0, &self.n_blobs, n_blobs as u64);
        fill_lanes(head, 0, &self.z, &[z.c0, z.c1]);
        let input = one_block_lanes(&[root[0], root[1], root[2], root[3], n_blobs as u64, 0, 0, 0]);
        let out = w.keccak(gpow(self.head_requests).0, input, true, false);
        assert_eq!(lanes::<4>(&commitment), out[..4], "the commitment is leanDA's");
        fill_lanes(&mut w.tables[self.head_table], 0, &self.commitment, &out[..16]);
        let digest_input = one_block_lanes(&[out[0], out[1], out[2], out[3], z.c0, z.c1, 0, 0]);
        let digest = w.keccak(gpow(self.head_requests + 1).0, digest_input, true, false);
        let native = lanes::<4>(&verifier::da::digest(Some(commitment)));
        assert_eq!(native, digest[..4], "the DA digest is the statement's");
        let public = self
            .statement
            .fill(&mut w, [empty_list_digest(), empty_list_digest(), native]);
        w.finish_keccak(&self.circuit);
        (w, public)
    }
}

impl Default for FixedDaCircuit {
    fn default() -> Self {
        Self::new()
    }
}
