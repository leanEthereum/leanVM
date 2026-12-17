//! Run the ordinary protocol on public dummy inputs at one fixed specialization.

use primitives::field::{F64, F192 as F};
use primitives::multilinear::eq_table;
use verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS, input_weights, output_weights};

use crate::list::{self, Constants, Input, ZERO};
use crate::wire::ProverState;
use crate::{OutputClaim, Shape, Witness, commit_states};

const LAYERS: usize = 12;
const SHAPE: Shape = Shape::new(2, LAYERS);
const LOG: usize = SHAPE.n_log();
const SPLITS: usize = LOG - 4 + 1;
const COINS: usize = 1 + SPLITS + 11 + 1;
const LABEL: usize = 47 + 2 * SPLITS + 3 * 11 + 3;
const OPEN: usize = 1 + LAYERS * LABEL;
const WORDS: usize = OPEN + 2 * (LOG + 6) + 64;

struct Tape {
    claim: OutputClaim,
    coins: Vec<F>,
    rho: Vec<F>,
}

fn field(c: &mut Constants) -> F {
    F::new(c.word(), c.word(), c.word())
}

impl Tape {
    fn new() -> Self {
        let mut c = Constants(3);
        let instance = (0..LOG).map(|_| field(&mut c)).collect();
        let w = eq_table(
            &(0..verifier::KECCAK_WORD_BITS)
                .map(|_| field(&mut c))
                .collect::<Vec<_>>(),
        );
        let rho = w[verifier::KECCAK_INPUT_BASE..][..INPUT_WORDS].to_vec();
        let v = |w: &[F]| w.iter().map(|&x| x.into()).collect::<Vec<verifier::E>>();
        let weights = output_weights(&v(&w[..OUTPUT_WORDS]))
            .into_iter()
            .map(Into::into)
            .collect();
        let block_weights = input_weights(&v(&rho)).into_iter().map(Into::into).collect();
        let claim = OutputClaim {
            instance,
            weights,
            block_weights,
        };
        let coins = (0..1 + LAYERS * COINS + 1 + LOG + 6).map(|_| field(&mut c)).collect();
        Self { claim, coins, rho }
    }

    fn continuation(&self, i: usize) -> Vec<F> {
        let mut coins = self.coins.clone();
        if i != 0 {
            let mut c = Constants(4 + i as u64);
            for t in 0..LAYERS {
                let start = 1 + t * COINS + 1 + SPLITS + 3;
                coins[start..start + 8].fill_with(|| field(&mut c));
            }
            let n = coins.len();
            coins[n - 6..].fill_with(|| field(&mut c));
        }
        coins
    }

    fn proof(&self, a: Input, b: Input, suffix: usize) -> Vec<F> {
        let mut ps = ProverState::new(self.continuation(suffix));
        let mut committed = vec![F64::ZERO; 1 << SHAPE.stack_log()];
        commit_states(SHAPE, &[a, b], &mut committed[..SHAPE.slots() * SHAPE.n()]);
        let witness = Witness::from_committed(SHAPE, 2, &committed);
        let opening = witness.prove(&mut ps, &committed, &self.claim);
        assert_eq!(opening.point.len(), LOG + 6);
        let out = ps.finish();
        assert_eq!(out.len(), WORDS);
        out
    }
}

const OBSERVATIONS: usize = 80;
const COLUMNS: usize = 16;
const SIDE: usize = 61;

fn rank(mut rows: Vec<Vec<F>>) -> usize {
    let n = rows[0].len();
    let mut r = 0;
    for j in 0..n {
        if let Some(i) = (r..rows.len()).find(|&i| rows[i][j] != F::ZERO) {
            rows.swap(r, i);
            let (a, b) = rows.split_at_mut(r + 1);
            let pivot = &mut a[r][j..];
            let inv = pivot[0].inv();
            for x in pivot.iter_mut() {
                *x *= inv;
            }
            for row in b {
                let scale = row[j];
                if scale != F::ZERO {
                    for (x, &y) in row[j..].iter_mut().zip(pivot.iter()) {
                        *x += scale * y;
                    }
                }
            }
            r += 1;
        }
    }
    r
}

fn map<T: Send, G: Fn(usize) -> T + Sync>(n: usize, f: G) -> Vec<T> {
    let threads = std::env::var("WORKERS").map_or(4, |s| s.parse().unwrap());
    let mut rows = (0..n).map(|_| None).collect::<Vec<_>>();
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let job = || {
            let mut results = Vec::new();
            loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if i >= n {
                    break;
                }
                results.push((i, f(i)));
            }
            results
        };
        let handles = (0..threads).map(|_| scope.spawn(job)).collect::<Vec<_>>();
        for handle in handles {
            for (i, t) in handle.join().unwrap() {
                rows[i] = Some(t);
            }
        }
    });
    rows.into_iter().map(Option::unwrap).collect()
}

fn label(t: usize) -> usize {
    1 + t * LABEL
}

fn terminals(p: &[F], t: usize) -> &[F] {
    &p[label(t + 1) - 3..label(t + 1)]
}

fn xor(p: &[F], q: &[F]) -> Vec<F> {
    assert_eq!(p.len(), q.len());
    p.iter().zip(q).map(|(&x, &y)| x + y).collect()
}

impl Tape {
    /// Take differences on one input at the first of two slots.
    fn difference(&self, [a, b]: [Input; 2], right: Input, suffix: usize, zero: &[F]) -> Vec<F> {
        let p = self.proof(b, right, suffix);
        if a == ZERO {
            xor(&p, zero)
        } else {
            xor(&p, &self.proof(a, right, suffix))
        }
    }

    /// Decode the endpoint and shifted coefficient differences using the two verifier recurrences.
    fn polar(&self, t: usize, p: &[F], rows: &mut Vec<F>) -> F {
        let start = 1 + t * COINS;
        let coins = &self.coins[start..start + COINS];
        let w = &p[label(t)..label(t + 1)];
        let s = verifier::keccak::layer_point(coins[0].into()).into();
        let product = primitives::multilinear::poly_eval(&w[..47], s);
        let mut value = product;
        for j in 0..SPLITS {
            let r = if t > 0 {
                self.coins[start - COINS + 1 + j]
            } else if j + 1 == SPLITS {
                self.coins[0]
            } else {
                self.claim.instance[4 + j]
            };
            let a = w[47 + 2 * j];
            let b = w[48 + 2 * j];
            let constant = value + r * (a + b);
            if j + 1 == SPLITS {
                rows.extend([constant, constant + a + b]);
            }
            let x = coins[1 + j];
            value = constant + x * (a + x * b);
        }
        for j in 0..3 {
            let k = 47 + 2 * SPLITS + 3 * j;
            let h0 = w[k];
            let h2 = w[k + 1];
            let h3 = w[k + 2];
            let h1 = value + h2 + h3;
            let x = coins[1 + SPLITS + j];
            if t != 0 {
                rows.push(h1 + x.square() * h3);
            }
            rows.extend([h2 + x * h3, h3]);
            value = h0 + x * (h1 + x * (h2 + x * h3));
        }
        product
    }
}

fn cells(input: &Input, output: &Input) -> Vec<F> {
    use verifier::keccak::{input_words, output_words};
    input
        .iter()
        .copied()
        .chain(input_words(input, 0, 0, 0))
        .chain(output_words(output))
        .map(|x| F::new(x, 0, 0))
        .collect()
}

fn ambient_table() -> usize {
    let rows = (0..3200)
        .map(|i| {
            let mut x = [ZERO; 2];
            x[i / 1600][(i / 64) % 25] = 1 << (i % 64);
            cells(&x[0], &x[1])
        })
        .collect();
    rank(rows) + 1
}

fn bus(input: &Input, output: &Input) -> Vec<F> {
    let mut c = Constants(700);
    let weights = eq_table(&[field(&mut c), field(&mut c)]);
    let a = field(&mut c);
    let b = field(&mut c);
    let mut sectors = vec![F::ZERO; 8];
    for (start, data) in [(0, input), (17, output)] {
        for (cell, (lo, hi)) in verifier::layout::keccak_cell_lanes(false).into_iter().enumerate() {
            let index = 2 + start + cell;
            let value = |limb: Option<usize>| F64(limb.map_or(0, |i| data[i]));
            sectors[index / 4] += weights[index % 4] * (a.mul_base(value(lo)) + b.mul_base(value(hi)));
        }
    }
    sectors
}

struct Auxiliary {
    table: Vec<F>,
    slot: Vec<F>,
    sectors: Vec<F>,
}

impl Tape {
    fn auxiliary(&self, a: Input, b: Input, p: &[F]) -> Auxiliary {
        let permute = |mut x: Input| {
            primitives::hash::keccak_f(&mut x);
            x
        };
        let input = std::array::from_fn(|j| a[j] ^ b[j]);
        let (y, z) = (permute(a), permute(b));
        let output = std::array::from_fn(|j| y[j] ^ z[j]);
        let mut table = cells(&input, &output);
        table.push(p[0]);
        let sectors = bus(&input, &output);
        let beta = self.coins[LAYERS * COINS];
        let gamma = self.coins[LAYERS * COINS + 1];
        let input_claim: F = self
            .rho
            .iter()
            .zip(verifier::keccak::input_words(&input, 0, 0, 0))
            .map(|(&w, x)| w.mul_base(F64(x)))
            .sum();
        let eq0: F = self.claim.instance.iter().map(|&r| F::ONE + r).product();
        let qx = gamma * (p[0] + gamma * eq0 * input_claim);
        let t = terminals(p, LAYERS - 1);
        let qy = t[0] + beta * (t[1] + beta * t[2]);
        let mut slot = vec![qx, qy];
        slot.extend(&p[OPEN + 2 * LOG..]);
        Auxiliary { table, slot, sectors }
    }
}

fn check_basis(tape: &Tape, zeros: &[Vec<F>]) -> bool {
    let basis = list::basis();
    let rows = map(basis.len(), |i| {
        let e = &basis[i];
        assert!(e.cell.is_some());
        let mut row = Vec::new();
        for (s, zero) in zeros.iter().enumerate().take(20) {
            let p = tape.difference(e.ends, ZERO, s, zero);
            let folded: F = p[WORDS - 64..]
                .iter()
                .enumerate()
                .map(|(j, &x)| x.mul_base(F64(1 << j)))
                .sum();
            row.extend([folded.c0, folded.c1, folded.c2].map(|x| F::new(x, 0, 0)));
        }
        row
    });
    // Apply the same public opening functionals to generators of ker(T_x).
    // Rank 50 after adjoining them certifies the image on the 13 occupied lanes.
    let mut columns = vec![Vec::new(); list::BASIS];
    for s in 0..20 {
        let coins = tape.continuation(s);
        let n = coins.len();
        let step: F = coins[n - 6 - LOG..n - 6].iter().map(|&z| F::ONE + z).product();
        let weights = eq_table(&coins[n - 6..]);
        for (c, &w) in columns.iter_mut().zip(&weights) {
            c.extend((step * w).to_limbs().map(|x| F::new(x, 0, 0)));
        }
    }
    let space = verifier::Subspace::new(24);
    let projected = (0..64u64).all(|u| {
        let z = space.at(verifier::K(u << 22));
        let w = [verifier::K(1), z[22], z[23], z[22] * z[23]];
        let mut joined = list::PROJECTED.map(|j| rows[j].clone()).to_vec();
        for j in 0..50 {
            if j % 4 != 0 {
                let col = columns[j]
                    .iter()
                    .zip(&columns[j / 4 * 4])
                    .map(|(&a, &b)| a + b.mul_base(F64(w[j % 4].0)))
                    .collect();
                joined.push(col);
            }
        }
        rank(joined) == list::BASIS
    });
    projected && rank(rows) == list::BASIS
}

struct Column {
    responses: [Vec<F>; LAYERS],
    rectangle: [Vec<F>; LAYERS],
    auxiliary: Option<Auxiliary>,
}

fn check(tape: &Tape) -> bool {
    let common = list::common();
    let zeros = map(OBSERVATIONS, |s| tape.proof(ZERO, ZERO, s));
    let basis = check_basis(tape, &zeros);
    println!("base words pass {basis}");
    let right = map(SIDE, |j| {
        assert_eq!(common[j].ends[0], ZERO);
        tape.proof(ZERO, common[j].ends[1], 0)
    });
    let columns = map(common.len(), |i| {
        let mut responses = std::array::from_fn(|_| Vec::new());
        let mut rectangle = std::array::from_fn(|_| Vec::new());
        let edge = common[i].ends;
        let one = tape.difference(edge, ZERO, 0, &zeros[0]);
        for (s, zero) in zeros.iter().enumerate() {
            let p = if s == 0 {
                one.clone()
            } else {
                tape.difference(edge, ZERO, s, zero)
            };
            for (t, row) in responses.iter_mut().enumerate() {
                row.extend_from_slice(terminals(&p, t));
            }
        }
        let second = (SIDE..2 * SIDE).contains(&i);
        for j in 0..if second { SIDE } else { COLUMNS } {
            let both = tape.difference(edge, common[j].ends[1], 0, &right[j]);
            let mixed = xor(&one, &both);
            for t in 0..LAYERS {
                let mut coefficients = Vec::new();
                let product = tape.polar(t, &mixed, &mut coefficients);
                if j < COLUMNS {
                    responses[t].extend(coefficients);
                }
                if second {
                    rectangle[t].push(product);
                }
            }
        }
        let auxiliary = (i < 2 * SIDE).then(|| tape.auxiliary(edge[0], edge[1], &one));
        Column {
            responses,
            rectangle,
            auxiliary,
        }
    });
    let aux = columns.iter().filter_map(|c| c.auxiliary.as_ref()).collect::<Vec<_>>();
    let table = rank(aux.iter().map(|a| a.table.clone()).collect()) == ambient_table();
    let slot = rank(aux.iter().map(|a| a.slot.clone()).collect()) == 77;
    let bus = rank(aux.iter().take(8).map(|a| a.sectors.clone()).collect()) == 8;
    println!("table pass {table}, opening pass {slot}, bus pass {bus}");
    let result = map(LAYERS, |t| {
        let required = 200 + COLUMNS * if t == 0 { 8 } else { 11 };
        let top = rank(columns.iter().map(|c| c.responses[t].clone()).collect()) == required;
        let last = rank(columns[SIDE..2 * SIDE].iter().map(|c| c.rectangle[t].clone()).collect()) >= 58;
        (top, last)
    });
    let top = result.iter().all(|r| r.0);
    let last = result.iter().all(|r| r.1);
    println!("joint polar test pass {top}, last rectangle pass {last}");
    basis && table && slot && bus && top && last
}

pub fn run() {
    let tape = Tape::new();
    assert!(check(&tape), "response certificate failed");
    println!("public response certificate passes");
}
