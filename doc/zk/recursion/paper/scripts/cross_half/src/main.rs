//! Which retained coordinates of the Keccak reduction have a mixed difference between two switched calls.
//!
//! Section 33 claims: two calls with different top pack bits have a zero mixed difference in every earlier coordinate
//! (the 47 product coefficients and every pack-round endpoint, the top pack round included) and in general a nonzero
//! one in the top coordinates (segment endpoints and shifted position coefficients). Runs the unchanged stable reduction
//! at `Shape::new(2, 12)` (nine call-index bits, five pack bits) with the fixed public coins of the response checker.

include!(concat!(env!("OUT_DIR"), "/lib.rs"));

#[path = "../../../../protocol/src/list.rs"]
#[allow(dead_code)]
mod list;
#[path = "../../../../protocol/src/wire.rs"]
mod wire;

use list::{Constants, Input, ZERO};
// `F64`, `F192` and `eq_table` are imported by the included `lib.rs`.
type F = F192;
use verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS, input_weights, output_weights};

const LAYERS: usize = 12;
const SHAPE: Shape = Shape::new(2, LAYERS);
const LOG: usize = SHAPE.n_log();
const SPLITS: usize = LOG - 4 + 1;
const COINS: usize = 1 + SPLITS + 11 + 1;
const LABEL: usize = 47 + 2 * SPLITS + 3 * 11 + 3;

fn field(c: &mut Constants) -> F {
    F::new(c.word(), c.word(), c.word())
}

struct Tape {
    claim: OutputClaim,
    coins: Vec<F>,
}

impl Tape {
    fn new() -> Self {
        let mut c = Constants(3);
        let instance = (0..LOG).map(|_| field(&mut c)).collect();
        let w = eq_table(&(0..verifier::KECCAK_WORD_BITS).map(|_| field(&mut c)).collect::<Vec<_>>());
        let rho = w[verifier::KECCAK_INPUT_BASE..][..INPUT_WORDS].to_vec();
        let v = |w: &[F]| w.iter().map(|&x| x.into()).collect::<Vec<verifier::E>>();
        let weights = output_weights(&v(&w[..OUTPUT_WORDS])).into_iter().map(Into::into).collect();
        let block_weights = input_weights(&v(&rho)).into_iter().map(Into::into).collect();
        let claim = OutputClaim { instance, weights, block_weights };
        let coins = (0..1 + LAYERS * COINS + 1 + LOG + 6).map(|_| field(&mut c)).collect();
        Self { claim, coins }
    }

    /// The proof scalars with the given inputs placed at the given call indices, the all-zero input elsewhere.
    fn proof(&self, placed: &[(usize, Input)]) -> Vec<F> {
        let n = placed.iter().map(|p| p.0).max().unwrap() + 1;
        let mut inputs = vec![ZERO; n];
        for &(i, x) in placed {
            inputs[i] = x;
        }
        let mut ps = ProverState::new(self.coins.clone());
        let mut committed = vec![F64::ZERO; 1 << SHAPE.stack_log()];
        commit_states(SHAPE, &inputs, &mut committed[..SHAPE.slots() * SHAPE.n()]);
        let witness = Witness::from_committed(SHAPE, n, &committed);
        let _ = witness.prove(&mut ps, &committed, &self.claim);
        ps.finish()
    }

    /// Decode, from a wire difference, the 47 product coefficients, the endpoints `(h(0), h(1))` of every pack round
    /// and of the segment round, and the shifted position coefficients, as the verifier's recurrences do.
    fn decode(&self, t: usize, p: &[F]) -> (Vec<F>, Vec<[F; 2]>, Vec<F>) {
        let start = 1 + t * COINS;
        let coins = &self.coins[start..start + COINS];
        let w = &p[1 + t * LABEL..1 + (t + 1) * LABEL];
        let s = verifier::keccak::layer_point(coins[0].into()).into();
        let mut value = primitives::multilinear::poly_eval(&w[..47], s);
        let mut ends = Vec::new();
        for j in 0..SPLITS {
            let r = if t > 0 {
                self.coins[start - COINS + 1 + j]
            } else if j + 1 == SPLITS {
                self.coins[0]
            } else {
                self.claim.instance[4 + j]
            };
            let (a, b) = (w[47 + 2 * j], w[48 + 2 * j]);
            let constant = value + r * (a + b);
            ends.push([constant, constant + a + b]);
            let x = coins[1 + j];
            value = constant + x * (a + x * b);
        }
        let mut shifted = Vec::new();
        for j in 0..3 {
            let k = 47 + 2 * SPLITS + 3 * j;
            let (h0, h2, h3) = (w[k], w[k + 1], w[k + 2]);
            let h1 = value + h2 + h3;
            let x = coins[1 + SPLITS + j];
            if t != 0 {
                shifted.push(h1 + x.square() * h3);
            }
            shifted.extend([h2 + x * h3, h3]);
            value = h0 + x * (h1 + x * (h2 + x * h3));
        }
        (w[..47].to_vec(), ends, shifted)
    }
}

fn add(ps: &[&[F]]) -> Vec<F> {
    (0..ps[0].len()).map(|k| ps.iter().map(|p| p[k]).sum()).collect()
}

fn zero(v: &[F]) -> bool {
    v.iter().all(|&x| x == F::ZERO)
}

fn main() {
    parallel::set_num_threads(1);
    let tape = Tape::new();
    let common = list::common();
    let (u, v) = (common[0].ends[1], common[1].ends[1]);
    // (first call, second call, name). The expected zeros follow from the two pack numbers.
    let cases: [(usize, usize, &str); 4] = [
        (0, 1, "same pack"),
        (0, 16, "packs differing in pack bit 0, same half"),
        (0, 256, "different halves (top pack bit)"),
        (5, 256 + 16 * 7 + 9, "different halves, several pack bits"),
    ];
    let mut ok = true;
    for (i, j, name) in cases {
        let p = |a: bool, b: bool| {
            tape.proof(&[(i, if a { u } else { ZERO }), (j, if b { v } else { ZERO })])
        };
        let (p11, p01, p10, p00) = (p(true, true), p(false, true), p(true, false), p(false, false));
        let mixed = add(&[&p11, &p01, &p10, &p00]);
        let (pi, pj) = (i >> 4, j >> 4);
        // The first pack round whose two endpoints can both see the two calls: above the highest differing pack bit.
        let differ = pi ^ pj;
        let first_shared = if differ == 0 { 0 } else { (usize::BITS - differ.leading_zeros()) as usize };
        println!("{name}: calls {i} and {j}, packs {pi} and {pj}");
        for t in 0..LAYERS {
            let (product, ends, shifted) = tape.decode(t, &mixed);
            let rounds: Vec<bool> = ends.iter().map(|e| zero(e)).collect();
            let expect_product = pi != pj;
            let mut good = zero(&product) == expect_product;
            for (k, &z) in rounds.iter().enumerate().take(SPLITS - 1) {
                good &= z == (k < first_shared);
            }
            good &= !rounds[SPLITS - 1] && !zero(&shifted);
            ok &= good;
            println!(
                "  label {t:2}: product zero {}, pack rounds zero {:?}, segment zero {}, shifted zero {}, as expected {good}",
                zero(&product),
                &rounds[..SPLITS - 1],
                rounds[SPLITS - 1],
                zero(&shifted)
            );
        }
    }
    println!("cross-half structure {}", if ok { "passes" } else { "FAILS" });
    assert!(ok);
}
