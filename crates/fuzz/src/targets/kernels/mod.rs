//! The `kernels` group: the prover's field, hashes, NTT, commitments and multilinear kernels, in every CPU tier this
//! machine runs, against plain references written here. A disagreement is High: two implementations of one function
//! differ. A forgery accepted is Critical.

use crate::{Cost, Outcome, Source, Target};

mod bits;
mod da;
mod field;
mod hash;
mod merkle;
mod ntt;
mod parallel;
mod sponge;
mod tiered;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "kernel-field",
        about: "K and E, the unreduced, batched and eight-lane kernels, and the verifier's field, against a schoolbook",
        cost: Cost::Cheap,
        run: field::run,
    },
    &Target {
        name: "kernel-hash",
        about: "Keccak-256 and SHAKE256, one-shot, streaming, batched and the permutation, against sha3 and the spec",
        cost: Cost::Cheap,
        run: hash::run,
    },
    &Target {
        name: "kernel-ntt",
        about: "the additive NTT and its planned encode against a naive novel-basis evaluation",
        cost: Cost::Cheap,
        run: ntt::run,
    },
    &Target {
        name: "kernel-merkle",
        about: "Keccak and SHAKE commitments in every tier against the scalar transform and a tree hashed here, across the cut; openings read back by the verifier, edited ones refused",
        cost: Cost::Cheap,
        run: merkle::run,
    },
    &Target {
        name: "kernel-sponge",
        about: "the Fiat-Shamir duplex and its grind, serial and pooled, against a duplex written here and the verifier's transcript; the smallest nonce",
        cost: Cost::Cheap,
        run: sponge::run,
    },
    &Target {
        name: "kernel-bits",
        about: "the bit transpose, the bit fold and streaming copies against bit loops",
        cost: Cost::Cheap,
        run: bits::run,
    },
    &Target {
        name: "kernel-parallel",
        about: "every thread-pool primitive at edge counts and chunks against a sequential loop; find_first's minimality; panics and nested dispatch",
        cost: Cost::Cheap,
        run: parallel::run,
    },
    &Target {
        name: "kernel-tiered",
        about: "commit_shake, mle_eval, combine_rows and dot_rows in every tier against references; leanPCS round trips",
        cost: Cost::Cheap,
        run: tiered::run,
    },
    &Target {
        name: "kernel-da",
        about: "LeanDA's encoding against a naive evaluation, its commitment against sha3, cell openings and forgeries",
        cost: Cost::Cheap,
        run: da::run,
    },
];

/// High for the first kernel of `checks` that disagrees, with `detail`.
pub fn all(checks: &[(&str, bool)], detail: impl FnOnce() -> String) -> crate::Outcome {
    match checks.iter().find(|(_, ok)| !ok) {
        Some((kernel, _)) => Err(crate::Finding::high(
            format!("{kernel} disagrees with its reference"),
            detail(),
        )),
        None => Ok(()),
    }
}

/// `f()` in every tier this build runs here, each against `want`.
pub fn in_tiers<T: PartialEq + std::fmt::Debug>(kernel: &str, want: &T, detail: &str, f: impl Fn() -> T) -> Outcome {
    for tier in dispatch::__tiers_here() {
        let got = dispatch::__with_tier(tier, &f);
        if got != *want {
            return Err(crate::Finding::high(
                format!("{kernel} in tier {tier:?} disagrees with its reference"),
                format!("{detail}\ngot {got:?}\nwant {want:?}"),
            ));
        }
    }
    Ok(())
}

/// Critical if `accepted`: a forgery of `what` passed.
pub fn refuse(accepted: bool, what: &str, detail: impl FnOnce() -> String) -> crate::Outcome {
    match accepted {
        true => Err(crate::Finding::critical(format!("{what} accepted"), detail())),
        false => Ok(()),
    }
}

/// A `K` element, often on an edge: zero, one, all ones, a single bit, a run of ones.
pub fn k(src: &mut Source) -> u64 {
    match src.below(6) {
        0 => u64::MAX << src.below(64),
        1 => u64::MAX >> src.below(64),
        _ => src.edgy_u64(),
    }
}

/// An `E` element as its limbs, `y^0` first, often with zero limbs.
pub fn e(src: &mut Source) -> [u64; 3] {
    std::array::from_fn(|_| if src.chance(1, 4) { 0 } else { k(src) })
}

/// `n` `K` words expanded from one draw, a few replaced by edges.
pub fn words(src: &mut Source, n: usize) -> Vec<u64> {
    let mut out = src.bulk_u64(n);
    for _ in 0..src.below(4) {
        if n > 0 {
            let i = src.below(n);
            out[i] = k(src);
        }
    }
    out
}

/// The verifier's `E` of limbs.
pub fn ve(x: [u64; 3]) -> verifier::E {
    verifier::E::new(x[0], x[1], x[2])
}

/// Plain references: bit loops and the specifications' definitions, nothing shared with the code under test.
pub mod reference {
    use verifier::K;

    /// The carry-less product, a bit at a time.
    pub fn clmul(a: u64, b: u64) -> u128 {
        (0..64)
            .filter(|i| a >> i & 1 == 1)
            .fold(0, |acc, i| acc ^ u128::from(b) << i)
    }

    /// Long division by `x^64 + x^4 + x^3 + x + 1`, a bit at a time.
    pub fn reduce(mut p: u128) -> u64 {
        for i in (64..128).rev() {
            if p >> i & 1 == 1 {
                p ^= 0x1B << (i - 64) | 1 << i;
            }
        }
        p as u64
    }

    pub fn mul_k(a: u64, b: u64) -> u64 {
        reduce(clmul(a, b))
    }

    pub fn pow_k(a: u64, e: u128) -> u64 {
        (0..128).rev().fold(1, |acc, i| {
            let sq = mul_k(acc, acc);
            if e >> i & 1 == 1 { mul_k(sq, a) } else { sq }
        })
    }

    /// The schoolbook product in `E`, then `y^4 = y^2 + y` and `y^3 = y + 1`.
    pub fn mul_e(a: [u64; 3], b: [u64; 3]) -> [u64; 3] {
        let mut p = [0u128; 5];
        for i in 0..3 {
            for j in 0..3 {
                p[i + j] ^= clmul(a[i], b[j]);
            }
        }
        let (p3, p4) = (p[3], p[4]);
        [reduce(p[0] ^ p3), reduce(p[1] ^ p3 ^ p4), reduce(p[2] ^ p4)]
    }

    pub fn add_e(a: [u64; 3], b: [u64; 3]) -> [u64; 3] {
        std::array::from_fn(|i| a[i] ^ b[i])
    }

    pub fn pow_e(a: [u64; 3], e: u128) -> [u64; 3] {
        (0..128).rev().fold([1, 0, 0], |acc, i| {
            let sq = mul_e(acc, acc);
            if e >> i & 1 == 1 { mul_e(sq, a) } else { sq }
        })
    }

    /// Ethereum's Keccak-256, from `sha3`.
    pub fn keccak256(data: &[u8]) -> [u8; 32] {
        use sha3::Digest;
        sha3::Keccak256::digest(data)[..].try_into().unwrap()
    }

    /// SHAKE256 read to `n` bytes, from `sha3`.
    pub fn shake256(data: &[u8], n: usize) -> Vec<u8> {
        use sha3::digest::ExtendableOutput;
        let mut out = vec![0; n];
        sha3::Shake256::digest_xof(data, &mut out);
        out
    }

    pub fn shake40(data: &[u8]) -> [u8; 40] {
        shake256(data, 40).try_into().unwrap()
    }

    /// The root of a binary tree of SHAKE256-320 over `level`, a power of two of digests.
    pub fn shake_root(mut level: Vec<[u8; 40]>) -> [u8; 40] {
        while level.len() > 1 {
            level = level.chunks(2).map(|p| shake40(&[p[0], p[1]].concat())).collect();
        }
        level[0]
    }

    /// The novel polynomial basis on the domain `{0, 1, 2, ...}` (an integer `i` is the polynomial of its bits):
    /// `X_k = prod_{j in bits(k)} W_j / W_j(2^j)`, `W_j(x) = prod_{u < 2^j} (x + u)`. In the verifier's `K`, which
    /// `kernel-field` checks against the bit loops.
    pub struct Novel {
        /// `w[j][b]`: the normalized `W_j` at `2^b`.
        w: Vec<[u64; DIM]>,
    }

    /// The largest domain, as a logarithm.
    pub const DIM: usize = 17;

    impl Novel {
        /// The table, by the products themselves, built once.
        pub fn get() -> &'static Self {
            static NOVEL: std::sync::OnceLock<Novel> = std::sync::OnceLock::new();
            NOVEL.get_or_init(|| {
                let w_at = |j: usize, x: u64| (0..1u64 << j).fold(K::ONE, |acc, u| acc * K(x ^ u));
                let w = (0..DIM)
                    .map(|j| {
                        let norm = w_at(j, 1 << j).inv();
                        std::array::from_fn(|b| (w_at(j, 1 << b) * norm).0)
                    })
                    .collect();
                Novel { w }
            })
        }

        /// The normalized `W_j` at `x`: it is F2-linear, so the sum of its values at the bits of `x`.
        pub fn w(&self, j: usize, x: usize) -> u64 {
            (0..DIM)
                .filter(|b| x >> b & 1 == 1)
                .fold(0, |acc, b| acc ^ self.w[j][b])
        }

        /// `[X_0(x), ..., X_{n-1}(x)]`, `n` a power of two.
        pub fn basis_at(&self, x: usize, n: usize) -> Vec<K> {
            let mut out = vec![K::ONE; n];
            for j in 0..n.trailing_zeros() as usize {
                let wj = K(self.w(j, x));
                for i in 0..1 << j {
                    out[i | 1 << j] = out[i] * wj;
                }
            }
            out
        }
    }

    /// `sum_k coeffs[k] X_k(x)` at every `x < 2^dim`, a lane of novel-basis coefficients each.
    pub fn evaluate(lanes: &[Vec<u64>], dim: usize) -> Vec<Vec<u64>> {
        let novel = Novel::get();
        let n = lanes.iter().map(Vec::len).max().unwrap_or(1).next_power_of_two();
        let mut out = vec![vec![0; 1 << dim]; lanes.len()];
        for x in 0..1 << dim {
            let basis = novel.basis_at(x, n);
            for (lane, out) in lanes.iter().zip(&mut out) {
                out[x] = lane.iter().zip(&basis).fold(K::ZERO, |acc, (&c, &b)| acc + K(c) * b).0;
            }
        }
        out
    }
}
