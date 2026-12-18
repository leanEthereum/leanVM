//! Properties of the products, on every arm this build has: each equals a schoolbook reference and the portable form.

use proptest::prelude::*;

use super::*;

/// Edge words: zero, one, all bits, the top bit, the top nibble that drives the reduction's spill, the modulus tail.
const CORNERS: [u64; 6] = [0, 1, u64::MAX, 1 << 63, 0xF000_0000_0000_0000, 0x1B];

/// A word: uniform, a corner, a single bit, or uniform with a chosen top nibble.
fn word() -> impl Strategy<Value = u64> {
    prop_oneof![
        4 => any::<u64>(),
        1 => proptest::sample::select(CORNERS.as_slice()),
        1 => (0..64u32).prop_map(|i| 1 << i),
        1 => (any::<u64>(), 0..16u64).prop_map(|(w, n)| w & !(0xF << 60) | n << 60),
    ]
}

fn k() -> impl Strategy<Value = K> {
    word().prop_map(K)
}

fn e() -> impl Strategy<Value = E> {
    (word(), word(), word()).prop_map(|(c0, c1, c2)| E::new(c0, c1, c2))
}

/// A 128-bit coefficient before its reduction: two words.
fn wide() -> impl Strategy<Value = [u64; 2]> {
    [word(), word()]
}

/// `p` modulo `x^64 + x^4 + x^3 + x + 1`, by long division.
fn reference_reduce(mut p: u128) -> u64 {
    for bit in (64..128).rev() {
        if (p >> bit) & 1 != 0 {
            p ^= ((1u128 << 64) | 0x1B) << (bit - 64);
        }
    }
    p as u64
}

/// The schoolbook carry-less product, then its reduction.
fn reference_mul(a: u64, b: u64) -> u64 {
    reference_reduce(
        (0..64)
            .filter(|i| (a >> i) & 1 != 0)
            .fold(0, |p, i| p ^ (b as u128) << i),
    )
}

/// `x * y` in `E` from the schoolbook products, folded by `y^3 = y + 1`.
fn reference_e_mul(x: E, y: E) -> E {
    let (a, b) = ([x.c0, x.c1, x.c2], [y.c0, y.c1, y.c2]);
    let mut d = [0u64; 5];
    for i in 0..3 {
        for j in 0..3 {
            d[i + j] ^= reference_mul(a[i], b[j]);
        }
    }
    // y^3 = y + 1, y^4 = y^2 + y.
    E::new(d[0] ^ d[3], d[1] ^ d[3] ^ d[4], d[2] ^ d[4])
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8192))]

    #[test]
    fn k_product_is_the_reference(a in k(), b in k()) {
        prop_assert_eq!((a * b).0, reference_mul(a.0, b.0));
        prop_assert_eq!(portable::k_mul(a, b), a * b);
        prop_assert_eq!(a.square(), a * a);
        prop_assert_eq!(portable::k_square(a), a.square());
    }

    #[test]
    fn k_is_a_field(a in k(), b in k(), c in k()) {
        prop_assert_eq!(a * b, b * a);
        prop_assert_eq!((a * b) * c, a * (b * c));
        prop_assert_eq!(a * (b + c), a * b + a * c);
        prop_assert_eq!(a + b, K(a.0 ^ b.0));
        prop_assert_eq!(portable::k_inv(a), a.inv());
        if a != K::ZERO {
            prop_assert_eq!(a * a.inv(), K::ONE);
        }
    }

    #[test]
    fn reduce_is_long_division(hi in word(), lo in word()) {
        let p = (hi as u128) << 64 | lo as u128;
        prop_assert_eq!(reduce(p), reference_reduce(p));
    }

    #[test]
    fn e_product_is_the_reference(x in e(), y in e(), c in k()) {
        prop_assert_eq!(x * y, reference_e_mul(x, y));
        prop_assert_eq!(portable::e_mul(x, y), x * y);
        prop_assert_eq!(x.square(), reference_e_mul(x, x));
        prop_assert_eq!(portable::e_square(x), x.square());
        prop_assert_eq!(x * c, reference_e_mul(x, E::from(c)));
        prop_assert_eq!(portable::e_mul_k(x, c), x * c);
    }

    #[test]
    fn e_unreduced_products_reduce_to_the_product(x in e(), y in e(), c in k()) {
        prop_assert_eq!(x.mul_unreduced(y), portable::e_mul_unreduced(x, y));
        prop_assert_eq!(E::reduce(x.mul_unreduced(y)), x * y);
        prop_assert_eq!(x.mul_k_unreduced(c), portable::e_mul_k_unreduced(x, c));
        prop_assert_eq!(E::reduce(x.mul_k_unreduced(c)), x * c);
    }

    #[test]
    fn e_reduce_is_the_portable_one(u in [wide(), wide(), wide()]) {
        prop_assert_eq!(E::reduce(u), portable::e_reduce(u));
    }

    #[test]
    fn e_is_a_field(x in e(), y in e(), z in e()) {
        prop_assert_eq!(x * y, y * x);
        prop_assert_eq!((x * y) * z, x * (y * z));
        prop_assert_eq!(x * (y + z), x * y + x * z);
        prop_assert_eq!(x + y, E::new(x.c0 ^ y.c0, x.c1 ^ y.c1, x.c2 ^ y.c2));
    }

    #[test]
    fn e_inverse(x in e(), c in k(), c2 in word()) {
        for v in [x, E::from(c), E::new(0, 0, c2)] {
            prop_assert_eq!(portable::e_inv(v), v.inv());
            if v != E::ZERO {
                prop_assert_eq!(v * v.inv(), E::ONE);
            }
        }
        prop_assert_eq!(portable::frobenius(x), (0..64).fold(x, |v, _| v.square()));
    }
}

#[test]
fn powers_are_the_squaring_runs() {
    for (table, run) in POWERS.iter().zip([7, 15, 31]) {
        for (i, &word) in table.iter().enumerate() {
            let v = K(((i % 16) as u64) << (4 * (i / 16)));
            assert_eq!(K(word), (0..run).fold(v, |v, _| v * v));
        }
    }
}

#[test]
fn zero_and_the_generator() {
    assert_eq!(K::ZERO.inv(), K::ZERO);
    assert_eq!(E::ZERO.inv(), E::ZERO);
    let y = E::new(0, 1, 0);
    assert_eq!(y * y * y, y + E::ONE);
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "vpclmulqdq"
))]
#[test]
#[should_panic(expected = "assertion `left == right` failed")]
fn dot_base_rejects_unequal_lengths() {
    x8::dot_base(&[[0; 24]; 2], &[[0; 8]; 1]);
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "pclmulqdq",
    target_feature = "vpclmulqdq"
))]
#[test]
#[should_panic(expected = "assertion `left == right` failed")]
fn dot_base_ymm_rejects_unequal_lengths() {
    x4::dot_base(&[[0; 24]; 2], &[[0; 8]; 1]);
}
