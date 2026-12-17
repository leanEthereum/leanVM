//! The products against a schoolbook reference and fixed vectors, on every arm this build has.

use super::*;

/// A xorshift generator of test inputs.
fn xorshift(mut state: u64) -> impl FnMut() -> u64 {
    move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    }
}

/// Known answers `(a, b, a * b)`, which the schoolbook product also reproduces.
const K_VECTORS: [(u64, u64, u64); 3] = [
    (0x01090913877ed8ed, 0x66ab35ac2768468f, 0x50c4519dc383744a),
    (0xa7715ae18f12a3b5, 0x05743059f43fa4f5, 0xeb64cd9cd9cda6df),
    (0xbd3efb4705e79ddd, 0x3aff618604de4ae0, 0xc3d7a95fa9cb59bb),
];

/// An `E` vector: `(a, b, a * b, a * a)`, by limbs.
type ReferenceVector = ([u64; 3], [u64; 3], [u64; 3], [u64; 3]);

/// Known answers, which the schoolbook product also reproduces.
const E_VECTORS: [ReferenceVector; 4] = [
    (
        [0x950e87d7f5606615, 0x2c61275c9e6b6cf8, 0x1f00bca0042db923],
        [0x6dbca290a9eab706, 0x4c10a4fe30cffdda, 0xf26fff4cc4fd394d],
        [0x888a0fc35abaf5f6, 0x68a84cbc132b0649, 0x9fdeaf613003cabe],
        [0x8fba131ad5d46b8c, 0x1c170457f537a805, 0x3632cc098ca15135],
    ),
    (
        [0x6814a2bc786a6d2d, 0xa26b351e6c8042c5, 0x54760e7fbc051c6c],
        [0xd4c08880a5a4666d, 0x29610ae0eed8f1e7, 0xc34bd8e2fe5213e5],
        [0x2ad322ebf2f9043b, 0x8ac800aa67154c80, 0x6d0f76651d3c4d0c],
        [0xcf800ef2b83bb43a, 0xefe1c6cd064dd44c, 0x57dc5c7a60e2981b],
    ),
    (
        [0x6c50afb6e9fb123d, 0x6f28d015a2aa0b9d, 0x4e385994ebac94af],
        [0x194f9545adba52ce, 0xc675ce05588f882f, 0x57de8c051d4b7ef2],
        [0xea6b9f9d23d4a1ff, 0xd82aa6058c431457, 0x5fd4d8fda2f1e74a],
        [0x8f30fe43aa05b396, 0xe3593591eccd9efe, 0x7c5a1b128788c51f],
    ),
    (
        [0xd998efd82733e933, 0x6df216c33f8f3201, 0x11dc6f3fcb57d5d8],
        [0x8860a84722025e05, 0x33176469aa6ef630, 0x607507ebc5b864d7],
        [0xfa3a0d66cdfbc1b3, 0xbd47bd3343aad307, 0xdaf50186477f6a77],
        [0x69c8d8c24f416884, 0x4b597d648a162147, 0x95603a5d95c9512a],
    ),
];

/// Edge operands: zero, one, all bits, the top bits that drive the reduction's spill, and the modulus tail.
const CORNERS: [u64; 6] = [0, 1, u64::MAX, 1 << 63, 0xF000_0000_0000_0000, 0x1B];

/// Schoolbook product, then long division by the modulus.
fn reference_mul(a: u64, b: u64) -> u64 {
    let mut p = (0..64)
        .filter(|i| (a >> i) & 1 != 0)
        .fold(0u128, |p, i| p ^ (b as u128) << i);
    for bit in (64..128).rev() {
        if (p >> bit) & 1 != 0 {
            p ^= ((1u128 << 64) | 0x1B) << (bit - 64);
        }
    }
    p as u64
}

/// `x * y` in `E` from the schoolbook products, folded by `y^3 = y + 1`.
fn reference_e_mul(x: E, y: E) -> E {
    let m = |a, b| reference_mul(a, b);
    let (a, b) = ([x.c0, x.c1, x.c2], [y.c0, y.c1, y.c2]);
    let mut d = [0u64; 5];
    for i in 0..3 {
        for j in 0..3 {
            d[i + j] ^= m(a[i], b[j]);
        }
    }
    // y^3 = y + 1, y^4 = y^2 + y.
    E::new(d[0] ^ d[3], d[1] ^ d[3] ^ d[4], d[2] ^ d[4])
}

/// The operands: the vectors' limbs, the corners and pseudorandom words.
fn operands() -> impl Iterator<Item = u64> + Clone {
    let mut next = xorshift(0x9E37_79B9_7F4A_7C15);
    let random: [u64; 40] = core::array::from_fn(|_| next());
    K_VECTORS
        .into_iter()
        .flat_map(|(a, b, c)| [a, b, c])
        .chain(CORNERS)
        .chain(random)
}

#[test]
fn k_matches_reference() {
    for (a, b, c) in K_VECTORS {
        assert_eq!(K(a) * K(b), K(c));
    }
    // Inputs with bit 127 set, which no product of two words has.
    assert_eq!(reduce(1 << 127), 0x8000_0000_0000_00af);
    assert_eq!(reduce(u128::MAX), 0xffff_ffff_ffff_ff35);
    for a in operands() {
        for b in operands() {
            assert_eq!((K(a) * K(b)).0, reference_mul(a, b));
            assert_eq!(portable::k_mul(K(a), K(b)), K(a) * K(b));
        }
        assert_eq!(K(a).square(), K(a) * K(a));
        assert_eq!(portable::k_square(K(a)), K(a).square());
        if a != 0 {
            assert_eq!(K(a) * K(a).inv(), K::ONE);
        }
    }
    assert_eq!(K::ZERO.inv(), K::ZERO);
}

#[test]
fn e_matches_reference() {
    let e = |limbs: [u64; 3]| E::new(limbs[0], limbs[1], limbs[2]);
    for (a, b, c, s) in E_VECTORS {
        assert_eq!(e(a) * e(b), e(c));
        assert_eq!(reference_e_mul(e(a), e(b)), e(c));
        assert_eq!(e(a).square(), e(s));
    }
    let words: [u64; 52] = core::array::from_fn({
        let mut all = operands();
        move |_| all.next().unwrap_or(0)
    });
    for w in words.windows(6) {
        let (x, y) = (E::new(w[0], w[1], w[2]), E::new(w[3], w[4], w[5]));
        assert_eq!(x * y, reference_e_mul(x, y));
        assert_eq!(portable::e_mul(x, y), x * y);
        assert_eq!(x.square(), reference_e_mul(x, x));
        assert_eq!(portable::e_square(x), x.square());
        assert_eq!(x * K(w[3]), reference_e_mul(x, E::from(K(w[3]))));
        assert_eq!(portable::e_mul_k(x, K(w[3])), x * K(w[3]));
        for v in [x, E::from(K(w[0])), E::new(0, 0, w[2])] {
            if v != E::ZERO {
                assert_eq!(v * v.inv(), E::ONE);
            }
        }
        assert_eq!(x.frobenius(), (0..64).fold(x, |v, _| v.square()));
        for n in 0..20 {
            assert_eq!(x.pow(n), (0..n).fold(E::ONE, |v, _| v * x));
        }
        // `K`'s units have order dividing `2^64 - 1`.
        assert_eq!(E::from(K(w[1] | 1)).pow(u64::MAX), E::ONE);
    }
    // Every top nibble of every limb's high half, through the products by `K` too.
    let mut s = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = move || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    for _ in 0..1000 {
        let x = E::new(next(), next(), next());
        let y = E::new(next(), next(), next());
        let k = K(next());
        assert_eq!(x * y, reference_e_mul(x, y));
        assert_eq!(x * k, reference_e_mul(x, E::from(k)));
    }
    assert_eq!(E::GEN.pow(u64::MAX), E::ONE);
    let y = E::new(0, 1, 0);
    assert_eq!(y * y * y, y + E::ONE);
    assert_eq!(E::ZERO.inv(), E::ZERO);
}

#[test]
fn encodings_sums_and_products() {
    let (x, y) = (
        E::new(0x0102_0304_0506_0708, 0x1112_1314_1516_1718, 0x2122_2324_2526_2728),
        E::new(3, 5, 6),
    );
    assert_eq!(K(0x0102_0304_0506_0708).to_bytes(), [8, 7, 6, 5, 4, 3, 2, 1]);
    let bytes = [
        0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01, 0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11, 0x28, 0x27,
        0x26, 0x25, 0x24, 0x23, 0x22, 0x21,
    ];
    assert_eq!(x.to_bytes(), bytes);
    assert_eq!(K(0b1100) + K(0b1010), K(0b0110));
    assert_eq!(x + y, E::new(x.c0 ^ 3, x.c1 ^ 5, x.c2 ^ 6));
    let mut z = x;
    z += y;
    assert_eq!(z, x + y);
    assert_eq!([x, y, E::ONE].into_iter().sum::<E>(), x + y + E::ONE);
    assert_eq!([x, y, E::ONE].iter().sum::<E>(), x + y + E::ONE);
    assert_eq!([x, y, E::GEN].iter().product::<E>(), x * y * E::GEN);
    assert_eq!(core::iter::empty::<E>().sum::<E>(), E::ZERO);
    assert_eq!([].iter().product::<E>(), E::ONE);
    assert_eq!(E::GEN, E::from(K(2)));
}
