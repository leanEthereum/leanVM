//! Property-test strategies for the field kernels: edge words that drive the reductions, mixed with uniform words.

use proptest::array::{uniform4, uniform8};
use proptest::prelude::*;

use super::gf2_64::{F64, R64};
use super::gf2_64x3::F192;

/// Words a reduction mishandles first: the identities, all ones, the top bit, the top nibble, the modulus' low part.
static EDGES: [u64; 8] = [
    0,
    1,
    u64::MAX,
    1 << 63,
    (1 << 63) | 1,
    0xF000_0000_0000_0000,
    0x0FFF_FFFF_FFFF_FFFF,
    R64,
];

/// A coefficient word: uniform half the time, else an edge, a single bit, a top-nibble pattern or a high run of ones.
///
/// A set top nibble makes the high half of a product spill past bit 64 again when folded by `x^4 + x^3 + x + 1`.
pub fn word() -> impl Strategy<Value = u64> {
    prop_oneof![
        5 => any::<u64>(),
        2 => proptest::sample::select(EDGES.as_slice()),
        1 => (0..64u32).prop_map(|i| 1 << i),
        1 => (1..16u64, any::<u64>()).prop_map(|(top, low)| top << 60 | low >> 4),
        1 => (0..64u32).prop_map(|i| u64::MAX << i),
    ]
}

/// A base-field element.
pub fn f64() -> impl Strategy<Value = F64> {
    word().prop_map(F64)
}

/// Whole elements a product mishandles first: zero, one, `y`, all ones, the top bit of every limb.
static CORNERS: [[u64; 3]; 5] = [[0; 3], [1, 0, 0], [0, 1, 0], [u64::MAX; 3], [1 << 63; 3]];

/// An extension element: limbs drawn by `word`, a base-field one, or a whole-element corner.
pub fn f192() -> impl Strategy<Value = F192> {
    prop_oneof![
        8 => (word(), word(), word()).prop_map(|(c0, c1, c2)| F192::new(c0, c1, c2)),
        2 => word().prop_map(|c0| F192::new(c0, 0, 0)),
        1 => proptest::sample::select(CORNERS.as_slice()).prop_map(F192::from_limbs),
    ]
}

/// A uniform extension element: distinct with overwhelming probability, so a misplaced lane shows.
pub fn f192_uniform() -> impl Strategy<Value = F192> {
    any::<[u64; 3]>().prop_map(F192::from_limbs)
}

/// Four extension elements.
pub fn f192x4() -> impl Strategy<Value = [F192; 4]> {
    uniform4(f192())
}

/// Eight extension elements.
pub fn f192x8() -> impl Strategy<Value = [F192; 8]> {
    uniform8(f192())
}

/// Eight base-field elements.
pub fn f64x8() -> impl Strategy<Value = [F64; 8]> {
    uniform8(f64())
}
