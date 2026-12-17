//! Evaluate the intermediate position weights in the factored form used by
//! keccak_form in the guest. Only the first and final claims use a full table.

use crate::field::E;
use crate::hash::{KECCAK_PI, KECCAK_RHO, STATE_LANES};
use crate::keccak::linear_transpose;
use crate::multilinear::dot;

type Lanes = [E; STATE_LANES];

pub enum Weights {
    Full(Vec<E>),
    Factored {
        lanes: Box<Lanes>,
        bits: [E; 6],
        slices: Box<[E; 64]>,
    },
}

// Entry r is the dot product of eq(b,z) with eq(a,z+r) using cyclic shifts.
// In an odd shift there is a carry precisely for odd z.
fn shifts(a: &[E], b: &[E]) -> Vec<E> {
    if a.is_empty() {
        return vec![E::ONE];
    }
    let prev = shifts(&a[1..], &b[1..]);
    let same = E::ONE + a[0] + b[0];
    let even = a[0] * (E::ONE + b[0]);
    let odd = b[0] * (E::ONE + a[0]);
    let mut out = Vec::with_capacity(2 * prev.len());
    for (j, &v) in prev.iter().enumerate() {
        out.push(same * v);
        out.push(even * v + odd * prev[(j + 1) % prev.len()]);
    }
    out
}

impl Weights {
    pub fn new(lanes: Lanes, bits: &[E], slices: &[E], last: bool) -> Self {
        if last {
            let values: Vec<_> = lanes.iter().flat_map(|&w| slices.iter().map(move |&s| w * s)).collect();
            Self::Full(linear_transpose(&values))
        } else {
            Self::Factored {
                lanes: Box::new(lanes),
                bits: bits.try_into().unwrap(),
                slices: Box::new(slices.try_into().unwrap()),
            }
        }
    }

    pub fn full(&self) -> &[E] {
        match self {
            Self::Full(v) => v,
            Self::Factored { .. } => unreachable!("only the end claims enter the opening"),
        }
    }

    pub fn first_lane(&self, z: usize) -> E {
        match self {
            Self::Full(v) => v[z],
            Self::Factored { lanes, slices, .. } => {
                let weight =
                    |i: usize, offset| lanes[KECCAK_PI[i]] * slices[(z + KECCAK_RHO[i] as usize + offset) % 64];
                weight(0, 0) + (0..5).map(|y| weight(5 * y + 1, 0) + weight(5 * y + 4, 1)).sum()
            }
        }
    }

    pub fn at(&self, local: &[E], eq_z: &[E], eq_lane: &[E]) -> E {
        match self {
            Self::Full(v) => v.chunks(64).zip(eq_lane).map(|(lane, &e)| e * dot(eq_z, lane)).sum(),
            Self::Factored { lanes, bits, .. } => {
                let shift = shifts(bits, &local[..6]);
                let mut total = E::ZERO;
                let mut column = [E::ZERO; 5];
                let mut next = [E::ZERO; 5];
                let mut f = [E::ZERO; 5];
                for i in 0..STATE_LANES {
                    let w = lanes[KECCAK_PI[i]];
                    let z = KECCAK_RHO[i] as usize;
                    let moved = w * shift[z];
                    total += eq_lane[i] * moved;
                    column[i % 5] += moved;
                    next[i % 5] += w * shift[(z + 1) % 64];
                    f[i % 5] += eq_lane[i];
                }
                for x in 0..5 {
                    total += f[x] * (column[(x + 1) % 5] + next[(x + 4) % 5]);
                }
                total
            }
        }
    }
}
