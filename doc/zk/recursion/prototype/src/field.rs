//! An extension field expression. Constants fold immediately. Other operations
//! give fixed addresses in the guest, independently of the values at them.

use crate::emit::{alloc, emit, hint, with};
use isa::{BitsDest, Op, RHint};
use std::iter::{Product, Sum};
use std::ops::{Add, AddAssign, Mul, MulAssign};
use verifier::E as Value;
pub use verifier::K;

#[derive(Clone, Copy, Debug, Default)]
pub struct E {
    // Only public words have limbs at assembly time.
    pub c0: u64,
    pub c1: u64,
    pub c2: u64,
    cell: Option<u32>,
}

impl E {
    pub const ZERO: Self = Self::new(0, 0, 0);
    pub const ONE: Self = Self::new(1, 0, 0);
    pub const GEN: Self = Self::new(2, 0, 0);
    pub const Y: Self = Self::new(0, 1, 0);
    pub const Y2: Self = Self::new(0, 0, 1);

    pub const fn new(c0: u64, c1: u64, c2: u64) -> Self {
        Self { c0, c1, c2, cell: None }
    }

    pub fn local(o: u32) -> Self {
        Self {
            cell: Some(o),
            ..Self::ZERO
        }
    }

    pub fn constant(self) -> Option<Value> {
        self.cell.is_none().then(|| Value::new(self.c0, self.c1, self.c2))
    }

    pub fn at(self) -> u32 {
        self.cell
            .unwrap_or_else(|| with(|b| b.literal(self.constant().unwrap())))
    }

    pub fn square(self) -> Self {
        self * self
    }

    pub fn pow(self, exponent: u64) -> Self {
        Self::from(self.constant().unwrap().pow(exponent))
    }

    pub fn bits(self, n: usize) -> Vec<Self> {
        assert!((1..=192).contains(&n));
        let value = self.at();
        let base = alloc(n);
        hint(RHint::BitDecompose {
            value,
            bits: BitsDest::Stack(base),
            nbits: n as u32,
        });
        let bits: Vec<_> = (0..n).map(|i| E::local(base + i as u32)).collect();
        for bit in &bits {
            boolean(*bit);
        }
        let recovered = bits
            .iter()
            .enumerate()
            .map(|(i, &v)| {
                let mut w = [0u64; 3];
                w[i / 64] = 1 << (i % 64);
                v * E::new(w[0], w[1], w[2])
            })
            .sum();
        equal(self, recovered);
        bits
    }

    pub fn limbs(self) -> [Self; 3] {
        let value = self.at();
        let base = alloc(3);
        hint(RHint::FieldLimbs { value, base, len: 3 });
        std::array::from_fn(|i| E::local(base + i as u32))
    }
}

pub fn equal(x: E, y: E) -> bool {
    let (a, b) = (x.at(), y.at());
    if a != b {
        emit(Op::Xor { a, b, c: E::ZERO.at() });
    }
    true
}

pub fn nonzero(x: E) -> bool {
    let value = x.at();
    let dst = alloc(1);
    hint(RHint::Inverse { value, dst });
    emit(Op::Mul {
        a: value,
        b: dst,
        c: E::ONE.at(),
    });
    true
}

pub fn boolean(bit: E) {
    let a = bit.at();
    emit(Op::Mul { a, b: a, c: a });
}

pub fn in_k(x: E, y: E) {
    emit(Op::Jump {
        oc: E::ZERO.at(),
        od: x.at(),
        of: y.at(),
    });
}

pub fn join(x: E, y: E, z: E) -> E {
    x + E::Y * y + E::Y2 * z
}

pub fn powers(x: E, n: usize) -> Vec<E> {
    std::iter::successors(Some(E::ONE), |&p| Some(p * x)).take(n).collect()
}

impl From<Value> for E {
    fn from(x: Value) -> Self {
        E::new(x.c0, x.c1, x.c2)
    }
}

impl From<K> for E {
    fn from(x: K) -> Self {
        E::new(x.0, 0, 0)
    }
}

impl Add for E {
    type Output = E;
    fn add(self, y: E) -> E {
        match (self.constant(), y.constant()) {
            (Some(a), Some(b)) => E::from(a + b),
            (Some(Value::ZERO), _) => y,
            (_, Some(Value::ZERO)) => self,
            _ if self.cell == y.cell => E::ZERO,
            _ => {
                let (a, b) = (self.at(), y.at());
                with(|g| g.binary(a, b, false))
            }
        }
    }
}

impl Mul for E {
    type Output = E;
    fn mul(self, y: E) -> E {
        match (self.constant(), y.constant()) {
            (Some(a), Some(b)) => E::from(a * b),
            (Some(Value::ZERO), _) | (_, Some(Value::ZERO)) => E::ZERO,
            (Some(Value::ONE), _) => y,
            (_, Some(Value::ONE)) => self,
            _ => {
                let (a, b) = (self.at(), y.at());
                with(|g| g.binary(a, b, true))
            }
        }
    }
}

impl Mul<K> for E {
    type Output = E;
    fn mul(self, k: K) -> E {
        self * E::from(k)
    }
}

impl Mul<E> for K {
    type Output = E;
    fn mul(self, v: E) -> E {
        E::from(self) * v
    }
}

impl MulAssign for E {
    fn mul_assign(&mut self, y: E) {
        *self = *self * y;
    }
}

impl AddAssign for E {
    fn add_assign(&mut self, y: E) {
        *self = *self + y;
    }
}

impl Sum for E {
    fn sum<I: Iterator<Item = E>>(it: I) -> E {
        it.fold(E::ZERO, |s, v| s + v)
    }
}

impl<'a> Sum<&'a E> for E {
    fn sum<I: Iterator<Item = &'a E>>(it: I) -> E {
        it.copied().sum()
    }
}

impl<'a> Product<&'a E> for E {
    fn product<I: Iterator<Item = &'a E>>(it: I) -> E {
        it.fold(E::ONE, |s, &v| s * v)
    }
}

pub struct Scaled(E);

impl Scaled {
    pub fn new(x: E) -> Self {
        Self(x)
    }
    pub fn mul(&self, x: E) -> E {
        self.0 * x
    }
}
