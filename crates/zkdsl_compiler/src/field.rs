//! The field the compiler folds constants in: the verifier's `K` and `E`, under the names the prover gives them, with
//! the few operations the verifier does not need.

pub use verifier::{E as F192, K as F64};

/// The generator `g = x` of `K` and its powers.
pub trait Base: Sized {
    const G: Self;
    fn pow(self, exponent: u128) -> Self;
}

impl Base for F64 {
    const G: Self = F64(2);

    fn pow(self, mut exponent: u128) -> Self {
        let (mut base, mut out) = (self, F64::ONE);
        while exponent != 0 {
            if exponent & 1 == 1 {
                out = out * base;
            }
            base = base * base;
            exponent >>= 1;
        }
        out
    }
}

/// `g^i`.
pub fn g_pow(i: usize) -> F64 {
    F64::G.pow(i as u128)
}

/// The base-field element a word is, or `None` when its `y` or `y^2` coefficient is nonzero.
pub fn as_base(word: F192) -> Option<F64> {
    (word.c1 == 0 && word.c2 == 0).then_some(F64(word.c0))
}

/// The word whose bits are `n`'s: `c0` its low 64 bits, `c1` its high, `c2` zero.
pub const fn word(n: u128) -> F192 {
    F192::new(n as u64, (n >> 64) as u64, 0)
}

/// The integer whose bits spell a word's coefficients, `c0` low: the inverse of [`word`], `None` when `c2` is nonzero.
pub const fn int(w: F192) -> Option<u128> {
    if w.c2 == 0 {
        Some(w.c0 as u128 | (w.c1 as u128) << 64)
    } else {
        None
    }
}

/// The word whose bits a decimal integer below `2^192` spells, `c0` its low 64 bits.
pub fn parse_word(s: &str) -> Option<F192> {
    if s.is_empty() {
        return None;
    }
    let mut limbs = [0u64; 3];
    for c in s.bytes() {
        let mut carry = u128::from(c.is_ascii_digit().then(|| c - b'0')?);
        for limb in &mut limbs {
            let v = u128::from(*limb) * 10 + carry;
            *limb = v as u64;
            carry = v >> 64;
        }
        if carry != 0 {
            return None;
        }
    }
    Some(F192::new(limbs[0], limbs[1], limbs[2]))
}

/// The decimal integer whose bits spell a word: the inverse of [`parse_word`].
pub fn decimal(w: F192) -> String {
    const CHUNK: u128 = 10_000_000_000_000_000_000;
    let (mut limbs, mut chunks) = ([w.c2, w.c1, w.c0], Vec::new());
    loop {
        let mut rem = 0u128;
        for limb in &mut limbs {
            let v = rem << 64 | u128::from(*limb);
            *limb = (v / CHUNK) as u64;
            rem = v % CHUNK;
        }
        chunks.push(rem);
        if limbs == [0; 3] {
            break;
        }
    }
    let mut out = chunks.pop().expect("one chunk").to_string();
    for chunk in chunks.iter().rev() {
        out += &format!("{chunk:019}");
    }
    out
}

/// A word's limbs in hex, `c2:c1:c0`.
pub fn hex(w: F192) -> String {
    format!("{:#x}:{:#x}:{:#x}", w.c2, w.c1, w.c0)
}
