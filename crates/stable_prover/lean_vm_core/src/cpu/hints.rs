//! Runtime hint machinery: the resolved hint ops an [`isa::Program`] carries ([`RHint`], from the `isa` crate the
//! compiler shares), and the g-power table + reverse index the hint interpreter grows on demand.

use primitives::field::{F64, div_by_g, mul_by_g};

pub(crate) use isa::{BitsDest, RHint};

/// The cells a provable run can address, which the [`GPow`] index covers: a memory of `2^29`
/// cells would overflow the `2^30` stack with its three columns, so no larger one can be committed.
pub(crate) const MAX_CELLS: u32 = 1 << (verifier::MAX_STACKED_LOG - 2);

/// The exponents the [`GPow`] table can cover: an address below [`MAX_CELLS`], or a `pc` (a return
/// target `pc + 2` too) of a bytecode a stack commits, below `2^30`.
pub(crate) const MAX_INDEX: usize = 1 << verifier::MAX_LOG_BYTECODE;

/// The `g^k` table paired with a reverse index `g^k ↦ k`, both grown on demand
/// (recursion depth, and so the address range, is unbounded).
///
/// The interpreter needs both directions: a cell index becomes the address `g^k`,
/// and a pointer word read back out of memory must be inverted to the index it
/// addresses. The reverse index holds the exponents [`Self::note`] announces, the
/// bases of the frames and buffers the run stores as pointers, and every `STRIDE`th
/// one: a lookup that misses divides by `g` until it meets one of those, then
/// announces the result. Past the table, a hinted g-power or a range check's
/// complement, it falls back to [`Self::dlog`] below the caller's bound.
pub struct GPow {
    pow: Vec<F64>,
    /// `g^k ↦ k` for the announced `k`.
    index: WordMap,
    /// The same for every multiple `k` of `STRIDE` that `pow` covers.
    coarse: WordMap,
    /// [`Self::dlog`]'s baby steps `g^j ↦ j` for `j < 2^LOG_BABY` and its giant step `g^(-2^LOG_BABY)`, built on
    /// first use.
    baby: Option<Box<(WordMap, F64)>>,
}

/// A map from 64-bit keys to `u32` for the interpreter's hot lookups, by field element or cell: open addressing with
/// linear probing, never deleting or overwriting. The keys are not chosen by an adversary.
#[derive(Default)]
pub(crate) struct WordMap {
    slots: Vec<Option<(u64, u32)>>,
    len: usize,
}

impl WordMap {
    /// The slot holding `key`, or the empty one it would go in. The table is not empty.
    fn slot(&self, key: u64) -> usize {
        let mask = self.slots.len() - 1;
        let hash = (key ^ (key >> 32)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut i = (hash >> (64 - self.slots.len().trailing_zeros())) as usize;
        while let Some((k, _)) = &self.slots[i] {
            if *k == key {
                break;
            }
            i = (i + 1) & mask;
        }
        i
    }

    pub(crate) fn get(&self, key: u64) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        self.slots[self.slot(key)].map(|(_, v)| v)
    }

    /// The value at `key`, `value` put there first if there is none.
    #[inline(never)]
    pub(crate) fn get_or_insert(&mut self, key: u64, value: u32) -> u32 {
        if 2 * (self.len + 1) > self.slots.len() {
            // At most half full: double, and put every entry back.
            let size = (2 * self.slots.len()).max(16);
            let old = std::mem::replace(&mut self.slots, vec![None; size]);
            for (k, v) in old.into_iter().flatten() {
                let i = self.slot(k);
                self.slots[i] = Some((k, v));
            }
        }
        let i = self.slot(key);
        match self.slots[i] {
            Some((_, v)) => v,
            None => {
                self.slots[i] = Some((key, value));
                self.len += 1;
                value
            }
        }
    }
}

/// Spacing of the coarse index, and so the most divisions a missed lookup costs.
const STRIDE: usize = 64;

impl GPow {
    /// Seeded with `g^0 = 1`, grown to cover index `upto`, nothing announced.
    pub fn new(upto: usize) -> Self {
        let mut g = Self {
            pow: vec![F64::ONE],
            index: WordMap::default(),
            coarse: WordMap::default(),
            baby: None,
        };
        g.coarse.get_or_insert(F64::ONE.0, 0);
        g.grow_to(upto);
        g
    }

    /// `g^k`. Panics past the grown range, which is the honest outcome: every
    /// index the interpreter reads has been covered by a [`Self::grow_to`].
    pub fn pow(&self, k: usize) -> F64 {
        self.pow[k]
    }

    /// Extend the forward table to cover index `upto`.
    pub fn grow_to(&mut self, upto: usize) {
        if upto >= self.pow.len() {
            self.extend(upto);
        }
    }

    #[inline(never)]
    fn extend(&mut self, upto: usize) {
        assert!(upto < MAX_INDEX, "address space overflow (program too large)");
        // ×g is ×x = `mul_by_g` (shift+fold), not a full product.
        let from = self.pow.len();
        self.pow.resize(upto + 1, F64::ZERO);
        for k in from..=upto {
            let p = mul_by_g(self.pow[k - 1]);
            self.pow[k] = p;
            if k.is_multiple_of(STRIDE) {
                self.coarse.get_or_insert(p.0, k as u32);
            }
        }
    }

    /// Announce that `g^k` may come back for inversion, because the interpreter
    /// is about to store it in memory as an address. Covers `k` first.
    pub fn note(&mut self, k: usize) {
        self.grow_to(k);
        self.index.get_or_insert(self.pow[k].0, k as u32);
    }

    /// The discrete log of `x`, if it is a g-power below `MAX_CELLS`, covering it.
    pub fn log(&mut self, x: F64) -> Option<u32> {
        self.log_below(x, MAX_CELLS as usize)
    }

    /// The discrete log of `x`, if it is a g-power below `bound` (at most `MAX_INDEX`), covering it.
    pub(crate) fn log_below(&mut self, x: F64, bound: usize) -> Option<u32> {
        debug_assert!(bound <= MAX_INDEX);
        if let Some(k) = self.lookup(x) {
            return ((k as usize) < bound).then_some(k);
        }
        let k = self
            .resolve(x)
            .or_else(|| self.dlog(x, crate::log2_ceil_usize(bound) as u32).map(|k| k as usize))?;
        (k < bound).then(|| {
            self.note(k);
            k as u32
        })
    }

    /// The exponent of `x` if announced.
    pub(crate) fn lookup(&self, x: F64) -> Option<u32> {
        self.index.get(x.0)
    }

    /// The exponent of `x` if it is not announced: divide by `g` down to a multiple of
    /// `STRIDE`. Past the table by fewer than `STRIDE` too, so that a run of addresses
    /// climbing past the table stays off the discrete log.
    fn resolve(&self, x: F64) -> Option<usize> {
        let mut y = x;
        for j in 0..STRIDE {
            if let Some(k) = self.coarse.get(y.0) {
                return Some(k as usize + j);
            }
            y = div_by_g(y);
        }
        None
    }

    /// Find `n < 2^nbits` with `g^n = x` (for `nbits` below `LOG_BABY`, any `n < 2^LOG_BABY`), by baby-step
    /// giant-step.
    #[cfg_attr(leanvm_fv, inline(never))]
    pub(crate) fn dlog(&mut self, x: F64, nbits: u32) -> Option<u128> {
        let (baby, giant) = &**self.baby.get_or_insert_with(|| {
            let (mut baby, mut p) = (WordMap::default(), F64::ONE);
            for j in 0..1u32 << LOG_BABY {
                baby.get_or_insert(p.0, j);
                p = mul_by_g(p);
            }
            // `p = g^(2^LOG_BABY)`, one past the table.
            Box::new((baby, p.inv()))
        });
        let mut y = x;
        for a in 0..1u64 << nbits.saturating_sub(LOG_BABY) {
            if let Some(j) = baby.get(y.0) {
                return Some((a as u128) << LOG_BABY | j as u128);
            }
            y *= *giant;
        }
        None
    }
}

/// The baby steps of [`GPow::dlog`].
const LOG_BABY: u32 = 17;

#[cfg(test)]
mod tests {
    use super::*;

    /// Every covered exponent resolves through the coarse index without being announced.
    #[test]
    fn log_resolves_unannounced_exponents() {
        let mut g = GPow::new(10_000);
        for k in [0, 1, 63, 64, 65, 4_095, 9_999, 10_000] {
            assert_eq!(g.log(g.pow(k)), Some(k as u32));
        }
        // Past the covered range, a bounded discrete log finds it and the table grows.
        let past = mul_by_g(g.pow(10_000));
        assert_eq!(g.log(past), Some(10_001));
        assert_eq!(g.pow(10_001), past);
        assert_eq!(g.log(F64::ZERO), None);
    }

    /// An announced exponent at or past the bound is refused, so a return target past `MAX_CELLS`
    /// never reads as an address.
    #[test]
    fn log_below_refuses_exponents_past_its_bound() {
        let mut g = GPow::new(200);
        g.note(100);
        assert_eq!(g.log_below(g.pow(100), 100), None);
        assert_eq!(g.log_below(g.pow(100), 101), Some(100));
        assert_eq!(g.log(F64::G.pow(MAX_CELLS as u128 + 5)), None);
    }
}
