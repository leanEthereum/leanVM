//! The field in the power basis of a challenge `s`: an element is its 192 coefficients on
//! `1, s, ..., s^191`, and a product is a carry-less one reduced modulo the minimal polynomial
//! of `s`.
//!
//! The rounds after the bit-level ones stay in this basis. Their tables come out of carry-less
//! sums already in it, and moving every entry to the standard basis would cost more than
//! reducing by a dense modulus does.
//!
//! A table row is laid out by word: word `k` of entry `j` at `k * width + j`.

use primitives::field::F192;
use primitives::field::gf2_64::mul_wide;

use crate::basis::{PolyEval, PowerBasis, add_mul};

pub type Element = [u64; 3];

/// A row kernel's vector form, where one is compiled and its first argument (a row's or a run's width) is whole
/// vectors of it, else `portable`. The caller bounds every row.
macro_rules! row_kernel {
    ($width:expr, $kernel:ident($($arg:expr),*), $portable:expr) => {
        cfg_select! {
            all(target_arch = "x86_64", target_feature = "avx2", target_feature = "pclmulqdq") => {
                if $width.is_multiple_of(x86::STEP) {
                    // SAFETY: the features are enabled at compile time, and the caller bounds every row.
                    unsafe { x86::$kernel($($arg),*) }
                } else {
                    $portable
                }
            }
            all(target_arch = "aarch64", target_feature = "aes") => {
                if $width.is_multiple_of(2) {
                    // SAFETY: the feature is enabled at compile time, and the caller bounds every row.
                    unsafe { neon::$kernel($($arg),*) }
                } else {
                    $portable
                }
            }
            _ => $portable,
        }
    };
}

pub struct PowerField {
    pub basis: PowerBasis,
    /// `s^192`, the modulus without its leading term.
    modulus: Element,
    /// `floor(x^384 / modulus)` without its leading term, for Barrett's reduction.
    barrett: Element,
    eval: PolyEval,
}

/// The carry-less product of two elements, six words.
#[cfg(test)]
fn mul_wide3(a: &Element, b: &Element) -> [u64; 6] {
    let mut out = [0u64; 6];
    add_mul(&mut out, a, b);
    out
}

impl PowerField {
    /// `None` when `s` lies in a proper subfield.
    pub fn new(s: F192) -> Option<Self> {
        let basis = PowerBasis::new(s)?;
        let mut power = F192::ONE;
        for _ in 0..192 {
            power *= s;
        }
        let modulus = basis.to_poly(power);
        // Long division of `x^384` by `x^192 + modulus`.
        let mut dividend = [0u64; 7];
        dividend[6] = 1;
        let mut barrett = [0u64; 3];
        for bit in (192..=384).rev() {
            if dividend[bit / 64] >> (bit % 64) & 1 == 1 {
                let shift = bit - 192;
                if shift < 192 {
                    barrett[shift / 64] |= 1 << (shift % 64);
                }
                dividend[bit / 64] ^= 1 << (bit % 64);
                let (words, bits) = (shift / 64, shift % 64);
                for (i, &m) in modulus.iter().enumerate() {
                    dividend[words + i] ^= m << bits;
                    if bits > 0 {
                        dividend[words + i + 1] ^= m >> (64 - bits);
                    }
                }
            }
        }
        Some(Self {
            basis,
            modulus,
            barrett,
            eval: PolyEval::new(s, 24),
        })
    }

    pub fn to_poly(&self, a: F192) -> Element {
        self.basis.to_poly(a)
    }

    pub fn to_field(&self, a: &Element) -> F192 {
        self.eval.eval(a)
    }

    /// A polynomial of at most 384 coefficients, modulo the minimal polynomial.
    #[cfg(test)]
    pub fn reduce(&self, p: &[u64; 6]) -> Element {
        let high: Element = [p[3], p[4], p[5]];
        // The quotient: `high`, plus the top half of `high * barrett`.
        let t = mul_wide3(&high, &self.barrett);
        let q: Element = [high[0] ^ t[3], high[1] ^ t[4], high[2] ^ t[5]];
        let r = mul_wide3(&q, &self.modulus);
        [p[0] ^ r[0], p[1] ^ r[1], p[2] ^ r[2]]
    }

    /// [`Self::reduce`] of a polynomial of four words, whose high half is its word 3 alone: most of the products
    /// vanish.
    #[inline(always)]
    fn reduce4(&self, p: &[u64; 4]) -> Element {
        let q = p[3] ^ (mul_wide(p[3], self.barrett[2]) >> 64) as u64;
        let mut r = [0u64; 4];
        add_mul(&mut r, &[q], &self.modulus);
        [p[0] ^ r[0], p[1] ^ r[1], p[2] ^ r[2]]
    }

    /// The split constants of `c`: `c`, `c * x^64` and `c * x^128`, reduced. A product by `c` is then the other
    /// factor's words times these, four words reduced once, where a product of two elements is six words and a
    /// full reduction. The table's passes multiply this way, by what is fixed for the pass: a fold by its challenge,
    /// a round's factor by the position weights.
    pub fn split(&self, c: &Element) -> [Element; 3] {
        let c1 = self.reduce4(&[0, c[0], c[1], c[2]]);
        [*c, c1, self.reduce4(&[0, c1[0], c1[1], c1[2]])]
    }

    /// The split constants of a row's entries, a row each.
    pub fn split_row(&self, row: &[u64], width: usize) -> Vec<u64> {
        let mut out = vec![0u64; 9 * width];
        for j in 0..width {
            for (out, c) in out.chunks_exact_mut(3 * width).zip(self.split(&get(row, width, j))) {
                set(out, width, j, &c);
            }
        }
        out
    }

    /// `a` times the element whose split constants are `split`.
    #[inline(always)]
    fn mul_split(&self, a: &Element, split: &[Element; 3]) -> Element {
        let mut product = [0u64; 4];
        add_split(&mut product, a, split);
        self.reduce4(&product)
    }

    /// The sums over a quad of rows `t0..t3` that the two rounds folding it into one row take, unreduced. With
    /// `F(t) = sum of B[j] * T2[j]`, where `B[j] = a[j] * T1[j] + c[j]`, reduced, `a` given by its split constants
    /// ([`Self::split_row`]), and `Q` the same without `c`: `F(t0)`, `Q(t0 + t1)`, `F(t2)`, `Q(t2 + t3)`, `F(t1)`,
    /// `Q(t0 + t2)`, `Q(t1 + t3)` and `Q(t0 + t1 + t2 + t3)`. `T1` and `T2` read their row a run of `run` entries
    /// at a time: `T1[r + o] = t[s1 + o]` and `T2[r + o] = t[s2 + o]`, `(s1, s2)` the `r / run`-th of `sources`.
    pub fn quad_sums(
        &self,
        a: &[u64],
        c: &[u64],
        t: [&[u64]; 4],
        width: usize,
        run: usize,
        sources: &[(usize, usize)],
    ) -> [[u64; 6]; 8] {
        // The kernels index by raw pointers: the lengths are divided, so that no product wraps in a release build.
        assert!(a.len() / 9 >= width && t.iter().chain([&c]).all(|row| row.len() / 3 >= width));
        assert!(width.is_multiple_of(run) && sources.len() == width / run);
        let in_row = |s: usize| s.checked_add(run).is_some_and(|end| end <= width);
        assert!(sources.iter().all(|&(s1, s2)| in_row(s1) && in_row(s2)));
        row_kernel!(
            run,
            quad_sums(self, a, c, t, width, run, sources),
            self.quad_sums_portable(a, c, t, width, run, sources)
        )
    }

    pub fn quad_sums_portable(
        &self,
        a: &[u64],
        c: &[u64],
        t: [&[u64]; 4],
        width: usize,
        run: usize,
        sources: &[(usize, usize)],
    ) -> [[u64; 6]; 8] {
        let mut sums = [[0u64; 6]; 8];
        for (r, &(s1, s2)) in (0..width).step_by(run).zip(sources) {
            for o in 0..run {
                let w = [0, 1, 2].map(|k| get(&a[3 * k * width..], width, r + o));
                let b = t.map(|t| self.mul_split(&get(t, width, s1 + o), &w));
                let y = t.map(|t| get(t, width, s2 + o));
                let terms = quad_terms(b, y, get(c, width, r + o), |a, b| add(&a, &b));
                for (sum, (b, y)) in sums.iter_mut().zip(terms) {
                    add_mul(sum, &b, &y);
                }
            }
        }
        sums
    }

    /// `dst[j] = lo[j] + sum over others of weight * (lo[j] + row[j])`: the rows' sum at weights that sum to one,
    /// `lo` at the weight left out. The products are summed before they are reduced, once.
    pub fn fold_row<const N: usize>(&self, dst: &mut [u64], lo: &[u64], others: [(&[u64], &Element); N], width: usize) {
        // Divided, as in [`Self::quad_sums`].
        assert!(dst.len() / 3 >= width && lo.len() / 3 >= width);
        assert!(others.iter().all(|(row, _)| row.len() / 3 >= width));
        row_kernel!(
            width,
            fold_row(self, dst, lo, others, width),
            self.fold_row_portable(dst, lo, others, width)
        )
    }

    /// `dst[j] = wide[j]` reduced, for a row of four-word polynomials laid out by word.
    pub fn reduce_row(&self, dst: &mut [u64], wide: &[u64], width: usize) {
        // Divided, as in [`Self::quad_sums`].
        assert!(dst.len() / 3 >= width && wide.len() / 4 >= width);
        row_kernel!(
            width,
            reduce_row(self, dst, wide, width),
            self.reduce_row_portable(dst, wide, width)
        )
    }

    pub fn reduce_row_portable(&self, dst: &mut [u64], wide: &[u64], width: usize) {
        for j in 0..width {
            let p = [wide[j], wide[width + j], wide[2 * width + j], wide[3 * width + j]];
            set(dst, width, j, &self.reduce4(&p));
        }
    }

    pub fn fold_row_portable<const N: usize>(
        &self,
        dst: &mut [u64],
        lo: &[u64],
        others: [(&[u64], &Element); N],
        width: usize,
    ) {
        let others = others.map(|(row, weight)| (row, self.split(weight)));
        for j in 0..width {
            let l = get(lo, width, j);
            let mut product = [0u64; 4];
            for (row, split) in &others {
                add_split(&mut product, &add(&l, &get(row, width, j)), split);
            }
            set(dst, width, j, &add(&l, &self.reduce4(&product)));
        }
    }
}

#[inline(always)]
fn add(a: &Element, b: &Element) -> Element {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]]
}

/// `product += a * c`, unreduced, for `c` given by its split constants.
#[inline(always)]
fn add_split(product: &mut [u64; 4], a: &Element, split: &[Element; 3]) {
    for (&a, c) in a.iter().zip(split) {
        add_mul(product, &[a], c);
    }
}

/// The factors whose products [`PowerField::quad_sums`] sums, in its order, from the four rows' `b = a * T1` and
/// `y = T2` at an entry: `c` is in every row's `B`, so not in a sum of two.
#[inline(always)]
fn quad_terms<T: Copy>(b: [T; 4], y: [T; 4], c: T, add: impl Fn(T, T) -> T) -> [(T, T); 8] {
    let (b02, b13, y02, y13) = (add(b[0], b[2]), add(b[1], b[3]), add(y[0], y[2]), add(y[1], y[3]));
    [
        (add(b[0], c), y[0]),
        (add(b[0], b[1]), add(y[0], y[1])),
        (add(b[2], c), y[2]),
        (add(b[2], b[3]), add(y[2], y[3])),
        (add(b[1], c), y[1]),
        (b02, y02),
        (b13, y13),
        (add(b02, b13), add(y02, y13)),
    ]
}

/// Entry `j` of a row.
#[inline(always)]
pub fn get(row: &[u64], width: usize, j: usize) -> Element {
    [row[j], row[width + j], row[2 * width + j]]
}

#[inline(always)]
pub fn set(row: &mut [u64], width: usize, j: usize, value: &Element) {
    for k in 0..3 {
        row[k * width + j] = value[k];
    }
}

/// The x86 kernels on a register of [`Vector`](crate::clmul::Vector) lanes, two entries to a lane.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "pclmulqdq"))]
mod x86 {
    use super::*;
    use crate::clmul::{V, Vector};

    /// Entries to a register.
    pub const STEP: usize = 2 * V::N;

    #[inline(always)]
    unsafe fn load3(row: &[u64], width: usize, j: usize) -> [V; 3] {
        unsafe { std::array::from_fn(|k| V::load(row.as_ptr().add(k * width + j))) }
    }

    #[inline(always)]
    unsafe fn store3(row: &mut [u64], width: usize, j: usize, value: [V; 3]) {
        for (k, v) in value.into_iter().enumerate() {
            unsafe { V::store(row.as_mut_ptr().add(k * width + j), v) };
        }
    }

    #[inline(always)]
    fn xor3(a: &[V; 3], b: &[V; 3]) -> [V; 3] {
        std::array::from_fn(|k| a[k].xor(b[k]))
    }

    /// The products of the entries, as partial sums by word offset: `out[half][s]` holds the
    /// 128-bit sum of `a[i] * b[k]` over `i + k = s`, for the even or the odd entries. Karatsuba's
    /// six products where the schoolbook takes nine.
    #[inline(always)]
    fn partial(a: &[V; 3], b: &[V; 3]) -> [[V; 5]; 2] {
        let product = |x: V, y: V| [x.clmul::<0x00>(y), x.clmul::<0x11>(y)];
        let (p0, p1, p2) = (product(a[0], b[0]), product(a[1], b[1]), product(a[2], b[2]));
        let m = |i: usize, k: usize| product(a[i].xor(a[k]), b[i].xor(b[k]));
        let (m01, m02, m12) = (m(0, 1), m(0, 2), m(1, 2));
        std::array::from_fn(|h| {
            [
                p0[h],
                m01[h].xor(p0[h]).xor(p1[h]),
                m02[h].xor(p0[h]).xor(p2[h]).xor(p1[h]),
                m12[h].xor(p1[h]).xor(p2[h]),
                p2[h],
            ]
        })
    }

    /// Word `w` of a product from its partial sums by offset, in the low word of each lane.
    #[inline(always)]
    fn word<const N: usize>(sums: &[V; N], w: usize) -> V {
        let low = if w < N { sums[w] } else { V::zero() };
        let high = if w > 0 { sums[w - 1].high() } else { V::zero() };
        low.xor(high)
    }

    /// [`PowerField::reduce4`] of the polynomials given by their words in the low word of each lane.
    #[inline(always)]
    fn reduce4(field: &PowerField, p: &[V; 4]) -> [V; 3] {
        let q = p[3].xor(p[3].clmul::<0x00>(V::splat(field.barrett[2])).high());
        let r: [V; 3] = std::array::from_fn(|k| q.clmul::<0x00>(V::splat(field.modulus[k])));
        std::array::from_fn(|k| word(&r, k).xor(p[k]))
    }

    /// `sums += a * c`, for the entries of `a` and the elements `c` whose split constants are `split`
    /// ([`PowerField::split`]): word `k` of an entry times constant `k`, summed by word offset for the even and
    /// the odd entries.
    #[inline(always)]
    fn add_split(sums: &mut [[V; 3]; 2], a: &[V; 3], split: &[[V; 3]; 3]) {
        for (a, c) in a.iter().zip(split) {
            for (m, &c) in c.iter().enumerate() {
                sums[0][m] = sums[0][m].xor(a.clmul::<0x00>(c));
                sums[1][m] = sums[1][m].xor(a.clmul::<0x11>(c));
            }
        }
    }

    /// The even and the odd entries' reductions, interleaved back.
    #[inline(always)]
    fn reduce_pair(field: &PowerField, sums: &[[V; 3]; 2]) -> [V; 3] {
        let [even, odd] = sums.map(|sums| reduce4(field, &std::array::from_fn(|w| word(&sums, w))));
        std::array::from_fn(|k| even[k].unpacklo(odd[k]))
    }

    #[inline(always)]
    fn mul_split(field: &PowerField, a: &[V; 3], split: &[[V; 3]; 3]) -> [V; 3] {
        let mut sums = [[V::zero(); 3]; 2];
        add_split(&mut sums, a, split);
        reduce_pair(field, &sums)
    }

    pub unsafe fn quad_sums(
        field: &PowerField,
        a: &[u64],
        c: &[u64],
        t: [&[u64]; 4],
        width: usize,
        run: usize,
        sources: &[(usize, usize)],
    ) -> [[u64; 6]; 8] {
        let mut acc = [[V::zero(); 5]; 8];
        for (r, &(s1, s2)) in (0..width).step_by(run).zip(sources) {
            for o in (0..run).step_by(STEP) {
                // SAFETY: the caller bounds every row and run, `a` at three rows, one to each constant.
                let (w, c, x, y) = unsafe {
                    (
                        [0, 1, 2].map(|k| load3(&a[3 * k * width..], width, r + o)),
                        load3(c, width, r + o),
                        t.map(|t| load3(t, width, s1 + o)),
                        t.map(|t| load3(t, width, s2 + o)),
                    )
                };
                let b = x.map(|x| mul_split(field, &x, &w));
                for (acc, (b, y)) in acc.iter_mut().zip(quad_terms(b, y, c, |a, b| xor3(&a, &b))) {
                    let p = partial(&b, &y);
                    for s in 0..5 {
                        acc[s] = acc[s].xor(p[0][s].xor(p[1][s]));
                    }
                }
            }
        }
        let finish = |acc: [V; 5]| {
            let mut out = [0u64; 6];
            for (s, sum) in acc.iter().enumerate() {
                let sum = sum.sum();
                out[s] ^= sum as u64;
                out[s + 1] ^= (sum >> 64) as u64;
            }
            out
        };
        acc.map(finish)
    }

    pub unsafe fn reduce_row(field: &PowerField, dst: &mut [u64], wide: &[u64], width: usize) {
        for j in (0..width).step_by(STEP) {
            let w: [V; 4] = std::array::from_fn(|k| unsafe { V::load(wide.as_ptr().add(k * width + j)) });
            let [even, odd] = [0, 1].map(|half| {
                let at = |x: V| if half == 0 { x } else { x.high() };
                reduce4(field, &w.map(at))
            });
            unsafe { store3(dst, width, j, std::array::from_fn(|k| even[k].unpacklo(odd[k]))) };
        }
    }

    pub unsafe fn fold_row<const N: usize>(
        field: &PowerField,
        dst: &mut [u64],
        lo: &[u64],
        others: [(&[u64], &Element); N],
        width: usize,
    ) {
        let others = others.map(|(row, weight)| (row, field.split(weight).map(|c| c.map(V::splat))));
        for j in (0..width).step_by(STEP) {
            let l = unsafe { load3(lo, width, j) };
            let mut sums = [[V::zero(); 3]; 2];
            for (row, split) in &others {
                add_split(&mut sums, &xor3(&l, &unsafe { load3(row, width, j) }), split);
            }
            unsafe { store3(dst, width, j, xor3(&l, &reduce_pair(field, &sums))) };
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
mod neon {
    use core::arch::aarch64::*;

    use primitives::field::gf2_64::aarch64::{pmull_hi_asm as mul_hi, pmull_lo_asm as mul_lo};

    use super::*;

    /// Entries `j` and `j + 1` of a row, a lane each, by word.
    #[inline(always)]
    unsafe fn load3(row: &[u64], width: usize, j: usize) -> [uint64x2_t; 3] {
        unsafe { std::array::from_fn(|k| vld1q_u64(row.as_ptr().add(k * width + j))) }
    }

    #[inline(always)]
    unsafe fn xor3(a: &[uint64x2_t; 3], b: &[uint64x2_t; 3]) -> [uint64x2_t; 3] {
        unsafe { std::array::from_fn(|k| veorq_u64(a[k], b[k])) }
    }

    /// The products `a[i] * b[k]` of every word pair, of each lane, as 128-bit sums by offset `i + k`.
    #[inline(always)]
    unsafe fn partial(a: &[uint64x2_t; 3], b: &[uint64x2_t; 3]) -> [[uint64x2_t; 5]; 2] {
        unsafe {
            let mut out = [[vdupq_n_u64(0); 5]; 2];
            for i in 0..3 {
                for k in 0..3 {
                    out[0][i + k] = veorq_u64(out[0][i + k], mul_lo(a[i], b[k]));
                    out[1][i + k] = veorq_u64(out[1][i + k], mul_hi(a[i], b[k]));
                }
            }
            out
        }
    }

    /// Word `w` of each lane's product: the low half of its sum `w` and the high half of its
    /// sum `w - 1`.
    #[inline(always)]
    unsafe fn word<const N: usize>(sums: &[[uint64x2_t; N]; 2], w: usize) -> uint64x2_t {
        unsafe {
            let low = if w < N {
                vzip1q_u64(sums[0][w], sums[1][w])
            } else {
                vdupq_n_u64(0)
            };
            let high = if w > 0 {
                vzip2q_u64(sums[0][w - 1], sums[1][w - 1])
            } else {
                vdupq_n_u64(0)
            };
            veorq_u64(low, high)
        }
    }

    /// [`PowerField::reduce4`] of two polynomials, a lane each, given by their four words.
    #[inline(always)]
    unsafe fn reduce4(field: &PowerField, p: &[uint64x2_t; 4]) -> [uint64x2_t; 3] {
        unsafe {
            let barrett = vdupq_n_u64(field.barrett[2]);
            let q = veorq_u64(p[3], vzip2q_u64(mul_lo(p[3], barrett), mul_hi(p[3], barrett)));
            let mut r = [[vdupq_n_u64(0); 3]; 2];
            for k in 0..3 {
                let m = vdupq_n_u64(field.modulus[k]);
                r[0][k] = mul_lo(q, m);
                r[1][k] = mul_hi(q, m);
            }
            std::array::from_fn(|k| veorq_u64(p[k], word(&r, k)))
        }
    }

    #[inline(always)]
    unsafe fn store3(row: &mut [u64], width: usize, j: usize, value: &[uint64x2_t; 3]) {
        unsafe {
            for (k, &v) in value.iter().enumerate() {
                vst1q_u64(row.as_mut_ptr().add(k * width + j), v);
            }
        }
    }

    /// `sums += a * c`, for two entries of `a`, a lane each, and the elements `c` whose split constants are
    /// `split` ([`PowerField::split`]): word `k` of an entry times constant `k`, summed by word offset.
    #[inline(always)]
    unsafe fn add_split(sums: &mut [[uint64x2_t; 3]; 2], a: &[uint64x2_t; 3], split: &[[uint64x2_t; 3]; 3]) {
        unsafe {
            for (&a, c) in a.iter().zip(split) {
                for (m, &c) in c.iter().enumerate() {
                    sums[0][m] = veorq_u64(sums[0][m], mul_lo(a, c));
                    sums[1][m] = veorq_u64(sums[1][m], mul_hi(a, c));
                }
            }
        }
    }

    #[inline(always)]
    unsafe fn mul_split(field: &PowerField, a: &[uint64x2_t; 3], split: &[[uint64x2_t; 3]; 3]) -> [uint64x2_t; 3] {
        unsafe {
            let mut sums = [[vdupq_n_u64(0); 3]; 2];
            add_split(&mut sums, a, split);
            reduce4(field, &std::array::from_fn(|w| word(&sums, w)))
        }
    }

    pub unsafe fn quad_sums(
        field: &PowerField,
        a: &[u64],
        c: &[u64],
        t: [&[u64]; 4],
        width: usize,
        run: usize,
        sources: &[(usize, usize)],
    ) -> [[u64; 6]; 8] {
        unsafe {
            let mut acc = [[vdupq_n_u64(0); 5]; 8];
            for (r, &(s1, s2)) in (0..width).step_by(run).zip(sources) {
                for o in (0..run).step_by(2) {
                    // The caller bounds `a` at three rows, one to each constant.
                    let w = [0, 1, 2].map(|k| load3(&a[3 * k * width..], width, r + o));
                    let b = t.map(|t| mul_split(field, &load3(t, width, s1 + o), &w));
                    let y = t.map(|t| load3(t, width, s2 + o));
                    let terms = quad_terms(b, y, load3(c, width, r + o), |a, b| xor3(&a, &b));
                    for (acc, (b, y)) in acc.iter_mut().zip(terms) {
                        let p = partial(&b, &y);
                        for s in 0..5 {
                            acc[s] = veorq_u64(acc[s], veorq_u64(p[0][s], p[1][s]));
                        }
                    }
                }
            }
            let finish = |acc: [uint64x2_t; 5]| {
                let mut out = [0u64; 6];
                for (s, &sum) in acc.iter().enumerate() {
                    out[s] ^= vgetq_lane_u64(sum, 0);
                    out[s + 1] ^= vgetq_lane_u64(sum, 1);
                }
                out
            };
            acc.map(finish)
        }
    }

    pub unsafe fn reduce_row(field: &PowerField, dst: &mut [u64], wide: &[u64], width: usize) {
        unsafe {
            for j in (0..width).step_by(2) {
                let w: [uint64x2_t; 4] = std::array::from_fn(|k| vld1q_u64(wide.as_ptr().add(k * width + j)));
                store3(dst, width, j, &reduce4(field, &w));
            }
        }
    }

    pub unsafe fn fold_row<const N: usize>(
        field: &PowerField,
        dst: &mut [u64],
        lo: &[u64],
        others: [(&[u64], &Element); N],
        width: usize,
    ) {
        unsafe {
            let others = others.map(|(row, weight)| (row, field.split(weight).map(|c| c.map(|x| vdupq_n_u64(x)))));
            for j in (0..width).step_by(2) {
                let l = load3(lo, width, j);
                let mut sums = [[vdupq_n_u64(0); 3]; 2];
                for (row, split) in &others {
                    add_split(&mut sums, &xor3(&l, &load3(row, width, j)), split);
                }
                let folded = reduce4(field, &std::array::from_fn(|w| word(&sums, w)));
                store3(dst, width, j, &xor3(&l, &folded));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// `usize::MAX + 8` wraps to 7.
    #[test]
    #[should_panic(expected = "in_row")]
    fn quad_sums_rejects_an_offset_that_wraps() {
        let field = PowerField::new(StdRng::seed_from_u64(41).random()).unwrap();
        let (a, row) = ([0; 9 * 16], [0; 3 * 16]);
        field.quad_sums(&a, &row, [&row; 4], 16, 8, &[(usize::MAX, 0), (0, 0)]);
    }

    /// Three times this width wraps to 8.
    #[test]
    #[should_panic(expected = "dst.len() / 3 >= width")]
    fn fold_row_rejects_a_width_that_wraps() {
        let field = PowerField::new(StdRng::seed_from_u64(41).random()).unwrap();
        field.fold_row(&mut [0; 8], &[0; 8], [], usize::MAX / 3 + 3);
    }

    #[test]
    fn arithmetic_matches_the_standard_basis() {
        let mut rng = StdRng::seed_from_u64(41);
        let s = rng.random();
        let field = PowerField::new(s).unwrap();
        let width = 16;
        let elements = |rng: &mut StdRng| -> (Vec<F192>, Vec<u64>) {
            let values: Vec<F192> = (0..width).map(|_| rng.random()).collect();
            let mut row = vec![0u64; 3 * width];
            for (j, &v) in values.iter().enumerate() {
                set(&mut row, width, j, &field.to_poly(v));
            }
            (values, row)
        };
        let ((a0, ra0), (a1, ra1), (b0, rb0), (b1, rb1)) = (
            elements(&mut rng),
            elements(&mut rng),
            elements(&mut rng),
            elements(&mut rng),
        );
        // Runs of eight, `T1` read from the other run and `T2` from its own.
        let sources: Vec<_> = (0..width).step_by(8).map(|r| ((r + 8) % width, r)).collect();
        let split = field.split_row(&ra0, width);
        let rows: [&[u64]; 4] = [&rb0, &rb1, &ra0, &ra1];
        let sums = field.quad_sums(&split, &ra1, rows, width, 8, &sources);
        assert_eq!(sums, field.quad_sums_portable(&split, &ra1, rows, width, 8, &sources));
        // `F`, with the constant, and `Q`, without, of the sum of the rows picked.
        let value = |picked: &[usize], constant: F192| -> F192 {
            let t: Vec<F192> = (0..width)
                .map(|j| picked.iter().map(|&i| [&b0, &b1, &a0, &a1][i][j]).sum())
                .collect();
            (0..width)
                .map(|j| (a0[j] * t[(j + 8) % width] + constant * a1[j]) * t[j])
                .sum()
        };
        let (f, q) = (|i| value(&[i], F192::ONE), |picked| value(picked, F192::ZERO));
        let expected = [
            f(0),
            q(&[0, 1]),
            f(2),
            q(&[2, 3]),
            f(1),
            q(&[0, 2]),
            q(&[1, 3]),
            q(&[0, 1, 2, 3]),
        ];
        assert_eq!(sums.map(|sum| field.to_field(&field.reduce(&sum))), expected);

        let (challenge, weights): (F192, [F192; 2]) = rng.random();
        let [c, w0, w1] = [challenge, weights[0], weights[1]].map(|e| field.to_poly(e));
        let (mut fast, mut slow) = (vec![0u64; 3 * width], vec![0u64; 3 * width]);
        field.fold_row(&mut fast, &ra0, [(&ra1[..], &c)], width);
        field.fold_row_portable(&mut slow, &ra0, [(&ra1[..], &c)], width);
        assert_eq!(fast, slow);
        for j in 0..width {
            assert_eq!(
                field.to_field(&get(&fast, width, j)),
                primitives::multilinear::interp(a0[j], a1[j], challenge)
            );
        }
        let others = [(&ra1[..], &c), (&rb0[..], &w0), (&rb1[..], &w1)];
        field.fold_row(&mut fast, &ra0, others, width);
        field.fold_row_portable(&mut slow, &ra0, others, width);
        assert_eq!(fast, slow);
        for j in 0..width {
            let expected =
                a0[j] + challenge * (a0[j] + a1[j]) + weights[0] * (a0[j] + b0[j]) + weights[1] * (a0[j] + b1[j]);
            assert_eq!(field.to_field(&get(&fast, width, j)), expected);
        }
        let wide: Vec<u64> = (0..4 * width).map(|_| rng.random()).collect();
        field.reduce_row(&mut fast, &wide, width);
        field.reduce_row_portable(&mut slow, &wide, width);
        assert_eq!(fast, slow);
        let eval = PolyEval::new(s, 32);
        for j in 0..width {
            let p = [wide[j], wide[width + j], wide[2 * width + j], wide[3 * width + j]];
            assert_eq!(field.to_field(&get(&fast, width, j)), eval.eval(&p));
        }
    }
}
