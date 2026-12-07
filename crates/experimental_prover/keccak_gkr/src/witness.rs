//! The witness: every round's state before `chi`, sliced by bit position.
//!
//! A word holds one position of 64 instances, and a block is 512 instances: eight such words
//! per position, laid out position after position. Only the input state is committed, as lanes.

use std::marker::PhantomData;
use std::mem::MaybeUninit;

use parallel::SendPtr;
use primitives::field::F64;
use primitives::hash::positions::linear;
use primitives::hash::{RC, ROUNDS, STATE_LANES};
use primitives::stream::Stream;
use verifier::keccak::{BITS, LANE_BITS, along};

/// Instances a block holds, and the words one position of a block takes.
pub const BLOCK: usize = 512;
pub(crate) const BLOCK_WORDS: usize = 8;
/// Words one block of one state takes.
pub(crate) const BLOCK_LEN: usize = BITS * BLOCK_WORDS;

/// The eight words of position `j` of a sliced block.
#[inline(always)]
pub(crate) fn words(block: &[u64], j: usize) -> &[u64; BLOCK_WORDS] {
    block[j * BLOCK_WORDS..][..BLOCK_WORDS].try_into().expect("eight words")
}

/// Built only by [`Shape::new`], whose bounds the witness's raw writes rely on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// `log2` of the number of instances, at least 9.
    pub(crate) n_log: usize,
}

impl Shape {
    pub const fn new(n_instances: usize) -> Self {
        let n = if n_instances < BLOCK { BLOCK } else { n_instances };
        let n_log = n.next_power_of_two().ilog2() as usize;
        let shape = Self { n_log };
        // The bound the raw writes rely on. Every size this crate derives is at most the
        // `2^stack_log` words of the committed block, so bounding that one bounds them all;
        // without it `STATE_LANES * n` and `1 << stack_log` wrap, and a buffer too small for the
        // writes passes the checks that guard them.
        assert!(
            shape.stack_log() < usize::BITS as usize,
            "too many instances for one batch"
        );
        shape
    }

    pub const fn n_log(&self) -> usize {
        self.n_log
    }
    pub const fn n(&self) -> usize {
        1 << self.n_log
    }
    pub const fn n_blocks(&self) -> usize {
        self.n() / BLOCK
    }
    /// Variables of a pack index: the instance index without its low four bits.
    pub(crate) const fn pack_vars(&self) -> usize {
        self.n_log - 4
    }
    /// `log2` of the committed stack, in words: a slot per lane, the slots past the lanes spare.
    pub const fn stack_log(&self) -> usize {
        self.n_log + LANE_BITS
    }
    /// The words a batch proved alone commits: its inputs, rounded up to a whole lane of the stack, as
    /// `verifier::verify_keccak_batch` reads them.
    pub fn committed_len(&self) -> usize {
        let inputs = (STATE_LANES * self.n()) as u64;
        verifier::layout::committed_lanes(inputs, self.stack_log())
            << (self.stack_log() - verifier::INITIAL_FOLDING_FACTOR)
    }
}

/// A run of blocks, round after round: block `first + i` of round `r` (the input state being
/// round 0) is at word `(r * blocks + i) * BLOCK_LEN`.
pub struct Extent {
    first: usize,
    blocks: usize,
    words: Vec<MaybeUninit<u64>>,
}

/// Where one block of an [`Extent`] goes.
#[derive(Clone, Copy)]
pub struct Slot {
    base: SendPtr<u64>,
    stride: usize,
}

impl Extent {
    /// An extent for blocks `first .. first + blocks`, none of them written yet. A block is
    /// read only through a [`Witness`], whose builder vouches for the ones [`block`] wrote.
    pub fn new(first: usize, blocks: usize) -> Self {
        // A wrapped length would leave `slot`'s offsets past the buffer.
        assert!(first.checked_add(blocks).is_some(), "an extent's blocks are indexable");
        let len = blocks
            .checked_mul((ROUNDS + 1) * BLOCK_LEN)
            .expect("an extent's words fit in memory");
        let words = primitives::uninit_vec(len);
        Self { first, blocks, words }
    }

    pub fn end(&self) -> usize {
        self.first + self.blocks
    }

    /// The slot of block `g`, which must be one of this extent's. Slots of distinct blocks
    /// are disjoint.
    pub fn slot(&mut self, g: usize) -> Slot {
        assert!((self.first..self.end()).contains(&g));
        Slot {
            // SAFETY: the block's first round lies in the buffer.
            base: SendPtr(unsafe { self.words.as_mut_ptr().add((g - self.first) * BLOCK_LEN).cast() }),
            stride: self.blocks * BLOCK_LEN,
        }
    }

    /// # Safety
    ///
    /// [`block`] has written block `g`.
    unsafe fn round(&self, round: usize, g: usize) -> &[u64] {
        let words = &self.words[(round * self.blocks + g - self.first) * BLOCK_LEN..][..BLOCK_LEN];
        // SAFETY: by the caller's contract.
        unsafe { words.assume_init_ref() }
    }
}

pub struct Witness {
    pub shape: Shape,
    /// The first `written` blocks of the batch, in order. The others are all `padding`.
    extents: Vec<Extent>,
    written: usize,
    padding: Option<Extent>,
}

/// Transpose a 64 by 64 bit matrix: bit `c` of row `r` becomes bit `r` of row `c`.
#[inline]
pub(crate) fn transpose64(a: &mut [u64; 64]) {
    cfg_select! {
        all(
            target_arch = "x86_64",
            target_feature = "avx512f",
            target_feature = "avx512vbmi",
            target_feature = "gfni"
        ) => {
            // SAFETY: the features are enabled at compile time.
            unsafe { x86::transpose64(a) }
        }
        all(target_arch = "x86_64", target_feature = "avx2") => {
            // SAFETY: the feature is enabled at compile time.
            unsafe { avx2::transpose64(a) }
        }
        target_arch = "aarch64" => {
            // SAFETY: aarch64 always has NEON.
            unsafe { neon::transpose64(a) }
        }
        _ => transpose64_portable(a),
    }
}

pub fn transpose64_portable(a: &mut [u64; 64]) {
    let mut j = 32;
    let mut mask = 0x0000_0000_ffff_ffffu64;
    while j != 0 {
        for k in (0..64).filter(|k| k & j == 0) {
            let t = ((a[k] >> j) ^ a[k + j]) & mask;
            a[k + j] ^= t;
            a[k] ^= t << j;
        }
        j >>= 1;
        mask ^= mask << j;
    }
}

type Word = [u64; BLOCK_WORDS];

fn xor(a: Word, b: Word) -> Word {
    std::array::from_fn(|i| a[i] ^ b[i])
}

/// Run one block of instances, padded with all-zero inputs, and write its input state and the
/// state each round applies `chi` to, all sliced, into `slot`.
///
/// # Safety
/// `slot` is a slot of a live [`Extent`] that no other call is writing.
pub unsafe fn block(inputs: &[[u64; STATE_LANES]], slot: Slot) {
    assert!(inputs.len() <= BLOCK);
    let mut state = vec![[0u64; BLOCK_WORDS]; BITS];
    let mut u = vec![[0u64; BLOCK_WORDS]; BITS];
    let mut rows = [0u64; 64];
    for lane in 0..STATE_LANES {
        for w in 0..BLOCK_WORDS {
            for (i, row) in rows.iter_mut().enumerate() {
                *row = inputs.get(64 * w + i).map_or(0, |x| x[lane]);
            }
            transpose64(&mut rows);
            for z in 0..64 {
                state[64 * lane + z][w] = rows[z];
            }
        }
    }
    // A round's state is next read by the layer that proves it, long after this pass.
    // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
    let stream = unsafe { Stream::new() };
    let store = |round: usize, words: &[Word]| {
        // SAFETY: the slot holds a block of every round.
        unsafe { stream.copy_uninit(slot.base.add(round * slot.stride), words.as_flattened()) };
    };
    store(0, &state);
    for round in 1..=ROUNDS {
        linear(&state, &mut u, xor);
        store(round, &u);
        for lane in 0..STATE_LANES {
            let (a, b, c) = (64 * lane, along(64 * lane, 1), along(64 * lane, 2));
            // A lane's 64 positions are 512 consecutive words in each table: `chi` word by word
            // over them, which vectorizes with plain loads (by position, it took gathers).
            let flat = |at: usize| -> &[u64] { u[at..at + 64].as_flattened() };
            let (ua, ub, uc) = (flat(a), flat(b), flat(c));
            for (k, s) in state[a..a + 64].as_flattened_mut().iter_mut().enumerate() {
                *s = ua[k] ^ (!ub[k] & uc[k]);
            }
        }
        for z in (0..64).filter(|z| RC[round - 1] >> z & 1 == 1) {
            state[z] = state[z].map(|w| !w);
        }
    }
}

/// One block's inputs as the committed column holds them: lane `l` at `l * BLOCK ..`, a word per
/// instance, the instances past the inputs zero.
pub fn block_lanes(inputs: &[[u64; STATE_LANES]]) -> Vec<u64> {
    assert!(inputs.len() <= BLOCK);
    let mut lanes = vec![0u64; STATE_LANES * BLOCK];
    for (i, input) in inputs.iter().enumerate() {
        for (lane, &word) in input.iter().enumerate() {
            lanes[lane * BLOCK + i] = word;
        }
    }
    lanes
}

/// The committed column, written a block at a time: lane `l` of instance `i` at word `l * n + i`.
#[derive(Clone, Copy)]
struct Column<'a> {
    words: SendPtr<u64>,
    n: usize,
    _committed: PhantomData<&'a mut [MaybeUninit<F64>]>,
}

impl<'a> Column<'a> {
    /// The writer for `committed`, which holds at least the inputs' `STATE_LANES * n` words and
    /// at most the whole block: anything it has past the last lane is zeroed, so a caller whose
    /// spare slots carry other columns passes the inputs' prefix alone.
    fn new(shape: Shape, committed: &'a mut [MaybeUninit<F64>]) -> Self {
        let n = shape.n();
        assert!(committed.len() >= STATE_LANES * n && committed.len() <= 1 << shape.stack_log());
        committed[STATE_LANES * n..].fill(MaybeUninit::new(F64(0)));
        Self {
            words: SendPtr(committed.as_mut_ptr().cast()),
            n,
            _committed: PhantomData,
        }
    }

    /// Block `g` of every lane, laid out as [`block_lanes`] gives it.
    ///
    /// # Safety
    /// Block `g` is one of the column's, and no other call writes it.
    unsafe fn write_block(self, g: usize, lanes: &[u64]) {
        // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
        let stream = unsafe { Stream::new() };
        for lane in 0..STATE_LANES {
            // SAFETY: the words lie in the column, block `g` being the caller's alone.
            unsafe {
                stream.copy_uninit(
                    self.words.add(lane * self.n + g * BLOCK),
                    &lanes[lane * BLOCK..][..BLOCK],
                )
            };
        }
    }
}

/// Write the inputs into `committed`, padding the batch with all-zero inputs: lane `l` of
/// instance `i` is word `l * n + i`. Whatever `committed` has past the last lane is zeroed, so a
/// caller whose spare slots carry other columns (§cpu) passes the inputs' prefix alone.
pub fn commit_inputs(shape: Shape, inputs: &[[u64; STATE_LANES]], committed: &mut [MaybeUninit<F64>]) {
    assert!(inputs.len() <= shape.n());
    let column = Column::new(shape, committed);
    let written = inputs.len().div_ceil(BLOCK);
    let padding = vec![0u64; STATE_LANES * BLOCK];
    parallel::for_each(shape.n_blocks(), |g| {
        let lanes;
        let lanes = if g < written {
            lanes = block_lanes(&inputs[g * BLOCK..((g + 1) * BLOCK).min(inputs.len())]);
            &lanes
        } else {
            &padding
        };
        // SAFETY: block `g` owns its instances' words of every lane.
        unsafe { column.write_block(g, lanes) };
    });
}

impl Witness {
    /// Write the inputs into `committed` ([`commit_inputs`]) and run every instance, the blocks
    /// after the last input once, as the padding block.
    pub fn generate(shape: Shape, inputs: &[[u64; STATE_LANES]], committed: &mut [MaybeUninit<F64>]) -> Self {
        commit_inputs(shape, inputs, committed);
        Self::run(shape, inputs.len(), |g| {
            inputs[g * BLOCK..((g + 1) * BLOCK).min(inputs.len())].to_vec()
        })
    }

    /// The witness of the first `instances` instances, rebuilt from their committed inputs.
    ///
    /// - `committed` is laid out as [`commit_inputs`] writes it.
    /// - The blocks past the last input are the padding block.
    pub fn from_committed(shape: Shape, instances: usize, committed: &[F64]) -> Self {
        let n = shape.n();
        assert!(instances <= n && committed.len() >= STATE_LANES * n);
        Self::run(shape, instances, |g| {
            // Slot `l` holds lane `l` of every input, a word per instance. A step past the last
            // input reads the all-zero input the block pads with. Read a slot at a time: the slots are
            // `n` words apart, so an instance at a time their 25 streams share cache sets.
            let mut inputs = vec![[0u64; STATE_LANES]; BLOCK];
            for (lane, column) in committed[..STATE_LANES * n].chunks_exact(n).enumerate() {
                for (input, word) in inputs.iter_mut().zip(&column[g * BLOCK..][..BLOCK]) {
                    input[lane] = word.0;
                }
            }
            inputs
        })
    }

    /// The witness of `instances` instances, block `g`'s inputs being `inputs(g)`, the blocks
    /// after the last input run once, as the padding block.
    fn run(shape: Shape, instances: usize, inputs: impl Fn(usize) -> Vec<[u64; STATE_LANES]> + Sync) -> Self {
        assert!(instances <= shape.n());
        let written = instances.div_ceil(BLOCK);
        let mut extent = Extent::new(0, written);
        let slots: Vec<Slot> = (0..written).map(|g| extent.slot(g)).collect();
        parallel::for_each(written, |g| {
            // SAFETY: block `g` owns its slot.
            unsafe { block(&inputs(g), slots[g]) };
        });
        let padding = (written < shape.n_blocks()).then(|| {
            let mut extent = Extent::new(written, 1);
            // SAFETY: the extent's one slot, written here alone.
            unsafe { block(&[], extent.slot(written)) };
            extent
        });
        // SAFETY: the blocks below `written` were run into `extent` just above, and the padding
        // block into its own.
        unsafe { Self::from_extents(shape, vec![extent], written, padding) }
    }

    /// The witness of extents whose first `written` blocks [`block`] wrote: consecutive from
    /// block 0, the batch's remaining blocks all being `padding`, a one-block extent of no
    /// instance.
    ///
    /// # Safety
    /// [`block`] has written blocks `0 .. written` of `extents`, and `padding`'s one block.
    pub(crate) unsafe fn from_extents(
        shape: Shape,
        extents: Vec<Extent>,
        written: usize,
        padding: Option<Extent>,
    ) -> Self {
        let mut end = 0;
        for extent in &extents {
            assert_eq!(extent.first, end, "extents are consecutive");
            end = extent.end();
        }
        assert!(written <= end && written <= shape.n_blocks());
        assert!(written == shape.n_blocks() || padding.as_ref().is_some_and(|p| p.blocks == 1));
        Self {
            shape,
            extents,
            written,
            padding,
        }
    }

    /// Blocks `written()..` of the batch are all the padding block, every instance of which is
    /// the all-zero input.
    pub fn written(&self) -> usize {
        self.written
    }

    /// Block `g` of the state round `round` applies `chi` to, rounds counted from 1, or of the
    /// input state for `round` 0, sliced.
    pub fn layer(&self, round: usize, g: usize) -> &[u64] {
        if g >= self.written {
            let padding = self.padding.as_ref().expect("a block of the batch");
            // SAFETY: `from_extents` was told the padding's one block is written.
            return unsafe { padding.round(round, padding.first) };
        }
        let extent = self.extents.iter().find(|e| g < e.end()).expect("a written block");
        // SAFETY: `from_extents` was told the blocks below `written` are written.
        unsafe { extent.round(round, g) }
    }
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512vbmi",
    target_feature = "gfni"
))]
mod x86 {
    use core::arch::x86_64::*;

    use primitives::bits::bit_transpose_64bytes_m512;

    /// The register of group `g` after the word transpose: groups 0, 1, 4, 5, 2, 3, 6, 7.
    const ORDER: [usize; 8] = [0, 1, 4, 5, 2, 3, 6, 7];

    /// Byte `8 * c + g` of eight output rows: byte `c` of group `g`'s word.
    const SCATTER: [u8; 64] = {
        let mut idx = [0u8; 64];
        let mut i = 0;
        while i < 64 {
            idx[i] = (8 * ORDER[i % 8] + i / 8) as u8;
            i += 1;
        }
        idx
    };

    /// An 8 by 8 grid of 8 by 8 blocks: a block's bytes gathered into a word, its bits
    /// transposed there by an affine map, then the grid transposed, words across registers and
    /// bytes within them.
    #[inline(always)]
    pub unsafe fn transpose64(a: &mut [u64; 64]) {
        unsafe {
            // Word `b` of register `g`: the transposed block of rows `8 * g ..` and byte `b`.
            let w: [__m512i; 8] =
                std::array::from_fn(|g| bit_transpose_64bytes_m512(_mm512_loadu_si512(a.as_ptr().add(8 * g).cast())));
            // Word `b` of every register into register `b`: halves, quarters, then words.
            let mut r = w;
            for g in 0..4 {
                r[g] = _mm512_shuffle_i64x2::<0b01_00_01_00>(w[g], w[g + 4]);
                r[g + 4] = _mm512_shuffle_i64x2::<0b11_10_11_10>(w[g], w[g + 4]);
            }
            let mut q = r;
            for g in [0, 1, 4, 5] {
                q[g] = _mm512_shuffle_i64x2::<0b10_00_10_00>(r[g], r[g + 2]);
                q[g + 2] = _mm512_shuffle_i64x2::<0b11_01_11_01>(r[g], r[g + 2]);
            }
            let scatter = _mm512_loadu_si512(SCATTER.as_ptr().cast());
            for b in (0..8).step_by(2) {
                let (lo, hi) = (
                    _mm512_unpacklo_epi64(q[b], q[b + 1]),
                    _mm512_unpackhi_epi64(q[b], q[b + 1]),
                );
                _mm512_storeu_si512(a.as_mut_ptr().add(8 * b).cast(), _mm512_permutexvar_epi8(scatter, lo));
                _mm512_storeu_si512(
                    a.as_mut_ptr().add(8 * b + 8).cast(),
                    _mm512_permutexvar_epi8(scatter, hi),
                );
            }
        }
    }
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    not(all(target_feature = "avx512f", target_feature = "avx512vbmi", target_feature = "gfni"))
))]
mod avx2 {
    use core::arch::x86_64::*;

    /// A 4 by 4 transpose of words.
    #[inline(always)]
    unsafe fn transpose4([a, b, c, d]: [__m256i; 4]) -> [__m256i; 4] {
        unsafe {
            let (ab0, ab1) = (_mm256_unpacklo_epi64(a, b), _mm256_unpackhi_epi64(a, b));
            let (cd0, cd1) = (_mm256_unpacklo_epi64(c, d), _mm256_unpackhi_epi64(c, d));
            [
                _mm256_permute2x128_si256::<0x20>(ab0, cd0),
                _mm256_permute2x128_si256::<0x20>(ab1, cd1),
                _mm256_permute2x128_si256::<0x31>(ab0, cd0),
                _mm256_permute2x128_si256::<0x31>(ab1, cd1),
            ]
        }
    }

    /// The portable form's swaps, which commute, with rows `i + 16 l` in lane `l` of register
    /// `i`: those of `j` below 16 are across registers, a masked swap by shifts, and those of 16
    /// and 32 within one, a permutation of its 16- and 32-bit fields.
    #[inline(always)]
    pub unsafe fn transpose64(a: &mut [u64; 64]) {
        unsafe {
            let mut r = [_mm256_setzero_si256(); 16];
            for m in 0..4 {
                let rows = std::array::from_fn(|l| _mm256_loadu_si256(a.as_ptr().add(4 * m + 16 * l).cast()));
                r[4 * m..][..4].copy_from_slice(&transpose4(rows));
            }
            macro_rules! swap {
                ($j:expr, $mask:expr) => {
                    let mask = _mm256_set1_epi64x($mask);
                    for i in (0..16).filter(|i| i & $j == 0) {
                        let t = _mm256_and_si256(
                            _mm256_xor_si256(_mm256_srli_epi64::<$j>(r[i]), r[i + $j]),
                            mask,
                        );
                        r[i + $j] = _mm256_xor_si256(r[i + $j], t);
                        r[i] = _mm256_xor_si256(r[i], _mm256_slli_epi64::<$j>(t));
                    }
                };
            }
            swap!(8, 0x00ff_00ff_00ff_00ff);
            swap!(4, 0x0f0f_0f0f_0f0f_0f0f);
            swap!(2, 0x3333_3333_3333_3333);
            swap!(1, 0x5555_5555_5555_5555);
            // Rows `k` and `k + 32` trade the high half of the one for the low half of the other,
            // and rows `k` and `k + 16` the same of each 32-bit field.
            let halves = _mm256_setr_epi32(0, 4, 2, 6, 1, 5, 3, 7);
            let fields =
                _mm256_broadcastsi128_si256(_mm_setr_epi8(0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15));
            for x in &mut r {
                *x = _mm256_shuffle_epi8(_mm256_permutevar8x32_epi32(*x, halves), fields);
            }
            for m in 0..4 {
                let rows = transpose4(r[4 * m..][..4].try_into().unwrap());
                for (l, row) in rows.into_iter().enumerate() {
                    _mm256_storeu_si256(a.as_mut_ptr().add(4 * m + 16 * l).cast(), row);
                }
            }
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod neon {
    use core::arch::aarch64::*;

    /// The portable form's swaps, two rows to a register: rows `k` and `k + j` exchange the
    /// `j`-bit halves of each `2j`-bit field. For `j` of 8 and more that is a lane transpose of
    /// the two registers at width `j`; below, a masked swap by shifts.
    #[inline(always)]
    pub unsafe fn transpose64(a: &mut [u64; 64]) {
        unsafe {
            let mut v: [uint64x2_t; 32] = std::array::from_fn(|i| vld1q_u64(a.as_ptr().add(2 * i)));
            // Registers `i` and `i + d` hold rows `2i, 2i + 1` and `2i + 2d, 2i + 2d + 1`.
            macro_rules! lanes {
                ($d:expr, $trn1:ident, $trn2:ident, $as:ident, $back:ident) => {
                    for i in (0..32).filter(|i| i & $d == 0) {
                        let (x, y) = ($as(v[i]), $as(v[i + $d]));
                        (v[i], v[i + $d]) = ($back($trn1(x, y)), $back($trn2(x, y)));
                    }
                };
            }
            lanes!(16, vtrn1q_u32, vtrn2q_u32, vreinterpretq_u32_u64, vreinterpretq_u64_u32);
            lanes!(8, vtrn1q_u16, vtrn2q_u16, vreinterpretq_u16_u64, vreinterpretq_u64_u16);
            lanes!(4, vtrn1q_u8, vtrn2q_u8, vreinterpretq_u8_u64, vreinterpretq_u64_u8);
            macro_rules! swap {
                ($d:expr, $j:expr, $mask:expr) => {
                    let mask = vdupq_n_u64($mask);
                    for i in (0..32).filter(|i| i & $d == 0) {
                        let t = vandq_u64(veorq_u64(vshrq_n_u64::<$j>(v[i]), v[i + $d]), mask);
                        v[i + $d] = veorq_u64(v[i + $d], t);
                        v[i] = veorq_u64(v[i], vshlq_n_u64::<$j>(t));
                    }
                };
            }
            swap!(2, 4, 0x0f0f_0f0f_0f0f_0f0f);
            swap!(1, 2, 0x3333_3333_3333_3333);
            // Rows `2i` and `2i + 1` share a register: swap its halves to pair them across.
            let mask = vdupq_n_u64(0x5555_5555_5555_5555);
            for x in &mut v {
                let partner = vextq_u64::<1>(*x, *x);
                let t = vandq_u64(veorq_u64(vshrq_n_u64::<1>(*x), partner), mask);
                // Lane 0 is row `k`, taking `t << 1`; lane 1 is row `k + 1`, taking `t`.
                let t = vcombine_u64(vget_low_u64(vshlq_n_u64::<1>(t)), vget_low_u64(t));
                *x = veorq_u64(*x, t);
            }
            for (i, x) in v.iter().enumerate() {
                vst1q_u64(a.as_mut_ptr().add(2 * i), *x);
            }
        }
    }
}

#[cfg(test)]
impl Witness {
    /// [`generate`](Self::generate) over words already written.
    pub(crate) fn generate_over(shape: Shape, inputs: &[[u64; STATE_LANES]], committed: &mut [F64]) -> Self {
        // SAFETY: the witness writes only words.
        Self::generate(shape, inputs, unsafe { primitives::as_uninit_mut(committed) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::hash::positions::iota_bit;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    #[test]
    fn transpose_matches_the_portable_one() {
        let mut rng = StdRng::seed_from_u64(8);
        let a: [u64; 64] = rng.random();
        let (mut fast, mut slow) = (a, a);
        transpose64(&mut fast);
        transpose64_portable(&mut slow);
        assert_eq!(fast, slow);
        for r in 0..64 {
            for c in 0..64 {
                assert_eq!(slow[c] >> r & 1, a[r] >> c & 1);
            }
        }
    }

    /// The committed column is the inputs, a lane per slot and zero past them, and the witness's
    /// last layer gives the permutation's output.
    #[test]
    fn the_witness_follows_the_permutation() {
        let mut rng = StdRng::seed_from_u64(9);
        let inputs: Vec<[u64; STATE_LANES]> = (0..1100).map(|_| rng.random()).collect();
        let shape = Shape::new(inputs.len());
        let mut committed = vec![F64(1); 1 << shape.stack_log()];
        let witness = Witness::generate_over(shape, &inputs, &mut committed);
        let n = shape.n();
        for x in (0..n).step_by(37) {
            let state = inputs.get(x).copied().unwrap_or([0; STATE_LANES]);
            for lane in 0..STATE_LANES {
                assert_eq!(committed[lane * n + x].0, state[lane]);
            }
            let mut output = state;
            primitives::hash::keccak_f(&mut output);
            // The last round's `chi` and `iota` on the state it applies them to, bit by bit.
            let u = witness.layer(ROUNDS, x / BLOCK);
            let bit = |j: usize| u[j * BLOCK_WORDS + x % BLOCK / 64] >> (x % 64) & 1 == 1;
            for j in 0..BITS {
                let out = bit(j) ^ (!bit(along(j, 1)) & bit(along(j, 2))) ^ (j < 64 && iota_bit(ROUNDS, j));
                assert_eq!(out, output[j / 64] >> (j % 64) & 1 == 1, "instance {x} position {j}");
            }
        }
        assert!(committed[STATE_LANES * n..].iter().all(|w| w.0 == 0));
    }

    /// A shape whose committed block would not fit a `usize` is refused, rather than wrapping
    /// into sizes that let an undersized buffer pass the checks the raw writes rely on.
    #[test]
    #[should_panic(expected = "too many instances")]
    fn an_unrepresentable_batch_is_refused() {
        Shape::new(1usize << 63);
    }
}
