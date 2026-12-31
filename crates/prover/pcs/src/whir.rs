// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! WHIR with `K = GF(2)[x]/(x^64+x^4+x^3+x+1)` and
//! `E = K[y]/(y^3+y+1)`.
//!
//! The committed message is a
//! vector of [`F64`] values; every verifier challenge, fold-round message, weight,
//! and post-fold witness is [`F192`]-valued. A level's fold rounds are sumcheck rounds that fold its lanes
//! multilinearly.
//!
//! Representations:
//! - committed message / L0 codeword / L0 opened rows: `F64` (8 bytes)
//! - challenges, sumcheck messages, folded witnesses, deeper-level codewords
//!   and opened rows, `b_initial`, fold challenges: `F192` (24 bytes)
//! - the RS-encoding evaluation domain and all LCH twiddles stay in K, so the
//!   deeper-level (E-valued) encodes use K-twiddles via the mixed product
//!   [`F192::mul_base`] (3 PMULL) instead of a full E multiplication.
//!
//! Soundness note: the parameter search (`crates/verifier/tests/whir_table`) analyzes the challenge field
//! `E`; the committed alphabet remains `K = GF(2^64)`.

use crate::merkle;
use crate::ntt::{AdditiveNttF64, Codeword, Keep, LaneShape, Lanes, Split};
use crate::stack_open::Terms;
use fiat_shamir_prover::merkle::Hash;
use fiat_shamir_prover::{GrindFailed, ProverState};
use primitives::field::{Acc8, F64, F192, F192Unreduced, F192x8, fold_pairs8_ext, msg_terms8_ext, powers};
use primitives::hash::OUT_LEN;
use primitives::multilinear::{eq_table, interp};
use std::borrow::Cow;
use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::ops::Deref;
use std::sync::atomic::{AtomicU8, Ordering};

use verifier::{INITIAL_FOLDING_FACTOR, QUERY_GRINDING_BITS, WhirConfig};

pub use crate::merkle::{Keccak256, TreeHash};
pub use crate::whir_induce::*;
use crate::whir_lanes;
use crate::whir_ntt_ext::*;

// ===================================================================
// Multilinear helpers over E
// ===================================================================

/// Mixed inner product `Σ_i b[i] · witness[i]` (E x K via `mul_base`). The
/// evaluation-claim `target` for a K-witness against an E-basis.
pub fn inner_product_base_ext(witness: &[F64], b: &[F192]) -> F192 {
    assert_eq!(witness.len(), b.len());
    if witness.len() < PAR_THRESHOLD {
        return witness.iter().zip(b.iter()).map(|(&w, &e)| e.mul_base(w)).sum();
    }
    parallel::map_reduce(
        witness.len(),
        || F192::ZERO,
        |i| b[i].mul_base(witness[i]),
        |a, v| a + v,
    )
}

// ===================================================================
// Commit: F64 message -> interleaved RS codeword -> Merkle root
// ===================================================================

/// Public commitment for an `F64` message: the L0 Merkle root.
#[derive(Clone, Debug)]
pub struct Commitment {
    pub root: Hash,
}

/// Prover-side state retained after commit for the opening phase. The message
/// itself is not stored; the caller retains it for opening, and an opening of a
/// codeword the encode did not keep recomputes the rows a query reads from it.
///
/// The tree has `N`-byte digests of the hash `H`, leanVM's being Keccak-256.
pub struct ProverData<const N: usize = OUT_LEN, H = Keccak256> {
    ntt: AdditiveNttF64,
    codeword: Codeword,
    /// The zero and sparse lanes split off the encode of [`commit_oracle_with`], or none: `codeword` is then the
    /// dense lanes'.
    split: Option<Box<Split>>,
    /// The shape of each lane of the message [`commit_oracle_with`] was told, or none: the openings' sweeps skip what
    /// they say is zero.
    pub(crate) shapes: Vec<LaneShape>,
    pub(crate) merkle_tree: merkle::CutTree<N>,
    hash: PhantomData<fn() -> H>,
}

impl<const N: usize, H> ProverData<N, H> {
    /// The root of the committed oracle.
    pub fn root(&self) -> [u8; N] {
        self.merkle_tree.root()
    }

    /// The shape of each lane of the message that [`commit_oracle_with`] was told, or none.
    pub fn shapes(&self) -> &[LaneShape] {
        &self.shapes
    }

    /// The codeword rows at the sorted `positions`, back to back, kept or rebuilt from the stack, split lanes filled.
    fn rows(&self, stack: &[F64], positions: &[usize]) -> Vec<F64> {
        let Some(split) = &self.split else {
            return self.ntt.rows(&self.codeword, stack, positions);
        };
        let dense = match &self.codeword {
            Codeword::Nothing(plan, _) => self.ntt.rebuilt_rows(plan, split.dense_lanes(stack), positions),
            codeword => self.ntt.rows(codeword, stack, positions),
        };
        tracing::info_span!("Split rows").in_scope(|| split.rows_at(&self.ntt, positions, &dense))
    }
}

/// A commitment an opening takes: owned, which the opening drops once nothing reads it, or borrowed, which a later
/// opening reuses.
pub enum Oracle<'a, const N: usize = OUT_LEN, H = Keccak256> {
    Owned(Box<ProverData<N, H>>),
    Borrowed(&'a ProverData<N, H>),
}

impl<const N: usize, H> Deref for Oracle<'_, N, H> {
    type Target = ProverData<N, H>;

    fn deref(&self) -> &ProverData<N, H> {
        match self {
            Self::Owned(data) => data,
            Self::Borrowed(data) => data,
        }
    }
}

impl<const N: usize, H> From<ProverData<N, H>> for Oracle<'_, N, H> {
    fn from(data: ProverData<N, H>) -> Self {
        Self::Owned(Box::new(data))
    }
}

impl<'a, const N: usize, H> From<&'a ProverData<N, H>> for Oracle<'a, N, H> {
    fn from(data: &'a ProverData<N, H>) -> Self {
        Self::Borrowed(data)
    }
}

/// The largest L0 codeword the commit keeps where [`primitives::REBUILD_OVER_STORE`], in bytes. In [`Memory::Medium`]
/// and [`Memory::Low`], none is kept, on every target.
///
/// - Up to it, the commit keeps the codeword before its deep layers: its size adds to the peak memory, and it saves
///   the opening a rebuild from the stack and the encode a second stage fill.
/// - Above it, the codeword dominates the peak: when one gathered pass covers the layers before the deep pass,
///   the commit keeps none and encodes half of the cosets at a time; otherwise it keeps them as below.
const KEEP_CODEWORD_MAX_BYTES: usize = 1 << 32;

/// How much memory the proofs may take. Each mode gives the same proofs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Memory {
    /// The fastest, the default.
    Full,
    /// Less memory than [`Memory::Full`], more time.
    Medium,
    /// The least memory, the most time.
    Low,
}

static MEMORY: AtomicU8 = AtomicU8::new(Memory::Full as u8);

/// Sets the memory mode of the proofs that follow, in the whole process.
pub fn set_memory(memory: Memory) {
    MEMORY.store(memory as u8, Ordering::Relaxed);
}

/// The memory mode [`set_memory`] set last, [`Memory::Full`] if none.
pub fn memory() -> Memory {
    [Memory::Full, Memory::Medium, Memory::Low][usize::from(MEMORY.load(Ordering::Relaxed))]
}

/// Sets the low memory mode if `on`, else the full one: lower peak memory, slower proving.
pub fn set_low_memory(on: bool) {
    set_memory(if on { Memory::Low } else { Memory::Full });
}

/// Commit to the `F64` message of a `2^log_n`-word witness: the message is its
/// leading `n_lanes` lane blocks of `2^(log_n - INITIAL_FOLDING_FACTOR)` words each, one
/// RS codeword per lane, Merkle-committed one leaf per codeword position. A leaf is the
/// `n_lanes` words of its position, lane 0 first, lane `t` encoding message block `t`.
///
/// `n_lanes` is read off the message length. The witness is zero past the message, and the
/// lanes there, up to `2^INITIAL_FOLDING_FACTOR`, are neither encoded, hashed nor sent.
///
/// The encoded row ends with zero lanes up to a whole AVX-512 vector, so the NTT has no
/// masked tail. They are not part of the leaf.
pub fn commit(message: &[F64], log_n: usize, log_inv_rate: usize) -> (Commitment, ProverData) {
    let oracle = commit_oracle(message, log_n, log_inv_rate);
    (Commitment { root: oracle.root() }, oracle)
}

/// [`commit`] in the trees of the hash `H`, of `N`-byte digests.
pub fn commit_oracle<const N: usize, H: TreeHash<N>>(
    message: &[F64],
    log_n: usize,
    log_inv_rate: usize,
) -> ProverData<N, H> {
    let max_keep = if memory() != Memory::Full {
        // No L0 codeword kept, at any size and on every target, and each coset encoded in two pieces. A leaf is the
        // message's lanes, as in the full mode.
        let options = CommitOptions {
            keep_codeword: false,
            parts: 2,
            ..CommitOptions::default()
        };
        let n_lanes = message.len() >> (log_n - INITIAL_FOLDING_FACTOR);
        return commit_leaves(message, log_n, log_inv_rate, &options, n_lanes);
    } else {
        KEEP_CODEWORD_MAX_BYTES
    };
    commit_keeping(message, log_n, log_inv_rate, max_keep)
}

/// [`commit`], with `max_keep` in place of [`KEEP_CODEWORD_MAX_BYTES`].
fn commit_keeping<const N: usize, H: TreeHash<N>>(
    message: &[F64],
    log_n: usize,
    log_inv_rate: usize,
    max_keep: usize,
) -> ProverData<N, H> {
    assert!(log_inv_rate >= 1, "log_inv_rate must be >= 1 for a non-trivial RS code");
    assert!(
        log_n > INITIAL_FOLDING_FACTOR,
        "witness must be wider than the interleaving"
    );
    let log_rows = log_n - INITIAL_FOLDING_FACTOR;
    let n_lanes = message.len() >> log_rows;
    assert_eq!(message.len(), n_lanes << log_rows, "message is whole lane blocks");
    assert!(
        (1..=1usize << INITIAL_FOLDING_FACTOR).contains(&n_lanes),
        "at most 2^INITIAL_FOLDING_FACTOR lanes carry data"
    );
    let k_code = log_rows + log_inv_rate;
    let n_positions = 1usize << k_code;
    let row_words = n_lanes.next_multiple_of(8);

    // Leaves are hashed as the encode finishes each block of rows.
    let tree = merkle::MerkleBuilder::<N, H>::new(n_positions, row_words, n_lanes);
    let ntt = AdditiveNttF64::standard(k_code);
    let codeword =
        tracing::info_span!("NTT", kind = "base encode", log_domain = k_code, lanes = row_words).in_scope(|| {
            let on_rows = |row, rows: &[F64]| tree.absorb(row, rows);
            let keep = if !primitives::REBUILD_OVER_STORE {
                Keep::Whole
            } else if n_positions * row_words * size_of::<F64>() > max_keep {
                Keep::Nothing
            } else {
                Keep::BeforeDeep
            };
            ntt.encode_lane_major(message, n_lanes, row_words, log_inv_rate, keep, &on_rows)
        });
    let merkle_tree = tracing::info_span!("Merkle").in_scope(|| tree.finish());

    ProverData {
        ntt,
        codeword,
        split: None,
        shapes: Vec::new(),
        merkle_tree,
        hash: PhantomData,
    }
}

/// What [`commit_oracle_with`] is told of its message and asked to keep. None of it changes the root of the table or
/// the proof of an opening.
#[derive(Clone, Copy, Debug)]
pub struct CommitOptions<'a> {
    /// Empty, or the shape of each lane block of the message, which the encode trusts to skip the transforms of zeros
    /// and to split off the zero and sparse lanes.
    pub shapes: &'a [LaneShape],
    /// The table's lanes before the message's first, all zero: the message is the table's lane blocks from this one
    /// on. They are neither stored nor encoded, and an opening takes the same message.
    pub first_lane: usize,
    /// Whether to keep the L0 codeword as [`commit_oracle`] does in the full memory mode, or none of it, at any size
    /// and on every target, where the encode can rebuild the rows a query reads from the message. The medium and low
    /// modes keep none.
    pub keep_codeword: bool,
    /// With no codeword kept, the pieces each coset is encoded in, one at a time: a power of two. One encodes the
    /// cosets in halves of the codeword.
    pub parts: usize,
}

impl Default for CommitOptions<'_> {
    fn default() -> Self {
        Self {
            shapes: &[],
            first_lane: 0,
            keep_codeword: true,
            parts: 1,
        }
    }
}

/// [`commit_oracle`] of the `2^log_n`-word table that is zero but for `message`, its lane blocks from
/// `options.first_lane` on, in leaves of every lane, `2^INITIAL_FOLDING_FACTOR` words: the same root, and
/// [`open_point`](crate::stack_open::open_point) of `message` gives the proof of the whole table.
///
/// # Panics
///
/// If the lanes do not fit the table, if the shapes are neither none nor one per lane block, if `parts` is not a power
/// of two or is more than one with a codeword kept, or, with debug assertions, if a lane does not have its shape.
pub fn commit_oracle_with<const N: usize, H: TreeHash<N>>(
    message: &[F64],
    log_n: usize,
    log_inv_rate: usize,
    options: &CommitOptions<'_>,
) -> ProverData<N, H> {
    commit_leaves(message, log_n, log_inv_rate, options, 1 << INITIAL_FOLDING_FACTOR)
}

/// [`commit_oracle_with`] in leaves cut to their first `leaf_words` words.
fn commit_leaves<const N: usize, H: TreeHash<N>>(
    message: &[F64],
    log_n: usize,
    log_inv_rate: usize,
    options: &CommitOptions<'_>,
    leaf_words: usize,
) -> ProverData<N, H> {
    let CommitOptions {
        shapes,
        first_lane,
        keep_codeword,
        parts,
    } = *options;
    assert!(log_inv_rate >= 1, "log_inv_rate must be >= 1 for a non-trivial RS code");
    assert!(
        log_n > INITIAL_FOLDING_FACTOR,
        "witness must be wider than the interleaving"
    );
    assert!(parts == 1 || !keep_codeword, "parts only with no codeword kept");
    let (log_rows, all_lanes) = (log_n - INITIAL_FOLDING_FACTOR, 1usize << INITIAL_FOLDING_FACTOR);
    let n_lanes = message.len() >> log_rows;
    assert_eq!(message.len(), n_lanes << log_rows, "message is whole lane blocks");
    assert!(
        n_lanes >= 1 && first_lane + n_lanes <= all_lanes,
        "at most 2^INITIAL_FOLDING_FACTOR lanes, the message's inside them"
    );
    debug_assert!(
        shapes
            .iter()
            .zip(message.chunks_exact(1 << log_rows))
            .all(|(shape, lane)| lane.iter().enumerate().all(|(r, &w)| w == F64::ZERO || shape.allows(r))),
        "every lane has its shape"
    );
    let shapes: Vec<LaneShape> = shapes.iter().map(|shape| shape.within(log_rows)).collect();
    let lanes = Lanes::new(message, n_lanes, &shapes);
    let k_code = log_rows + log_inv_rate;
    let n_positions = 1usize << k_code;
    let row_words = n_lanes.next_multiple_of(8);

    // A leaf is the lanes before the message's first, then a row, then zero lanes: the zero blocks it starts with,
    // with the zero lanes the row starts with, are absorbed once for all leaves.
    let zero_lanes = shapes.iter().take_while(|&&shape| shape == LaneShape::Zero).count();
    let tree = merkle::MerkleBuilder::<N, H>::with_zeros(n_positions, row_words, first_lane, zero_lanes, leaf_words);
    let ntt = AdditiveNttF64::standard(k_code);
    let (codeword, split) = tracing::info_span!("NTT", kind = "base encode", log_domain = k_code, lanes = row_words)
        .in_scope(|| {
            // Zero and sparse lanes split off: the engine encodes the others, and the rows it hands over are filled.
            let split = tracing::info_span!("Split")
                .in_scope(|| Split::new(&ntt, lanes, 0, row_words, log_inv_rate))
                .map(Box::new);
            let encoded = split.as_ref().map_or(row_words, |split| split.dense_words);
            let keep = if !keep_codeword || memory() != Memory::Full {
                Keep::Nothing
            } else if !primitives::REBUILD_OVER_STORE {
                Keep::Whole
            } else if n_positions * encoded * size_of::<F64>() > KEEP_CODEWORD_MAX_BYTES {
                Keep::Nothing
            } else {
                Keep::BeforeDeep
            };
            let codeword = match &split {
                None => {
                    let on_rows = |row, rows: &[F64]| tree.absorb(row, rows);
                    ntt.encode_lanes(lanes, row_words, log_inv_rate, keep, parts, &on_rows)
                }
                Some(split) => {
                    let on_rows =
                        |row, rows: &[F64]| split.with_rows(&ntt, row, rows, |row, rows| tree.absorb(row, rows));
                    ntt.encode_lanes(split.dense_lanes(message), encoded, log_inv_rate, keep, parts, &on_rows)
                }
            };
            (codeword, split)
        });
    let merkle_tree = tracing::info_span!("Merkle").in_scope(|| tree.finish());

    ProverData {
        ntt,
        codeword,
        split,
        shapes,
        merkle_tree,
        hash: PhantomData,
    }
}

/// Codeword + Merkle tree for one deeper WHIR commitment level: a row is one position across the
/// `num_interleaved` lanes, one Merkle leaf of `num_interleaved * 24` bytes.
///
/// A codeword kept before its deep layers has them finished on the rows a query opens.
pub(crate) struct LigeroWitness<const N: usize> {
    ntt: AdditiveNttF64,
    codeword: Codeword,
    pub tree: merkle::CutTree<N>,
    pub block_len: usize,
    pub num_interleaved: usize,
}

impl<const N: usize> LigeroWitness<N> {
    /// The rows at the sorted `positions`, back to back, each as the K words its Merkle leaf is hashed from.
    fn opened_words(&self, positions: &[usize]) -> Vec<F64> {
        self.ntt.rows(&self.codeword, &[], positions)
    }

    /// The rows at `queries`, in order and back to back, and their opening.
    fn open<H: TreeHash<N>>(&self, queries: &[usize]) -> (Vec<F192>, Vec<u8>) {
        let group = self.tree.group_positions(queries);
        let group_rows = self.opened_words(&group);
        let mut rows = Vec::with_capacity(queries.len() * self.num_interleaved);
        rows.extend(queries.iter().flat_map(|&q| {
            self.tree
                .leaf(&group, &group_rows, q)
                .as_chunks::<3>()
                .0
                .iter()
                .map(|w| F192::new(w[0].0, w[1].0, w[2].0))
        }));
        let opening = self.tree.open::<H>(queries, &group, &group_rows);
        (rows, opening)
    }

    #[inline]
    pub fn root(&self) -> [u8; N] {
        self.tree.root()
    }
}

/// Commit an extension-field polynomial at one recursive WHIR level.
///
/// - Each lane of the row-major message is RS-encoded with base-field twiddles.
/// - The codeword is then Merkle-committed, one leaf per row.
/// - A codeword of more than `keep_max` bytes is not kept where the encode can rebuild the rows a query reads from the
///   message, which is kept instead. With no `keep_max`, every codeword is kept.
pub(crate) fn ligero_commit_ext<const N: usize, H: TreeHash<N>>(
    poly: &[F192],
    log_msg_cols: usize,
    log_num_interleaved: usize,
    log_inv_rate: usize,
    keep_max: Option<usize>,
) -> LigeroWitness<N> {
    let ntt = AdditiveNttF64::standard(log_msg_cols + log_inv_rate);
    let msg_cols = 1usize << log_msg_cols;
    let num_interleaved = 1usize << log_num_interleaved;
    let block_len = msg_cols << log_inv_rate;
    let log_block_len = log_msg_cols + log_inv_rate;
    assert_eq!(poly.len(), num_interleaved * msg_cols);

    // One leaf per row, its F192s as K words: hashed as the encode finishes each block.
    let row_words = 3 * num_interleaved;
    let builder = merkle::MerkleBuilder::<N, H>::new(block_len, row_words, row_words);
    let codeword = tracing::info_span!(
        "NTT",
        kind = "extension encode",
        log_domain = log_block_len,
        lanes = num_interleaved
    )
    .in_scope(|| {
        let on_rows = |row, rows: &[F64]| builder.absorb(row, rows);
        if keep_max.is_some_and(|max| block_len * row_words * size_of::<F64>() > max) {
            return ntt.encode_interleaved_message(words(poly), row_words, log_inv_rate, &on_rows);
        }
        let defer_deep = primitives::REBUILD_OVER_STORE;
        ntt.encode_interleaved_with(words(poly), row_words, log_inv_rate, defer_deep, &on_rows)
    });
    let tree = tracing::info_span!("Merkle").in_scope(|| builder.finish());

    LigeroWitness {
        ntt,
        codeword,
        tree,
        block_len,
        num_interleaved,
    }
}

// ===================================================================
// The final level's sumcheck over E
// ===================================================================
//
// Each round sends (u_0, u_2) of the quadratic
// q(X) = u_0 + u_1 X + u_2 X^2 with q(0) + q(1) = T_r, verifier derives
// u_1 = T_r + u_2 (char 2), round eval q(r) = u_0 + r T_r + (r + r^2) u_2.

/// (u_0, u_2) per round in E.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SumcheckMessage {
    pub(crate) u_0: F192,
    pub(crate) u_2: F192,
}

/// Transmit the constant and quadratic coefficients (the claim fixes the linear one).
fn send_msg(ps: &mut ProverState, m: SumcheckMessage) {
    ps.add_round_poly(&[m.u_0, F192::ZERO, m.u_2], false);
}

/// Round-quadratic in coefficient form `c + b X + a X^2`.
#[derive(Clone, Copy, Debug)]
struct RoundQuad {
    c: F192, // u_0
    b: F192, // u_1 (X coeff), derived from T_r and u_2
    a: F192, // u_2 (X^2 coeff)
}

impl RoundQuad {
    /// The quadratic a round message stands for, given the claim it answers:
    /// `h(0) + h(1) = claim` fixes the linear coefficient.
    #[inline]
    fn from_msg(msg: SumcheckMessage, t_r: F192) -> Self {
        Self {
            c: msg.u_0,
            b: t_r + msg.u_2,
            a: msg.u_2,
        }
    }
    #[inline]
    fn eval(&self, r: F192) -> F192 {
        (self.a * r + self.b) * r + self.c
    }
}

/// `out[j] = interp(x[2j], x[2j + 1], r)`. Returns `out`, written.
#[inline(always)]
fn fold_adjacent<'o>(out: &'o mut [MaybeUninit<F192>], x: &[F192], r: F192) -> &'o mut [F192] {
    assert_eq!(x.len(), 2 * out.len(), "a pair per output");
    let (o8, o_r) = out.as_chunks_mut::<8>();
    let (x16, x_r) = x.as_chunks::<16>();
    for (d, c) in o8.iter_mut().zip(x16) {
        let (even, odd) = deinterleave(c);
        *d = fold_pairs8_ext(&even, &odd, r).map(MaybeUninit::new);
    }
    for (d, p) in o_r.iter_mut().zip(x_r.as_chunks::<2>().0.iter()) {
        d.write(interp(p[0], p[1], r));
    }
    // SAFETY: `x` holds a pair per output, so the eights and the rest cover `out`, each element written once.
    unsafe { out.assume_init_mut() }
}

/// The even and the odd elements of sixteen consecutive ones.
#[inline]
fn deinterleave(x: &[F192; 16]) -> ([F192; 8], [F192; 8]) {
    let [lo, hi] = x.as_chunks::<8>().0 else { unreachable!() };
    let (even, odd) = F192x8::even_odd(F192x8::from_array(lo), F192x8::from_array(hi));
    (even.to_array(), odd.to_array())
}

/// `(sum f0*b0, sum (f0+f1)*(b0+b1))` over the adjacent pairs `(f[2j], f[2j + 1])`, unreduced. A trailing odd
/// element contributes nothing.
#[inline]
pub(crate) fn adjacent_dots(f: &[F192], b: &[F192]) -> (Acc8, Acc8) {
    let (f16, f_r) = f.as_chunks::<16>();
    let (b16, b_r) = b.as_chunks::<16>();
    let (mut u_0, mut u_2) = (Acc8::ZERO, Acc8::ZERO);
    for (x, y) in f16.iter().zip(b16) {
        let ((f0, f1), (b0, b1)) = (deinterleave(x), deinterleave(y));
        let (t_0, t_2) = msg_terms8_ext(&f0, &f1, &b0, &b1);
        u_0 ^= t_0;
        u_2 ^= t_2;
    }
    // Fewer than eight pairs are left: scalar products, summed before they enter an accumulator.
    let (mut r_0, mut r_2) = (F192Unreduced::ZERO, F192Unreduced::ZERO);
    for (p, q) in f_r.as_chunks::<2>().0.iter().zip(b_r.as_chunks::<2>().0.iter()) {
        r_0 ^= p[0].mul_unreduced(q[0]);
        r_2 ^= (p[0] + p[1]).mul_unreduced(q[0] + q[1]);
    }
    u_0 ^= Acc8::from(r_0);
    u_2 ^= Acc8::from(r_2);
    (u_0, u_2)
}

/// The round message of `f` against `b`.
fn round_msg_lsb(f: &[F192], b: &[F192]) -> SumcheckMessage {
    let n = f.len();
    debug_assert!(n.is_power_of_two() && n >= 2);
    debug_assert_eq!(b.len(), n);

    // `ROUND_CHUNK` is even, so no pair straddles two tasks.
    let dots = |c: usize| {
        let at = c * ROUND_CHUNK..(c * ROUND_CHUNK + ROUND_CHUNK).min(n);
        adjacent_dots(&f[at.clone()], &b[at])
    };
    let add = |(mut a0, mut a2): (Acc8, Acc8), (c0, c2): (Acc8, Acc8)| {
        a0 ^= c0;
        a2 ^= c2;
        (a0, a2)
    };
    let (n_tasks, zero) = (n.div_ceil(ROUND_CHUNK), (Acc8::ZERO, Acc8::ZERO));
    let (u_0, u_2) = if n / 2 < PAR_THRESHOLD {
        (0..n_tasks).map(dots).fold(zero, add)
    } else {
        parallel::map_reduce(n_tasks, || zero, dots, add)
    };
    SumcheckMessage {
        u_0: u_0.reduce(),
        u_2: u_2.reduce(),
    }
}

/// Outputs a fused fold writes before its message reads them, so the reads hit settled stores rather than stores
/// still in flight.
const FOLD_STAGE: usize = 256;

/// Fold outputs of at least this many elements (8 MiB) take streaming stores.
///
/// An output this large is evicted from a worker's share of the L3 before the next round reads it, so an ordinary
/// store only adds the line fetch.
const STREAM_FOLD_MIN: usize = 1 << 19;

/// Fused fold + next-round message: the witness and the basis fold, and the
/// next-round message is built over the freshly folded values in the same pass.
fn fold_and_msg_lsb(f: &[F192], b: &[F192], r: F192) -> (Vec<F192>, Vec<F192>, SumcheckMessage) {
    let n = f.len();
    debug_assert!(n.is_power_of_two() && n >= 2);
    debug_assert_eq!(b.len(), n);
    let half = n / 2;

    // `half` is a power of two and so are `ROUND_CHUNK` and `FOLD_STAGE`: every window has even
    // length and starts at an even index, so no message pair straddles one.
    let stream = half >= STREAM_FOLD_MIN;
    let task = |ci: usize, fc: &mut [MaybeUninit<F192>], bc: &mut [MaybeUninit<F192>]| {
        let base = ci * ROUND_CHUNK;
        let len = fc.len();
        let mut acc = (Acc8::ZERO, Acc8::ZERO);
        let fold = |fo: &mut [MaybeUninit<F192>], bo: &mut [MaybeUninit<F192>], at: std::ops::Range<usize>| {
            let fo = fold_adjacent(fo, &f[at.clone()], r);
            let bo = fold_adjacent(bo, &b[at], r);
            adjacent_dots(fo, bo)
        };
        let (mut sf, mut sb) = ([MaybeUninit::uninit(); FOLD_STAGE], [MaybeUninit::uninit(); FOLD_STAGE]);
        // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
        let st = unsafe { primitives::stream::Stream::new() };
        for s in (0..len).step_by(FOLD_STAGE) {
            let k = FOLD_STAGE.min(len - s);
            let at = 2 * (base + s)..2 * (base + s + k);
            let (u_0, u_2) = if stream {
                // Folded in L1, then streamed: an output this large is not read back from cache.
                let d = fold(&mut sf[..k], &mut sb[..k], at);
                // SAFETY: `fold` wrote the first `k` elements of both stages.
                let (sf, sb) = unsafe { (sf[..k].assume_init_ref(), sb[..k].assume_init_ref()) };
                st.copy(&mut fc[s..s + k], sf);
                st.copy(&mut bc[s..s + k], sb);
                d
            } else {
                fold(&mut fc[s..s + k], &mut bc[s..s + k], at)
            };
            acc.0 ^= u_0;
            acc.1 ^= u_2;
        }
        acc
    };
    // One output per input pair, so the tasks write every slot of `nf` and `nb`.
    let mut msg = (Acc8::ZERO, Acc8::ZERO);
    // SAFETY: the fill writes every element before it reads any.
    let [nf, nb] = unsafe {
        primitives::filled_vecs([half; 2], |[nf, nb]| {
            msg = accumulate_msg_chunks(nf, nb, ROUND_CHUNK, task)
        })
    };
    let (u_0, u_2) = msg;
    (
        nf,
        nb,
        SumcheckMessage {
            u_0: u_0.reduce(),
            u_2: u_2.reduce(),
        },
    )
}

/// Below this many items a pass runs on the calling thread: a dispatch costs more than it saves.
const PAR_THRESHOLD: usize = 4096;

/// Elements per task wherever a round is chunked.
const ROUND_CHUNK: usize = 2048;

/// Sum the per-task `(u_0, u_2)` accumulators of `task(i, ..)`, which fills chunk `i` of two output tables,
/// sequentially for the small instances where dispatch costs more than the work. Unreduced accumulators
/// combine by XOR and `reduce` is linear, so both paths land on the same message.
#[inline]
fn accumulate_msg_chunks(
    f: &mut [MaybeUninit<F192>],
    b: &mut [MaybeUninit<F192>],
    chunk: usize,
    task: impl Fn(usize, &mut [MaybeUninit<F192>], &mut [MaybeUninit<F192>]) -> (Acc8, Acc8) + Sync,
) -> (Acc8, Acc8) {
    if f.len() < PAR_THRESHOLD {
        let (mut u_0, mut u_2) = (Acc8::ZERO, Acc8::ZERO);
        for (t, (fc, bc)) in f.chunks_mut(chunk).zip(b.chunks_mut(chunk)).enumerate() {
            let (t0, t2) = task(t, fc, bc);
            u_0 ^= t0;
            u_2 ^= t2;
        }
        (u_0, u_2)
    } else {
        parallel::map_reduce_chunks_mut(
            [f, b],
            [chunk; 2],
            || (),
            || (Acc8::ZERO, Acc8::ZERO),
            |(), acc, t, [fc, bc]| {
                let (t0, t2) = task(t, fc, bc);
                acc.0 ^= t0;
                acc.1 ^= t2;
            },
            |(mut a0, mut a2), (c0, c2)| {
                a0 ^= c0;
                a2 ^= c2;
                (a0, a2)
            },
        )
    }
}

/// `x`'s adjacent pairs folded at `r`.
fn fold_lsb(x: &[F192], r: F192) -> Vec<F192> {
    // SAFETY: the fill writes every element before it reads any.
    unsafe {
        primitives::filled_vec(x.len() / 2, |out| {
            parallel::chunks_mut(out, ROUND_CHUNK, |i, out| {
                let at = 2 * i * ROUND_CHUNK..2 * (i * ROUND_CHUNK + out.len());
                fold_adjacent(out, &x[at], r);
            })
        })
    }
}

/// `acc[j] += s * v[j]`, eight at a time where the multiplier is wide.
#[inline]
fn add_scaled(acc: &mut [F192], v: &[F192], s: F192) {
    let (a8, a_r) = acc.as_chunks_mut::<8>();
    let (v8, v_r) = v.as_chunks::<8>();
    let s8 = F192x8::splat(s);
    for (a, v) in a8.iter_mut().zip(v8) {
        *a = (F192x8::from_array(a) + s8 * F192x8::from_array(v)).to_array();
    }
    for (a, &v) in a_r.iter_mut().zip(v_r) {
        *a += s * v;
    }
}

/// An opened row's lanes, in fold order, folded by the level's challenges: round `j` takes lanes `2m` and `2m + 1`
/// to `interp(v_2m, v_2m+1, r_j)`.
pub(crate) fn fold_row(row: impl IntoIterator<Item = F192>, rs: &[F192]) -> F192 {
    let mut vals: Vec<F192> = row.into_iter().collect();
    assert_eq!(vals.len(), 1 << rs.len(), "a row holds one value per lane");
    for &r in rs {
        let half = vals.len() / 2;
        for i in 0..half {
            vals[i] = interp(vals[2 * i], vals[2 * i + 1], r);
        }
        vals.truncate(half);
    }
    vals[0]
}

/// The weight the opening starts from, as terms: the table `A`, one row of [`Terms::n_terms`] per lane, and the
/// terms themselves, which project lanes onto them and lift a row of `A` over a lane.
pub(crate) struct InitialBasis {
    pub(crate) a: Vec<F192>,
    pub(crate) terms: Terms,
}

/// `count` query positions in transcript order, duplicates kept, for `count >= 1`. `block_len = 2^d`; each squeezed
/// element yields `⌊192/d⌋` positions as its disjoint d-bit chunks, low bits first and possibly straddling two limbs,
/// as `verifier`'s `whir.rs` reads them. The opening carries a repeated position once.
fn sample_queries_ordered(ch: &mut ProverState, block_len: usize, count: usize) -> Vec<usize> {
    let d = block_len.trailing_zeros() as usize;
    let per = 192 / d;
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let [c0, c1, c2] = ch.sample().to_limbs();
        let limbs = [c0, c1, c2, 0];
        for j in 0..per.min(count - out.len()) {
            let (limb, shift) = (j * d / 64, j * d % 64);
            let window = (limbs[limb] as u128 | (limbs[limb + 1] as u128) << 64) >> shift;
            out.push(window as usize & (block_len - 1));
        }
    }
    out
}

/// One level's claims batched into the running one with powers of the level's challenge `lambda`, the running claim
/// keeping `lambda^0 = 1`: claim `tau` (counting from 1) adds `lambda^tau` times its weight and its value.
fn glue<const N: usize>(w: &mut [F192], claim: &mut F192, pending: [(Vec<F192>, F192); N], lambda: F192) {
    let scalars = &powers(lambda, N + 1)[1..];
    for ((b_new, value), &scalar) in pending.iter().zip(scalars) {
        assert_eq!(b_new.len(), w.len());
        *claim += scalar * *value;
    }
    let chunk = parallel::recommended_chunk_size(w.len());
    parallel::chunks_mut(w, chunk, |i, acc| {
        let at = i * chunk..i * chunk + acc.len();
        for ((b_new, _), &scalar) in pending.iter().zip(scalars) {
            add_scaled(acc, &b_new[at.clone()], scalar);
        }
    });
}

/// The tail sumcheck on `<w, f> = claim` over the low variables first, each round's message sent before its
/// challenge. Returns the claim it ends on, with `f` and `w` folded to one value each.
fn tail_sumcheck(ps: &mut ProverState, mut f: Vec<F192>, mut w: Vec<F192>, mut claim: F192) -> (F192, F192, F192) {
    let rounds = f.len().ilog2();
    let mut msg = round_msg_lsb(&f, &w);
    for j in 0..rounds {
        let _span = tracing::info_span!("Tail round", round = j).entered();
        send_msg(ps, msg);
        let r = ps.sample();
        claim = RoundQuad::from_msg(msg, claim).eval(r);
        if f.len() > 2 {
            (f, w, msg) = fold_and_msg_lsb(&f, &w, r);
        } else {
            (f, w) = (vec![interp(f[0], f[1], r)], vec![interp(w[0], w[1], r)]);
        }
    }
    (claim, f[0], w[0])
}

/// Run one level's `k` fold rounds on `p` and `w` from `claim`: each sends its message, grinds `grinding_bits` bits,
/// draws its challenge and folds the low variable. Returns the challenges and the claim they end on.
fn fold_rounds(
    ps: &mut ProverState,
    p: &mut Vec<F192>,
    w: &mut Vec<F192>,
    mut claim: F192,
    k: usize,
    level: usize,
    grinding_bits: u32,
) -> Result<(Vec<F192>, F192), GrindFailed> {
    let mut rs = Vec::with_capacity(k);
    let mut msg = round_msg_lsb(p, w);
    for j in 0..k {
        let _span = tracing::info_span!("Fold round", level, round = j).entered();
        send_msg(ps, msg);
        ps.grind(grinding_bits)?;
        let r = ps.sample();
        claim = RoundQuad::from_msg(msg, claim).eval(r);
        if j + 1 < k {
            let (nf, nb, next) = fold_and_msg_lsb(p, w, r);
            (*p, *w, msg) = (nf, nb, next);
        } else {
            // The level glues its claims before the next message, so the last fold sends none.
            (*p, *w) = (fold_lsb(p, r), fold_lsb(w, r));
        }
        rs.push(r);
    }
    Ok((rs, claim))
}

/// Prove `Σ_x witness(x) · b_initial(x) = target` against the L0 commitment
/// produced by [`commit`] at `log_inv_rate = config.log_inv_rates[0]`.
///
/// `witness` is owned or lent: where the L0 open recomputes the codeword rows it reads, it keeps it until then.
/// Otherwise the last level-0 round reads it last, and a large owned stack is gone before the level-1 commit
/// allocates.
///
/// `witness` may be shorter than `2^log_n`: it is a whole number of lane blocks, the stack's from the commitment's
/// first lane on, zero before and past them. The level-0 rounds project only those, while `b_initial` keeps the weight
/// over every lane.
///
/// Every level's fold rounds are degree-2 sumcheck rounds on the folded polynomial against the running weight, each
/// folding one lane variable. A non-final level then commits the whole folded polynomial as the next level's message,
/// binds it with one OOD point, then opens its own oracle at its queries, whose folded rows and column weights are
/// glued into the running claim. The final level sends its folded polynomial and closes with a sumcheck over it.
///
/// Scalars enter the shared transcript as they are transmitted. The caller has already bound the initial commitment
/// and target.
///
/// A deeper level keeps its codeword as [`ligero_commit_ext`] does with `keep_deeper`.
pub(crate) fn recursive_prover_with_prepared_basis<const N: usize, H: TreeHash<N>>(
    config: &WhirConfig,
    witness: Cow<'_, [F64]>,
    b_initial: InitialBasis,
    target: F192,
    prover_data: Oracle<'_, N, H>,
    keep_deeper: Option<usize>,
    ps: &mut ProverState,
) -> Result<(), GrindFailed> {
    let r = config.folds.len() - 1;
    let initial_k = config.folds[0];

    let log_msg_cols_0 = config.log_n - initial_k;
    let block_len_0 = 1usize << (log_msg_cols_0 + config.log_inv_rates[0]);
    let num_interleaved_0 = 1usize << initial_k;
    // The committed lanes: only the ones that carry data, so the witness is a
    // whole number of lane blocks but generally NOT `2^log_n` words.
    let lane_block = 1usize << log_msg_cols_0;
    let n_lanes = witness.len() / lane_block;
    assert_eq!(witness.len(), n_lanes * lane_block, "witness is whole lane blocks");
    assert!(
        n_lanes >= 1 && n_lanes <= num_interleaved_0,
        "at most 2^initial_k lanes"
    );
    let row_words = n_lanes.next_multiple_of(8);
    assert_eq!(
        prover_data.codeword.plan().words(),
        block_len_0 * prover_data.split.as_ref().map_or(row_words, |split| split.dense_words)
    );

    // Nothing is absorbed on entry. The commitment was bound by the `add_root` that
    // transmitted it, and the target is `sum_i lambda^i * claim_i` over claim values bound by their
    // own reads, with lambda drawn from the state: the state already determines both. Every caller
    // must therefore have transmitted its root before opening against it, which is what makes the
    // fold challenges depend on the commitment.
    //
    // The prover's messages never depend on the running claim; it is tracked only to check, in tests, that the
    // rounds keep it.
    let mut claim = target;

    // Level 0: its rounds run on the weight's terms.
    // A rebuilding L0 open recomputes its rows from the stack, so that lives until then.
    let keep_stack = matches!(prover_data.codeword, Codeword::Nothing(..));
    let first_lane = prover_data.merkle_tree.row_offset();
    let mut lanes = whir_lanes::LaneRounds::new(witness, b_initial, lane_block).with_first_lane(first_lane);
    let mut rs = Vec::with_capacity(initial_k);
    for j in 0..initial_k {
        let _span = tracing::info_span!("Fold round", level = 0, round = j).entered();
        let msg = lanes.message();
        send_msg(ps, msg);
        ps.grind(config.fold_grinding_bits[0])?;
        let r = ps.sample();
        claim = RoundQuad::from_msg(msg, claim).eval(r);
        lanes.fold(r);
        rs.push(r);
    }
    let (mut p, mut w, mut stack) = lanes.finish(keep_stack);
    let mut prover_data = Some(prover_data);
    let mut wtns_prev: Option<LigeroWitness<N>> = None;

    for level in 0..=r {
        if level > 0 {
            (rs, claim) = fold_rounds(
                ps,
                &mut p,
                &mut w,
                claim,
                config.folds[level],
                level,
                config.fold_grinding_bits[level],
            )?;
        }
        let mu = p.len().ilog2() as usize;
        assert_eq!(w.len(), p.len());
        let block_len = wtns_prev.as_ref().map_or(block_len_0, |wt| wt.block_len);

        if level == r {
            let _span = tracing::info_span!("Final level").entered();
            ps.add_scalars(&p);
            ps.grind(QUERY_GRINDING_BITS)?;
            let queries = sample_queries_ordered(ps, block_len, config.queries[level]);
            let wtns = wtns_prev.as_ref().expect("the final level is not level 0");
            let (rows, opening) = wtns.open::<H>(&queries);
            ps.add_merkle_opening(opening);
            if cfg!(test) {
                for (row, &q) in rows.chunks_exact(wtns.num_interleaved).zip(&queries) {
                    let at = novel_eval(&p, F64(q as u64));
                    assert_eq!(fold_row(row.iter().copied(), &rs), at, "final row {q}");
                }
            }
            let (end, f, b) = tracing::info_span!("Tail").in_scope(|| tail_sumcheck(ps, p, w, claim));
            if cfg!(test) {
                assert_eq!(end, f * b, "the rounds keep the running claim");
            }
            return Ok(());
        }

        // Commit the folded polynomial as the next level's message.
        let k_next = config.folds[level + 1];
        assert!(mu >= k_next);
        let span = tracing::info_span!("Commit", level = level + 1).entered();
        let wtns_next: LigeroWitness<N> =
            ligero_commit_ext::<N, H>(&p, mu - k_next, k_next, config.log_inv_rates[level + 1], keep_deeper);
        drop(span);
        H::add_root(ps, &wtns_next.root());

        // Bind the next level's list before drawing this level's queries: one OOD point, then its value. The claim
        // stays pending until the level's batching challenge, which the query message draws last.
        let eq = eq_table(&ps.sample_vec(mu));
        let y = parallel::map_reduce(
            p.len().div_ceil(ROUND_CHUNK),
            || F192::ZERO,
            |t| {
                let at = t * ROUND_CHUNK..((t + 1) * ROUND_CHUNK).min(p.len());
                p[at.clone()].iter().zip(&eq[at]).map(|(&a, &b)| a * b).sum()
            },
            |a, b| a + b,
        );
        ps.add_scalar(y);

        ps.grind(QUERY_GRINDING_BITS)?;
        let queries = sample_queries_ordered(ps, block_len, config.queries[level]);
        let lambda = ps.sample();
        let weights = powers(lambda, queries.len());

        // The rows at the queries, lanes in fold order.
        let span = tracing::info_span!("Open", level).entered();
        let rows: Vec<F192> = match prover_data.take() {
            Some(prover_data) => {
                let l0_tree = &prover_data.merkle_tree;
                // The tree keeps no leaves: the rows of whole leaf groups are read back and rehashed.
                let group = l0_tree.group_positions(&queries);
                let group_rows = prover_data.rows(&stack, &group);
                // The lanes the commitment leaves out are zero.
                let mut rows = Vec::with_capacity(queries.len() * num_interleaved_0);
                for &q in &queries {
                    let leaf = l0_tree.leaf(&group, &group_rows, q);
                    assert!(
                        (n_lanes..=num_interleaved_0 - first_lane).contains(&leaf.len()),
                        "a leaf holds the witness's lanes"
                    );
                    let zeros = |n| std::iter::repeat_n(F192::ZERO, n);
                    let after = num_interleaved_0 - first_lane - leaf.len();
                    rows.extend(
                        zeros(first_lane)
                            .chain(leaf.iter().map(|&k| F192::from(k)))
                            .chain(zeros(after)),
                    );
                }
                let opening =
                    tracing::info_span!("Merkle open").in_scope(|| l0_tree.open::<H>(&queries, &group, &group_rows));
                ps.add_merkle_opening(opening);
                // Nothing reads the L0 codeword, its stack or its tree again.
                drop((prover_data, std::mem::take(&mut stack)));
                rows
            }
            None => {
                let (rows, opening) = wtns_prev.as_ref().expect("a committed level").open::<H>(&queries);
                ps.add_merkle_opening(opening);
                rows
            }
        };
        drop(span);

        // Each query claims the folded polynomial at its point, its row folded by the level's challenges.
        let span = tracing::info_span!("Induce", level).entered();
        let values: Vec<F192> = rows
            .chunks_exact(1 << rs.len())
            .zip(&queries)
            .map(|(row, &q)| {
                let value = fold_row(row.iter().copied(), &rs);
                if cfg!(test) {
                    let at = novel_eval(&p, F64(q as u64));
                    assert_eq!(value, at, "level {level}, row {q}");
                }
                value
            })
            .collect();
        let enforced = values.iter().zip(&weights).map(|(&v, &wt)| v * wt).sum();
        let basis = induce_basis_auto(mu, block_len.ilog2() as usize - mu, &queries, &weights);
        drop(span);
        let pending = [(eq, y), (basis, enforced)];
        tracing::info_span!("Glue", level).in_scope(|| glue(&mut w, &mut claim, pending, lambda));
        if cfg!(test) {
            assert_eq!(
                claim,
                p.iter().zip(&w).map(|(&a, &b)| a * b).sum(),
                "level {level} keeps the claim"
            );
        }

        wtns_prev = Some(wtns_next);
    }
    unreachable!("the final level returns")
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::stack_open::{RingSwitchOpen, StackClaim, open_batch_mixed_whir_stacked};
    use crate::stack_open::{open_oracle, open_point, project_claims};
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use verifier::MIN_LOG_INV_RATE;

    /// At log_n = 18 the production profile's L0 has log_msg_cols = 12 and
    /// enough queries to trip the sparse transposed-NTT dispatch; the smaller
    /// shape stays on the dense path (cols < 12).
    #[test]
    fn induce_dispatch_follows_the_shape() {
        let pc = verifier::derive_config(18, MIN_LOG_INV_RATE).unwrap();
        assert!(
            induce_use_ntt_heuristic(18 - pc.folds[0], pc.log_inv_rates[0], pc.queries[0]),
            "shape must select the sparse transposed-NTT induce at L0"
        );
        let pc16 = verifier::derive_config(16, MIN_LOG_INV_RATE).unwrap();
        assert!(!induce_use_ntt_heuristic(
            16 - pc16.folds[0],
            pc16.log_inv_rates[0],
            pc16.queries[0]
        ));
    }

    /// A commitment of one lane, of a few and of all of them opens to claims that reach past its lanes. The prover's
    /// own checks run on the way: every query's folded row is the folded polynomial's value there, and every level
    /// keeps the running claim.
    #[test]
    fn commits_of_few_lanes_open() {
        for (log_n, lanes) in [(16usize, &[1usize, 5, 64][..]), (18, &[5, 64][..])] {
            let pc = verifier::derive_config(log_n, MIN_LOG_INV_RATE).unwrap();
            let lane_block = 1usize << (log_n - pc.folds[0]);
            for &n_lanes in lanes {
                let mut rng = StdRng::seed_from_u64(0x5AFE + n_lanes as u64);
                let used = n_lanes * lane_block;
                let mut witness: Vec<F64> = (0..1usize << log_n).map(|_| rng.random()).collect();
                witness[used..].fill(F64::ZERO);
                // The first and the last committed lane, and the whole stack, whose weight reaches past them.
                let lane_vars = log_n - pc.folds[0];
                let claims: Vec<_> = [(0, lane_vars), (used - lane_block, lane_vars), (0, log_n)]
                    .into_iter()
                    .map(|(offset, vars)| {
                        let low_point: Vec<F192> = (0..vars).map(|_| rng.random()).collect();
                        let value = inner_product_base_ext(
                            &witness[offset..offset + (1 << vars)],
                            &primitives::multilinear::eq_table(&low_point),
                        );
                        StackClaim::Point {
                            offset,
                            low_point,
                            value,
                        }
                    })
                    .collect();
                let ring = RingSwitchOpen {
                    offset: 0,
                    claims: Vec::new(),
                };

                let message = &witness[..used];
                let (_, pd) = commit(message, log_n, pc.log_inv_rates[0]);
                let mut ps = fiat_shamir_prover::ProverState::from_label(b"whir-test");
                open_batch_mixed_whir_stacked(&mut ps, message.to_vec(), pd, &pc, &claims, &ring).unwrap();
            }
        }
    }

    /// An opening that rebuilds the L0 rows from the stack, as above [`KEEP_CODEWORD_MAX_BYTES`], gives the proof of
    /// one that kept the codeword, at every rate, with padding lanes. At `log_n` 19 the plan rebuilds whatever the
    /// pool's size.
    #[test]
    fn rebuilt_rows_give_the_kept_codewords_proof() {
        if !primitives::REBUILD_OVER_STORE {
            return; // The commit keeps the whole codeword.
        }
        let (log_n, n_lanes) = (19, 43);
        for log_inv_rate in MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE {
            let pc = verifier::derive_config(log_n, log_inv_rate).unwrap();
            let mut rng = StdRng::seed_from_u64(0xC0DE + log_inv_rate as u64);
            let used = n_lanes << (log_n - pc.folds[0]);
            let witness: Vec<F64> = (0..used).map(|_| rng.random()).collect();
            let low_point: Vec<F192> = (0..log_n).map(|_| rng.random()).collect();
            let mut stack = witness.clone();
            stack.resize(1 << log_n, F64::ZERO);
            let value = inner_product_base_ext(&stack, &primitives::multilinear::eq_table(&low_point));
            let claims = [StackClaim::Point {
                offset: 0,
                low_point,
                value,
            }];
            let ring = RingSwitchOpen {
                offset: 0,
                claims: Vec::new(),
            };
            let prove = |max_keep| {
                let pd: ProverData = commit_keeping(&witness, log_n, pc.log_inv_rates[0], max_keep);
                let root = pd.root();
                assert_eq!(matches!(pd.codeword, Codeword::Nothing(..)), max_keep == 0);
                let mut ps = fiat_shamir_prover::ProverState::from_label(b"whir-test");
                open_batch_mixed_whir_stacked(&mut ps, witness.clone(), pd, &pc, &claims, &ring).unwrap();
                (root, ps.into_proof())
            };
            assert_eq!(prove(0), prove(usize::MAX), "log_inv_rate = {log_inv_rate}");
        }
    }

    /// The shape of lane `l` of `lanes` in `layout`: all dense, every kind in turn, the first half zero, all zero, or
    /// dense but for a few zero and sparse lanes.
    fn shape_of(layout: usize, l: usize, lanes: usize, log_rows: usize) -> LaneShape {
        let run = |log_period: u32, offset: usize, len: usize| LaneShape::Sparse {
            log_period,
            offset,
            len,
        };
        let p = (log_rows as u32).min(9);
        match layout {
            0 => LaneShape::Dense,
            1 => [
                LaneShape::Dense,
                LaneShape::Zero,
                run(3, l % 8, 1),
                run(p, 37 * l % (1 << p), 2 + l % 7),
            ][l % 4],
            2 if l < lanes / 2 => LaneShape::Zero,
            2 => [run(1, 0, 1), LaneShape::Dense, run(p, l, 3)][l % 3],
            3 => LaneShape::Zero,
            _ => match l % 16 {
                1 => LaneShape::Zero,
                2 => run(5, l / 16, 1),
                3 => run(6, 60, 9),
                4 => run(log_rows as u32, 3 << (log_rows - 2), 1500),
                _ => LaneShape::Dense,
            },
        }
    }

    /// The shapes of `n_lanes` lanes in `layout`, random lanes that have them, and the `2^log_n`-word table that holds
    /// them from lane `first` on.
    fn table_of(
        rng: &mut StdRng,
        (log_n, first, n_lanes, layout): (usize, usize, usize, usize),
    ) -> (Vec<LaneShape>, Vec<F64>, Vec<F64>) {
        let log_rows = log_n - INITIAL_FOLDING_FACTOR;
        let shapes: Vec<LaneShape> = (0..n_lanes).map(|l| shape_of(layout, l, n_lanes, log_rows)).collect();
        let message: Vec<F64> = (0..n_lanes << log_rows)
            .map(|i| {
                let allowed = shapes[i >> log_rows].allows(i % (1 << log_rows));
                if allowed { rng.random() } else { F64::ZERO }
            })
            .collect();
        let mut table = vec![F64::ZERO; first << log_rows];
        table.extend_from_slice(&message);
        table.resize(1 << log_n, F64::ZERO);
        (shapes, message, table)
    }

    /// leanVM's tree, as `verifier`'s private `KeccakTree` is.
    struct Keccak;

    impl verifier::Tree for Keccak {
        type Root = verifier::Digest;

        fn next_root(&mut self, transcript: &mut verifier::Transcript) -> Result<Self::Root, verifier::VerifierError> {
            transcript.next_digest()
        }

        fn open(
            &mut self,
            transcript: &mut verifier::Transcript,
            root: Self::Root,
            height: usize,
            queries: &[u64],
            leaf_words: usize,
        ) -> Result<Vec<Vec<verifier::K>>, verifier::VerifierError> {
            transcript.merkle(root, height, queries, leaf_words)
        }
    }

    /// Whether the verifier accepts `proof`, from a prover state of the label `whir-test`, as an opening to `value` at
    /// `point` of the commitment of `root` whose leaves hold `lanes` lanes.
    fn accepts(config: &WhirConfig, lanes: usize, root: [u8; 32], point: &[F192], value: F192, proof: &[u8]) -> bool {
        let iv = verifier::Digest(primitives::hash::hash(b"whir-test"));
        let mut transcript = verifier::Transcript::new(proof, iv, verifier::Digest([0; 32]), true);
        let point: Vec<verifier::E> = point.iter().map(|&x| x.into()).collect();
        let weight = |x: &[verifier::E]| verifier::eq_eval(&point, x);
        let root = verifier::Digest(root);
        verifier::verify_whir(&mut transcript, &mut Keccak, config, lanes, value.into(), root, &weight).is_ok()
            && transcript.finish().is_ok()
    }

    /// [`commit_oracle_with`] of a table's lanes from a first lane on has the root of [`commit`] of the whole table,
    /// and an opening of those lanes gives the proof of [`open_point`] on the whole table, which the verifier accepts
    /// with leaves of every lane: at each rate, told the lanes' shapes or not, keeping a codeword or not, in parts or
    /// not, opened by [`open_point`], by [`open_oracle`] on lent words, or lent and opened twice, once with deeper
    /// levels that keep no codeword and the claim's projection known. At `log_n` 19 the plan of 34 or more dense lanes
    /// rebuilds at each rate whatever the pool's size, and on a pool of 32 threads or more level 1 keeps only its
    /// message. In the medium and low memory modes, set for the commit alone, a commitment asked to keep its codeword
    /// keeps none where the opening can rebuild the rows, and [`commit`] of the table up to its last committed lane
    /// gives the root and the proof of the full mode, which the verifier accepts with leaves of that many lanes. Each
    /// mode gives the same proofs, so the tests that run meanwhile check the same values.
    ///
    /// At rates 3 and 4, a pool of 16 threads or fewer puts every layer of an encode from `2^16` words in the deep pass.
    /// At `2^13` words each pool does that at each rate, so the commit with options meets that plan on each pool.
    #[test]
    fn lanes_in_full_leaves_give_the_dense_root_and_proof() {
        let mut rng = StdRng::seed_from_u64(0x1EAD);
        let rates = MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE;
        let mut split_rebuilt = [0; verifier::MAX_LOG_INV_RATE + 1];
        let (mut mode_rebuilt, mut opened) = (split_rebuilt, 0);
        let cases = [
            (16, 0, 1, 3),
            (16, 0, 43, 1),
            (16, 3, 5, 1),
            (16, 17, 17, 2),
            (16, 20, 44, 2),
            (16, 34, 30, 3),
            (16, 51, 13, 0),
            (16, 63, 1, 1),
            (17, 0, 64, 1),
            (17, 20, 44, 4),
            (19, 0, 43, 4),
            (19, 20, 44, 4),
            (19, 5, 30, 2),
        ];
        let runs = rates.clone().flat_map(|rate| cases.map(|case| (rate, case)));
        for (log_inv_rate, case) in runs {
            let (log_n, first, n_lanes, layout) = case;
            let pc = verifier::derive_config(log_n, log_inv_rate).unwrap();
            let log_rows = log_n - INITIAL_FOLDING_FACTOR;
            let (shapes, message, table) = table_of(&mut rng, case);
            let low_point: Vec<F192> = (0..log_n).map(|_| rng.random()).collect();
            let value = inner_product_base_ext(&table, &eq_table(&low_point));
            let lane_weights = eq_table(&low_point[log_rows..]);
            let claim = StackClaim::Point {
                offset: 0,
                low_point: low_point.clone(),
                value,
            };
            let context = format!("log_n = {log_n}, log_inv_rate = {log_inv_rate}, layout = {layout}, lanes {first}..");

            // leanVM's own commitment of the table up to its last committed lane, its leaf that many lanes.
            let used = &table[..(first + n_lanes) << log_rows];
            let commit_used = |memory| {
                set_memory(memory);
                let (_, data) = commit(used, log_n, log_inv_rate);
                set_memory(Memory::Full);
                let root = data.root();
                let mut ps = ProverState::from_label(b"whir-test");
                open_point(&mut ps, &pc, data, used.to_vec(), claim.clone()).unwrap();
                (root, ps.into_proof())
            };
            let full = commit_used(Memory::Full);
            assert!(
                accepts(&pc, first + n_lanes, full.0, &low_point, value, &full.1),
                "{context}"
            );
            for memory in [Memory::Medium, Memory::Low] {
                assert!(commit_used(memory) == full, "{context}, {memory:?}");
            }

            let (_, dense) = commit(&table, log_n, log_inv_rate);
            let root = dense.root();
            let mut ps = ProverState::from_label(b"whir-test");
            open_point(&mut ps, &pc, dense, table, claim.clone()).unwrap();
            let proof = ps.into_proof();
            let lanes = 1 << INITIAL_FOLDING_FACTOR;
            assert!(accepts(&pc, lanes, root, &low_point, value, &proof), "{context}");
            assert!(
                !accepts(&pc, lanes, root, &low_point, value + F192::ONE, &proof),
                "{context}, another value"
            );

            for (told, keep_codeword, parts, memory) in [
                (false, true, 1, Memory::Full),
                (true, true, 1, Memory::Full),
                (true, false, 1, Memory::Full),
                (false, false, 2, Memory::Full),
                (true, false, 4, Memory::Full),
                (true, true, 1, Memory::Medium),
                (false, true, 1, Memory::Low),
            ]
            .into_iter()
            {
                let options = CommitOptions {
                    shapes: if told { &shapes } else { &[] },
                    first_lane: first,
                    keep_codeword,
                    parts,
                };
                let context = format!("{context}, {options:?}, {memory:?}");
                set_memory(memory);
                let data: ProverData = commit_oracle_with(&message, log_n, log_inv_rate, &options);
                set_memory(Memory::Full);
                assert_eq!(data.root(), root, "{context}");
                let rebuilt = matches!(data.codeword, Codeword::Nothing(..));
                split_rebuilt[log_inv_rate] += usize::from(data.split.is_some() && rebuilt);
                mode_rebuilt[log_inv_rate] += usize::from(memory != Memory::Full && rebuilt);
                let mut ps = ProverState::from_label(b"whir-test");
                let (claim, lent) = (claim.clone(), &message[..]);
                match opened % 4 {
                    0 => open_point(&mut ps, &pc, data, message.clone(), claim).unwrap(),
                    1 => open_oracle(&mut ps, &pc, data, lent, claim, None, None).unwrap(),
                    way => {
                        // A lent commitment opens again: twice, with deeper levels that keep their codewords or not,
                        // the first time with the claim's projection known. The lanes' projections weighted by the
                        // point's lane coordinates give the claim's value.
                        let claims = std::slice::from_ref(&claim);
                        let projection = project_claims(lent, data.shapes(), &pc, claims).remove(0);
                        let lanes = lane_weights[first..].iter().zip(&projection);
                        assert_eq!(lanes.map(|(&l, &p)| l * p).sum::<F192>(), value, "{context}, value");
                        let known = Some(&projection[..]);
                        open_oracle(&mut ps, &pc, &data, lent, claim.clone(), known, Some(0)).unwrap();
                        assert_eq!(ps.into_proof(), proof, "{context}, keeping none");
                        ps = ProverState::from_label(b"whir-test");
                        let keep_deeper = [None, Some(1 << 26)][way - 2];
                        open_oracle(&mut ps, &pc, data, lent, claim, None, keep_deeper).unwrap();
                    }
                }
                opened += 1;
                assert_eq!(ps.into_proof(), proof, "{context}");
            }
        }
        for rate in rates.clone() {
            let rebuilt = split_rebuilt[rate] > 0 && mode_rebuilt[rate] > 0;
            assert!(rebuilt, "rate {rate}: split lanes and the low modes rebuild the rows");
        }

        let (log_n, first) = (13, 20);
        let (shapes, message, table) = table_of(&mut rng, (log_n, first, 44, 1));
        for log_inv_rate in rates {
            let root = commit(&table, log_n, log_inv_rate).1.root();
            for (told, parts) in [(false, 1), (true, 4)] {
                let options = CommitOptions {
                    shapes: if told { &shapes } else { &[] },
                    first_lane: first,
                    keep_codeword: false,
                    parts,
                };
                let data: ProverData = commit_oracle_with(&message, log_n, log_inv_rate, &options);
                let context = format!("log_inv_rate = {log_inv_rate}, {options:?}");
                assert_eq!(data.root(), root, "{context}");
                assert!(
                    matches!(data.codeword, Codeword::BeforeDeep(..)),
                    "{context}: every layer in the deep pass"
                );
            }
        }
    }

    /// A lane that does not have the shape the commit is told fails a debug assertion.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "every lane has its shape")]
    fn a_wrong_lane_shape_fails() {
        let mut witness = vec![F64::ZERO; 2 << 10];
        witness[(1 << 10) + 1] = F64::ONE;
        let shapes = [
            LaneShape::Dense,
            LaneShape::Sparse {
                log_period: 1,
                offset: 0,
                len: 1,
            },
        ];
        let options = CommitOptions {
            shapes: &shapes,
            ..CommitOptions::default()
        };
        let _: ProverData = commit_oracle_with(&witness, 16, 1, &options);
    }

    /// The sparse transposed-NTT induce must be byte-identical to the dense
    /// LCH-expansion induce. Covers a domain
    /// of a single window (`log_msg_cols` of 10 or less), and the ones of 2 to 6
    /// layers above the windows of the second pass (`log_msg_cols` 12 to 16).
    #[test]
    fn induce_via_ntt_matches_dense() {
        let mut rng = StdRng::seed_from_u64(9);
        for (log_msg_cols, log_inv_rate, n_queries) in [
            (12usize, 1usize, 130usize),
            (12, 2, 130),
            (6, 2, 40),
            (7, 3, 40),
            (14, 2, 130),
            (13, 3, 100),
            (16, 1, 130),
        ] {
            let block_len = 1usize << (log_msg_cols + log_inv_rate);
            // Distinct sorted query positions.
            let mut qs: Vec<usize> = Vec::new();
            let mut seen = std::collections::HashSet::new();
            while qs.len() < n_queries {
                let q = rng.random_range(0..block_len);
                if seen.insert(q) {
                    qs.push(q);
                }
            }
            qs.sort_unstable();
            let weights = powers(rng.random(), n_queries);
            let dense = induce_basis(log_msg_cols, &eval_sk_at_vks(log_msg_cols), &qs, &weights);
            let via_ntt = induce_basis_via_ntt(log_msg_cols, log_inv_rate, &qs, &weights);
            assert_eq!(dense, via_ntt, "basis_poly mismatch at log_msg_cols = {log_msg_cols}");
        }
    }

    /// After a level's folds, the folded polynomial at a domain point is the opened codeword row there folded by the
    /// level's challenges.
    #[test]
    fn folded_polynomial_matches_the_folded_codeword_rows() {
        let mut rng = StdRng::seed_from_u64(0xC0DE);
        for (k, mu, log_inv_rate) in [(1usize, 4usize, 1usize), (2, 6, 2), (4, 8, 1), (4, 10, 3)] {
            let f: Vec<F192> = (0..1 << (mu + k)).map(|_| rng.random()).collect();
            let wtns = ligero_commit_ext::<OUT_LEN, Keccak256>(&f, mu, k, log_inv_rate, None);
            let rs: Vec<F192> = (0..k).map(|_| rng.random()).collect();
            let p = rs.iter().fold(f, |p, &r| fold_ref(&p, r));
            let queries: Vec<usize> = (0..20).map(|_| rng.random_range(0..wtns.block_len)).collect();
            let (rows, _) = wtns.open::<Keccak256>(&queries);
            for (row, &q) in rows.chunks_exact(1 << k).zip(&queries) {
                let at = novel_eval(&p, F64(q as u64));
                assert_eq!(fold_row(row.iter().copied(), &rs), at, "k {k}, mu {mu}, position {q}");
            }
        }
    }

    /// Scalar `(u_0, u_2)` over adjacent pairs; a trailing odd element is ignored.
    pub(crate) fn msg_ref(f: &[F192], b: &[F192]) -> SumcheckMessage {
        let (mut u_0, mut u_2) = (F192::ZERO, F192::ZERO);
        for (p, q) in f.as_chunks::<2>().0.iter().zip(b.as_chunks::<2>().0.iter()) {
            u_0 += p[0] * q[0];
            u_2 += (p[0] + p[1]) * (q[0] + q[1]);
        }
        SumcheckMessage { u_0, u_2 }
    }

    /// Scalar fold of the adjacent pairs at `r`.
    pub(crate) fn fold_ref(x: &[F192], r: F192) -> Vec<F192> {
        x.as_chunks::<2>().0.iter().map(|&[a, b]| interp(a, b, r)).collect()
    }

    /// The adjacent-pair round kernels agree with scalar references, at the sizes the rounds run.
    #[test]
    fn adjacent_round_kernels_match_scalar() {
        let mut rng = StdRng::seed_from_u64(0xADD);
        let r = rng.random();
        for log in [1usize, 2, 3, 4, 5, 6, 8, 12, 13, 14] {
            let n = 1usize << log;
            let f: Vec<F192> = (0..n).map(|_| rng.random()).collect();
            let b: Vec<F192> = (0..n).map(|_| rng.random()).collect();
            assert_eq!(round_msg_lsb(&f, &b), msg_ref(&f, &b), "round_msg_lsb, n={n}");

            let (nb_ref, nf_ref) = (fold_ref(&b, r), fold_ref(&f, r));
            let (nf, nb, msg) = fold_and_msg_lsb(&f, &b, r);
            assert_eq!(
                (&nf, &nb, msg),
                (&nf_ref, &nb_ref, msg_ref(&nf_ref, &nb_ref)),
                "fold, n={n}"
            );
        }
    }

    /// `add_scaled` is `acc += s * v` at every length, remainders included.
    #[test]
    fn add_scaled_matches_scalar() {
        let mut rng = StdRng::seed_from_u64(0x5CA1E);
        let s = rng.random();
        for n in [1usize, 2, 7, 8, 9, 16, 18, 64, 4099] {
            let acc: Vec<F192> = (0..n).map(|_| rng.random()).collect();
            let v: Vec<F192> = (0..n).map(|_| rng.random()).collect();
            let mut got = acc.clone();
            add_scaled(&mut got, &v, s);
            let want: Vec<F192> = acc.iter().zip(&v).map(|(&a, &v)| a + s * v).collect();
            assert_eq!(got, want, "n={n}");
        }
    }
}
