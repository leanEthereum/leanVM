//! Tests of the additive NTT: its encodes and the reads of the rows they kept.

use std::sync::atomic::{AtomicUsize, Ordering};

use primitives::field::F64;
use primitives::log2_strict_usize;
use rand::{Rng, SeedableRng, rngs::StdRng};

use super::encode::{Codeword, Keep};
use super::source::{LaneShape, Source};
use super::stage::transpose_lane_major;
use super::twiddles::AdditiveNttF64;
use super::window::Window;

/// Test oracle: fill every replica with a copy of a message held elsewhere.
fn replicate_rows(data: &mut [F64], msg: &[F64]) {
    for replica in data.chunks_mut(msg.len()) {
        replica.copy_from_slice(msg);
    }
}

/// A row sink that copies each handed-over block into `dst` at its row, without locking.
/// Every row is handed over exactly once, so the blocks written from pool tasks are disjoint.
fn sink_into(dst: &mut [F64], row_words: usize) -> impl Fn(usize, &[F64]) + Sync + '_ {
    let len = dst.len();
    let base = parallel::SendPtr(dst.as_mut_ptr());
    move |row, rows| {
        assert!((row * row_words).checked_add(rows.len()).is_some_and(|end| end <= len));
        // SAFETY: in bounds, and the sink contract hands each row over once, so no
        // other task writes this range. `dst` is borrowed for as long as the sink lives.
        unsafe { base.slice(row * row_words, rows.len()) }.copy_from_slice(rows);
    }
}

/// Scalar reference: one butterfly at a time over `num_ntts` interleaved lanes.
fn forward_scalar_from_layer(ntt: &AdditiveNttF64, data: &mut [F64], num_ntts: usize, start_layer: usize) {
    let n_total = data.len();
    let log_d = log2_strict_usize(n_total / num_ntts);

    for layer in start_layer..log_d {
        let num_blocks = 1usize << layer;
        let block_size = 1usize << (log_d - layer);
        let block_size_half = block_size >> 1;
        let block_elems = block_size * num_ntts;
        for block in 0..num_blocks {
            let twiddle = ntt.twiddle(layer, block);
            let block_start = block * block_elems;
            for row in 0..block_size_half {
                let off_top = block_start + row * num_ntts;
                let off_bot = off_top + block_size_half * num_ntts;
                for lane in 0..num_ntts {
                    let v = data[off_bot + lane];
                    let new_u = data[off_top + lane] + v * twiddle;
                    data[off_top + lane] = new_u;
                    data[off_bot + lane] = v + new_u;
                }
            }
        }
    }
}

/// Check forward∘inverse = id and scalar == parallel.
#[test]
fn inverse_roundtrip_and_variants_agree() {
    let mut rng = StdRng::seed_from_u64(1);
    for log_d in [1usize, 3, 6, 10] {
        let ntt = AdditiveNttF64::standard(log_d);
        let n = 1usize << log_d;
        let orig: Vec<F64> = (0..n).map(|_| rng.random()).collect();

        let mut a = orig.clone();
        forward_scalar_from_layer(&ntt, &mut a, 1, 0);
        let mut c = orig.clone();
        ntt.transform(&mut Window::new(&mut c, 1, 0), 0, Source::Replicas, None, false);
        assert_eq!(a, c, "parallel == scalar at log_d={log_d}");

        ntt.inverse_transform(&mut a, 1);
        assert_eq!(a, orig, "inverse roundtrip at log_d={log_d}");

        // Two interleaved lanes, through the serial forward transform and back.
        let lanes: Vec<F64> = (0..2 * n).map(|_| rng.random()).collect();
        let (mut serial, mut parallel) = (lanes.clone(), lanes.clone());
        ntt.forward_transform(&mut serial, 2);
        forward_scalar_from_layer(&ntt, &mut parallel, 2, 0);
        assert_eq!(serial, parallel, "forward == scalar, two lanes, at log_d={log_d}");
        ntt.inverse_transform(&mut serial, 2);
        assert_eq!(serial, lanes, "two-lane roundtrip at log_d={log_d}");
    }
}

#[test]
fn interleaved_parallel_matches_scalar() {
    // Invariant: the parallel transform equals the scalar reference, word for word.
    //
    // Each shape forces one plan of the driver, under the budgets used off Apple silicon:
    //
    //     (log_d, lanes, start)   plan
    //     (7, 3, 0)               deep pass only, a single sub-block
    //     (7, 17 or 24, 0)        the same, with a vector tail or whole vectors
    //     (12, 8, 0 or 1)         one gathered pass, then deep sub-blocks
    //     (14, 64, 0 or 1)        one gathered pass, then deep sub-blocks
    //     (10, 2048, 0)           wide rows shrink the cache budgets: one gathered pass
    //     (12, 2048, 1)           two gathered passes, with streaming stores
    //     (18, 48, 1)             one gathered pass whose groups drain a line at a time
    //     (20, 9, 1)              streaming stores, rows that are not whole cache lines
    //
    // A non-zero start is the commit path, which enters at the rate layer.
    let mut rng = StdRng::seed_from_u64(0xC0FFEE);
    for (log_d, lanes, start_layer) in [
        (7usize, 3usize, 0usize),
        (7, 17, 0),
        (7, 24, 0),
        (12, 8, 0),
        (12, 8, 1),
        (14, 64, 0),
        (14, 64, 1),
        (10, 2048, 0),
        (12, 2048, 1),
        (18, 48, 1),
        (20, 9, 1),
    ] {
        let ntt = AdditiveNttF64::standard(log_d);
        let original: Vec<F64> = (0..lanes << log_d).map(|_| rng.random()).collect();

        // Reference: one butterfly at a time.
        let mut want = original.clone();
        forward_scalar_from_layer(&ntt, &mut want, lanes, start_layer);
        // Under test: the pass-planning driver.
        let mut got = original;
        let mut win = Window::new(&mut got, lanes, 0);
        ntt.transform(&mut win, start_layer, Source::Replicas, None, false);

        assert_eq!(got, want, "log_d={log_d}, lanes={lanes}, start_layer={start_layer}");
    }
}

#[test]
fn fused_encode_matches_replicate_then_transform() {
    // Invariant: encoding in place equals replicating the message, then transforming.
    //
    // The in-place encode never materializes the replicas up front.
    // Its message is the buffer's own first replica, which the plan must overwrite last.
    // The plans are those of the budgets used off Apple silicon.
    //
    //     (log_d, lanes, rate)   plan
    //     (9, 8, 1)              replicate first, then deep pass only
    //     (12, 64, 2)            one gathered pass reading the first replica
    //     (14, 8, 1)             one gathered pass reading the first replica
    //     (14, 64, 2)            one gathered pass reading the first replica
    //     (12, 2048, 1)          two gathered passes, with streaming stores
    //     (18, 48, 2)            one gathered pass reading the first replica, groups draining a line at a time
    //     (20, 9, 2)             the same with rows that are not whole cache lines
    //     (4, 8, 4)              rate = log_d: no layer left, rows handed over at the end
    //
    // The handed-over rows must tile the codeword once, each block already final.
    let mut rng = StdRng::seed_from_u64(0xE0C0DE);
    for (log_d, lanes, log_inv_rate) in [
        (9usize, 8usize, 1usize),
        (12, 64, 2),
        (14, 8, 1),
        (14, 64, 2),
        (12, 2048, 1),
        (18, 48, 2),
        (20, 9, 2),
        (4, 8, 4),
    ] {
        let ntt = AdditiveNttF64::standard(log_d);
        let msg_len = (lanes << log_d) >> log_inv_rate;
        let msg: Vec<F64> = (0..msg_len).map(|_| rng.random()).collect();

        // Reference: 2^rate explicit copies, then the scalar transform from the rate layer.
        let mut want = vec![F64::ZERO; msg_len << log_inv_rate];
        replicate_rows(&mut want, &msg);
        forward_scalar_from_layer(&ntt, &mut want, lanes, log_inv_rate);

        // Under test: only the first replica holds the message, the rest is zero.
        let mut got = vec![F64::ZERO; msg_len << log_inv_rate];
        got[..msg_len].copy_from_slice(&msg);
        ntt.encode_interleaved_in_place(&mut got, lanes, log_inv_rate);
        assert_eq!(got, want, "log_d={log_d}, lanes={lanes}, rate={log_inv_rate}");

        // Under test: a separate message, with the rows handed to a sink.
        let mut handed = vec![F64::ZERO; got.len()];
        let hits: Vec<AtomicUsize> = (0..1usize << log_d).map(|_| AtomicUsize::new(0)).collect();
        let write = sink_into(&mut handed, lanes);
        let codeword = ntt.encode_interleaved_with(&msg, lanes, log_inv_rate, false, &|row, rows| {
            for hit in &hits[row..row + rows.len() / lanes] {
                hit.fetch_add(1, Ordering::Relaxed);
            }
            write(row, rows)
        });
        drop(write);
        let Codeword::Whole(sep, _) = codeword else {
            panic!("an encode not asked to defer keeps its codeword whole")
        };
        assert_eq!(
            sep, want,
            "separate message, log_d={log_d}, lanes={lanes}, rate={log_inv_rate}"
        );
        // Every row handed over exactly once, so the blocks tile the rows, and each is final.
        assert!(
            hits.iter().all(|h| h.load(Ordering::Relaxed) == 1),
            "blocks tile the rows, log_d={log_d}"
        );
        assert_eq!(handed, want, "a handed-over block is final, log_d={log_d}");
    }
}

/// Every lane of the codeword must be exactly the single-lane RS codeword of
/// that lane's contiguous message block, which is what makes a commitment over
/// `n_lanes` lanes equal to the `2^INITIAL_FOLDING_FACTOR`-lane one with a zero tail.
/// The shapes cover the transposing fused first pass, its fallback, and lane
/// counts that are not powers of two (the padding-free commit's whole point).
#[test]
fn lane_major_msg_encode_matches_per_lane_reference() {
    let mut rng = StdRng::seed_from_u64(0x1A2E);
    for (log_rows, log_inv_rate, n_lanes) in [
        (2usize, 1usize, 3usize),
        (3, 1, 1),
        (5, 2, 7),
        (9, 1, 5),
        (12, 2, 37),
        (14, 1, 64),
    ] {
        let log_d = log_rows + log_inv_rate;
        let ntt = AdditiveNttF64::standard(log_d);
        let rows = 1usize << log_rows;
        let msg: Vec<F64> = (0..rows * n_lanes).map(|_| rng.random()).collect();

        let row_words = n_lanes.next_multiple_of(8);
        // SAFETY: the transpose writes every word.
        let mut got = unsafe {
            primitives::filled_vec(row_words << log_rows, |out| {
                transpose_lane_major(out, &msg, n_lanes, row_words, log_rows)
            })
        };
        got.resize((row_words << log_rows) << log_inv_rate, F64::ZERO);
        ntt.encode_interleaved_in_place(&mut got, row_words, log_inv_rate);

        let block_len = 1usize << log_d;
        for lane in 0..row_words {
            // The leading lanes are zero padding, the rest encode message block `row_words - 1 - lane`.
            let mut want = vec![F64::ZERO; block_len];
            if lane >= row_words - n_lanes {
                let block = row_words - 1 - lane;
                replicate_rows(&mut want, &msg[block * rows..(block + 1) * rows]);
                let mut win = Window::new(&mut want, 1, 0);
                ntt.transform(&mut win, log_inv_rate, Source::Replicas, None, false);
            }
            for pos in 0..block_len {
                assert_eq!(
                    got[pos * row_words + lane],
                    want[pos],
                    "lane {lane} pos {pos} at log_rows={log_rows}, rate={log_inv_rate}, n_lanes={n_lanes}"
                );
            }
        }
    }
}

/// The lane-major encode reads the message in its first gathered pass, so it must equal the
/// transpose into block 0 followed by the in-place encode: rows handed over and rows opened.
/// The shapes cover a fused first pass (with and without padding lanes, at both rates),
/// a deep-only plan, and a domain too small for any gathered pass.
#[test]
fn lane_major_encode_matches_transpose_then_in_place() {
    let mut rng = StdRng::seed_from_u64(0x7A5E);
    for (log_rows, log_inv_rate, n_lanes) in [
        (13usize, 2usize, 47usize),
        (14, 1, 40),
        (13, 1, 17),
        (12, 2, 64),
        (5, 2, 7),
    ] {
        let log_d = log_rows + log_inv_rate;
        let ntt = AdditiveNttF64::standard(log_d);
        let msg: Vec<F64> = (0..n_lanes << log_rows).map(|_| rng.random()).collect();
        let row_words = n_lanes.next_multiple_of(8);
        // SAFETY: the transpose writes every word.
        let mut want = unsafe {
            primitives::filled_vec(row_words << log_rows, |out| {
                transpose_lane_major(out, &msg, n_lanes, row_words, log_rows)
            })
        };
        want.resize((row_words << log_rows) << log_inv_rate, F64::ZERO);
        ntt.encode_interleaved_in_place(&mut want, row_words, log_inv_rate);

        for keep in [Keep::Whole, Keep::BeforeDeep, Keep::Nothing] {
            let mut handed = vec![F64::ZERO; want.len()];
            let on_rows = sink_into(&mut handed, row_words);
            let codeword = ntt.encode_lane_major(&msg, n_lanes, &[], row_words, log_inv_rate, keep, &on_rows);
            drop(on_rows);
            let keep_nothing = keep == Keep::Nothing;
            let context =
                format!("log_rows={log_rows}, rate={log_inv_rate}, n_lanes={n_lanes}, keep_nothing={keep_nothing}");
            assert_eq!(handed, want, "handed-over rows, {context}");
            let mut positions: Vec<usize> = (0..40).map(|_| rng.random_range(0..1 << log_d)).collect();
            positions.sort_unstable();
            if let Codeword::Whole(words, _) = &codeword {
                assert_eq!(*words, want, "codeword, {context}");
            }
            let rows = ntt.rows(&codeword, &msg, &positions);
            for (&q, row) in positions.iter().zip(rows.chunks_exact(row_words)) {
                assert_eq!(row[..], want[q * row_words..][..row_words], "row {q}, {context}");
            }
        }
    }
}

/// Lanes of random shapes, each zero where its shape says: zero lanes, sparse lanes of every period and offset, dense
/// lanes, in runs of eight that share a shape and alone.
fn shaped_lanes(rng: &mut StdRng, n_lanes: usize, log_rows: usize) -> (Vec<LaneShape>, Vec<F64>) {
    let random_shape = |rng: &mut StdRng| match rng.random_range(0..4) {
        0 => LaneShape::Dense,
        1 => LaneShape::Zero,
        _ => {
            let log_period = rng.random_range(0..=log_rows as u32 + 1);
            LaneShape::Sparse {
                log_period,
                offset: rng.random_range(0..1 << log_period),
            }
        }
    };
    let mut shapes = Vec::new();
    while shapes.len() < n_lanes {
        let run = if rng.random() { 8 } else { 1 };
        let shape = random_shape(rng);
        shapes.extend(std::iter::repeat_n(shape, run.min(n_lanes - shapes.len())));
    }
    let mut msg = Vec::new();
    for shape in &shapes {
        msg.extend((0..1usize << log_rows).map(|r| if shape.allows(r) { rng.random() } else { F64::ZERO }));
    }
    (shapes, msg)
}

/// `allows_residues` is the brute-force search for an allowed row among the residues, for every shape of a small lane.
#[test]
fn allows_residues_finds_every_allowed_row() {
    let log_rows = 6;
    let rows = 1usize << log_rows;
    let sparse = (0..=log_rows as u32 + 1)
        .flat_map(|log_period| (0..1usize << log_period).map(move |offset| LaneShape::Sparse { log_period, offset }));
    for shape in [LaneShape::Dense, LaneShape::Zero].into_iter().chain(sparse) {
        for step in (0..=log_rows).map(|k| 1usize << k) {
            for width in 1..=step {
                for lo in 0..=step - width {
                    let brute = (0..rows).any(|j| (lo..lo + width).contains(&(j % step)) && shape.allows(j));
                    assert_eq!(
                        shape.allows_residues(lo, width, step, rows),
                        brute,
                        "{shape:?}, step {step}, residues {lo}..{}",
                        lo + width
                    );
                }
            }
        }
    }
}

/// An encode told the lanes' shapes skips the transforms of their zeros: its rows handed over and opened are the
/// encode's without them, at the shapes of `lane_major_encode_matches_transpose_then_in_place` and one whose
/// gathered pass takes several tasks.
#[test]
fn shaped_lanes_give_the_unshaped_encode() {
    let mut rng = StdRng::seed_from_u64(0x5BA5);
    for (log_rows, log_inv_rate, n_lanes) in [
        (13usize, 2usize, 47usize),
        (14, 1, 40),
        (13, 1, 17),
        (12, 2, 64),
        (5, 2, 7),
        (16, 1, 64),
    ] {
        let log_d = log_rows + log_inv_rate;
        let ntt = AdditiveNttF64::standard(log_d);
        let row_words = n_lanes.next_multiple_of(8);
        for _ in 0..4 {
            let (shapes, msg) = shaped_lanes(&mut rng, n_lanes, log_rows);
            let encode = |shapes: &[LaneShape], keep| {
                let mut handed = vec![F64::ZERO; (row_words << log_rows) << log_inv_rate];
                let on_rows = sink_into(&mut handed, row_words);
                let codeword = ntt.encode_lane_major(&msg, n_lanes, shapes, row_words, log_inv_rate, keep, &on_rows);
                drop(on_rows);
                (handed, codeword)
            };
            let positions: Vec<usize> = (0..1 << log_d).step_by(7).collect();
            for keep in [Keep::Whole, Keep::BeforeDeep, Keep::Nothing] {
                let (want, plain) = encode(&[], keep);
                let (got, shaped) = encode(&shapes, keep);
                let context = format!("log_rows={log_rows}, rate={log_inv_rate}, n_lanes={n_lanes}, shapes={shapes:?}");
                assert!(got == want, "handed-over rows, {context}");
                let rows = |codeword| ntt.rows(codeword, &msg, &positions);
                assert!(rows(&shaped) == rows(&plain), "opened rows, {context}");
            }
        }
    }
}

/// Without the deep writeback, the handed-over rows and the rows finished on demand
/// must equal the full encode's, wherever the plan splits off a deep pass. Whether a shape
/// splits depends on the cache budget and the pool, so only some shape must.
///
/// A deep-only plan with a separate message keeps only the message, and finishes each row from one replica of it:
/// `(9, 8, 1)` and, with tasks of several replicas, `(10, 48, 7)`.
/// The in-place, deep-only, deferred branch runs in `lane_major_encode_matches_transpose_then_in_place`,
/// at shape `(5, 2, 7)`.
#[test]
fn deferred_deep_rows_match_the_full_encode() {
    let mut rng = StdRng::seed_from_u64(0xDEE9);
    let shapes = [
        (14usize, 51usize, 1usize),
        (15, 64, 2),
        (9, 8, 1),
        (10, 48, 7),
        (4, 8, 4),
    ];
    let mut splits = 0;
    for (log_d, lanes, log_inv_rate) in shapes {
        let ntt = AdditiveNttF64::standard(log_d);
        let msg_len = (lanes << log_d) >> log_inv_rate;
        let msg: Vec<F64> = (0..msg_len).map(|_| rng.random()).collect();
        let mut want = vec![F64::ZERO; msg_len << log_inv_rate];
        want[..msg_len].copy_from_slice(&msg);
        ntt.encode_interleaved_in_place(&mut want, lanes, log_inv_rate);

        let mut handed = vec![F64::ZERO; msg_len << log_inv_rate];
        let sink = sink_into(&mut handed, lanes);
        let codeword = ntt.encode_interleaved_with(&msg, lanes, log_inv_rate, true, &sink);
        drop(sink);
        assert_eq!(handed, want, "handed-over rows, log_d={log_d}, lanes={lanes}");
        splits += usize::from(matches!(codeword, Codeword::BeforeDeep(..)));
        let mut positions: Vec<usize> = (0..40).map(|_| rng.random_range(0..1 << log_d)).collect();
        positions.sort_unstable();
        let rows = ntt.rows(&codeword, &[], &positions);
        for (&q, row) in positions.iter().zip(rows.chunks_exact(lanes)) {
            assert_eq!(
                row[..],
                want[q * lanes..][..lanes],
                "row {q}, log_d={log_d}, lanes={lanes}"
            );
        }
    }
    assert!(splits > 0, "some shape plans a deferred deep pass");
}

/// What the far layers do to a sparse lane. The message of one lane has `2^k` rows, a row `jh * 2^t + x`; the encode's
/// layers from `start` that pair rows `2^t` or more apart (the first `k - t`) act on every low residue `x` by one and
/// the same map, since a layer's twiddle reads only the block, that is the bits above its pair bit. So after them
/// - a residue `x` whose rows are all zero is still zero, and
/// - if the message is zero except where `jh` is a multiple of `2^s`, the row `(i, x)` depends on `i` through `i >> s`
///   alone, within a coset: it holds the same word on every run of `2^s` consecutive `i`.
///
/// A `jh` that is not such a multiple gives no run. (The word of a row is the value at the point `i` of a polynomial
/// whose terms are the products of `W_b`, `b` a set bit of `jh`, and `W_b` is linear and zero on the first `b` basis
/// vectors, so a term repeats over runs of `2^(lowest set bit of jh)`.)
#[test]
fn far_layers_repeat_a_sparse_lane_over_runs() {
    let mut rng = StdRng::seed_from_u64(77);
    let (k, t, log_inv_rate) = (10usize, 4usize, 2usize);
    let log_d = k + log_inv_rate;
    let ntt = AdditiveNttF64::standard(log_d);
    // The first `k - t` layers of the encode, which starts at layer `log_inv_rate`.
    let far = |msg: &[F64]| {
        let mut data: Vec<F64> = (0..1 << log_inv_rate).flat_map(|_| msg.iter().copied()).collect();
        for layer in log_inv_rate..log_inv_rate + k - t {
            let size = 1usize << (log_d - layer);
            for block in 0..1usize << layer {
                let twiddle = ntt.twiddle(layer, block);
                for row in 0..size / 2 {
                    let (top, bottom) = (block * size + row, block * size + size / 2 + row);
                    let new_top = data[top] + data[bottom] * twiddle;
                    data[top] = new_top;
                    data[bottom] += new_top;
                }
            }
        }
        data
    };
    for s in 0..=3usize {
        // Nonzero only at `jh` multiples of `2^s` and at two residues.
        let mut msg = vec![F64::ZERO; 1 << k];
        for jh in (0..1usize << (k - t)).step_by(1 << s) {
            for x in [3usize, 11] {
                msg[jh << t | x] = rng.random();
            }
        }
        let out = far(&msg);
        for coset in 0..1usize << log_inv_rate {
            for x in 0..1usize << t {
                for i in 0..1usize << (k - t) {
                    let at = |i: usize| out[coset << k | i << t | x];
                    if ![3, 11].contains(&x) {
                        assert_eq!(at(i), F64::ZERO, "a zero residue stays zero");
                    }
                    assert_eq!(at(i), at(i >> s << s), "s = {s}, coset {coset}, i = {i}, x = {x}");
                }
            }
        }
    }
    // A message with an odd `jh` repeats over no run.
    let mut msg = vec![F64::ZERO; 1 << k];
    msg[1 << t | 3] = F64(5);
    let out = far(&msg);
    assert!((0..1usize << (k - t)).any(|i| out[i << t | 3] != out[(i >> 1 << 1) << t | 3]));
}
