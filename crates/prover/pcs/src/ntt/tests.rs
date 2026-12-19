//! Tests of the additive NTT: its encodes and the reads of the rows they kept.

use std::sync::atomic::{AtomicUsize, Ordering};

use primitives::field::F64;
use primitives::log2_strict_usize;
use rand::{Rng, SeedableRng, rngs::StdRng};

use super::encode::{Codeword, Keep};
use super::source::{LaneShape, Lanes, Source};
use super::split::Split;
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
        let codeword = ntt.encode_interleaved_with(&msg, lanes, log_inv_rate, Keep::Whole, &|row, rows| {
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
                transpose_lane_major(out, &Lanes::new(&msg, n_lanes, &[]), row_words, log_rows)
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
                transpose_lane_major(out, &Lanes::new(&msg, n_lanes, &[]), row_words, log_rows)
            })
        };
        want.resize((row_words << log_rows) << log_inv_rate, F64::ZERO);
        ntt.encode_interleaved_in_place(&mut want, row_words, log_inv_rate);

        for keep in [Keep::Whole, Keep::BeforeDeep, Keep::Nothing] {
            let mut handed = vec![F64::ZERO; want.len()];
            let on_rows = sink_into(&mut handed, row_words);
            let codeword = ntt.encode_lane_major(
                Lanes::new(&msg, n_lanes, &[]),
                row_words,
                log_inv_rate,
                keep,
                1,
                &on_rows,
            );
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
            let rows = ntt.rows(&codeword, Some(Lanes::new(&msg, n_lanes, &[])), &positions);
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
            let period = 1usize << log_period;
            LaneShape::Sparse {
                log_period,
                offset: rng.random_range(0..period),
                len: match rng.random_range(0..3) {
                    0 => 1,
                    1 => rng.random_range(1..=period.min(80)),
                    _ => rng.random_range(1..=period),
                },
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

/// Every shape of a lane of `2^log_rows` rows: zero lanes, dense ones, and runs of every period up to `log_period`,
/// offset and length.
fn every_shape(log_period: u32) -> impl Iterator<Item = LaneShape> {
    let sparse = (0..=log_period).flat_map(|log_period| {
        let period = 1usize << log_period;
        (0..period).flat_map(move |offset| {
            (1..=period).map(move |len| LaneShape::Sparse {
                log_period,
                offset,
                len,
            })
        })
    });
    [LaneShape::Dense, LaneShape::Zero].into_iter().chain(sparse)
}

/// A shape within a lane allows the rows of the lane the shape allows.
#[test]
fn a_shape_within_a_lane_allows_its_rows() {
    let log_rows = 4;
    for shape in every_shape(log_rows as u32 + 2) {
        let within = shape.within(log_rows);
        assert!(
            (0..1usize << log_rows).all(|r| within.allows(r) == shape.allows(r)),
            "{shape:?}, {within:?}"
        );
        assert!(!matches!(within, LaneShape::Sparse { log_period, .. } if log_period as usize > log_rows));
    }
}

/// `allows_residues` is the brute-force search for an allowed row among the residues, for every shape within a small
/// lane.
#[test]
fn allows_residues_finds_every_allowed_row() {
    let log_rows = 5;
    let rows = 1usize << log_rows;
    for shape in every_shape(log_rows as u32) {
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
/// plain encode's, at the shapes of `lane_major_encode_matches_transpose_then_in_place` and one whose gathered pass
/// takes several tasks, kept whole, before its deep layers, or as nothing in one piece a coset or several.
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
            let shapes: Vec<LaneShape> = shapes.iter().map(|shape| shape.within(log_rows)).collect();
            let encode = |shapes: &[LaneShape], keep, parts| {
                let mut handed = vec![F64::ZERO; (row_words << log_rows) << log_inv_rate];
                let on_rows = sink_into(&mut handed, row_words);
                let lanes = Lanes::new(&msg, n_lanes, shapes);
                let codeword = ntt.encode_lane_major(lanes, row_words, log_inv_rate, keep, parts, &on_rows);
                drop(on_rows);
                (handed, codeword)
            };
            let positions: Vec<usize> = (0..1 << log_d).step_by(7).collect();
            let (want, plain) = encode(&[], Keep::Whole, 1);
            for (keep, parts) in [
                (Keep::Whole, 1),
                (Keep::BeforeDeep, 1),
                (Keep::Nothing, 1),
                (Keep::Nothing, 2),
                (Keep::Nothing, 8),
                (Keep::Nothing, 1 << 20),
            ] {
                let (got, shaped) = encode(&shapes, keep, parts);
                let context = format!(
                    "log_rows={log_rows}, rate={log_inv_rate}, n_lanes={n_lanes}, parts={parts}, shapes={shapes:?}"
                );
                assert!(got == want, "handed-over rows, {context}");
                let rows = |codeword| ntt.rows(codeword, Some(Lanes::new(&msg, n_lanes, &[])), &positions);
                assert!(rows(&shaped) == rows(&plain), "opened rows, {context}");
            }
        }
    }
}

/// A split encode, the dense lanes through the engine and the zero and sparse ones filled into the rows it hands over,
/// gives the rows of the plain encode, handed over and read back, at the shapes of `shaped_lanes_give_the_unshaped_encode`.
#[test]
fn split_lanes_give_the_plain_encode() {
    let mut rng = StdRng::seed_from_u64(0x5B17);
    let mut splits = 0;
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
        let len = (row_words << log_rows) << log_inv_rate;
        let positions: Vec<usize> = (0..1 << log_d).step_by(5).collect();
        for _ in 0..4 {
            let (shapes, msg) = shaped_lanes(&mut rng, n_lanes, log_rows);
            let mut want = vec![F64::ZERO; len];
            let on_rows = sink_into(&mut want, row_words);
            ntt.encode_lane_major(
                Lanes::new(&msg, n_lanes, &[]),
                row_words,
                log_inv_rate,
                Keep::Whole,
                1,
                &on_rows,
            );
            drop(on_rows);
            let Some(split) = Split::new(&ntt, Lanes::new(&msg, n_lanes, &shapes), row_words, log_inv_rate) else {
                continue;
            };
            splits += 1;
            for keep in [Keep::Whole, Keep::BeforeDeep, Keep::Nothing] {
                let context = format!("log_rows={log_rows}, rate={log_inv_rate}, n_lanes={n_lanes}, shapes={shapes:?}");
                let mut got = vec![F64::ZERO; len];
                let fill = sink_into(&mut got, row_words);
                let on_rows = |row, rows: &[F64]| split.with_rows(&ntt, row, rows, &fill);
                let dense = split.dense_lanes(&msg);
                let codeword = ntt.encode_lane_major(dense, split.dense_words, log_inv_rate, keep, 1, &on_rows);
                drop(fill);
                assert!(got == want, "handed-over rows, {context}");
                let rows = split.rows_at(&ntt, &positions, &ntt.rows(&codeword, Some(dense), &positions));
                let want_rows: Vec<F64> = positions
                    .iter()
                    .flat_map(|&q| want[q * row_words..][..row_words].to_vec())
                    .collect();
                assert!(rows == want_rows, "opened rows, {context}");
            }
        }
    }
    assert!(splits > 0, "some shapes split");
}

/// A row-major encode that keeps only its message hands over the rows of the one that keeps its codeword whole, and
/// rebuilds the same rows from the message, at sizes whose plan runs one gathered pass and at rates where the encode
/// holds half of the cosets or four of them.
#[test]
fn a_message_kept_alone_rebuilds_the_rows() {
    let mut rng = StdRng::seed_from_u64(0xE55A);
    let mut rebuilt = 0;
    for (log_rows, lanes, log_inv_rate) in [
        (14usize, 48usize, 1usize),
        (14, 48, 2),
        (13, 96, 1),
        (15, 24, 3),
        (13, 48, 3),
        (13, 48, 4),
    ] {
        let log_d = log_rows + log_inv_rate;
        let ntt = AdditiveNttF64::standard(log_d);
        let msg: Vec<F64> = (0..lanes << log_rows).map(|_| rng.random()).collect();
        let len = msg.len() << log_inv_rate;
        let encode = |keep| {
            let mut handed = vec![F64::ZERO; len];
            let sink = sink_into(&mut handed, lanes);
            let codeword = ntt.encode_interleaved_with(&msg, lanes, log_inv_rate, keep, &sink);
            drop(sink);
            (handed, codeword)
        };
        let (want, whole) = encode(Keep::Whole);
        let (got, kept) = encode(Keep::Nothing);
        let context = format!("log_rows={log_rows}, lanes={lanes}, rate={log_inv_rate}");
        assert!(got == want, "handed-over rows, {context}");
        rebuilt += usize::from(matches!(kept, Codeword::Message(..)));
        let positions: Vec<usize> = (0..1 << log_d).step_by(37).collect();
        assert!(
            ntt.rows(&kept, None, &positions) == ntt.rows(&whole, None, &positions),
            "rows, {context}"
        );
    }
    assert!(rebuilt > 0, "some plan rebuilds from the message");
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
        let codeword = ntt.encode_interleaved_with(&msg, lanes, log_inv_rate, Keep::BeforeDeep, &sink);
        drop(sink);
        assert_eq!(handed, want, "handed-over rows, log_d={log_d}, lanes={lanes}");
        splits += usize::from(matches!(codeword, Codeword::BeforeDeep(..)));
        let mut positions: Vec<usize> = (0..40).map(|_| rng.random_range(0..1 << log_d)).collect();
        positions.sort_unstable();
        let rows = ntt.rows(&codeword, None, &positions);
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
