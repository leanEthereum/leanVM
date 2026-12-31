//! The thread pool: every primitive on counts and chunk sizes at the edges against a sequential loop, `find_first`'s
//! minimality, a panicking task and a nested dispatch surfacing on the dispatcher, the pool usable after both. The
//! supervisor runs workers at 1 to 32 threads.

use super::all;
use crate::{Ctx, Outcome, Source, catch};
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};

/// A task count: none, one, around a claim batch or a chunk, or large.
fn count(src: &mut Source) -> usize {
    match src.below(6) {
        0 => src.below(3),
        1 => *src.pick(&[63, 64, 65, 127, 128, 4095, 4096, 4097, 8191, 8193]),
        2 => (1 << src.below(18)) + src.below(3) - 1,
        3 => src.below(1 << 18),
        _ => src.below(5000),
    }
}

/// A chunk width for `n` items: one, all, more than all, small primes, or any.
fn width(src: &mut Source, n: usize) -> usize {
    match src.below(5) {
        0 => 1,
        1 => n.max(1),
        2 => n + src.range(1, 5),
        3 => *src.pick(&[2, 3, 7, 64, 97]),
        _ => src.range(1, n.max(1)),
    }
}

fn item(i: usize) -> u64 {
    (i as u64 ^ 0xdead_beef)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .rotate_left(i as u32 % 64)
}

/// Whether every counter is exactly one.
fn once(hits: &[AtomicU32]) -> bool {
    hits.iter().all(|h| h.load(Ordering::Relaxed) == 1)
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = count(src);
    let op = src.below(6);
    ctx.note(format!(
        "op {op}, {} tasks, {} threads",
        match n {
            0..=1 => "0 or 1",
            2..=64 => "few",
            65..=4096 => "some",
            _ => "many",
        },
        parallel::num_threads()
    ));
    match op {
        0 => cover(n),
        1 => first(src, n, ctx),
        2 => reductions(n),
        3 => chunked(src, n),
        4 => panics(src, n, ctx),
        _ => nested(n, ctx),
    }
}

/// Every index exactly once, by index, by range, by element and collected.
fn cover(n: usize) -> Outcome {
    let (each, ranges) = (
        (0..n).map(|_| AtomicU32::new(0)).collect::<Vec<_>>(),
        AtomicUsize::new(0),
    );
    parallel::for_each(n, |i| {
        each[i].fetch_add(1, Ordering::Relaxed);
    });
    let chunks: Vec<AtomicU32> = (0..n).map(|_| AtomicU32::new(0)).collect();
    parallel::for_each_chunk(n, |start, end| {
        if start >= end || end > n {
            ranges.fetch_add(1, Ordering::Relaxed);
            return;
        }
        chunks[start..end].iter().for_each(|h| {
            h.fetch_add(1, Ordering::Relaxed);
        });
    });
    let mut data = vec![0usize; n];
    parallel::for_each_mut(&mut data, |i, x| *x = i ^ 0x5555);
    let mut filled = vec![0u64; n];
    parallel::fill(&mut filled, item);
    // A heap-owning item: a slot written twice or never would leak or double-free.
    let collected = parallel::map_collect(n, |i| vec![i as u32; i % 3]);
    let chunk = parallel::recommended_chunk_size(n);
    all(
        &[
            ("parallel::for_each", once(&each)),
            (
                "parallel::for_each_chunk",
                once(&chunks) && ranges.load(Ordering::Relaxed) == 0,
            ),
            (
                "parallel::for_each_mut",
                data.iter().enumerate().all(|(i, &x)| x == i ^ 0x5555),
            ),
            ("parallel::fill", filled.iter().enumerate().all(|(i, &x)| x == item(i))),
            (
                "parallel::map_collect",
                collected.iter().enumerate().all(|(i, v)| *v == vec![i as u32; i % 3]),
            ),
            ("parallel::recommended_chunk_size", (1..=n.max(1)).contains(&chunk)),
        ],
        || format!("{n} tasks, {} threads", parallel::num_threads()),
    )
}

/// The smallest hit, wherever the hits fall: none, the first or last index, a few, or dense from a point.
fn first(src: &mut Source, n: usize, ctx: &Ctx) -> Outcome {
    let m = n.max(1);
    let hits: Vec<usize> = match src.below(5) {
        0 => Vec::new(),
        1 => vec![n.saturating_sub(1)],
        2 => vec![0],
        3 => (0..src.range(1, 8)).map(|_| src.below(m)).collect(),
        _ => vec![src.below(m)],
    };
    let dense = src.chance(1, 3);
    if dense {
        ctx.note("find_first dense");
    }
    let hit = |i: usize| hits.contains(&i) || dense && hits.first().is_some_and(|&h| i > h);
    let want = (0..n).find(|&i| hit(i));
    let got = parallel::find_first(n, hit);
    all(&[("parallel::find_first", got == want)], || {
        format!("{n} tasks, hits {hits:?} dense {dense}: got {got:?}, want {want:?}")
    })
}

/// Reductions against sequential folds; at most one state per worker.
fn reductions(n: usize) -> Outcome {
    let sum = (0..n).fold(0u64, |s, i| s.wrapping_add(item(i)));
    let xor = (0..n).fold(0u64, |s, i| s ^ item(i));
    let max = (0..n).map(item).max().unwrap_or(0);
    let inits = AtomicUsize::new(0);
    let with_state = parallel::map_reduce_with_state(
        n,
        || {
            inits.fetch_add(1, Ordering::Relaxed);
            [0u8; 16]
        },
        || (0u64, 0u64),
        |scratch, acc, i| {
            scratch[i % 16] = scratch[i % 16].wrapping_add(1);
            *acc = (acc.0.wrapping_add(item(i)), acc.1 + 1);
        },
        |a, b| (a.0.wrapping_add(b.0), a.1 + b.1),
    );
    let pairs = parallel::map_reduce(n, || (0, 0), |i| (item(i), 1u64), |a, b| (a.0 ^ b.0, a.1 + b.1));
    all(
        &[
            (
                "parallel::map_reduce",
                parallel::map_reduce(n, || 0, item, u64::wrapping_add) == sum,
            ),
            ("parallel::map_reduce of pairs", pairs == (xor, n as u64)),
            (
                "parallel::fold_reduce",
                parallel::fold_reduce(n, || 0, |acc, i| *acc = item(i).max(*acc), u64::max) == max,
            ),
            ("parallel::map_reduce_with_state", with_state == (sum, n as u64)),
            (
                "parallel::map_reduce_with_state's states",
                inits.load(Ordering::Relaxed) <= parallel::num_threads(),
            ),
        ],
        || format!("{n} tasks, {} states", inits.load(Ordering::Relaxed)),
    )
}

/// Chunks of one buffer, and of two at their own widths, the shorter giving empty slices past its end.
fn chunked(src: &mut Source, n: usize) -> Outcome {
    let c = width(src, n);
    let mut data = vec![u64::MAX; n];
    let calls = AtomicUsize::new(0);
    parallel::chunks_mut(&mut data, c, |i, sub| {
        calls.fetch_add(1, Ordering::Relaxed);
        sub.iter_mut()
            .enumerate()
            .for_each(|(k, x)| *x = (i as u64) << 32 | k as u64);
    });
    let chunks = data
        .iter()
        .enumerate()
        .all(|(j, &x)| x == ((j / c) as u64) << 32 | (j % c) as u64);

    let (na, nb) = (n, n / 2 + src.below(3));
    let (wa, wb) = (c, width(src, nb));
    let (mut a, mut b) = (vec![0u64; na], vec![0u64; nb]);
    let tasks = parallel::map_reduce_chunks_mut(
        [&mut a, &mut b],
        [wa, wb],
        || (),
        || 0usize,
        |_, acc, i, [ca, cb]| {
            ca.iter_mut().enumerate().for_each(|(k, x)| *x = (i * wa + k) as u64);
            cb.iter_mut()
                .enumerate()
                .for_each(|(k, x)| *x = (i * wb + k) as u64 | 1 << 40);
            *acc += 1;
        },
        |x, y| x + y,
    );
    all(
        &[
            (
                "parallel::chunks_mut",
                chunks && calls.load(Ordering::Relaxed) == n.div_ceil(c),
            ),
            (
                "parallel::map_reduce_chunks_mut's tasks",
                tasks == na.div_ceil(wa).max(nb.div_ceil(wb)),
            ),
            (
                "parallel::map_reduce_chunks_mut",
                a.iter().enumerate().all(|(j, &x)| x == j as u64)
                    && b.iter().enumerate().all(|(j, &x)| x == j as u64 | 1 << 40),
            ),
        ],
        || format!("{n} items in chunks of {c}; {na} of {wa} and {nb} of {wb}: {tasks} tasks"),
    )
}

/// A panicking task: the dispatch re-raises it on the caller, and the next dispatch runs normally.
fn panics(src: &mut Source, n: usize, ctx: &Ctx) -> Outcome {
    let n = n.max(1);
    let at = src.below(n);
    let raised = catch(|| {
        parallel::for_each(n, |i| {
            if i == at {
                panic!("fuzz: a task panics on purpose");
            }
        })
    })
    .is_err();
    ctx.note("task panic");
    all(&[("parallel: a task's panic", raised)], || {
        format!("task {at} of {n} panicked and the dispatch returned")
    })?;
    cover(n)
}

/// A dispatch from inside a task panics rather than deadlocking, and the pool stays usable.
fn nested(n: usize, ctx: &Ctx) -> Outcome {
    let n = n.clamp(1, 4096);
    let raised = catch(|| parallel::for_each(n, |_| parallel::for_each(2, |_| {}))).is_err();
    ctx.note("nested dispatch");
    all(&[("parallel: a nested dispatch", raised)], || {
        format!("a dispatch inside a task of {n} returned")
    })?;
    reductions(n)
}
