//! `concurrency-soak`: a cycle of public calls, some each on a fresh thread, repeated in one process. After warm-up
//! cycles, whatever a cycle allocates it frees: the heap in use, the RSS, the threads and the file descriptors at the
//! end of each cycle must not trend up, and every cycle gives the bytes of the first.

use super::{Job, digest, poisoned, with_default_memory};
use crate::{Ctx, Finding, Outcome, Source};

/// Cycles before the measured ones: caches, thread-local buffers and the allocator settle.
const WARM_UP: usize = 2;
/// A heap that grows more than this per cycle, and by more than `LEAK_TOTAL` in all, leaks.
const LEAK_SLOPE: f64 = (1 << 20) as f64;
const LEAK_TOTAL: usize = 8 << 20;
/// The RSS may drift with the allocator's fragmentation: only a steep, steady climb is a finding.
const RSS_SLOPE: f64 = (64 << 20) as f64;

/// What the process holds at the end of a cycle.
#[derive(Clone, Copy, Debug)]
struct Sample {
    /// Bytes `malloc` hands out, where the C library says (glibc).
    heap: Option<usize>,
    rss: Option<usize>,
    threads: Option<usize>,
    fds: Option<usize>,
}

fn count(dir: &str) -> Option<usize> {
    std::fs::read_dir(dir).ok().map(Iterator::count)
}

/// The least of a few reads of `count(dir)`: a thread that `join` returned from can still be listed while the kernel
/// tears it down.
fn settled(dir: &str) -> Option<usize> {
    (0..5)
        .map(|i| {
            if i > 0 {
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
            count(dir)
        })
        .min()
        .flatten()
}

/// The names of the process's threads, for a finding.
fn thread_names() -> String {
    let mut names: Vec<String> = std::fs::read_dir("/proc/self/task")
        .into_iter()
        .flatten()
        .filter_map(|e| std::fs::read_to_string(e.ok()?.path().join("comm")).ok())
        .map(|n| n.trim().to_string())
        .collect();
    names.sort();
    names.join(", ")
}

fn sample() -> Sample {
    let rss = std::fs::read_to_string("/proc/self/statm")
        .ok()
        .and_then(|s| s.split_whitespace().nth(1).and_then(|p| p.parse::<usize>().ok()))
        .map(|pages| pages * 4096);
    Sample {
        heap: heap_in_use(),
        rss,
        threads: settled("/proc/self/task"),
        fds: settled("/proc/self/fd"),
    }
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn heap_in_use() -> Option<usize> {
    #[repr(C)]
    #[allow(dead_code)]
    struct Mallinfo2 {
        arena: usize,
        ordblks: usize,
        smblks: usize,
        hblks: usize,
        hblkhd: usize,
        usmblks: usize,
        fsmblks: usize,
        uordblks: usize,
        fordblks: usize,
        keepcost: usize,
    }
    unsafe extern "C" {
        fn mallinfo2() -> Mallinfo2;
    }
    // SAFETY: glibc's `mallinfo2` takes nothing and returns this struct by value.
    let m = unsafe { mallinfo2() };
    Some(m.uordblks + m.hblkhd)
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
fn heap_in_use() -> Option<usize> {
    None
}

/// The least-squares slope of `ys` per step.
fn slope(ys: &[usize]) -> f64 {
    let n = ys.len() as f64;
    let mean_x = (n - 1.0) / 2.0;
    let mean_y = ys.iter().map(|&y| y as f64).sum::<f64>() / n;
    let (mut num, mut den) = (0.0, 0.0);
    for (x, &y) in ys.iter().enumerate() {
        num += (x as f64 - mean_x) * (y as f64 - mean_y);
        den += (x as f64 - mean_x).powi(2);
    }
    if den == 0.0 { 0.0 } else { num / den }
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    if poisoned(ctx) {
        return Ok(());
    }
    let n_ops = src.range(1, 3);
    let mut ops = Vec::with_capacity(n_ops);
    for _ in 0..n_ops {
        let heavy = src.chance(1, 2);
        let job = Job::draw(src, ctx, heavy)?;
        let fresh_thread = src.chance(1, 3);
        ctx.note(format!(
            "{}{}",
            job.kind(),
            if fresh_thread { " on a fresh thread" } else { "" }
        ));
        ops.push((job, fresh_thread));
    }
    let cycles = WARM_UP + if ctx.depth >= 2 { 10 } else { 6 };
    let describe = || {
        let ops: Vec<String> = (ops.iter())
            .map(|(job, fresh)| format!("{}{}", job.describe(), if *fresh { " (fresh thread)" } else { "" }))
            .collect();
        format!("{}, {cycles} cycles of: {}", crate::pick::case_env(), ops.join("; "))
    };

    with_default_memory(|| {
        let mut first: Vec<Result<Vec<u8>, String>> = Vec::new();
        let mut samples = Vec::new();
        for cycle in 0..cycles {
            for (i, (job, fresh)) in ops.iter().enumerate() {
                let out = crate::catch(|| {
                    if *fresh {
                        std::thread::scope(|s| s.spawn(|| job.run()).join())
                            .unwrap_or_else(|p| std::panic::resume_unwind(p))
                    } else {
                        job.run()
                    }
                })
                .map_err(|f| {
                    Finding::high(
                        format!("soak: {}", f.key),
                        format!("{}\ncycle {cycle}: {}", f.detail, describe()),
                    )
                })?;
                if cycle == 0 {
                    job.check(&out)?;
                    first.push(out);
                } else if out != first[i] {
                    return Err(Finding::high(
                        format!(
                            "determinism: a {} gives other bytes on a later call in one process",
                            job.kind()
                        ),
                        format!(
                            "cycle {cycle}: {} then {}\n{}",
                            digest(&first[i]),
                            digest(&out),
                            describe()
                        ),
                    ));
                }
            }
            if cycle >= WARM_UP {
                samples.push(sample());
            }
        }
        judge(ctx, &samples, &describe)
    })
}

fn judge(ctx: &Ctx, samples: &[Sample], describe: &dyn Fn() -> String) -> Outcome {
    let series = |f: fn(&Sample) -> Option<usize>| -> Option<Vec<usize>> { samples.iter().map(f).collect() };
    let show = |ys: &[usize]| ys.iter().map(|y| y.to_string()).collect::<Vec<_>>().join(" ");
    if let Some(heap) = series(|s| s.heap) {
        let s = slope(&heap);
        let grew = heap.last().unwrap().saturating_sub(heap[0]);
        ctx.note(format!(
            "heap slope 2^{} per cycle",
            (s.max(1.0) as usize).next_power_of_two().trailing_zeros()
        ));
        if s > LEAK_SLOPE && grew > LEAK_TOTAL && heap.windows(2).filter(|w| w[1] > w[0]).count() * 4 >= heap.len() * 3
        {
            return Err(Finding::medium(
                "leak: the heap in use grows with each cycle of public calls",
                format!(
                    "{s:.0} bytes per cycle; in use after each cycle: {}\n{}",
                    show(&heap),
                    describe()
                ),
            ));
        }
    }
    if let Some(rss) = series(|s| s.rss) {
        let s = slope(&rss);
        if s > RSS_SLOPE && rss.windows(2).all(|w| w[1] >= w[0]) {
            return Err(Finding::medium(
                "leak: the RSS climbs with each cycle of public calls",
                format!(
                    "{s:.0} bytes per cycle; RSS after each cycle: {}\n{}",
                    show(&rss),
                    describe()
                ),
            ));
        }
    }
    for (what, ys) in [
        ("threads", series(|s| s.threads)),
        ("file descriptors", series(|s| s.fds)),
    ] {
        // One more now and then is a thread or descriptor still closing: a leak grows every cycle.
        if let Some(ys) = ys
            && ys[ys.len() - 1] >= ys[0] + 2
            && ys.windows(2).all(|w| w[1] >= w[0])
        {
            return Err(Finding::medium(
                format!("leak: {what} grow with each cycle of public calls"),
                format!(
                    "after each cycle: {}; threads now: {}\n{}",
                    show(&ys),
                    thread_names(),
                    describe()
                ),
            ));
        }
    }
    Ok(())
}
