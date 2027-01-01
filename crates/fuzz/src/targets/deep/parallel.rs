//! Deep liveness hunts on the thread pool and on what depends on its size.
//!
//! `deep-parallel-dispatchers`: several user threads dispatch at once, on work at and below the pool's size, some of it
//! panicking or nesting. Each gets the result of a sequential loop, a panic reaches its own dispatcher alone, and all
//! end. `deep-parallel-threads`: a proof made here and in fresh processes at thread counts no worker of a campaign
//! draws, past 64 above all, where the encode's blocks, the executor's segments and every chunk split are cut
//! otherwise: the bytes must be equal.

use crate::honest::{self, fixtures};
use crate::{Cost, Ctx, Finding, Outcome, Rng, Source, Target, catch};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::process::{Command, Stdio};
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "deep-parallel-dispatchers",
        about: "several user threads dispatch to the pool at once, on work at and below its size, with panicking, nesting and slow tasks: each gets a sequential loop's result, a panic reaches its own dispatcher alone, none hangs",
        cost: Cost::Cheap,
        run: dispatchers,
    },
    &Target {
        name: "deep-parallel-threads",
        about: "a leanPCS opening or a test program's proof, here and in fresh processes at thread counts no worker draws (6 to 513, most past 64): the same bytes, no failure, no hang",
        cost: Cost::Medium,
        run: threads,
    },
];

fn item(i: usize) -> u64 {
    (i as u64 ^ 0xfeed).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

/// A task count around the pool's size, where a claim is one task and some workers get none.
fn count(rng: &mut Rng, pool: usize) -> usize {
    let near = [
        0,
        1,
        2,
        3,
        pool - 1,
        pool,
        pool + 1,
        2 * pool + 1,
        4 * pool,
        16 * pool + 3,
    ];
    match rng.below(4) {
        0 => rng.index(5000),
        _ => near[rng.index(near.len())],
    }
}

/// One user thread's dispatches, each against a sequential loop: what differs, if anything.
fn user(seed: u64, rounds: usize, pool: usize) -> Result<(), String> {
    let mut rng = Rng::new(seed);
    for round in 0..rounds {
        let (n, op) = (count(&mut rng, pool), rng.below(8));
        let (at, pause) = (rng.index(n.max(1)), Duration::from_micros(rng.below(400)));
        // Only these two may panic: any other panic is another dispatcher's, or the pool's own.
        let expects_panic = matches!(op, 4 | 5);
        let outcome = catch_unwind(AssertUnwindSafe(|| match op {
            0 => parallel::map_collect(n, item) == (0..n).map(item).collect::<Vec<_>>(),
            1 => parallel::map_reduce(n, || 0, item, |a, b| a ^ b) == (0..n).fold(0, |x, i| x ^ item(i)),
            2 => parallel::find_first(n, |i| i >= at) == (at < n).then_some(at),
            3 => {
                // Three buffers of three chunk counts: tasks past a buffer's end get an empty slice of it.
                let (mut a, mut b, mut c) = (vec![0u64; n], vec![0u64; n / 3], Vec::<u64>::new());
                let width = at + 1;
                let tasks = parallel::map_reduce_chunks_mut(
                    [&mut a, &mut b, &mut c],
                    [width, 1, 5],
                    || (),
                    || 0usize,
                    |_, acc, i, [x, y, z]| {
                        x.iter_mut().enumerate().for_each(|(k, x)| *x = item(i * width + k));
                        y.iter_mut().for_each(|y| *y = item(i));
                        *acc += 1 + z.len();
                    },
                    |x, y| x + y,
                );
                tasks == n.div_ceil(width).max(n / 3)
                    && a.iter().enumerate().all(|(j, &x)| x == item(j))
                    && b.iter().enumerate().all(|(j, &y)| y == item(j))
            }
            4 => {
                parallel::for_each(n.max(1), |i| assert!(i != at, "fuzz: a task panics on purpose"));
                false
            }
            5 => {
                parallel::for_each(n.max(1), |_| parallel::for_each(2, |_| {}));
                false
            }
            6 => {
                // Slow tasks keep the dispatch open while the other users queue behind it.
                let done = AtomicUsize::new(0);
                parallel::for_each(n.min(2 * pool), |_| {
                    std::thread::sleep(pause / 8);
                    done.fetch_add(1, Ordering::Relaxed);
                });
                done.into_inner() == n.min(2 * pool)
            }
            _ => {
                // Long enough, now and then, for the workers to park before the next dispatch.
                std::thread::sleep(pause);
                true
            }
        }));
        match (outcome, expects_panic) {
            (Ok(true), false) | (Err(_), true) => {}
            (Ok(_), _) => return Err(format!("round {round}: op {op} on {n} tasks (at {at}) is wrong")),
            (Err(_), false) => return Err(format!("round {round}: op {op} on {n} tasks (at {at}) panicked")),
        }
    }
    Ok(())
}

fn dispatchers(src: &mut Source, ctx: &Ctx) -> Outcome {
    let pool = parallel::num_threads();
    let (users, rounds) = (src.range(2, 6), src.range(1, 32));
    let seeds: Vec<u64> = (0..users).map(|_| src.u64()).collect();
    ctx.note(format!("{users} users, {pool} threads"));
    // The users' expected panics go through the hook: drop what it recorded.
    let _ = catch(|| ());
    let barrier = Barrier::new(users);
    let results: Vec<Result<(), String>> = std::thread::scope(|s| {
        let spawned: Vec<_> = (seeds.iter())
            .map(|&seed| {
                let barrier = &barrier;
                s.spawn(move || {
                    barrier.wait();
                    user(seed, rounds, pool)
                })
            })
            .collect();
        (spawned.into_iter())
            .map(|user| {
                user.join()
                    .unwrap_or_else(|_| Err("panicked outside a dispatch".into()))
            })
            .collect()
    });
    let _ = catch(|| ());
    match results
        .iter()
        .enumerate()
        .find_map(|(u, r)| r.as_ref().err().map(|e| (u, e)))
    {
        None => Ok(()),
        Some((u, e)) => Err(Finding::high(
            "parallel: concurrent dispatchers do not each get a sequential loop's result",
            format!("{pool} threads, {users} users of {rounds} rounds, seeds {seeds:?}: user {u}, {e}"),
        )),
    }
}

/// The file a child writes its digest to: set in a child's environment only.
const CHILD_OUT: &str = "LEANVM_FUZZ_DEEP_THREADS_OUT";

/// The thread counts a child runs at: what no worker draws, around the powers of two that size the encode's blocks
/// and the claims' batches.
const CHILD_THREADS: &[usize] = &[6, 7, 11, 13, 17, 65, 96, 127, 129, 172, 255, 257, 384, 513];

/// The bytes the job of `seed` proves: a leanPCS claim and its opening proof, or a test program's proof.
fn job(seed: u64, ctx: &Ctx) -> Result<(String, Vec<u8>), String> {
    let mut rng = Rng::new(seed);
    if rng.below(2) == 0 {
        let n = lean_pcs::MIN_VARIABLES + rng.index(3);
        let words: Vec<u64> = (0..1usize << n).map(|_| rng.next_u64()).collect();
        let point: Vec<verifier::E> = (0..n)
            .map(|_| verifier::E::new(rng.next_u64(), rng.next_u64(), rng.next_u64()))
            .collect();
        let (claim, proof) = lean_pcs::open(lean_pcs::commit(words), &point);
        lean_pcs::replay(&claim, &proof).map_err(|e| format!("leanPCS rejects its opening of 2^{n} words: {e:?}"))?;
        Ok((
            format!("a leanPCS opening of 2^{n} words"),
            [claim.encode(), proof].concat(),
        ))
    } else {
        let fixtures = fixtures(ctx);
        let (f, rate) = (&fixtures[rng.index(fixtures.len())], 1 + rng.index(4));
        let (proof, _) = honest::prove(&f.program, &f.witness, f.public_input, rate)?;
        honest::verify(&f.program, f.public_input, &proof)?;
        Ok((format!("{} at rate {rate}", f.name), proof))
    }
}

fn hex(bytes: &[u8]) -> String {
    keccak256::hash(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn threads(src: &mut Source, ctx: &Ctx) -> Outcome {
    if let Some(out) = std::env::var_os(CHILD_OUT) {
        // `repro --seed S`: the parent drew its job from the same seed.
        let seed = std::env::args().skip_while(|a| a != "--seed").nth(1);
        let seed = seed.and_then(|s| s.parse().ok()).expect("a child is given its seed");
        let (_, bytes) = job(seed, ctx).map_err(|e| Finding::high("liveness: an honest job fails", e))?;
        crate::write_atomic(std::path::Path::new(&out), hex(&bytes));
        return Ok(());
    }
    let (seed, pool) = (src.u64(), parallel::num_threads());
    let fail = |key: &str, detail: String| {
        Finding::high(
            key,
            format!("{}, job of seed {seed}: {detail}", crate::pick::case_env()),
        )
    };
    let start = Instant::now();
    let (what, bytes) = catch(|| job(seed, ctx))
        .map_err(|f| f.with_severity(crate::Severity::High))?
        .map_err(|e| fail("liveness: an honest job fails", e))?;
    let limit = start.elapsed() * 50 + Duration::from_secs(300);
    ctx.note(what.split(' ').take(2).collect::<Vec<_>>().join(" "));
    for _ in 0..src.range(1, 3) {
        let n = *src.pick(CHILD_THREADS);
        let Some(child) = in_child(ctx, seed, n, limit).map_err(|e| {
            fail(
                "parallel: a fresh process fails or hangs at some thread count",
                format!("{what} at {n} threads: {e}"),
            )
        })?
        else {
            return Ok(());
        };
        ctx.note(format!("a child at {n} threads"));
        if child != hex(&bytes) {
            return Err(fail(
                "determinism: other bytes at another thread count",
                format!("{what}: {} at {pool} threads, {child} at {n}", hex(&bytes)),
            ));
        }
    }
    Ok(())
}

/// The digest of the job of `seed` in a fresh process of this binary at `threads` threads, `None` when this is not
/// the `leanvm-fuzz` binary, or why there is none.
fn in_child(ctx: &Ctx, seed: u64, threads: usize, limit: Duration) -> Result<Option<String>, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let is_cli = (exe.file_name()).is_some_and(|name| name.to_string_lossy().starts_with("leanvm-fuzz"));
    let Some(out_dir) = ctx.dir.parent().filter(|_| is_cli) else {
        return Ok(None);
    };
    let file = ctx.path(&format!("deep-parallel/{}-{seed:x}-{threads}", std::process::id()));
    let _ = std::fs::remove_file(&file);
    let mut child = Command::new(exe)
        .args(["repro", "deep-parallel-threads", "--quiet", "--seed"])
        .args([&seed.to_string(), "--out"])
        .arg(out_dir)
        .env("LEANVM_NUM_THREADS", threads.to_string())
        .env(CHILD_OUT, &file)
        .env_remove("LEANVM_FUZZ_SHOW_PANICS")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| e.to_string())?;
    let start = Instant::now();
    while child.try_wait().map_err(|e| e.to_string())?.is_none() {
        if start.elapsed() > limit {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("no end after {limit:?}"));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    // A key is a line: far less than a pipe holds.
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    let digest = std::fs::read_to_string(&file).ok();
    let _ = std::fs::remove_file(&file);
    match digest {
        Some(digest) if output.status.success() => Ok(Some(digest)),
        _ => Err(format!(
            "{}, {}",
            output.status,
            String::from_utf8_lossy(&output.stdout).trim()
        )),
    }
}
