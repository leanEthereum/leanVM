//! `concurrency-setup`: `setup`, `set_num_threads` and `init` called again, with the pool's thread count, `0` or
//! another, the memory mode set between calls and flipped during one, and fresh processes at 1 to 64 threads. Only
//! another thread count may panic, as documented, and the pool works after it; every run of the job gives the bytes
//! of the first.

use super::{Job, deadline, poisoned, with_default_memory};
use crate::{Ctx, Finding, Outcome, Source};
use dispatch::TieredProver;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// The file a child writes its job's digest to: set in a child's environment only.
pub const CHILD_OUT: &str = "LEANVM_FUZZ_CONC_OUT";

/// The thread counts a child runs at: small, odd, around a power of two and this machine's cores.
const CHILD_THREADS: &[usize] = &[1, 2, 3, 4, 5, 7, 8, 12, 13, 16, 24, 31, 32, 33, 48, 63, 64];

/// The job of `seed`, as parent and child draw it: anything but the memory mode.
fn job_of(seed: u64, ctx: &Ctx) -> Result<Job, Finding> {
    let mut src = Source::from_seed(seed);
    let heavy = seed.is_multiple_of(3);
    Ok(match Job::draw(&mut src, ctx, heavy)? {
        Job::LowMemory(_) => Job::Open {
            vars: lean_pcs::MIN_VARIABLES,
            seed,
        },
        job => job,
    })
}

fn hex(bytes: &Result<Vec<u8>, String>) -> String {
    match bytes {
        Ok(bytes) => keccak256::hash(bytes).iter().map(|b| format!("{b:02x}")).collect(),
        Err(e) => format!("error {e}"),
    }
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    if poisoned(ctx) {
        return Ok(());
    }
    let seed = src.u64();
    let job = job_of(seed, ctx)?;
    ctx.note(job.kind());
    let threads = parallel::num_threads();
    let detail = |extra: &str| {
        format!(
            "{}, job {} (seed {seed}): {extra}",
            crate::pick::case_env(),
            job.describe()
        )
    };
    with_default_memory(|| {
        let t = Instant::now();
        let reference = crate::catch(|| job.run()).map_err(|f| f.with_severity(crate::Severity::High))?;
        let alone = t.elapsed();
        job.check(&reference)?;
        let same = |out: &Result<Vec<u8>, String>, how: &str| {
            if *out == reference {
                Ok(())
            } else {
                Err(Finding::high(
                    format!("determinism: a {} gives other bytes {how}", job.kind()),
                    detail(&format!("{} then {}", hex(&reference), hex(out))),
                ))
            }
        };
        for _ in 0..src.range(2, 8) {
            match src.below(8) {
                0 => {
                    ctx.note("setup(0)");
                    crate::catch(|| lean_vm::setup(0).expect("the pool starts its threads"))
                        .map_err(|f| f.with_severity(crate::Severity::High).in_context("setup(0) again"))?;
                }
                1 => {
                    ctx.note("setup with the pool's count");
                    crate::catch(|| lean_vm::setup(threads).expect("the pool starts its threads")).map_err(|f| {
                        f.with_severity(crate::Severity::High)
                            .in_context("setup with the pool's count")
                    })?;
                }
                2 => {
                    ctx.note("set_num_threads and init again");
                    crate::catch(|| {
                        TieredProver::set_num_threads(threads);
                        TieredProver::init().expect("the pool starts its threads");
                    })
                    .map_err(|f| {
                        f.with_severity(crate::Severity::High)
                            .in_context("set_num_threads and init again")
                    })?;
                }
                3 => {
                    let other = (1..=64).filter(|&n| n != threads).nth(src.below(63)).unwrap_or(1);
                    ctx.note("setup with another count");
                    match crate::catch(|| lean_vm::setup(other)) {
                        Err(f) if f.detail.contains("already runs") => {}
                        Err(f) => return Err(f.in_context("setup with another count")),
                        Ok(Err(e)) => {
                            return Err(Finding::medium(
                                "setup: the pool cannot start its threads",
                                detail(&format!("setup({other}): {e}")),
                            ));
                        }
                        Ok(Ok(())) => {
                            return Err(Finding::low(
                                "setup: another thread count does not panic, as documented",
                                detail(&format!("setup({other})")),
                            ));
                        }
                    }
                }
                4 => {
                    let on = src.bool();
                    ctx.note(format!("low memory {on}"));
                    lean_vm::set_low_memory(on);
                }
                5 => {
                    let fresh = src.bool();
                    ctx.note(format!("run again{}", if fresh { " on a fresh thread" } else { "" }));
                    let out = crate::catch(|| {
                        if fresh {
                            std::thread::scope(|s| s.spawn(|| job.run()).join())
                                .unwrap_or_else(|p| std::panic::resume_unwind(p))
                        } else {
                            job.run()
                        }
                    })
                    .map_err(|f| f.with_severity(crate::Severity::High).in_context("run again"))?;
                    same(&out, "on a later call")?;
                }
                6 => {
                    ctx.note("run while another thread flips the memory mode");
                    let stop = AtomicBool::new(false);
                    let mut flip = crate::Rng::new(src.u64());
                    let out = std::thread::scope(|s| {
                        s.spawn(|| {
                            while !stop.load(Ordering::Relaxed) {
                                lean_vm::set_low_memory(flip.below(2) == 1);
                                std::thread::sleep(Duration::from_micros(flip.below(2000)));
                            }
                        });
                        let out = crate::catch(|| job.run());
                        stop.store(true, Ordering::Relaxed);
                        out
                    })
                    .map_err(|f| {
                        f.with_severity(crate::Severity::High)
                            .in_context("memory mode flipped mid-call")
                    })?;
                    same(&out, "while another thread flips the memory mode")?;
                }
                _ => {
                    let n = *src.pick(CHILD_THREADS);
                    if let Some(digest) =
                        in_child(ctx, seed, n, deadline(alone) * 4 + Duration::from_secs(120), &detail)?
                    {
                        ctx.note(format!("a child at {n} threads"));
                        if digest != hex(&reference) {
                            return Err(Finding::high(
                                format!(
                                    "determinism: a {} gives other bytes at another thread count",
                                    job.kind()
                                ),
                                detail(&format!(
                                    "{threads} threads: {}, {n} threads: {digest}",
                                    hex(&reference)
                                )),
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    })
}

/// The digest of the job of `seed` in a fresh process of this binary at `threads` threads, or `None` when this is not
/// the `leanvm-fuzz` binary or already a child.
fn in_child(
    ctx: &Ctx,
    seed: u64,
    threads: usize,
    limit: Duration,
    detail: &dyn Fn(&str) -> String,
) -> Result<Option<String>, Finding> {
    let exe = std::env::current_exe().ok();
    let is_cli = exe
        .as_ref()
        .and_then(|e| e.file_name())
        .is_some_and(|name| name.to_string_lossy().starts_with("leanvm-fuzz"));
    let Some(out_dir) = ctx
        .dir
        .parent()
        .filter(|_| is_cli && std::env::var_os(CHILD_OUT).is_none())
    else {
        return Ok(None);
    };
    let digest_file = ctx.path(&format!("concurrency/child-{}-{seed:x}-{threads}", std::process::id()));
    let _ = std::fs::remove_file(&digest_file);
    // Linux's link to this process's binary still runs it once a rebuild replaced the file.
    let proc_exe = std::path::Path::new("/proc/self/exe");
    let exe = if proc_exe.exists() {
        proc_exe.to_path_buf()
    } else {
        exe.unwrap()
    };
    let mut child = std::process::Command::new(exe)
        .args([
            "repro",
            "concurrency-child",
            "--quiet",
            "--seed",
            &seed.to_string(),
            "--out",
        ])
        .arg(out_dir)
        .env("LEANVM_NUM_THREADS", threads.to_string())
        .env(CHILD_OUT, &digest_file)
        .env_remove("LEANVM_FUZZ_SHOW_PANICS")
        .stdin(std::process::Stdio::null())
        .stdout(log(&digest_file, "stdout")?)
        .stderr(log(&digest_file, "stderr")?)
        .spawn()
        .map_err(|e| Finding::low("setup: cannot start a child process", e.to_string()))?;
    let t = Instant::now();
    let status = loop {
        if let Ok(Some(status)) = child.try_wait() {
            break status;
        }
        if t.elapsed() > limit {
            let _ = child.kill();
            let _ = child.wait();
            return Err(Finding::high(
                "concurrency: a fresh process hangs at some thread count",
                detail(&format!("{threads} threads, killed after {limit:?}")),
            ));
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let read = |ext: &str| {
        let path = digest_file.with_extension(ext);
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        let _ = std::fs::remove_file(&path);
        text
    };
    let (stdout, stderr) = (read("stdout"), read("stderr"));
    let digest = std::fs::read_to_string(&digest_file).ok();
    let _ = std::fs::remove_file(&digest_file);
    match digest {
        Some(digest) if status.success() && stdout.trim() == "-" => Ok(Some(digest)),
        _ => {
            let tail: String = stderr
                .lines()
                .rev()
                .take(20)
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
                .collect::<Vec<_>>()
                .join("\n");
            Err(Finding::high(
                format!(
                    "concurrency: a fresh process fails at some thread count: {}",
                    crate::findings::normalize(stdout.trim())
                ),
                detail(&format!(
                    "{threads} threads, {status}; stdout {}\nstderr:\n{tail}",
                    stdout.trim()
                )),
            ))
        }
    }
}

/// A file beside `digest_file` for a child's stream `ext`.
fn log(digest_file: &std::path::Path, ext: &str) -> Result<std::fs::File, Finding> {
    std::fs::File::create(digest_file.with_extension(ext))
        .map_err(|e| Finding::low("setup: a child's log", e.to_string()))
}

/// In a child: `setup` at its own thread count again, then the job, its digest written for the parent.
pub fn child(_: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(out) = std::env::var_os(CHILD_OUT) else {
        return Ok(());
    };
    lean_vm::setup(parallel::num_threads()).expect("the pool starts its threads");
    // `repro --seed S` reads the tail of seed `S`: the parent drew its job from the same.
    let seed = std::env::args()
        .skip_while(|a| a != "--seed")
        .nth(1)
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| Finding::low("setup: a child without --seed", ""))?;
    let job = job_of(seed, ctx)?;
    let out_bytes = job.run();
    job.check(&out_bytes)?;
    crate::write_atomic(std::path::Path::new(&out), hex(&out_bytes));
    Ok(())
}
