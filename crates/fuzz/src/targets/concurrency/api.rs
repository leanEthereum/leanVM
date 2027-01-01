//! `concurrency-api`: jobs of the public API on several user threads of one process at once. Some start together,
//! some later, some on a thread another job's thread spawns just before its own call, some on another job's thread
//! after it. Each must give the bytes it gives alone; a panic or a job still running long past its time alone is a
//! finding.

use super::{Job, POISONED, deadline, digest, poisoned, with_default_memory};
use crate::{Ctx, Finding, Outcome, Source};
use std::any::Any;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::sync::mpsc::{Sender, channel};
use std::time::{Duration, Instant};

/// How a job starts.
#[derive(Clone, Copy, Debug)]
enum Start {
    /// On its own thread, this long after the first.
    After(Duration),
    /// On a thread that job `j`'s thread spawns right before its call.
    SpawnedBy(usize),
    /// On job `j`'s thread, once its call returns.
    Then(usize),
}

/// Each job's bytes or error, in job order.
type Outs = Vec<Result<Vec<u8>, String>>;

type Ran = (usize, Result<Result<Vec<u8>, String>, Box<dyn Any + Send>>, Duration);

struct Plan {
    jobs: Vec<Job>,
    starts: Vec<Start>,
}

impl Plan {
    fn children(&self, i: usize, spawned: bool) -> impl Iterator<Item = usize> + '_ {
        (0..self.jobs.len()).filter(move |&c| match self.starts[c] {
            Start::SpawnedBy(j) => spawned && j == i,
            Start::Then(j) => !spawned && j == i,
            Start::After(_) => false,
        })
    }

    /// Job `i` on this thread: the threads it spawns first, then its call, then the jobs that follow it here.
    fn go(self: &Arc<Self>, i: usize, tx: &Sender<Ran>) {
        for c in self.children(i, true) {
            let (plan, tx) = (self.clone(), tx.clone());
            std::thread::spawn(move || plan.go(c, &tx));
        }
        let t = Instant::now();
        let out = catch_unwind(AssertUnwindSafe(|| self.jobs[i].run()));
        let _ = tx.send((i, out, t.elapsed()));
        for c in self.children(i, false) {
            self.go(c, tx);
        }
    }
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    if poisoned(ctx) {
        return Ok(());
    }
    let n = src.range(2, if ctx.depth >= 2 { 10 } else { 6 });
    let mut jobs = Vec::with_capacity(n);
    let mut starts = Vec::with_capacity(n);
    for i in 0..n {
        jobs.push(Job::draw(src, ctx, true)?);
        starts.push(match (i, src.below(5)) {
            (0, _) | (_, 0 | 1) => Start::After(Duration::ZERO),
            (_, 2) => Start::After(Duration::from_millis(src.below(400) as u64)),
            (_, 3) => Start::SpawnedBy(src.below(i)),
            _ => Start::Then(src.below(i)),
        });
    }
    let aggregates = jobs.iter().filter(|j| matches!(j, Job::Aggregate(_))).count();
    ctx.note(format!("{aggregates} aggregates at once"));
    for (job, start) in jobs.iter().zip(&starts) {
        let start = match start {
            Start::After(d) if d.is_zero() => "together",
            Start::After(_) => "staggered",
            Start::SpawnedBy(_) => "spawned mid-call",
            Start::Then(_) => "after another on its thread",
        };
        ctx.note(format!("{} {start}", job.kind()));
    }
    let plan = Arc::new(Plan { jobs, starts });
    let describe = || {
        let lines: Vec<String> = (plan.jobs.iter().zip(&plan.starts))
            .enumerate()
            .map(|(i, (job, start))| format!("  {i}: {start:?} {}", job.describe()))
            .collect();
        format!("{}\n{}", crate::pick::case_env(), lines.join("\n"))
    };

    with_default_memory(|| {
        let concurrent_first = src.chance(1, 4);
        let mut alone = None;
        if !concurrent_first {
            alone = Some(run_alone(&plan, &describe)?);
        }
        let limit = alone
            .as_ref()
            .map_or(Duration::from_secs(1200), |(_, total)| deadline(*total));
        let together = run_together(&plan, limit, &describe)?;
        let (alone, _) = match alone {
            Some(alone) => alone,
            None => run_alone(&plan, &describe)?,
        };
        for (i, job) in plan.jobs.iter().enumerate() {
            if matches!(job, Job::LowMemory(_)) {
                continue;
            }
            job.check(&alone[i]).map_err(|f| f.in_context("alone"))?;
            if together[i] != alone[i] {
                return Err(Finding::high(
                    format!("concurrency: a {} gives other bytes beside other calls", job.kind()),
                    format!(
                        "job {i}: alone {}, concurrently {}\n{}",
                        digest(&alone[i]),
                        digest(&together[i]),
                        describe()
                    ),
                ));
            }
        }
        Ok(())
    })
}

/// Each job in turn on this thread: its bytes, and the time they all took.
fn run_alone(plan: &Plan, describe: &dyn Fn() -> String) -> Result<(Outs, Duration), Finding> {
    let t = Instant::now();
    let out = crate::catch(|| {
        (plan.jobs.iter())
            .map(|job| match job {
                Job::LowMemory(_) => Ok(Vec::new()),
                job => job.run(),
            })
            .collect()
    })
    .map_err(|f| {
        let detail = format!("{}\n{}", f.detail, describe());
        Finding::high(format!("public API, alone: {}", f.key), detail)
    })?;
    lean_vm::set_low_memory(false);
    Ok((out, t.elapsed()))
}

/// The jobs as the plan starts them: each one's bytes, a panic or a job past `limit` a finding.
fn run_together(plan: &Arc<Plan>, limit: Duration, describe: &dyn Fn() -> String) -> Result<Outs, Finding> {
    let n = plan.jobs.len();
    let caught = crate::catch(|| {
        let (tx, rx) = channel::<Ran>();
        let t = Instant::now();
        let launcher = {
            let (plan, tx) = (plan.clone(), tx.clone());
            std::thread::spawn(move || {
                let mut roots: Vec<(Duration, usize)> = (0..plan.jobs.len())
                    .filter_map(|i| match plan.starts[i] {
                        Start::After(d) => Some((d, i)),
                        _ => None,
                    })
                    .collect();
                roots.sort();
                for (d, i) in roots {
                    if let Some(wait) = d.checked_sub(t.elapsed()) {
                        std::thread::sleep(wait);
                    }
                    let (plan, tx) = (plan.clone(), tx.clone());
                    std::thread::spawn(move || plan.go(i, &tx));
                }
            })
        };
        drop(tx);
        let mut out: Vec<Option<Ran>> = (0..n).map(|_| None).collect();
        let mut first_panic = None;
        while out.iter().any(Option::is_none) {
            let left = limit.saturating_sub(t.elapsed());
            match rx.recv_timeout(left) {
                Ok((i, Err(payload), d)) => {
                    first_panic.get_or_insert(payload);
                    out[i] = Some((i, Ok(Err("panicked".into())), d));
                }
                Ok(ran) => {
                    let i = ran.0;
                    out[i] = Some(ran);
                }
                Err(_) => {
                    // Threads blocked in the library stay blocked: this process runs no more cases.
                    POISONED.store(true, Ordering::Relaxed);
                    let stuck: Vec<String> = (0..n)
                        .filter(|&i| out[i].is_none())
                        .map(|i| format!("{i}: {}", plan.jobs[i].describe()))
                        .collect();
                    let kinds: std::collections::BTreeSet<&str> = (0..n)
                        .filter(|&i| out[i].is_none())
                        .map(|i| plan.jobs[i].kind())
                        .collect();
                    return Err(Finding::high(
                        format!(
                            "concurrency: calls hang beside each other ({})",
                            kinds.into_iter().collect::<Vec<_>>().join(", ")
                        ),
                        format!("still running after {limit:?}: {}\n{}", stuck.join("; "), describe()),
                    ));
                }
            }
        }
        let _ = launcher.join();
        if let Some(payload) = first_panic {
            // Re-raised here, the panic hook's record of the first panic names where it was raised.
            resume_unwind(payload);
        }
        Ok(out
            .into_iter()
            .map(|r| r.expect("every job reported").1.expect("no panic left"))
            .collect())
    });
    match caught {
        Ok(result) => result,
        Err(f) => Err(Finding::high(
            format!("concurrency: {}", f.key),
            format!("{}\n{}", f.detail, describe()),
        )),
    }
}
