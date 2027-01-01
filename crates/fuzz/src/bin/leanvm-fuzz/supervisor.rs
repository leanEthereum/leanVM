//! The campaign: `jobs` worker processes at a time, each one target for one time slice, for as long as asked.
//!
//! Isolation is the point of the processes: a stack overflow, an abort, an allocation failure, a deadlock in the
//! thread pool or a runaway allocation kills or stalls one worker, which the supervisor records as a finding against
//! the case the worker announced, and replaces.

use crate::store::{CaseInput, Store};
use fuzz::{Finding, Severity, Target};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{Sender, channel};
use std::time::{Duration, Instant};

pub struct CampaignArgs {
    pub targets: Vec<&'static Target>,
    pub jobs: usize,
    pub duration: Option<Duration>,
    pub seed: u64,
    pub depth: u8,
    pub slice: Duration,
    /// `None` draws each worker's `LEANVM_NUM_THREADS`, so proofs run at many thread counts.
    pub threads: Option<usize>,
    /// The most threads a worker draws.
    pub max_threads: usize,
    pub mem_limit_mb: Option<u64>,
    pub timeout_scale: f64,
    pub weights: BTreeMap<String, u32>,
    /// The CPU tiers, one drawn per worker.
    pub tiers: Vec<String>,
}

#[derive(Default)]
struct TargetStats {
    cases: u64,
    micros: u128,
    findings: BTreeMap<&'static str, u64>,
    notes: u64,
    crashes: u64,
    hangs: u64,
    workers: u64,
    /// The largest peak heap of any case, in bytes.
    peak: u64,
}

/// The thread counts a worker draws from.
const THREAD_COUNTS: [usize; 11] = [1, 2, 3, 5, 7, 8, 13, 16, 32, 65, 129];

/// A target's share of worker time when `--weights` does not name it.
const DEFAULT_WEIGHT: u32 = 3;

/// How much worker time a new note is worth in power scheduling, in seconds, and the most a target's weight grows.
const NOTE_VALUE: f64 = 60.0;
const MAX_BOOST: f64 = 5.0;

struct Worker {
    id: String,
    target: &'static Target,
    child: Child,
    started: Instant,
    /// When the case it is running started, if it is in one.
    case_started: Option<Instant>,
    /// Whether its stdout closed: every line it wrote was read, so its last case is known.
    closed: bool,
    threads: usize,
    tier: String,
    /// The campaign's tiers, which decide whether it proves again in the base tier.
    tiers: String,
    last_rss_check: Instant,
}

impl Worker {
    fn env(&self) -> String {
        format!(
            "LEANVM_TIER={} LEANVM_NUM_THREADS={} {}={}",
            self.tier,
            self.threads,
            fuzz::pick::TIERS_ENV,
            self.tiers
        )
    }
}

/// Forward the worker's protocol lines, tagged with its id, then `None` when its stdout closes.
fn spawn_reader(id: String, stdout: std::process::ChildStdout, tx: Sender<(String, Option<String>)>) {
    std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if let Some(rest) = line.strip_prefix("@@FUZZ ") {
                let _ = tx.send((id.clone(), Some(rest.to_string())));
            }
        }
        let _ = tx.send((id, None));
    });
}

/// Resident memory of `pid`, in MiB.
fn rss_mb(pid: u32) -> Option<u64> {
    if let Ok(status) = std::fs::read_to_string(format!("/proc/{pid}/status")) {
        let kb: u64 = status
            .lines()
            .find_map(|l| l.strip_prefix("VmRSS:"))?
            .trim()
            .trim_end_matches("kB")
            .trim()
            .parse()
            .ok()?;
        return Some(kb / 1024);
    }
    let out = Command::new("ps")
        .args(["-o", "rss=", "-p", &pid.to_string()])
        .output()
        .ok()?;
    String::from_utf8_lossy(&out.stdout)
        .trim()
        .parse::<u64>()
        .ok()
        .map(|kb| kb / 1024)
}

/// A stable key for a dead worker, from the end of its stderr: the panic location, the kind of abort.
fn crash_key(stderr: &str, status: &str) -> String {
    let lines: Vec<&str> = stderr.lines().collect();
    // `fuzz/sanitize.sh`'s builds: the report ends with `SUMMARY: AddressSanitizer: <kind> <frame>`.
    if let Some(l) = lines
        .iter()
        .rev()
        .find(|l| l.starts_with("SUMMARY: ") && l.contains("Sanitizer"))
    {
        let summary = l.trim_start_matches("SUMMARY: ");
        return format!("sanitizer: {}", fuzz::findings::normalize(summary));
    }
    if lines.iter().any(|l| l.contains("has overflowed its stack")) {
        return "stack overflow".into();
    }
    if let Some(l) = lines.iter().rev().find(|l| l.contains("memory allocation of")) {
        return format!("allocation failure: {}", fuzz::findings::normalize(l));
    }
    if let Some(i) = lines.iter().rposition(|l| l.contains("panicked at")) {
        let location = lines[i]
            .split("panicked at")
            .nth(1)
            .unwrap_or("")
            .trim()
            .trim_end_matches(':');
        let location = fuzz::findings::repo_relative(location);
        let message = lines.get(i + 1).copied().unwrap_or("");
        return format!(
            "abort after panic at {location}: {}",
            fuzz::findings::normalize(message)
        );
    }
    format!("died: {status}")
}

fn tail(path: &Path, max: usize) -> String {
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let start = text.len().saturating_sub(max);
    let start = (start..text.len())
        .find(|&i| text.is_char_boundary(i))
        .unwrap_or(text.len());
    text[start..].to_string()
}

pub fn run(store: &Store, args: CampaignArgs) {
    let exe = std::env::current_exe().expect("own executable");
    let started = Instant::now();
    let (tx, rx) = channel();
    let mut workers: Vec<Worker> = Vec::new();
    let mut stats: BTreeMap<&'static str, TargetStats> =
        args.targets.iter().map(|t| (t.name, Default::default())).collect();
    let mut seed = fuzz::Rng::new(args.seed);
    let mut spawned = 0u64;
    let mut last_report = Instant::now();
    // Worker seconds per target.
    let mut busy_secs: BTreeMap<&'static str, f64> = BTreeMap::new();
    let mut stopping = false;

    loop {
        if args.duration.is_some_and(|d| started.elapsed() > d) && !stopping {
            stopping = true;
            for w in &mut workers {
                let _ = w.child.kill();
            }
        }
        while !stopping && workers.len() < args.jobs {
            // Power scheduling: the target with the least worker time per unit of weight goes next, and a target whose
            // time keeps reaching new notes weighs up to `MAX_BOOST` times more, so a long campaign drifts toward the
            // targets still discovering behaviour while every target keeps at least its base share.
            let share = |t: &Target| {
                let busy = busy_secs.get(t.name).copied().unwrap_or(0.0);
                let notes = stats[t.name].notes as f64;
                let boost = if busy > 0.0 {
                    (1.0 + NOTE_VALUE * notes / busy).min(MAX_BOOST)
                } else {
                    1.0
                };
                let weight = args.weights.get(t.name).copied().unwrap_or(DEFAULT_WEIGHT).max(1);
                busy / (weight as f64 * boost)
            };
            let target = *args
                .targets
                .iter()
                .min_by(|a, b| share(a).total_cmp(&share(b)))
                .expect("at least one target");
            let id = format!("w{spawned}");
            spawned += 1;
            let threads = args.threads.unwrap_or_else(|| {
                // Whatever the cores: a thread count past them still splits the work differently.
                let counts: Vec<usize> = THREAD_COUNTS
                    .iter()
                    .copied()
                    .filter(|&n| n <= args.max_threads)
                    .collect();
                counts.get(seed.index(counts.len())).copied().unwrap_or(1)
            });
            let tier = args.tiers[seed.index(args.tiers.len())].clone();
            let stderr = std::fs::File::create(store.worker_file(&id, "stderr")).expect("worker stderr");
            let worker_seed = seed.next_u64();
            let mut child = Command::new(&exe)
                .arg("worker")
                .args(["--target", target.name, "--id", &id, "--out"])
                .arg(&store.out)
                .args(["--seed", &worker_seed.to_string(), "--depth", &args.depth.to_string()])
                .args(["--max-secs", &args.slice.as_secs().to_string()])
                .env("LEANVM_NUM_THREADS", threads.to_string())
                .env("LEANVM_TIER", &tier)
                .env(fuzz::pick::TIERS_ENV, args.tiers.join(","))
                .env("RUST_BACKTRACE", "1")
                .envs(args.mem_limit_mb.map(|mb| (fuzz::MEM_LIMIT_ENV, mb.to_string())))
                .stdout(Stdio::piped())
                .stderr(stderr)
                .spawn()
                .expect("spawn worker");
            spawn_reader(id.clone(), child.stdout.take().unwrap(), tx.clone());
            stats.get_mut(target.name).unwrap().workers += 1;
            *busy_secs.entry(target.name).or_default() += 1.0;
            workers.push(Worker {
                id,
                target,
                child,
                started: Instant::now(),
                case_started: None,
                closed: false,
                threads,
                tier,
                tiers: args.tiers.join(","),
                last_rss_check: Instant::now(),
            });
        }
        if workers.is_empty() {
            break;
        }

        // Events, for at most a second before the workers are checked again.
        let tick = Instant::now();
        while let Ok((id, line)) = rx.recv_timeout(Duration::from_millis(200)) {
            if let Some(w) = workers.iter_mut().find(|w| w.id == id) {
                let Some(line) = line else {
                    w.closed = true;
                    continue;
                };
                let s = stats.get_mut(w.target.name).unwrap();
                let mut parts = line.split_whitespace();
                match parts.next() {
                    Some("START") => w.case_started = Some(Instant::now()),
                    Some("END") => {
                        w.case_started = None;
                        s.cases += 1;
                        s.micros += parts.nth(1).and_then(|m| m.parse::<u128>().ok()).unwrap_or(0);
                        if let Some(sev) = parts.next().and_then(Severity::parse) {
                            *s.findings.entry(sev.as_str()).or_default() += 1;
                        }
                        if let Some(peak) = parts.next().and_then(|p| p.parse::<u64>().ok()) {
                            s.peak = s.peak.max(peak);
                        }
                    }
                    Some("NOTE") => s.notes += parts.next().and_then(|c| c.parse().ok()).unwrap_or(0),
                    _ => {}
                }
            }
            if tick.elapsed() > Duration::from_secs(1) {
                break;
            }
        }

        // Dead, hung and bloated workers.
        let mut i = 0;
        while i < workers.len() {
            let w = &mut workers[i];
            let s = stats.get_mut(w.target.name).unwrap();
            let timeout = Duration::from_secs_f64(w.target.cost.timeout_secs() as f64 * args.timeout_scale);
            let exited = if w.closed {
                w.child.try_wait().ok().flatten()
            } else {
                None
            };
            let finding = if let Some(status) = exited {
                let crashed = !stopping && (w.case_started.is_some() || !status.success());
                crashed.then(|| {
                    s.crashes += 1;
                    let describe = describe_status(&status);
                    let stderr = tail(&store.worker_file(&w.id, "stderr"), 6000);
                    let detail = format!("worker {describe}\n\nstderr tail:\n{stderr}");
                    let key = crash_key(&stderr, &describe);
                    // A sanitizer's report is memory corruption or a data race: an honest run may compute wrong.
                    if key.starts_with("sanitizer") {
                        Finding::high(key, detail)
                    } else {
                        Finding::medium(key, detail)
                    }
                })
            } else {
                let finding = if w.case_started.is_some_and(|t| t.elapsed() > timeout) {
                    s.hangs += 1;
                    // A case that never returns is a liveness bug: its target's budget is generous.
                    let secs = timeout.as_secs();
                    let detail = format!("killed after {secs}s in one case, {}", w.env());
                    Some(Finding::high(format!("hang: one case over {secs}s"), detail))
                } else if let Some(limit) = args.mem_limit_mb
                    && w.last_rss_check.elapsed() > Duration::from_secs(2)
                {
                    w.last_rss_check = Instant::now();
                    rss_mb(w.child.id()).filter(|&rss| rss > limit).map(|rss| {
                        Finding::medium(
                            format!("memory: resident set over {limit} MiB"),
                            format!("killed at {rss} MiB resident, {}", w.env()),
                        )
                    })
                } else {
                    None
                };
                if finding.is_none() {
                    i += 1;
                    continue;
                }
                let _ = w.child.kill();
                let _ = w.child.wait();
                finding
            };
            if let Some(finding) = finding {
                record_dead(store, w, finding);
            }
            *busy_secs.entry(w.target.name).or_default() += w.started.elapsed().as_secs_f64();
            let _ = std::fs::remove_file(store.worker_file(&w.id, "case"));
            workers.remove(i);
        }

        if last_report.elapsed() > Duration::from_secs(10) {
            last_report = Instant::now();
            report(store, &stats, started.elapsed(), workers.len());
        }
    }
    report(store, &stats, started.elapsed(), 0);
}

fn describe_status(status: &std::process::ExitStatus) -> String {
    use std::os::unix::process::ExitStatusExt;
    match (status.code(), status.signal()) {
        (Some(code), _) => format!("exited with code {code}"),
        (_, Some(signal)) => format!("killed by signal {signal}"),
        _ => "died".into(),
    }
}

fn record_dead(store: &Store, w: &Worker, finding: Finding) {
    let case = std::fs::read(store.worker_file(&w.id, "case"))
        .map_or_else(|_| CaseInput::default(), |b| CaseInput::decode(&b));
    if store.record(w.target.name, &finding, &case, &w.env()) {
        eprintln!("NEW [{}] {}: {}", finding.severity.as_str(), w.target.name, finding.key);
    }
}

fn report(store: &Store, stats: &BTreeMap<&'static str, TargetStats>, elapsed: Duration, running: usize) {
    let mut table = format!(
        "elapsed {}s, {running} workers running\n{:<28} {:>10} {:>10} {:>7} {:>9} {:>6} {:>6} {:>6}  findings\n",
        elapsed.as_secs(),
        "target",
        "cases",
        "cases/s",
        "notes",
        "peak MiB",
        "crash",
        "hang",
        "spawns"
    );
    for (name, s) in stats {
        let rate = if s.micros > 0 {
            s.cases as f64 / (s.micros as f64 / 1e6)
        } else {
            0.0
        };
        let findings: Vec<String> = s.findings.iter().map(|(k, v)| format!("{k}:{v}")).collect();
        table += &format!(
            "{name:<28} {:>10} {:>10.1} {:>7} {:>9} {:>6} {:>6} {:>6}  {}\n",
            s.cases,
            rate,
            s.notes,
            s.peak >> 20,
            s.crashes,
            s.hangs,
            s.workers,
            findings.join(" ")
        );
    }
    let distinct = store.findings();
    let mut by_severity: BTreeMap<Severity, usize> = BTreeMap::new();
    for (severity, ..) in &distinct {
        *by_severity.entry(*severity).or_default() += 1;
    }
    let summary: Vec<String> = by_severity.iter().map(|(s, n)| format!("{} {n}", s.as_str())).collect();
    table += &format!(
        "distinct findings: {}\n",
        if summary.is_empty() {
            "none".into()
        } else {
            summary.join(", ")
        }
    );
    let _ = std::fs::write(store.out.join("stats.txt"), &table);
    eprintln!("{table}");
}
