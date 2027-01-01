//! `cargo leanvm-fuzz`: run a fuzzing campaign over leanVM, and triage what it finds. See `crates/fuzz/README.md`.

// The system allocator, counted: each case's peak heap is measured (`fuzz::resources`). Not `allocator::Jemalloc`, which
// never returns freed pages, so a worker's resident set would only grow and `--mem-limit-mb` would blame whichever
// case ran when it crossed the limit.
#[global_allocator]
static ALLOCATOR: fuzz::resources::Counting = fuzz::resources::Counting;

mod store;
mod supervisor;
mod worker;

use clap::{Parser, Subcommand};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Duration;
use store::{CaseInput, Store};

#[derive(Parser)]
#[command(about = "Fuzz leanVM: supervised workers, deduplicated findings, replayable cases")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Run a campaign until `--duration` (forever by default), resuming the corpus and findings in `--out`.
    Run {
        /// Comma-separated target names or prefixes (`soundness`, `isa-`), all by default.
        #[arg(long, default_value = "")]
        targets: String,
        /// Comma-separated target names or prefixes to leave out.
        #[arg(long, default_value = "")]
        exclude: String,
        #[arg(long, default_value = "fuzz-out")]
        out: PathBuf,
        /// Concurrent worker processes. Default: a quarter of the logical CPUs, since proofs use the pool.
        #[arg(long)]
        jobs: Option<usize>,
        /// `30m`, `8h`, `2d`; forever if omitted.
        #[arg(long, value_parser = parse_duration)]
        duration: Option<Duration>,
        /// Base seed; random if omitted (it is logged in `<out>/campaign.txt`).
        #[arg(long)]
        seed: Option<u64>,
        /// 0 smoke, 1 default, 2 heavy paths on every case.
        #[arg(long, default_value_t = 1)]
        depth: u8,
        /// Seconds a worker runs one target before the supervisor rotates it.
        #[arg(long, default_value_t = 600)]
        slice: u64,
        /// Each worker's `LEANVM_NUM_THREADS`; drawn per worker if omitted, 1 included.
        #[arg(long)]
        threads: Option<usize>,
        /// The most threads a worker draws, among 1, 2, 3, 5, 8, 16 and 32.
        #[arg(long, default_value_t = 32)]
        max_threads: usize,
        /// Kill and report a worker whose resident set exceeds this many MiB.
        #[arg(long)]
        mem_limit_mb: Option<u64>,
        /// Multiply every target's per-case timeout.
        #[arg(long, default_value_t = 1.0)]
        timeout_scale: f64,
        /// `target=weight,...`: shares of worker time, 3 for a target not listed. The guest's forgeries weigh least: the
        /// guest is proved correct in Lean, the Rust is not.
        #[arg(long, default_value = "aggregate-forge=1")]
        weights: String,
        /// Comma-separated CPU tiers, each worker in one of them (`LEANVM_TIER`). Default: every tier this build runs
        /// on this CPU.
        #[arg(long, default_value = "")]
        tiers: String,
    },
    /// List the targets.
    List,
    /// Replay one case in this process, loudly.
    Repro {
        target: String,
        /// A case file from `findings/`, a corpus entry or a libFuzzer artifact.
        #[arg(long)]
        input: Option<PathBuf>,
        /// A fresh case from this tail seed.
        #[arg(long)]
        seed: Option<u64>,
        #[arg(long, default_value = "fuzz-out")]
        out: PathBuf,
        #[arg(long, default_value_t = 1)]
        depth: u8,
        /// Print only the finding's key (for `minimize`).
        #[arg(long)]
        quiet: bool,
    },
    /// Shrink a case's input while it still reproduces the same finding key.
    Minimize {
        target: String,
        #[arg(long)]
        input: PathBuf,
        #[arg(long, default_value = "fuzz-out")]
        out: PathBuf,
        /// Where to write the smallest input (default: next to `--input`, `.min` appended).
        #[arg(long)]
        output: Option<PathBuf>,
    },
    /// Replay a campaign against this build: every recorded finding (fixed, still there, or changed?) and every corpus
    /// entry (a regression gate: each input that ever reached new behaviour, run again).
    Replay {
        #[arg(long, default_value = "fuzz-out")]
        out: PathBuf,
        /// Comma-separated target names or prefixes, all by default.
        #[arg(long, default_value = "")]
        targets: String,
        /// Only the recorded findings.
        #[arg(long)]
        findings_only: bool,
        /// Only the corpus.
        #[arg(long)]
        corpus_only: bool,
        /// Exit with status 1 if a finding at least this severe reproduces or appears (`critical`, `high`, `medium`, `low`).
        #[arg(long, default_value = "medium", value_parser = parse_severity)]
        fail_on: fuzz::Severity,
    },
    /// Prove every fixture at every rate in every tier this build runs here and print one digest line per proof.
    /// Proofs are deterministic: tiers that differ fail here, and two machines, thread counts or builds must print the
    /// same lines, which `--compare` checks against an earlier run's.
    Fingerprint {
        /// Only fixtures whose name contains this.
        #[arg(long, default_value = "")]
        filter: String,
        /// Compare with a file an earlier run wrote, exiting with status 1 on any difference.
        #[arg(long)]
        compare: Option<PathBuf>,
    },
    /// Summarize the findings of a campaign directory.
    Report {
        #[arg(long, default_value = "fuzz-out")]
        out: PathBuf,
        /// Exit with status 1 if any unsuppressed finding is at least this severe (`critical`, `high`, `medium`, `low`).
        #[arg(long, value_parser = parse_severity)]
        fail_on: Option<fuzz::Severity>,
    },
    /// Write cases for the Lean reference (`fuzz::lean`): a campaign's corpus replayed, then fresh cases, each run the
    /// `isa` group checks and each proof a target verifies written under `--export`, for `fuzz/lean-diff.py`.
    LeanExport {
        /// Comma-separated target names or prefixes.
        #[arg(
            long,
            default_value = "isa-,soundness-,diff-proof,diff-forge,diff-garbage,decode-vm-proof"
        )]
        targets: String,
        /// A campaign's `corpus/` directory, read only.
        #[arg(long)]
        corpus: Option<PathBuf>,
        #[arg(long)]
        export: PathBuf,
        /// This process's own campaign directory, for the targets' caches.
        #[arg(long, default_value = "fuzz-out")]
        out: PathBuf,
        /// Fresh cases after the corpus: a corpus entry cut at a random length, or nothing, then a tail seed.
        #[arg(long, default_value_t = 0)]
        fresh: usize,
        #[arg(long, default_value_t = 0)]
        seed: u64,
        /// Stop once this many proofs are written.
        #[arg(long, default_value_t = 20_000)]
        max_proofs: usize,
        /// `i/n`: the `i`-th of `n` processes sharing the cases.
        #[arg(long, default_value = "0/1")]
        shard: String,
        #[arg(long, default_value_t = 1)]
        depth: u8,
    },
    /// One worker process (the supervisor spawns these).
    #[command(hide = true)]
    Worker {
        #[arg(long)]
        target: String,
        #[arg(long)]
        id: String,
        #[arg(long)]
        out: PathBuf,
        #[arg(long)]
        seed: u64,
        #[arg(long)]
        depth: u8,
        #[arg(long)]
        max_secs: u64,
    },
}

fn parse_duration(s: &str) -> Result<Duration, String> {
    let (num, unit) = s.split_at(s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len()));
    let n: u64 = num.parse().map_err(|_| format!("bad duration `{s}`"))?;
    let unit = match unit {
        "" | "s" => 1,
        "m" => 60,
        "h" => 3600,
        "d" => 86400,
        _ => return Err(format!("bad duration unit in `{s}`")),
    };
    Ok(Duration::from_secs(n * unit))
}

fn parse_severity(s: &str) -> Result<fuzz::Severity, String> {
    fuzz::Severity::parse(s).ok_or_else(|| "a severity: critical, high, medium or low".into())
}

fn select(spec: &str, exclude: &str) -> Vec<&'static fuzz::Target> {
    let matches = |list: &str, name: &str| {
        list.split(',')
            .filter(|p| !p.is_empty())
            .any(|p| name.starts_with(p.trim()))
    };
    let chosen: Vec<_> = fuzz::all_targets()
        .into_iter()
        .filter(|t| spec.is_empty() || matches(spec, t.name))
        .filter(|t| !matches(exclude, t.name))
        .collect();
    assert!(
        !chosen.is_empty(),
        "no target matches `{spec}`; see `cargo leanvm-fuzz list`"
    );
    chosen
}

fn target(name: &str) -> &'static fuzz::Target {
    fuzz::find_target(name).unwrap_or_else(|| panic!("no target `{name}`; see `cargo leanvm-fuzz list`"))
}

/// Run `f` on a thread with a deep stack, for deep recursion on adversarial inputs.
fn with_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(f)
        .expect("spawn")
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e))
}

fn main() {
    let cli = Cli::parse();
    match cli.command {
        Command::Run {
            targets,
            exclude,
            out,
            jobs,
            duration,
            seed,
            depth,
            slice,
            threads,
            max_threads,
            mem_limit_mb,
            timeout_scale,
            weights,
            tiers,
        } => {
            let store = Store::new(&out);
            let seed = seed.unwrap_or_else(|| {
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos() as u64
            });
            let jobs = jobs.unwrap_or_else(|| (std::thread::available_parallelism().map_or(4, |n| n.get()) / 4).max(1));
            let weights: BTreeMap<String, u32> = weights
                .split(',')
                .filter_map(|kv| kv.split_once('='))
                .map(|(k, v)| (k.trim().to_string(), v.trim().parse().expect("weight")))
                .collect();
            let chosen = select(&targets, &exclude);
            let here: Vec<String> = fuzz::pick::tiers_here().into_iter().map(fuzz::pick::name).collect();
            let tiers: Vec<String> = if tiers.is_empty() {
                here
            } else {
                let tiers: Vec<String> = tiers.split(',').map(|t| t.trim().to_string()).collect();
                if let Some(t) = tiers.iter().find(|t| !here.contains(t)) {
                    panic!("--tiers {t}: this build runs {here:?} on this CPU");
                }
                tiers
            };
            let line = format!(
                "start seed={seed} jobs={jobs} depth={depth} tiers={} targets={}\n",
                tiers.join(","),
                chosen.iter().map(|t| t.name).collect::<Vec<_>>().join(",")
            );
            eprint!("{line}");
            store::append(&out.join("campaign.txt"), line.as_bytes());
            supervisor::run(
                &store,
                supervisor::CampaignArgs {
                    targets: chosen,
                    jobs,
                    duration,
                    seed,
                    depth,
                    slice: Duration::from_secs(slice),
                    threads,
                    max_threads,
                    mem_limit_mb,
                    timeout_scale,
                    weights,
                    tiers,
                },
            );
            print_report(&store);
        }
        Command::List => {
            for t in fuzz::all_targets() {
                println!(
                    "{:<30} {:<7} {}",
                    t.name,
                    format!("{:?}", t.cost).to_lowercase(),
                    t.about
                );
            }
        }
        Command::Repro {
            target: name,
            input,
            seed,
            out,
            depth,
            quiet,
        } => {
            let t = target(&name);
            let case = match (input, seed) {
                (Some(path), _) => CaseInput::decode(&std::fs::read(&path).expect("read input")),
                (None, Some(seed)) => CaseInput {
                    prefix: Vec::new(),
                    tail_seed: Some(seed),
                },
                (None, None) => panic!("give --input or --seed"),
            };
            if !quiet {
                // SAFETY: single threaded here, before any worker thread exists.
                unsafe { std::env::set_var("LEANVM_FUZZ_SHOW_PANICS", "1") };
            }
            fuzz::pick::init();
            let store = Store::new(&out);
            let result = with_big_stack(move || {
                let ctx = fuzz::Ctx::new(store.cache_dir(), depth);
                fuzz::run_case(t, &mut case.source(), &ctx)
            });
            match (&result.finding, quiet) {
                (Some(f), true) => println!("{}", f.key),
                (Some(f), false) => {
                    println!("{f}");
                    println!("notes: {:?}", result.notes);
                    std::process::exit(1);
                }
                (None, true) => println!("-"),
                (None, false) => println!("no finding; notes: {:?}", result.notes),
            }
        }
        Command::Replay {
            out,
            targets,
            findings_only,
            corpus_only,
            fail_on,
        } => {
            let store = Store::new(&out);
            let chosen = select(&targets, "");
            let mut failing = false;
            if !corpus_only {
                failing |= replay_findings(&store, &chosen, fail_on);
            }
            if !findings_only {
                fuzz::pick::init();
                failing |= with_big_stack(move || replay_corpus(&store, &chosen, fail_on));
            }
            if failing {
                std::process::exit(1);
            }
        }
        Command::Minimize {
            target: name,
            input,
            out,
            output,
        } => minimize(&name, &input, &out, output),
        Command::Fingerprint { filter, compare } => {
            fuzz::pick::init();
            let (lines, differ) = with_big_stack(move || fingerprint(&filter));
            for line in &lines {
                println!("{line}");
            }
            let mut failing = !differ.is_empty();
            for line in &differ {
                eprintln!("TIERS DIFFER {line}");
            }
            if let Some(path) = compare {
                let before = std::fs::read_to_string(&path).expect("read the earlier fingerprint");
                let before: BTreeSet<&str> = before.lines().collect();
                let now: BTreeSet<&str> = lines.iter().map(String::as_str).collect();
                for line in before.difference(&now) {
                    eprintln!("- {line}");
                    failing = true;
                }
                for line in now.difference(&before) {
                    eprintln!("+ {line}");
                    failing = true;
                }
            }
            if failing {
                std::process::exit(1);
            }
        }
        Command::Report { out, fail_on } => {
            let store = Store::new(&out);
            print_report(&store);
            if let Some(level) = fail_on
                && store.findings().iter().any(|(severity, ..)| *severity <= level)
            {
                std::process::exit(1);
            }
        }
        Command::LeanExport {
            targets,
            corpus,
            export,
            out,
            fresh,
            seed,
            max_proofs,
            shard,
            depth,
        } => {
            fuzz::pick::init();
            let (shard, shards) = shard
                .split_once('/')
                .and_then(|(i, n)| Some((i.parse::<usize>().ok()?, n.parse::<usize>().ok()?)))
                .expect("--shard i/n");
            let chosen = select(&targets, "");
            let mut cases: Vec<(&'static fuzz::Target, String, CaseInput)> = Vec::new();
            let mut prefixes: BTreeMap<&str, Vec<Vec<u8>>> = BTreeMap::new();
            for t in &chosen {
                let Some(corpus) = &corpus else { break };
                let mut entries: Vec<PathBuf> = std::fs::read_dir(corpus.join(t.name))
                    .map(|d| {
                        d.filter_map(|e| e.ok().map(|e| e.path()))
                            .filter(|p| p.extension().is_some_and(|x| x == "bin"))
                            .collect()
                    })
                    .unwrap_or_default();
                entries.sort();
                for path in entries {
                    let Ok(bytes) = std::fs::read(&path) else { continue };
                    let case = CaseInput::decode(&bytes);
                    prefixes.entry(t.name).or_default().push(case.prefix.clone());
                    cases.push((t, format!("corpus {}", path.display()), case));
                }
            }
            let mut rng = fuzz::Rng::new(seed);
            for i in 0..fresh {
                let t = chosen[rng.index(chosen.len())];
                let prefix = match prefixes.get(t.name) {
                    Some(p) if rng.below(4) != 0 => {
                        let p = &p[rng.index(p.len())];
                        p[..rng.index(p.len() + 1)].to_vec()
                    }
                    _ => Vec::new(),
                };
                let tail_seed = rng.next_u64();
                cases.push((
                    t,
                    format!("fresh {seed}/{i} tail {tail_seed}"),
                    CaseInput {
                        prefix,
                        tail_seed: Some(tail_seed),
                    },
                ));
            }
            let cases: Vec<_> = cases
                .into_iter()
                .enumerate()
                .filter(|(i, _)| i % shards == shard)
                .map(|(_, c)| c)
                .collect();
            fuzz::lean::arm(&export, max_proofs);
            let store = Store::new(&out);
            with_big_stack(move || {
                let ctx = fuzz::Ctx::new(store.cache_dir(), depth);
                let total = cases.len();
                for (n, (t, name, case)) in cases.into_iter().enumerate() {
                    fuzz::lean::set_context(&format!("{} {name}", t.name));
                    let result = fuzz::run_case(t, &mut case.source(), &ctx);
                    let (runs, proofs) = fuzz::lean::counts();
                    let finding = result
                        .finding
                        .map_or(String::new(), |f| format!(" finding {:?} {}", f.severity, f.key));
                    eprintln!("[{n}/{total}] {} {name}: {runs} runs, {proofs} proofs{finding}", t.name);
                    if proofs >= max_proofs {
                        break;
                    }
                }
            });
        }
        Command::Worker {
            target: name,
            id,
            out,
            seed,
            depth,
            max_secs,
        } => {
            fuzz::pick::init();
            let t = target(&name);
            with_big_stack(move || {
                worker::run(
                    &Store::new(&out),
                    worker::WorkerArgs {
                        target: t,
                        id,
                        seed,
                        depth,
                        max_time: Duration::from_secs(max_secs),
                    },
                )
            });
        }
    }
}

fn print_report(store: &Store) {
    let findings = store.findings();
    if findings.is_empty() {
        println!("no findings in {}", store.out.display());
        return;
    }
    for (severity, target, key, hits, dir) in findings {
        println!(
            "[{:<8}] {target:<28} x{hits:<6} {key}\n           {}",
            severity.as_str(),
            dir.display()
        );
    }
}

/// Each recorded finding's first case, in a subprocess so a crash is reported rather than fatal: whether it still gives
/// its key. Returns whether one at least `level` still does.
fn replay_findings(store: &Store, targets: &[&'static fuzz::Target], level: fuzz::Severity) -> bool {
    let scratch = std::env::temp_dir().join(format!("leanvm-fuzz-replay-{}", std::process::id()));
    let (mut fixed, mut still, mut changed, mut failing) = (0, 0, 0, false);
    for (severity, target, key, _, dir) in store.findings() {
        if !targets.iter().any(|t| t.name == target) {
            continue;
        }
        let Some(case) = std::fs::read_dir(&dir)
            .into_iter()
            .flatten()
            .filter_map(Result::ok)
            .map(|e| e.path())
            .find(|p| p.file_name().is_some_and(|n| n.to_string_lossy().starts_with("case-")))
        else {
            continue;
        };
        let input = std::fs::read(&case).expect("read case");
        let now = key_of(&target, &input, &store.out, &scratch);
        let verdict = if now == "-" {
            fixed += 1;
            "fixed  "
        } else if now == key || (process_level(&key) && now.starts_with("crash")) {
            still += 1;
            failing |= severity <= level;
            "STILL  "
        } else {
            changed += 1;
            failing |= severity <= level;
            "CHANGED"
        };
        println!("{verdict} [{:<8}] {target:<28} {key}", severity.as_str());
        if verdict == "CHANGED" {
            println!("        now: {now}");
        }
    }
    let _ = std::fs::remove_file(scratch);
    println!("findings: {fixed} fixed, {still} still reproduce, {changed} changed");
    failing
}

/// Every corpus entry of `targets`, once, in this process. Returns whether a finding at least `level` appeared.
fn replay_corpus(store: &Store, targets: &[&'static fuzz::Target], level: fuzz::Severity) -> bool {
    let ctx = fuzz::Ctx::new(store.cache_dir(), 1);
    let mut failing = false;
    for target in targets {
        let corpus = store.corpus(target.name);
        if corpus.is_empty() {
            continue;
        }
        let t = std::time::Instant::now();
        let mut keys: BTreeMap<String, (fuzz::Severity, usize)> = BTreeMap::new();
        for input in &corpus {
            let result = fuzz::run_case(target, &mut CaseInput::decode(input).source(), &ctx);
            if let Some(f) = result.finding {
                keys.entry(f.key).or_insert((f.severity, 0)).1 += 1;
            }
        }
        println!(
            "{:<28} {:>6} entries {:>8.1}s  {}",
            target.name,
            corpus.len(),
            t.elapsed().as_secs_f64(),
            if keys.is_empty() { "ok" } else { "FINDINGS" }
        );
        for (key, (severity, n)) in keys {
            failing |= severity <= level && !store.suppressed(target.name, &key);
            println!("    [{:<8}] x{n:<5} {key}", severity.as_str());
        }
    }
    failing
}

/// One line per fixture and rate: its cycles and the first 16 hex digits of the Keccak of its bytecode and of its
/// proof. Each proof is made in every tier this build runs here: the second list names those whose tiers differ.
fn fingerprint(filter: &str) -> (Vec<String>, Vec<String>) {
    let hex = |bytes: &[u8]| -> String { keccak256::hash(bytes)[..8].iter().map(|b| format!("{b:02x}")).collect() };
    let ctx = fuzz::Ctx::new(std::env::temp_dir().join("leanvm-fuzz-fingerprint"), 1);
    let (mut lines, mut differ) = (Vec::new(), Vec::new());
    for fixture in fuzz::honest::fixtures(&ctx).iter().filter(|f| f.name.contains(filter)) {
        let bytecode = hex(format!("{:?}", fixture.program.prog).as_bytes());
        for rate in verifier::MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE {
            let digests: Vec<(String, String)> = fuzz::pick::tiers_here()
                .into_iter()
                .map(|tier| {
                    let proof = dispatch::__with_tier(tier, || {
                        fuzz::honest::prove(&fixture.program, &fixture.witness, fixture.public_input, rate)
                    });
                    let digest = match proof {
                        Ok((proof, _)) => hex(&proof),
                        Err(e) => format!("refused: {e}"),
                    };
                    (fuzz::pick::name(tier), digest)
                })
                .collect();
            let line = format!(
                "{}\trate {rate}\tcycles {}\tbytecode {bytecode}\tproof {}",
                fixture.name, fixture.stats.cycles, digests[0].1
            );
            if digests.iter().any(|(_, d)| *d != digests[0].1) {
                differ.push(format!("{line}\t{digests:?}"));
            }
            lines.push(line);
        }
    }
    (lines, differ)
}

/// How long one replayed case may run before it counts as the hang it may be.
const KEY_TIMEOUT: Duration = Duration::from_secs(600);

/// Whether a key was recorded by the supervisor for a dead or killed worker, rather than returned by the target: such
/// a finding reproduces as a crash or a timeout, not as its key.
fn process_level(key: &str) -> bool {
    [
        "stack overflow",
        "died",
        "abort after panic",
        "hang",
        "memory",
        "allocation failure",
    ]
    .iter()
    .any(|p| key.starts_with(p))
}

/// The finding key `input` reproduces, from a subprocess so crashes count.
fn key_of(name: &str, input: &[u8], out: &Path, scratch: &Path) -> String {
    std::fs::write(scratch, input).expect("write scratch input");
    let stdout_file = scratch.with_extension("stdout");
    let mut child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["repro", name, "--quiet", "--input"])
        .arg(scratch)
        .arg("--out")
        .arg(out)
        .stdout(std::fs::File::create(&stdout_file).expect("repro stdout"))
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("run repro");
    let deadline = std::time::Instant::now() + KEY_TIMEOUT;
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait for repro") {
            break status;
        }
        if std::time::Instant::now() > deadline {
            let _ = child.kill();
            let _ = child.wait();
            return "crash: timeout".to_string();
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let stdout = std::fs::read_to_string(&stdout_file).unwrap_or_default();
    let _ = std::fs::remove_file(stdout_file);
    match stdout.lines().last() {
        Some(key) if status.success() => key.to_string(),
        _ => format!("crash: {status}"),
    }
}

/// Delta debugging on the input bytes: remove chunks, then zero bytes, keeping each edit that keeps the key.
fn minimize(name: &str, input: &Path, out: &Path, output: Option<PathBuf>) {
    let case = CaseInput::decode(&std::fs::read(input).expect("read input"));
    let scratch = std::env::temp_dir().join(format!("leanvm-fuzz-min-{}", std::process::id()));
    let mut best = case.encode();
    let key = key_of(name, &best, out, &scratch);
    assert_ne!(key, "-", "the input does not reproduce a finding");
    println!("key: {key}");
    // A case without a tail seed, or whose prefix alone keeps the key, shrinks as raw bytes.
    if case.tail_seed.is_some() && key_of(name, &case.prefix, out, &scratch) != key {
        println!("the finding needs its tail seed; keeping the case file");
    } else {
        best = case.prefix;
        let mut chunk = best.len().next_power_of_two();
        while chunk >= 1 {
            let mut i = 0;
            while i < best.len() {
                let mut candidate = best.clone();
                candidate.drain(i..(i + chunk).min(best.len()));
                if key_of(name, &candidate, out, &scratch) == key {
                    best = candidate;
                    println!("{} bytes", best.len());
                } else {
                    i += chunk;
                }
            }
            chunk /= 2;
        }
        for i in 0..best.len() {
            if best[i] != 0 {
                let mut candidate = best.clone();
                candidate[i] = 0;
                if key_of(name, &candidate, out, &scratch) == key {
                    best = candidate;
                }
            }
        }
    }
    let output = output.unwrap_or_else(|| input.with_extension("min"));
    std::fs::write(&output, &best).expect("write output");
    let _ = std::fs::remove_file(scratch);
    println!("{} bytes: {}", best.len(), output.display());
}
