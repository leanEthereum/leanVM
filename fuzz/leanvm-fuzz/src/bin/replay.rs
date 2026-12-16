//! `leanvm-fuzz-replay`: runs fuzz inputs in-process, one line each: path, outcome, milliseconds.
//!
//! ```text
//! leanvm-fuzz-replay --target T [--codec C] [--provers LIST] [--all-provers] [--time] [--max-inputs N]
//!                    [--list-provers] [--prune PATTERN] PATH...
//! ```
//!
//! `--prune PATTERN` runs each input catching its panic, deletes the inputs that panic (AFL++ will not start on a
//! crashing seed), and exits with 10 if a panic's message contains `PATTERN`: a sanity campaign's seeds found it.

use leanvm_fuzz::setup::allowed_provers;
use leanvm_fuzz::{Target, codec, fail_setup, setup, targets};
use std::panic::AssertUnwindSafe;
use std::path::{Path, PathBuf};
use std::time::Instant;

fn usage() -> ! {
    fail_setup(
        "usage: leanvm-fuzz-replay --target T [--codec C] [--provers LIST] [--all-provers] [--time] \
         [--max-inputs N] [--list-provers] [--prune PATTERN] PATH...",
    )
}

/// The inputs under `path`, recursively, skipping dotfiles, `README*` and `fuzzer_stats`.
fn walk(path: &Path, out: &mut Vec<PathBuf>) {
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
    if name.starts_with('.') || name.starts_with("README") || name.starts_with("fuzzer_stats") {
        return;
    }
    if path.is_dir() {
        for entry in std::fs::read_dir(path).unwrap_or_else(|e| fail_setup(&format!("{}: {e}", path.display()))) {
            walk(&entry.expect("a directory entry").path(), out);
        }
    } else {
        out.push(path.to_path_buf());
    }
}

fn percentile(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    sorted[((sorted.len() - 1) as f64 * p).round() as usize]
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut target, mut codec_name, mut all_provers, mut time, mut list, mut max_inputs) =
        (None, None, false, false, false, usize::MAX);
    let mut paths = Vec::new();
    let mut prune: Option<String> = None;
    let mut it = args.into_iter();
    while let Some(arg) = it.next() {
        let mut value = || it.next().unwrap_or_else(|| usage());
        match arg.as_str() {
            "--target" => target = Some(Target::parse(&value()).unwrap_or_else(|| usage())),
            "--codec" => codec_name = Some(value()),
            // SAFETY: single-threaded, before anything reads the environment.
            "--provers" => unsafe { std::env::set_var("LEANVM_FUZZ_PROVERS", value()) },
            "--all-provers" => all_provers = true,
            "--time" => time = true,
            "--list-provers" => list = true,
            "--max-inputs" => max_inputs = value().parse().unwrap_or_else(|_| usage()),
            "--prune" => prune = Some(value()),
            _ if arg.starts_with("--") => usage(),
            _ => paths.push(PathBuf::from(arg)),
        }
    }
    if list {
        for prover in allowed_provers() {
            println!("{}", prover.name());
        }
        return;
    }
    let target = target.unwrap_or_else(|| usage());
    let codec = match codec_name {
        Some(name) => codec::Codec::parse(&name).unwrap_or_else(|| usage()),
        None => codec::from_env(target),
    };
    let mut inputs = Vec::new();
    for path in &paths {
        walk(path, &mut inputs);
    }
    inputs.sort();
    inputs.truncate(max_inputs);
    let state = setup(target);
    let provers: Vec<Option<u8>> = if all_provers {
        (0..state.provers.len() as u8).map(Some).collect()
    } else {
        vec![None]
    };
    if let Some(pattern) = prune {
        let mut matched = false;
        for input in &inputs {
            let data = std::fs::read(input).unwrap_or_else(|e| fail_setup(&format!("{}: {e}", input.display())));
            let panicked = (0..state.provers.len() as u8).find_map(|p| {
                let run = std::panic::catch_unwind(AssertUnwindSafe(|| targets::run(state, codec, &data, Some(p))));
                run.err().map(|payload| {
                    let message = payload
                        .downcast_ref::<&str>()
                        .map(|s| s.to_string())
                        .or_else(|| payload.downcast_ref::<String>().cloned())
                        .unwrap_or_default();
                    format!("{message} [{}]", state.provers[usize::from(p)].name())
                })
            });
            if let Some(message) = panicked {
                matched |= message.contains(&pattern);
                println!("pruned {}: {message}", input.display());
                std::fs::remove_file(input).unwrap_or_else(|e| fail_setup(&format!("{}: {e}", input.display())));
            }
        }
        std::process::exit(if matched { 10 } else { 0 });
    }
    let mut times = Vec::new();
    for input in &inputs {
        let data = std::fs::read(input).unwrap_or_else(|e| fail_setup(&format!("{}: {e}", input.display())));
        for &prover in &provers {
            let start = Instant::now();
            let outcome = targets::run(state, codec, &data, prover);
            let ms = start.elapsed().as_secs_f64() * 1e3;
            times.push(ms);
            let outcome = outcome.map_or_else(|| "undecodable".to_string(), |o| format!("{o:?}"));
            let label = match prover {
                Some(p) => format!("{} [{}]", input.display(), state.provers[usize::from(p)].name()),
                None => input.display().to_string(),
            };
            println!("{label}\t{outcome}\t{ms:.1}");
        }
    }
    if time {
        times.sort_by(f64::total_cmp);
        println!(
            "p50_ms={:.1} p99_ms={:.1} max_ms={:.1}",
            percentile(&times, 0.5),
            percentile(&times, 0.99),
            times.last().copied().unwrap_or(0.0)
        );
    }
}
