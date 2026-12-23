//! `guest-export <lean_vm dir> [--check]`: write the guest's Lean data under `<lean_vm dir>`
//! (paths relative to `lean_vm/`), or with `--check` fail when any file differs from what is
//! there. Stale `Bytecode*.lean` and `AdviceHints*.lean` modules are removed on write and reported on check.
//!
//! `LEANVM_GUEST_DIFF=<dir> [LEANVM_GUEST_EXEC=<dir>] guest-export --guest-diff`: the guest-diff cases instead
//! (`lean_export::guest_diff`).
//!
//! `guest-export <lean_vm dir> --placeholders K [--check]` writes only what the Lean back end compiles the guest from,
//! the guest's configuration `Placeholders.lean` (`placeholder_map` at the log size `K`), reading nothing of the
//! compiled guest.
//!
//! `guest-export <lean_vm dir> --sources` prints the hash of the sources the guest is compiled from.

#[path = "../../../../../../crates/aggregation/guest_sources.rs"]
mod guest_sources;

use leanvm_guest_export::lean_export;
use std::collections::BTreeSet;
use std::path::Path;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--guest-diff") {
        lean_export::guest_diff::run();
        return;
    }
    const USAGE: &str = "usage: guest-export <lean_vm dir> [--placeholders K | --sources] [--check]";
    let check = args.iter().any(|a| a == "--check");
    let placeholders = args
        .iter()
        .position(|a| a == "--placeholders")
        .map(|i| args.get(i + 1).and_then(|k| k.parse::<usize>().ok()).expect(USAGE));
    let root = args
        .iter()
        .enumerate()
        .find(|&(i, a)| !a.starts_with("--") && (i == 0 || args[i - 1] != "--placeholders"))
        .map(|(_, a)| a)
        .expect(USAGE);
    let root = Path::new(root);
    if args.iter().any(|a| a == "--sources") {
        let leanvm = root.join("../../..");
        println!("{}", guest_sources::hash(&leanvm, &guest_sources::files(&leanvm)));
        return;
    }

    let files = if let Some(kbc) = placeholders {
        lean_export::config::files(kbc)
    } else {
        let t = std::time::Instant::now();
        let guest = lean_export::guest();
        eprintln!(
            "guest: 2^{} slots, {} instructions of code, {} functions ({:.1?})",
            guest.prog.len().trailing_zeros(),
            guest.code_len(),
            guest.fn_ranges.len(),
            t.elapsed()
        );
        lean_export::all_files()
    };

    // The chunk modules of an earlier export that this one does not write (it has fewer chunks); none under
    // `--placeholders`, which writes no chunk.
    let (offsets_dir, offsets) = lean_export::bytecode::OFFSETS.rsplit_once('/').unwrap();
    let chunked: [(&str, &[&str]); 2] =
        [(lean_export::bytecode::DATA, &["Bytecode", "AdviceHints"]), (offsets_dir, &[offsets])];
    let chunked = if placeholders.is_some() { &chunked[..0] } else { &chunked[..] };
    let mut stale = Vec::new();
    for &(dir, prefixes) in chunked {
        let ours = |n: &str| prefixes.iter().any(|p| n.starts_with(p)) && n.ends_with(".lean");
        let written: BTreeSet<String> = files
            .iter()
            .filter_map(|f| f.path.strip_prefix(&format!("{dir}/")).map(str::to_string))
            .filter(|n| ours(n))
            .collect();
        let present: BTreeSet<String> = std::fs::read_dir(root.join(dir))
            .map(|es| es.filter_map(|e| e.ok()?.file_name().into_string().ok()).filter(|n| ours(n)).collect())
            .unwrap_or_default();
        for extra in present.difference(&written) {
            if check {
                stale.push(format!("{dir}/{extra} (not generated)"));
            } else {
                std::fs::remove_file(root.join(dir).join(extra)).unwrap();
            }
        }
    }
    for f in &files {
        let path = root.join(&f.path);
        let same = std::fs::read_to_string(&path).ok().as_deref() == Some(f.text.as_str());
        if check {
            if !same {
                stale.push(f.path.clone());
            }
        } else if !same {
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, &f.text).unwrap();
        }
        eprintln!("{} {} ({} bytes)", if same { "=" } else if check { "!" } else { "w" }, f.path, f.text.len());
    }
    if !stale.is_empty() {
        eprintln!("stale; rerun guest-export without --check:");
        for s in &stale {
            eprintln!("  {s}");
        }
        std::process::exit(1);
    }
}
