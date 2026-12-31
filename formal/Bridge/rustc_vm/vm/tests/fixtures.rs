//! `leanvm_verify` against the deployed verifier (`verifier::verify_execution`) on the verifier
//! fixtures (`formal/Proofs/lean_vm/scripts/export-verifier-fixtures-rust.sh DIR`, `DIR` in `$VM_FIXTURES`,
//! else `/tmp/vmfix`) and on altered copies of each proof: cut, extended, a bit flipped at each end
//! and at pseudo-random positions.
//!
//! With `--cfg vm_asm`, `leanvm_verify_asm` is also the assembly of `../build.sh`, assembled and
//! linked in (`../../run/timing.sh`), and both tests run it too.

use std::fs;
use std::panic::{self, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::time::Instant;

#[cfg(vm_asm)]
unsafe extern "C" {
    fn leanvm_verify_asm(ctx: *mut u64) -> u64;
}

type Entry = unsafe extern "C" fn(*mut u64) -> u64;

/// The entries under test, by name: this crate as cargo compiles it, then the assembly if linked.
fn entries() -> Vec<(&'static str, Entry)> {
    #[allow(unused_mut)]
    let mut out: Vec<(&'static str, Entry)> = vec![("no_std", native_vm::leanvm_verify)];
    #[cfg(vm_asm)]
    out.push(("asm", leanvm_verify_asm));
    out
}

/// The areas of one call: the context and the working area.
struct Areas {
    ctx: [u64; 10],
    work: Vec<u64>,
}

impl Areas {
    fn new() -> Self {
        Self {
            ctx: [0; 10],
            work: vec![0xa5a5_a5a5_a5a5_a5a5; native_vm::WORK_WORDS],
        }
    }

    /// `entry` on the context `leanvm_verify` documents, `program` the prepared one.
    fn verify(&mut self, entry: Entry, program: &[u64], public: &[u64; 4], proof: &[u8]) -> u64 {
        let c = &mut self.ctx;
        c[0] = proof.as_ptr() as u64;
        c[1] = proof.len() as u64;
        c[2] = program.as_ptr() as u64;
        c[3] = program.len() as u64;
        c[4..8].copy_from_slice(public);
        c[8] = self.work.as_mut_ptr() as u64;
        c[9] = self.work.len() as u64;
        // SAFETY: the context and the areas it points to, as `leanvm_verify` asks.
        unsafe { entry(c.as_mut_ptr()) }
    }
}

/// The proof's altered copies, by name, the last `random` of them a bit flipped at a pseudo-random
/// position.
fn variants(proof: &[u8], random: usize) -> Vec<(String, Vec<u8>)> {
    let l = proof.len();
    let mut out = vec![
        ("honest".to_string(), proof.to_vec()),
        ("cut-1".into(), proof[..l - 1].to_vec()),
        ("cut-8".into(), proof[..l - 8].to_vec()),
        ("cut-front-16".into(), proof[16..].to_vec()),
        ("cut-half".into(), proof[..l / 2].to_vec()),
        ("cut-to-3".into(), proof[..3].to_vec()),
        ("cut-to-0".into(), Vec::new()),
        ("extra-1".into(), [proof, &[0]].concat()),
        ("extra-8".into(), [proof, &[0; 8]].concat()),
        ("extra-32".into(), [proof, &[0; 32]].concat()),
        ("extra-front-16".into(), [&[0; 16], proof].concat()),
    ];
    let scalar_bytes = verifier::E::ZERO.to_bytes().len();
    let rate = scalar_bytes * (1 + verifier::layout::N_TABLES);
    let root = rate + scalar_bytes;
    for (name, byte) in [
        ("first", 0),
        ("log-memory-mid", 8),
        ("log-memory-high", 16),
        ("rate", rate),
        ("root-first", root),
        ("root-last", root + 31),
        ("last", l - 1),
    ] {
        for bit in [0, 7] {
            let mut w = proof.to_vec();
            w[byte] ^= 1 << bit;
            out.push((format!("flip-{name}-bit-{bit}"), w));
        }
    }
    let mut state = 0x9e37_79b9_7f4a_7c15u64 ^ l as u64;
    for k in 0..random {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let bit = (state >> 11) as usize % (8 * l);
        let mut w = proof.to_vec();
        w[bit / 8] ^= 1 << (bit % 8);
        out.push((format!("random-{k}-bit-{bit}"), w));
    }
    out
}

/// What the crate `verifier` says of a proof; a panic is a rejection.
fn reference(bytecode: &verifier::Bytecode, public: &[u8; 32], proof: &[u8]) -> bool {
    panic::catch_unwind(AssertUnwindSafe(|| {
        verifier::verify_execution(bytecode, public, proof).is_ok()
    }))
    .unwrap_or(false)
}

/// A fixture: its name, bytecode words, their prepared program, public input, proof.
struct Fixture {
    name: String,
    words: Vec<u64>,
    prepared: Vec<u64>,
    public: [u8; 32],
    proof: Vec<u8>,
}

fn fixtures() -> Vec<Fixture> {
    let dir = PathBuf::from(std::env::var("VM_FIXTURES").unwrap_or_else(|_| "/tmp/vmfix".into()));
    let mut found: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e} (export the fixtures first)", dir.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("proof.bin").is_file())
        .collect();
    found.sort();
    assert!(!found.is_empty(), "no fixture under {}", dir.display());
    found
        .iter()
        .map(|path: &PathBuf| {
            let read = |file: &str| fs::read(Path::new(path).join(file)).unwrap();
            let bytecode = read("bytecode.bin");
            let words: Vec<u64> = bytecode
                .chunks_exact(8)
                .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
                .collect();
            Fixture {
                name: path.file_name().unwrap().to_string_lossy().into_owned(),
                prepared: native_vm::prepare(&words),
                words,
                public: read("public_input.bin").try_into().unwrap(),
                proof: read("proof.bin"),
            }
        })
        .collect()
}

fn public_words(public: &[u8; 32]) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(public[8 * i..8 * i + 8].try_into().unwrap()))
}

#[test]
fn agrees_with_the_deployed_verifier() {
    let random: usize = std::env::var("VM_RANDOM_FLIPS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(16);
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let mut areas = Areas::new();
    let (mut total, mut accepted, mut bad) = (0, 0, Vec::new());
    for f in fixtures() {
        let program = verifier::Bytecode::new(&f.words).unwrap();
        let public = public_words(&f.public);
        for (variant, proof) in variants(&f.proof, random) {
            let expect = reference(&program, &f.public, &proof);
            // The panic hook above is silent, so a rejected honest proof is reported with the disagreements.
            if !expect && variant == "honest" {
                bad.push(format!(
                    "{}/{variant}: the deployed verifier rejects the honest proof",
                    f.name
                ));
            }
            accepted += usize::from(expect);
            for (entry_name, entry) in entries() {
                let got = areas.verify(entry, &f.prepared, &public, &proof);
                total += 1;
                if got != u64::from(expect) {
                    bad.push(format!(
                        "{}/{variant} ({entry_name}): expected {}, got {got}",
                        f.name,
                        u8::from(expect)
                    ));
                }
            }
        }
    }
    panic::set_hook(hook);
    assert!(bad.is_empty(), "{} of {total} disagree:\n{}", bad.len(), bad.join("\n"));
    println!("{total} cases agree, {accepted} proofs accepted");
}

/// Times each entry and the deployed verifier on each fixture's honest proof, in this process:
/// `cargo test --release -- --ignored --nocapture timing`. `VM_REPS` runs of each, interleaved; the
/// best and the median, in milliseconds.
#[test]
#[ignore]
fn timing() {
    let reps: usize = std::env::var("VM_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(20);
    let mut areas = Areas::new();
    let entries = entries();
    let names: Vec<&str> = entries.iter().map(|(name, _)| *name).chain(["crate"]).collect();
    print!("{:24} {:>10}", "fixture", "bytes");
    for name in &names {
        print!(" {:>10} {:>10}", format!("{name} min"), format!("{name} med"));
    }
    println!();
    let mut totals = vec![(0.0, 0.0); names.len()];
    for f in fixtures() {
        let program = verifier::Bytecode::new(&f.words).unwrap();
        let public = public_words(&f.public);
        let mut samples = vec![Vec::with_capacity(reps); names.len()];
        for _ in 0..reps {
            for (k, (_, entry)) in entries.iter().enumerate() {
                let start = Instant::now();
                assert_eq!(areas.verify(*entry, &f.prepared, &public, &f.proof), 1);
                samples[k].push(start.elapsed().as_secs_f64() * 1e3);
            }
            let start = Instant::now();
            verifier::verify_execution(&program, &f.public, &f.proof).unwrap();
            samples[entries.len()].push(start.elapsed().as_secs_f64() * 1e3);
        }
        print!("{:24} {:10}", f.name, f.proof.len());
        for (sample, total) in samples.iter_mut().zip(&mut totals) {
            sample.sort_by(f64::total_cmp);
            let (min, median) = (sample[0], sample[sample.len() / 2]);
            *total = (total.0 + min, total.1 + median);
            print!(" {min:10.3} {median:10.3}");
        }
        println!();
    }
    print!("{:24} {:10}", "total", "");
    for (min, median) in &totals {
        print!(" {min:10.3} {median:10.3}");
    }
    println!();
}
