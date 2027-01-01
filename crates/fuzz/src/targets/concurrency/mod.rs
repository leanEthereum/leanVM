//! The `concurrency` group: the public API as an application drives it, from several threads at once, for many calls in
//! one process, and around `setup` and the memory mode. Every call must give the bytes it gives alone, in time, and
//! without a panic; a process must not grow its heap, threads or file descriptors from call to call.

use crate::targets::aggregation::{Inputs, Node, distinct, fixtures, kind, openings};
use crate::{Cost, Ctx, Finding, Outcome, Rng, Source, Target};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

mod api;
mod setup;
mod soak;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "concurrency-api",
        about: "several user threads call aggregate, verify, leanPCS commit, open and verify, LeanDA, leanSPHINCS and the memory mode at once, started together, staggered or from threads spawned mid-call: each gives its bytes alone, none panics, all end in time",
        cost: Cost::Heavy,
        run: api::run,
    },
    &Target {
        name: "concurrency-soak",
        about: "a cycle of public calls repeated in one process, some on fresh threads: after warm-up the heap, RSS, threads and file descriptors do not grow from cycle to cycle, and every cycle gives the first one's bytes",
        cost: Cost::Heavy,
        run: soak::run,
    },
    &Target {
        name: "concurrency-setup",
        about: "setup, set_num_threads and init again with the pool's count, 0 or another, the memory mode toggled between and during calls, fresh processes at 1 to 64 threads: the documented panic only, and the same bytes",
        cost: Cost::Heavy,
        run: setup::run,
    },
];

/// The process a `concurrency-setup` case starts, which runs one job at its own thread count.
static CHILD: Target = Target {
    name: "concurrency-child",
    about: "a job of `concurrency-setup` in a fresh process, its digest written where the parent reads it",
    cost: Cost::Heavy,
    run: setup::child,
};

/// The group's targets, and the child only in a process `concurrency-setup` started.
pub fn targets() -> Vec<&'static Target> {
    let mut all = TARGETS.to_vec();
    if std::env::var_os(setup::CHILD_OUT).is_some() {
        all.push(&CHILD);
    }
    all
}

/// Set once a case left threads blocked in the library: later cases of this process would inherit them.
static POISONED: AtomicBool = AtomicBool::new(false);

fn poisoned(ctx: &Ctx) -> bool {
    let p = POISONED.load(Ordering::Relaxed);
    if p {
        ctx.note("skipped: an earlier case of this process hung");
    }
    p
}

/// One public call, drawn whole before it runs so that it runs alike on any thread.
#[derive(Clone)]
pub enum Job {
    /// `lean_vm::aggregate` of a small node: its claims and proof, or its error.
    Aggregate(Box<Inputs>),
    /// `AggregateProof::verify` of an honest child against its claims, or against claims it does not cover.
    Verify(Box<Node>, aggregation::AggregateClaims),
    /// leanPCS `commit` then `open` of `2^vars` words from `seed`, and `verify` of the opening.
    Open { vars: usize, seed: u64 },
    /// `BlobMatrix::build` of blobs from the seeds, its root and the check of one cell.
    Da { seeds: Vec<u64>, cell: (usize, usize) },
    /// leanSPHINCS `key_gen`, `sign` and `verify` from a seed.
    Sphincs { seed: u64 },
    /// `lean_vm::set_low_memory`: no bytes, it must change no other call's.
    LowMemory(bool),
}

impl Job {
    /// A job drawn from `src`; `heavy` allows aggregations and the larger openings.
    pub fn draw(src: &mut Source, ctx: &Ctx, heavy: bool) -> Result<Job, Finding> {
        Ok(match src.weighted(&[if heavy { 3 } else { 0 }, 2, 3, 2, 1, 1]) {
            0 => {
                let f = fixtures(ctx)?;
                let mut inputs = Inputs {
                    rate: src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
                    ..Default::default()
                };
                let n = src.size(3);
                inputs.xmss = distinct(src, &f.xmss, n);
                let n = src.size(2);
                inputs.sphincs = distinct(src, &f.sphincs, n);
                if src.chance(1, 4) {
                    inputs.lean_pcs = openings(src, 1);
                }
                if src.chance(1, 4) {
                    inputs.blobs = vec![src.u64()];
                }
                if src.chance(1, 4) {
                    inputs.children.push(src.pick(&f.children).clone());
                }
                if inputs.xmss.is_empty() && inputs.sphincs.is_empty() && inputs.children.is_empty() {
                    inputs.xmss = distinct(src, &f.xmss, 1);
                }
                Job::Aggregate(Box::new(inputs))
            }
            1 => {
                let f = fixtures(ctx)?;
                let node = src.pick(&f.children).clone();
                let mut claims = node.0.clone();
                if src.bool() {
                    match src.below(3) {
                        0 if !claims.lean_xmss.is_empty() => {
                            claims.lean_xmss.pop();
                        }
                        1 => claims.da_commitment = claims.da_commitment.map_or(Some([7; 40]), |_| None),
                        _ => {
                            let (pk, message, _) = &f.xmss[f.xmss.len() - 1];
                            claims.lean_xmss.push((*pk, *message));
                        }
                    }
                }
                Job::Verify(Box::new(node), claims)
            }
            2 => Job::Open {
                vars: lean_pcs::MIN_VARIABLES + if heavy { src.below(4) } else { src.below(2) },
                seed: src.u64(),
            },
            3 => Job::Da {
                seeds: (0..src.range(1, 4)).map(|_| src.u64()).collect(),
                cell: (src.u64() as usize, src.u64() as usize),
            },
            4 => Job::Sphincs { seed: src.u64() },
            _ => Job::LowMemory(src.bool()),
        })
    }

    pub fn describe(&self) -> String {
        match self {
            Job::Aggregate(inputs) => format!("aggregate({})", inputs.describe()),
            Job::Verify(node, claims) => format!(
                "verify(child {} leanXMSS, own claims {})",
                node.0.lean_xmss.len(),
                node.0 == *claims
            ),
            Job::Open { vars, seed } => format!("leanPCS open({vars} variables, seed {seed:#x})"),
            Job::Da { seeds, .. } => format!("LeanDA({} blobs)", seeds.len()),
            Job::Sphincs { seed } => format!("leanSPHINCS(seed {seed:#x})"),
            Job::LowMemory(on) => format!("set_low_memory({on})"),
        }
    }

    /// Its kind, for a note or a finding's key.
    pub fn kind(&self) -> &'static str {
        match self {
            Job::Aggregate(_) => "aggregate",
            Job::Verify(..) => "verify",
            Job::Open { .. } => "leanPCS",
            Job::Da { .. } => "LeanDA",
            Job::Sphincs { .. } => "leanSPHINCS",
            Job::LowMemory(_) => "low memory",
        }
    }

    /// Run it: its bytes, or the error an aggregation gave.
    pub fn run(&self) -> Result<Vec<u8>, String> {
        match self {
            Job::Aggregate(inputs) => inputs.aggregate().map_err(|e| kind(&e)).map(|(claims, proof)| {
                let mut out = vec![u8::from(proof.verify(&claims))];
                out.extend(claims.to_bytes());
                out.extend(proof.to_bytes());
                out
            }),
            Job::Verify(node, claims) => Ok(vec![u8::from(node.1.verify(claims))]),
            Job::Open { vars, seed } => {
                let mut rng = Rng::new(*seed);
                let words: Vec<u64> = (0..1usize << vars).map(|_| rng.next_u64()).collect();
                let point: Vec<verifier::E> = (0..*vars)
                    .map(|_| verifier::E::new(rng.next_u64(), rng.next_u64(), rng.next_u64()))
                    .collect();
                let committed = lean_pcs::commit(words);
                let root = committed.commitment();
                let (claim, proof) = lean_pcs::open(committed, &point);
                let mut out = vec![u8::from(lean_pcs::verify(&claim, &proof))];
                out.extend(claim.encode());
                out.extend(root.root.0);
                out.extend(proof);
                Ok(out)
            }
            Job::Da { seeds, cell } => {
                let matrix = crate::targets::aggregation::blob_matrix(seeds).expect("1 to 3 blobs");
                let root = matrix.commitment();
                let (b, c) = (cell.0 % seeds.len(), cell.1 % lean_da::CELLS_PER_ROW);
                let symbols = matrix.cell(b, c).expect("in range");
                let path = matrix.merkle_path_for_cell(b, c).expect("in range");
                let mut out = root.to_vec();
                out.push(u8::from(lean_da::verify_cell(&root, seeds.len(), b, c, symbols, &path)));
                Ok(out)
            }
            Job::Sphincs { seed } => {
                let mut rng = Rng::new(*seed);
                let mut sk = [0u8; lean_sphincs::SECRET_KEY_LEN];
                rng.fill(&mut sk);
                let mut message = [0u8; lean_sphincs::MESSAGE_LEN];
                rng.fill(&mut message);
                let pk = lean_sphincs::key_gen(&sk);
                let signature = lean_sphincs::sign(&sk, &message);
                let mut out = pk.to_bytes().to_vec();
                out.push(u8::from(lean_sphincs::verify(&pk, &message, &signature)));
                out.extend(signature.to_bytes());
                Ok(out)
            }
            Job::LowMemory(on) => {
                lean_vm::set_low_memory(*on);
                Ok(Vec::new())
            }
        }
    }

    /// What its bytes must hold beside equality with another run: an honest call verifies.
    pub fn check(&self, out: &Result<Vec<u8>, String>) -> Outcome {
        let refused = |what: &str| {
            Err(Finding::high(
                format!("completeness: an honest {what} does not verify"),
                self.describe(),
            ))
        };
        match (self, out) {
            (Job::Aggregate(inputs), Ok(bytes)) => {
                if bytes.first() != Some(&1) {
                    return refused("aggregate");
                }
                if !bytes[1..].starts_with(&inputs.all_claims().to_bytes()) {
                    return Err(Finding::high(
                        "aggregation: the claims are not the inputs'",
                        self.describe(),
                    ));
                }
                Ok(())
            }
            (Job::Aggregate(_), Err(e)) => Err(Finding::high(
                format!("liveness: an honest aggregate fails: {e}"),
                self.describe(),
            )),
            (Job::Verify(node, claims), Ok(bytes)) if node.0 == *claims && bytes != &[1] => refused("child"),
            (Job::Open { .. }, Ok(bytes)) if bytes.first() != Some(&1) => refused("opening"),
            _ => Ok(()),
        }
    }
}

/// `f` with the pool's memory mode restored to the default after it, panic or not.
pub fn with_default_memory<T>(f: impl FnOnce() -> T) -> T {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            lean_vm::set_low_memory(false);
        }
    }
    let _restore = Restore;
    f()
}

/// A short digest of `bytes`, for a detail line.
pub fn digest(bytes: &Result<Vec<u8>, String>) -> String {
    match bytes {
        Ok(bytes) => keccak256::hash(bytes)[..8].iter().map(|b| format!("{b:02x}")).collect(),
        Err(e) => format!("error {e}"),
    }
}

/// How long a job may take beside others before it is a hang: far more than contention explains.
pub fn deadline(alone: Duration) -> Duration {
    (Duration::from_secs(120) + alone * 20).min(Duration::from_secs(1200))
}
