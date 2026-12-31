//! The prover, compiled once more per CPU tier (`crates/tiers`), run in the fastest tier this CPU supports.

/// The memory modes of the proofs ([`TieredProver::set_memory`]).
#[doc(hidden)]
pub use base::Memory;
use isa::{Program, Stats};
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock, PoisonError};
use verifier::{E, WhirConfig};

/// The prover, dispatched on the CPU: what the shared crates (`aggregation`, `lean_pcs`, `lean_vm`) prove and dispatch
/// through.
pub struct TieredProver;

macro_rules! tiers {
    ($(#[$cfg:meta] $tier:ident => $detected:expr, [$($feature:literal),*],)*) => {
        /// A copy of the prover: one compiled with a CPU tier's target features, or the build's own.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[allow(non_camel_case_types)]
        #[non_exhaustive]
        pub enum Tier {
            $(#[$cfg] $tier,)*
            base,
        }

        impl Tier {
            /// The tiers this build holds, fastest first: those with a feature the build's own lacks.
            pub const ALL: &[Tier] = &[$(#[$cfg] Tier::$tier,)* Tier::base];

            /// Whether `scripts/tier-rustc` compiled the tier with its features, and this CPU has them.
            fn runs_here(self) -> bool {
                match self {
                    $(#[$cfg] Tier::$tier => $tier::__TIER && $detected,)*
                    Tier::base => true,
                }
            }

            /// The tier's target features, none for the build's own.
            fn features(self) -> &'static [&'static str] {
                match self {
                    $(#[$cfg] Tier::$tier => &[$($feature),*],)*
                    Tier::base => &[],
                }
            }

            fn prove(
                self,
                program: &Program,
                witness: &[(String, Vec<Vec<E>>)],
                public_input: [E; 2],
                log_inv_rate: usize,
            ) -> Result<(Vec<u8>, Stats), String> {
                match self {
                    $(#[$cfg] Tier::$tier => $tier::BaseProver::prove(program, witness, public_input, log_inv_rate),)*
                    Tier::base => base::BaseProver::prove(program, witness, public_input, log_inv_rate),
                }
            }

            fn combine_rows(self, rows: &[u64], weights: &[E]) -> Vec<E> {
                match self {
                    $(#[$cfg] Tier::$tier => $tier::BaseProver::combine_rows(rows, weights),)*
                    Tier::base => base::BaseProver::combine_rows(rows, weights),
                }
            }

            /// Sets the mode of every copy this CPU runs, as [`__with_tier`] can run any.
            fn set_low_memory(on: bool) {
                $(#[$cfg] if Tier::$tier.runs_here() {
                    $tier::BaseProver::set_low_memory(on);
                })*
                base::BaseProver::set_low_memory(on);
            }

            /// [`Self::set_low_memory`] of a memory mode, in each copy's own type of it.
            fn set_memory(memory: Memory) {
                $(#[$cfg] if Tier::$tier.runs_here() {
                    $tier::BaseProver::set_memory(match memory {
                        Memory::Full => $tier::Memory::Full,
                        Memory::Medium => $tier::Memory::Medium,
                        Memory::Low => $tier::Memory::Low,
                    });
                })*
                base::BaseProver::set_memory(memory);
            }

            fn dot_rows(self, rows: &[u64], weights: &[E]) -> Vec<E> {
                match self {
                    $(#[$cfg] Tier::$tier => $tier::BaseProver::dot_rows(rows, weights),)*
                    Tier::base => base::BaseProver::dot_rows(rows, weights),
                }
            }

            fn commit_shake(self, words: &[u64], log_inv_rate: usize) -> (ShakeOracle, [u8; 40]) {
                match self {
                    $(#[$cfg] Tier::$tier => {
                        let (oracle, root) = $tier::BaseProver::commit_shake(words, log_inv_rate);
                        let open: Box<OpenShake> = Box::new(move |words, config, seed, point, value| {
                            oracle.open(words, config, seed, point, value)
                        });
                        (ShakeOracle(open), root)
                    })*
                    Tier::base => {
                        let (oracle, root) = base::BaseProver::commit_shake(words, log_inv_rate);
                        let open: Box<OpenShake> = Box::new(move |words, config, seed, point, value| {
                            oracle.open(words, config, seed, point, value)
                        });
                        (ShakeOracle(open), root)
                    }
                }
            }

            fn mle_eval(self, words: &[u64], point: &[E]) -> E {
                match self {
                    $(#[$cfg] Tier::$tier => $tier::BaseProver::mle_eval(words, point),)*
                    Tier::base => base::BaseProver::mle_eval(words, point),
                }
            }
        }
    };
}

include!("tiers.rs");

/// Words committed in a Merkle tree of SHAKE256-320 ([`TieredProver::commit_shake`]), opened in the tier that
/// committed them. It holds a closure, not the tier's oracle, so that no signature names a tier's type: rustdoc
/// resolves signatures for tiers that the build does not link.
pub struct ShakeOracle(Box<OpenShake>);

/// [`base::ShakeOracle::open`] on an oracle.
type OpenShake = dyn FnOnce(Vec<u64>, &WhirConfig, [[u64; 4]; 2], &[E], E) -> Vec<u8> + Send + Sync;

impl ShakeOracle {
    /// [`base::ShakeOracle::open`], in the tier that committed.
    pub fn open(self, words: Vec<u64>, config: &WhirConfig, seed: [[u64; 4]; 2], point: &[E], value: E) -> Vec<u8> {
        (self.0)(words, config, seed, point, value)
    }
}

/// `__with_tier`'s tier, as its index in `Tier::ALL`, or `usize::MAX`.
static FORCED: AtomicUsize = AtomicUsize::new(usize::MAX);

/// The tier proving runs in: the fastest this CPU runs, or the one `LEANVM_TIER` names.
///
/// # Panics
/// If `LEANVM_TIER` names no tier this build runs on this CPU.
pub fn tier() -> Tier {
    static TIER: OnceLock<Tier> = OnceLock::new();
    if let Some(&forced) = Tier::ALL.get(FORCED.load(Ordering::Relaxed)) {
        return forced;
    }
    *TIER.get_or_init(|| match std::env::var("LEANVM_TIER") {
        Ok(name) if !name.is_empty() => *__tiers_here()
            .iter()
            .find(|tier| format!("{tier:?}") == name)
            .unwrap_or_else(|| panic!("LEANVM_TIER={name}: this build runs {:?} on this CPU", __tiers_here())),
        _ => {
            let fastest = __tiers_here()[0];
            warn_unused_features(fastest);
            fastest
        }
    })
}

/// Warns on stderr when a tier fits this CPU and has a feature the prover's code selects on that neither the build's
/// own code nor `chosen` has: proving is slower than this CPU allows.
fn warn_unused_features(chosen: Tier) {
    let in_build = |feature: &str| IN_BUILD.iter().any(|&(name, on)| on && name == feature);
    let covered = |feature: &&str| in_build(feature) || chosen.features().contains(feature);
    let Some((name, features)) = TABLE.iter().find(|(_, features)| {
        features.iter().all(|feature| on_cpu(feature))
            && features
                .iter()
                .any(|feature| GATED.contains(feature) && !covered(feature))
    }) else {
        return;
    };
    let unused: Vec<&str> = features
        .iter()
        .filter(|feature| GATED.contains(feature) && !covered(feature))
        .copied()
        .collect();
    let fix = if cfg!(windows) {
        "build it with RUSTFLAGS=\"-C target-cpu=native\""
    } else if Tier::ALL.iter().any(|tier| format!("{tier:?}") == *name) {
        "build it in release with RUSTC_WRAPPER set to leanVM's scripts/tier-rustc, or with RUSTFLAGS=\"-C target-cpu=native\""
    } else {
        "build it with lean_vm's `cpu_tiers` feature and RUSTC_WRAPPER set to leanVM's scripts/tier-rustc, or with \
         RUSTFLAGS=\"-C target-cpu=native\""
    };
    let rule = "=".repeat(80);
    // Never fail on a closed stderr: proving goes on regardless.
    let _ = writeln!(
        std::io::stderr().lock(),
        "{rule}\nleanVM: this build of the prover does not use {} of this CPU, so proving is slower than it \
         could be.\nTo use them, {fix}. LEANVM_TIER={chosen:?} silences this.\n{rule}",
        unused.join(", ")
    );
}

/// The tiers this CPU runs, fastest first.
#[doc(hidden)]
pub fn __tiers_here() -> Vec<Tier> {
    Tier::ALL.iter().copied().filter(|tier| tier.runs_here()).collect()
}

/// Runs `f` with proving in `tier`, which this CPU must run; one call at a time.
#[doc(hidden)]
pub fn __with_tier<R>(tier: Tier, f: impl FnOnce() -> R) -> R {
    static ONE: Mutex<()> = Mutex::new(());
    struct Unforce;
    impl Drop for Unforce {
        fn drop(&mut self) {
            FORCED.store(usize::MAX, Ordering::Relaxed);
        }
    }
    let _one = ONE.lock().unwrap_or_else(PoisonError::into_inner);
    assert!(tier.runs_here(), "{tier:?} does not run on this CPU");
    FORCED.store(Tier::ALL.iter().position(|&t| t == tier).unwrap(), Ordering::Relaxed);
    let _unforce = Unforce;
    f()
}

impl TieredProver {
    /// Warm up the thread pool and choose the tier, so that no timed work pays for either. Idempotent.
    pub fn init() {
        base::BaseProver::init();
        tier();
    }

    /// Fixes the thread pool's size before it starts; `0` keeps the default. Panics if it is already another.
    pub fn set_num_threads(n: usize) {
        base::BaseProver::set_num_threads(n)
    }

    /// Sets whether proofs trade proving time for lower peak memory.
    pub fn set_low_memory(on: bool) {
        Tier::set_low_memory(on)
    }

    /// Sets the memory mode of the proofs that follow: [`Memory::Low`] is [`Self::set_low_memory`]'s. Each mode gives
    /// the same proofs.
    #[doc(hidden)]
    pub fn set_memory(memory: Memory) {
        Tier::set_memory(memory)
    }

    /// [`base::BaseProver::prove`].
    pub fn prove(
        program: &Program,
        witness: &[(String, Vec<Vec<E>>)],
        public_input: [E; 2],
        log_inv_rate: usize,
    ) -> Result<(Vec<u8>, Stats), String> {
        tier().prove(program, witness, public_input, log_inv_rate)
    }

    /// `f(i)` for every `i < n`, on the thread pool. `f` must not dispatch to the pool itself.
    pub fn map_collect<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
        base::BaseProver::map_collect(n, f)
    }

    /// [`base::BaseProver::combine_rows`].
    pub fn combine_rows(rows: &[u64], weights: &[E]) -> Vec<E> {
        tier().combine_rows(rows, weights)
    }

    /// [`base::BaseProver::dot_rows`].
    pub fn dot_rows(rows: &[u64], weights: &[E]) -> Vec<E> {
        tier().dot_rows(rows, weights)
    }

    /// [`base::BaseProver::commit_shake`].
    pub fn commit_shake(words: &[u64], log_inv_rate: usize) -> (ShakeOracle, [u8; 40]) {
        tier().commit_shake(words, log_inv_rate)
    }

    /// [`base::BaseProver::mle_eval`].
    pub fn mle_eval(words: &[u64], point: &[E]) -> E {
        tier().mle_eval(words, point)
    }
}
