//! Process setup, once before the fuzz loop (so before AFL++'s fork server forks), and the state every input shares.

use crate::canary::Canary;
use crate::generate::signers::Signers;
use crate::recipe::Witness;
use crate::store::StoreEntry;
use crate::{Target, fail_setup};
use experimental_dispatch::{__tiers_here, __with_tier, ExperimentalProver, Tier};
use isa::{Program, Prover};
use lean_da::BlobMatrix;
use stable_lean_vm_core::StableProver;
use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock};
use verifier::E;

/// A prover an input can run on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProverChoice {
    Stable,
    Tier(Tier),
}

impl ProverChoice {
    pub fn name(self) -> String {
        match self {
            ProverChoice::Stable => "stable".into(),
            ProverChoice::Tier(tier) => format!("{tier:?}"),
        }
    }
}

/// `f_stable()` on the stable prover, or `f_exp()` with the experimental prover in the chosen tier.
pub fn with_prover<R>(choice: ProverChoice, f_stable: impl FnOnce() -> R, f_exp: impl FnOnce() -> R) -> R {
    match choice {
        ProverChoice::Stable => f_stable(),
        ProverChoice::Tier(tier) => __with_tier(tier, f_exp),
    }
}

/// Every prover this build runs on this CPU: stable, then the tiers, fastest first.
pub fn available_provers() -> Vec<ProverChoice> {
    std::iter::once(ProverChoice::Stable)
        .chain(__tiers_here().into_iter().map(ProverChoice::Tier))
        .collect()
}

/// The provers inputs run on: the experimental prover's tiers, or those `LEANVM_FUZZ_PROVERS` names (a comma list of
/// tier names and `stable`, which runs only when named).
pub fn allowed_provers() -> Vec<ProverChoice> {
    let available = available_provers();
    let Some(list) = std::env::var("LEANVM_FUZZ_PROVERS")
        .ok()
        .filter(|l| !l.trim().is_empty())
    else {
        return available.into_iter().filter(|&p| p != ProverChoice::Stable).collect();
    };
    let names: Vec<String> = available.iter().map(|p| p.name()).collect();
    let mut allowed = Vec::new();
    for token in list.split(',').map(str::trim).filter(|t| !t.is_empty()) {
        match available.iter().find(|p| p.name() == token) {
            Some(&p) if !allowed.contains(&p) => allowed.push(p),
            Some(_) => {}
            None => fail_setup(&format!(
                "LEANVM_FUZZ_PROVERS: unknown prover `{token}`; available: {}",
                names.join(",")
            )),
        }
    }
    if allowed.is_empty() {
        fail_setup(&format!(
            "LEANVM_FUZZ_PROVERS selects no prover; available: {}",
            names.join(",")
        ));
    }
    allowed
}

/// A guest base's witness and public input.
pub type GuestBase = Arc<(Witness, [E; 2])>;

/// What every input of a process shares.
pub struct State {
    pub target: Target,
    pub provers: Vec<ProverChoice>,
    pub canary: Option<Canary>,
    pub signers: Option<Signers>,
    pub store: Vec<StoreEntry>,
    /// Blob matrices, by recipe.
    pub blobs: Mutex<HashMap<crate::recipe::Blobs, Arc<BlobMatrix>>>,
    /// The guest target's witnesses and public inputs, by base.
    pub guest_bases: Mutex<HashMap<u8, GuestBase>>,
}

impl State {
    /// The state without the process-wide setup: what the custom mutator, which runs inside `afl-fuzz`, uses.
    pub fn build(target: Target, store_dir: &Path) -> State {
        let (signers, store) = if target.needs_store() {
            (Some(Signers::new()), crate::store::load(store_dir))
        } else {
            (None, Vec::new())
        };
        State {
            target,
            provers: available_provers(),
            canary: None,
            signers,
            store,
            blobs: Mutex::default(),
            guest_bases: Mutex::default(),
        }
    }

    pub fn signers(&self) -> &Signers {
        self.signers.as_ref().expect("the target's signers")
    }

    pub fn prover(&self, index: u8) -> (usize, ProverChoice) {
        let i = usize::from(index) % self.provers.len();
        (i, self.provers[i])
    }

    /// The compiled program of `src`. Not cached: compiling costs little beside proving, and a cache would make a
    /// rerun of an input cover fewer edges than its first run, which AFL++ counts as instability.
    pub fn program(&self, src: &str) -> Program {
        let ast = zkdsl_compiler::parse(src).unwrap_or_else(|e| panic!("a recipe's program parses: {e}\n{src}"));
        Program::from(zkdsl_compiler::compile(&ast))
    }

    /// The matrix of `blobs`, cached.
    pub fn blob_matrix(&self, blobs: &crate::recipe::Blobs) -> Arc<BlobMatrix> {
        let mut cache = self.blobs.lock().unwrap();
        if let Some(matrix) = cache.get(blobs) {
            return matrix.clone();
        }
        if cache.len() >= 16 {
            cache.clear();
        }
        let matrix = Arc::new(crate::generate::blobs::matrix(blobs));
        cache.insert(blobs.clone(), matrix.clone());
        matrix
    }
}

static STATE: OnceLock<State> = OnceLock::new();

/// Proves once on every allowed prover at every rate, and the guest for the targets that prove it, so that the
/// provers' lazily built tables exist before the fork server forks: otherwise every child builds them again.
fn warm_up(state: &State) {
    let (src, witness, public_input) =
        crate::generate::bundled::program(crate::generate::bundled::index_of("fibonacci"));
    let program = state.program(src);
    let guest = state
        .target
        .needs_store()
        .then(|| crate::targets::guest::base_witness(state, 0));
    for &choice in &state.provers {
        for rate in 1..=4 {
            let proved = with_prover(
                choice,
                || StableProver::prove(&program, &witness, public_input, rate),
                || ExperimentalProver::prove(&program, &witness, public_input, rate),
            );
            proved.expect("the warm-up program proves");
        }
        if let Some(guest) = &guest {
            let (witness, public_input) = (&guest.0, guest.1);
            let rate = crate::targets::guest::base(0).exec.log_inv_rate();
            let unified = aggregation::unified_guest();
            let proved = with_prover(
                choice,
                || StableProver::prove(unified, witness, public_input, rate),
                || ExperimentalProver::prove(unified, witness, public_input, rate),
            );
            proved.expect("the warm-up guest proves");
        }
    }
}

/// Sets up the process for `target` and returns its state. Exits with code 2 on a setup error.
pub fn setup(target: Target) -> &'static State {
    let gb = std::env::var("LEANVM_FUZZ_RLIMIT_GB")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(12);
    if gb > 0 {
        let limit = libc::rlimit {
            rlim_cur: gb << 30,
            rlim_max: gb << 30,
        };
        // SAFETY: setrlimit reads the struct it is given.
        if unsafe { libc::setrlimit(libc::RLIMIT_AS, &limit) } != 0 {
            eprintln!("leanvm-fuzz: setrlimit({gb} GiB) failed; running without a memory limit");
        }
    }
    StableProver::set_num_threads(1);
    ExperimentalProver::set_num_threads(1);
    StableProver::init();
    ExperimentalProver::init();
    aggregation::unified_guest();
    let mut state = State::build(target, &crate::store::dir());
    state.provers = allowed_provers();
    state.canary = crate::canary::from_env(target);
    if target == Target::Aggregate {
        state.signers().presign_sphincs();
    }
    // Every base before the fork: a base built on an input's first run would make its later runs cover less.
    if target == Target::Guest {
        for base in 0..crate::targets::guest::BASES as u8 {
            crate::targets::guest::base_witness(&state, base);
        }
    }
    warm_up(&state);
    let threads = std::fs::read_dir("/proc/self/task").map_or(1, |dir| dir.count());
    if threads != 1 {
        fail_setup(&format!("setup left {threads} threads; forking is unsafe"));
    }
    eprintln!("leanvm-fuzz: setup done");
    STATE.get_or_init(|| state)
}
