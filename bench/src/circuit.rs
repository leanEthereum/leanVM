//! The leanCircuit benchmark: the same claims and signatures as `aggregate`, proved as a fixed circuit with no
//! virtual machine, on the stable prover's primitives.

use aggregation::signers_cache;
use bench_harness::{Plan, Timing};
use isa::{pretty_f64, pretty_integer};
use lean_circuit::programs::common::{claim_lanes, empty_list_digest, list_digest, native_statement};
use lean_circuit::programs::da::DaCircuit;
use lean_circuit::programs::sphincs::SphincsCircuit;
use lean_circuit::programs::xmss::XmssCircuit;
use lean_circuit::{Stats, prove};
use stable_lean_vm_core::StableProver;
use verifier::circuit::verify_circuit;

fn report(label: &str, stats: &Stats, proof_bytes: usize, prove_time: &Timing) {
    println!("{label}");
    let tables: Vec<String> = stats
        .tables
        .iter()
        .map(|(name, rows, log, cols)| format!("{name} {}x{cols} (2^{log})", pretty_integer(*rows as usize)))
        .collect();
    println!("  tables (rows x committed)   : {}", tables.join("  "));
    println!(
        "  committed cells             : {} = {}",
        pretty_integer(stats.committed_words as usize),
        crate::report::pow(stats.committed_words as usize)
    );
    println!(
        "  bus leaves, Keccak calls    : {}, {}",
        crate::report::pow(stats.bus_leaves as usize),
        pretty_integer(stats.permutations as usize)
    );
    crate::report::print_proof_size(proof_bytes);
    println!(
        "  proving time                : {} s{}      peak memory {} GiB",
        pretty_f64(prove_time.mean()),
        prove_time.spread(),
        crate::report::peak_gib()
    );
}

/// One program's circuit, rebuilt by the verifier from the claims: a witness from the inputs, and the statement.
trait Program {
    fn circuit(&self) -> &verifier::circuit::Circuit;
    fn witness(&self) -> (lean_circuit::CircuitWitness, [u8; 32]);
    /// What the verifier does from the claims alone: rebuild the circuit and the statement.
    fn verifier_side(&self) -> (verifier::circuit::Circuit, [u8; 32]);
}

struct Xmss {
    circuit: XmssCircuit,
    signers: Vec<signers_cache::LeanXmssSigner>,
}

impl Program for Xmss {
    fn circuit(&self) -> &verifier::circuit::Circuit {
        &self.circuit.circuit
    }
    fn witness(&self) -> (lean_circuit::CircuitWitness, [u8; 32]) {
        self.circuit.witness(&self.signers)
    }
    fn verifier_side(&self) -> (verifier::circuit::Circuit, [u8; 32]) {
        let claims: Vec<_> = self
            .signers
            .iter()
            .map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m))
            .collect();
        let statement = native_statement([list_digest(&claims), empty_list_digest()], [0; 4]);
        (XmssCircuit::new(claims.len()).circuit, statement)
    }
}

struct Sphincs {
    circuit: SphincsCircuit,
    signers: Vec<signers_cache::LeanSphincsSigner>,
}

impl Program for Sphincs {
    fn circuit(&self) -> &verifier::circuit::Circuit {
        &self.circuit.circuit
    }
    fn witness(&self) -> (lean_circuit::CircuitWitness, [u8; 32]) {
        self.circuit.witness(&self.signers)
    }
    fn verifier_side(&self) -> (verifier::circuit::Circuit, [u8; 32]) {
        let claims: Vec<_> = self
            .signers
            .iter()
            .map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m))
            .collect();
        let statement = native_statement([empty_list_digest(), list_digest(&claims)], [0; 4]);
        (SphincsCircuit::new(claims.len()).circuit, statement)
    }
}

struct Da {
    circuit: DaCircuit,
    blobs: Vec<lean_da::Blob>,
    commitment: [u8; 32],
}

impl Program for Da {
    fn circuit(&self) -> &verifier::circuit::Circuit {
        &self.circuit.circuit
    }
    fn witness(&self) -> (lean_circuit::CircuitWitness, [u8; 32]) {
        self.circuit.witness(&self.blobs)
    }
    fn verifier_side(&self) -> (verifier::circuit::Circuit, [u8; 32]) {
        // From the commitment alone: its challenge, the circuit it fixes, and the DA digest `H(commitment | z)`.
        let z = verifier::da::membership_challenge(&self.commitment);
        let mut preimage = self.commitment.to_vec();
        preimage.extend([z.c0, z.c1, 0, 0].iter().flat_map(|l| l.to_le_bytes()));
        let da: [u64; 4] = lean_circuit::programs::common::lanes(&keccak256::hash(&preimage));
        let statement = native_statement([empty_list_digest(), empty_list_digest()], da);
        (DaCircuit::new(z).circuit, statement)
    }
}

/// Prove one program as a circuit, then verify the proof from the claims.
pub fn run_circuit(n_xmss: usize, n_sphincs: usize, n_blobs: usize, log_inv_rate: usize, plan: Plan) {
    let programs = [n_xmss, n_sphincs, n_blobs].iter().filter(|&&n| n > 0).count();
    assert_eq!(programs, 1, "one program at a time: leanXMSS, leanSPHINCS or leanDA");
    let (program, label, per_unit): (Box<dyn Program>, String, Option<(usize, &str)>) = if n_xmss > 0 {
        let signers = signers_cache::get_signers::<StableProver>(n_xmss)[..n_xmss].to_vec();
        let label = format!("{} leanXMSS signatures", pretty_integer(n_xmss));
        (
            Box::new(Xmss {
                circuit: XmssCircuit::new(n_xmss),
                signers,
            }),
            label,
            Some((n_xmss, "signatures")),
        )
    } else if n_sphincs > 0 {
        let signers = signers_cache::get_lean_sphincs_signers::<StableProver>(n_sphincs)[..n_sphincs].to_vec();
        let label = format!("{} leanSPHINCS signatures", pretty_integer(n_sphincs));
        (
            Box::new(Sphincs {
                circuit: SphincsCircuit::new(n_sphincs),
                signers,
            }),
            label,
            Some((n_sphincs, "signatures")),
        )
    } else {
        assert_eq!(n_blobs, lean_da::DA_MAX_ROWS, "the leanDA circuit proves a full matrix");
        let blobs = crate::benchmark::blobs(n_blobs, 0);
        let commitment = lean_da::BlobMatrix::build(&blobs).expect("a full matrix").commitment();
        let circuit = DaCircuit::new(verifier::da::membership_challenge(&commitment));
        let label = format!("{} blobs", pretty_integer(n_blobs));
        (
            Box::new(Da {
                circuit,
                blobs,
                commitment,
            }),
            label,
            None,
        )
    };
    let trace_span = tracing::info_span!("circuit", log_inv_rate).entered();
    let ((proof, stats, public), prove_time) = plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        let (witness, public) = program.witness();
        let (proof, stats) = prove(program.circuit(), &witness, &public, log_inv_rate).expect("the circuit proves");
        (proof, stats, public)
    });
    let (_, verify_time) = Plan::new(plan.repeat, 0).measure_quiet(|_| {
        let (circuit, statement) = program.verifier_side();
        assert_eq!(statement, public, "the statement is the claims'");
        verify_circuit(&circuit, &statement, &proof).expect("the proof verifies");
    });
    drop(trace_span);
    report(
        &format!("\ncircuit, {label}"),
        &stats,
        proof.to_bytes().len(),
        &prove_time,
    );
    if let Some((n, unit)) = per_unit {
        println!(
            "  per signature               : {} {unit}/s",
            pretty_f64(n as f64 / prove_time.mean())
        );
    }
    println!(
        "  verifying                   : {} ms",
        pretty_f64(verify_time.mean() * 1000.0)
    );
}

/// Set to prove the leaves of `run_recursion` in a process of their own.
const PROVE_LEAVES: &str = "LEANCIRCUIT_PROVE_LEAVES";

/// The recursion circuit over `n` leanXMSS circuit leaves of `per_leaf` signatures each, proved at `leaf_rate`: the
/// node's witness and proof timed together, as the VM's `recursion` times its replay and execution with its proof.
/// The node's Fiat-Shamir IV is its key, computed once from its shape.
pub fn run_recursion(n: usize, per_leaf: usize, leaf_rate: usize, rate: usize, enable_tracing: bool, plan: Plan) {
    use lean_circuit::recursion::{Child, node};
    assert!((1..=16).contains(&n), "a node takes one to sixteen children");
    let signers = signers_cache::get_signers::<StableProver>(n * per_leaf);
    // The leaves are proved by this command rerun in a process of its own and read back from files, as the VM's
    // `recursion` does: the peak memory is then the node's.
    let path = |k: usize| {
        let iv = XmssCircuit::new(per_leaf).circuit.fiat_shamir_iv();
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        std::hash::Hash::hash(&(iv.0, signers_cache::VERSION, per_leaf, leaf_rate, k), &mut hasher);
        let name = format!(
            "../target/circuit-leaves-cache/leaf_{:016x}.bin",
            std::hash::Hasher::finish(&hasher)
        );
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(name)
    };
    let claims_of = |k: usize| -> Vec<[u64; 8]> {
        let signers = &signers[k * per_leaf..][..per_leaf];
        signers
            .iter()
            .map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m))
            .collect()
    };
    // Leaf `k` from the cache, if it is there and verifies: a leaf an earlier protocol proved is proved again.
    let cached = |k: usize| -> Option<verifier::Proof> {
        let proof = verifier::Proof::from_bytes(&std::fs::read(path(k)).ok()?)?;
        let statement = native_statement([list_digest(&claims_of(k)), empty_list_digest()], [0; 4]);
        verify_circuit(&XmssCircuit::new(per_leaf).circuit, &statement, &proof)
            .is_ok()
            .then_some(proof)
    };
    if std::env::var_os(PROVE_LEAVES).is_some() {
        for k in (0..n).filter(|&k| cached(k).is_none()) {
            println!("  proving leaf {}/{n}", k + 1);
            let xmss = XmssCircuit::new(per_leaf);
            let (witness, public) = xmss.witness(&signers[k * per_leaf..][..per_leaf]);
            let (proof, _) = prove(&xmss.circuit, &witness, &public, leaf_rate).expect("the leaf proves");
            // Written beside its place, then moved there: a reader never finds half a leaf.
            let path = path(k);
            let partial = path.with_extension(format!("{}.partial", std::process::id()));
            std::fs::create_dir_all(path.parent().expect("the cache's directory"))
                .and_then(|()| std::fs::write(&partial, proof.to_bytes()))
                .and_then(|()| std::fs::rename(&partial, &path))
                .expect("the leaf is cached");
        }
        return;
    }
    let load = || (0..n).map(cached).collect::<Option<Vec<_>>>();
    let proofs = load().unwrap_or_else(|| {
        let status = std::process::Command::new(std::env::current_exe().expect("this binary's path"))
            .args(std::env::args_os().skip(1))
            .env(PROVE_LEAVES, "1")
            .status()
            .expect("the leaves' process starts");
        assert!(status.success(), "the leaves' process failed");
        load().expect("every leaf is cached")
    });
    let leaves: Vec<_> = proofs
        .into_iter()
        .enumerate()
        .map(|(k, proof)| (XmssCircuit::new(per_leaf).circuit, claims_of(k), proof))
        .collect();
    if enable_tracing {
        bench_harness::init_tracing();
    }
    let children = |with_proofs: bool| -> Vec<Child<'_>> {
        leaves
            .iter()
            .map(|(circuit, claims, proof)| Child {
                circuit,
                log_inv_rate: leaf_rate,
                claims,
                proof: with_proofs.then_some(proof),
            })
            .collect()
    };
    // The key: the node's circuit from the children's shapes, and its IV.
    let started = std::time::Instant::now();
    let key = node(&children(false)).circuit;
    let iv = key.fiat_shamir_iv();
    let key_time = started.elapsed();
    let trace_span = tracing::info_span!("circuit recursion", rate).entered();
    let ((proof, stats, public, profile), prove_time) = plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        let started = std::time::Instant::now();
        let node = node(&children(true));
        let built = started.elapsed();
        assert!(node.failures.is_empty(), "valid children: {:?}", node.failures);
        let (proof, stats) =
            lean_circuit::prove_with_iv(&node.circuit, iv, &node.witness, &node.public, rate).expect("the node proves");
        if last {
            println!(
                "  witness (the node's circuit and values): {} s, proof {} s",
                pretty_f64(built.as_secs_f64()),
                pretty_f64((started.elapsed() - built).as_secs_f64())
            );
        }
        (proof, stats, node.public, node.profile)
    });
    let (_, verify_time) = Plan::new(plan.repeat, 0).measure_quiet(|_| {
        verifier::circuit::verify_circuit_with_iv(&key, iv, &public, &proof).expect("the node verifies");
    });
    drop(trace_span);
    let mut phases = std::collections::BTreeMap::<String, u64>::new();
    for (scope, _, rows) in &profile {
        *phases.entry(scope.clone()).or_default() += rows;
    }
    println!(
        "  key (circuit and IV from the shapes): {} s",
        pretty_f64(key_time.as_secs_f64())
    );
    println!("  rows per verifier phase      : {phases:?}");
    report(
        &format!(
            "\ncircuit recursion {n}\u{2192}1, over leaves of {} leanXMSS signatures, leaf rate = 1/{}, recursion rate = 1/{}",
            pretty_integer(per_leaf),
            1 << leaf_rate,
            1 << rate
        ),
        &stats,
        proof.to_bytes().len(),
        &prove_time,
    );
    println!(
        "  verifying                   : {} ms",
        pretty_f64(verify_time.mean() * 1000.0)
    );
}
