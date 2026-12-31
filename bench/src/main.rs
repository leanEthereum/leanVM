//! Benchmark CLI for signature and blob proofs, recursion, signing, and the Fibonacci demo.

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

use clap::{Parser, Subcommand};
use dispatch::TieredProver as P;

mod benchmark;
mod fibonacci;
mod keccak_rows;
mod report;
mod signing;

/// Run the CLI's command.
fn run(cli: Cli) {
    P::set_num_threads(cli.threads);
    P::set_low_memory(cli.low_memory);
    P::init();
    let plan = bench_harness::Plan::new(cli.repeat, cli.cooldown);
    if cli.tracing && !matches!(&cli.command, Command::Recursion { .. }) {
        bench_harness::init_tracing();
    }
    match cli.command {
        Command::Aggregate {
            xmss,
            sphincs,
            lean_pcs,
            lean_pcs_variables,
            blobs,
        } => {
            benchmark::run_aggregation(
                xmss,
                sphincs,
                lean_pcs,
                lean_pcs_variables,
                blobs,
                cli.log_inv_rate,
                plan,
            );
        }
        Command::Recursion {
            n,
            xmss_per_leaf,
            sphincs_per_leaf,
            blobs_per_leaf,
            leaf_log_inv_rate,
        } => {
            benchmark::run_recursion(
                n,
                xmss_per_leaf,
                sphincs_per_leaf,
                blobs_per_leaf,
                leaf_log_inv_rate.unwrap_or(cli.log_inv_rate),
                cli.log_inv_rate,
                cli.tracing,
                plan,
            );
        }
        Command::Fibonacci { n } => fibonacci::run_fibonacci(n, cli.log_inv_rate, plan),
        Command::KeccakRows { n } => keccak_rows::run_keccak_rows(n, cli.log_inv_rate, plan),
        Command::Sign { xmss, sphincs } => signing::run_signing(xmss, sphincs, plan),
    }
}

#[derive(Parser)]
#[command(name = "leanvm-bench")]
struct Cli {
    /// WHIR inverse-rate logarithm (1 through 4).
    #[arg(
        long,
        global = true,
        default_value_t = 1,
        value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(1..=4)
    )]
    log_inv_rate: usize,

    /// Enable hierarchical timing traces. Use RUST_LOG to adjust verbosity.
    #[arg(long, global = true)]
    tracing: bool,

    /// Measured proving passes after warmup.
    #[arg(
        long,
        global = true,
        default_value_t = 1,
        value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(1..)
    )]
    repeat: usize,

    /// Thread count (0: one per physical core).
    #[arg(long, global = true, default_value_t = 0)]
    threads: usize,

    /// Lower peak memory, slower proving (`lean_vm::set_low_memory`).
    #[arg(long, global = true)]
    low_memory: bool,

    /// Idle seconds before each measured pass.
    #[arg(long, global = true, default_value_t = 2)]
    cooldown: u64,

    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Prove signatures, opening proofs and blobs, then verify the proof. At least one count must be nonzero.
    Aggregate {
        /// leanXMSS signatures to aggregate.
        #[arg(long, default_value = "0")]
        xmss: usize,
        /// leanSPHINCS signatures to aggregate.
        #[arg(long, default_value = "0")]
        sphincs: usize,
        /// leanPCS opening proofs to aggregate, under one statement. Committing and opening are timed apart.
        #[arg(
            long = "leanpcs",
            default_value_t = 0,
            value_parser = clap::builder::RangedU64ValueParser::<usize>::new()
                .range(0..=lean_pcs::MAX_CLAIMS_PER_STATEMENT as u64)
        )]
        lean_pcs: usize,
        /// Variables of each leanPCS polynomial, of 2^variables words.
        #[arg(
            long = "leanpcs-variables",
            default_value_t = lean_pcs::MIN_VARIABLES,
            value_parser = clap::builder::RangedU64ValueParser::<usize>::new()
                .range(lean_pcs::MIN_VARIABLES as u64..=lean_pcs::MAX_VARIABLES as u64)
        )]
        lean_pcs_variables: usize,
        /// Blobs in one LeanDA commitment (128 KiB each).
        #[arg(
            long,
            default_value_t = 0,
            value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(0..=lean_da::DA_MAX_ROWS as u64)
        )]
        blobs: usize,
    },
    /// Aggregate n child proofs into one proof.
    Recursion {
        /// Number of child aggregates.
        #[arg(long, default_value = "2")]
        n: usize,
        /// leanXMSS signatures in each child. Sets the child proof's committed size,
        /// which is what the recursion cost should be quoted against.
        #[arg(long, default_value = "900")]
        xmss_per_leaf: usize,
        /// leanSPHINCS signatures in each child, on top of the leanXMSS ones.
        #[arg(long, default_value = "0")]
        sphincs_per_leaf: usize,
        /// Blobs in each child's LeanDA commitment. Use --xmss-per-leaf 0 for blobs alone.
        #[arg(
            long,
            default_value_t = 0,
            value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(0..=lean_da::DA_MAX_ROWS as u64)
        )]
        blobs_per_leaf: usize,
        /// WHIR inverse-rate logarithm of the leaves (1 through 4)
        #[arg(
            long,
            value_parser = clap::builder::RangedU64ValueParser::<usize>::new().range(1..=4)
        )]
        leaf_log_inv_rate: Option<usize>,
    },
    /// Prove and verify Fibonacci in the exponent (demo).
    Fibonacci {
        /// Number of recurrence steps.
        #[arg(long, default_value = "2000000")]
        n: usize,
    },
    /// Prove and verify a chain of signature hashes of one value, one `KECCAK` row each.
    KeccakRows {
        /// Number of rows.
        #[arg(long, default_value = "16384")]
        n: usize,
    },
    /// Generate keys and sign with each on the prover's thread pool, then verify. At least one count must be nonzero.
    Sign {
        /// leanXMSS keys per measured pass.
        #[arg(long, default_value = "0")]
        xmss: usize,
        /// leanSPHINCS keys per measured pass.
        #[arg(long, default_value = "0")]
        sphincs: usize,
    },
}

fn main() {
    let cli = Cli::parse();
    eprintln!("prover tier: {:?}", dispatch::tier());
    run(cli)
}
