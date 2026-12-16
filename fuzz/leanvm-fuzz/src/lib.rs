//! A crash fuzzer for the provers: typed recipes that decode from any bytes into inputs valid by construction, run
//! through `aggregation::aggregate` or `isa::Prover::prove` on the stable prover or an experimental CPU tier. The
//! only oracle is a crash (a panic, an abort, running out of memory, a hang).

pub mod canary;
pub mod codec;
pub mod config;
pub mod feedback;
pub mod generate;
pub mod mutate;
pub mod proofmap;
pub mod recipe;
pub mod seeds;
pub mod setup;
pub mod store;
pub mod targets;

pub use setup::{ProverChoice, State, setup};

/// One fuzz target: what a recipe builds and which entry point it runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    /// A compiled zkDSL program, through `Prover::prove`.
    Isa,
    /// Signatures, blobs and stored children, through `aggregate`.
    Aggregate,
    /// A stored child's proof and claims, edited, through `aggregate`.
    Child,
    /// The guest's witness for a fixed aggregation, edited, through `Prover::prove`.
    Guest,
}

impl Target {
    pub const ALL: [Target; 4] = [Target::Isa, Target::Aggregate, Target::Child, Target::Guest];

    pub fn name(self) -> &'static str {
        match self {
            Target::Isa => "isa",
            Target::Aggregate => "aggregate",
            Target::Child => "child",
            Target::Guest => "guest",
        }
    }

    pub fn parse(name: &str) -> Option<Target> {
        Self::ALL.into_iter().find(|t| t.name() == name)
    }

    /// Whether the target needs the signer pools and the child store.
    pub fn needs_store(self) -> bool {
        self != Target::Isa
    }
}

/// Prints `message` and exits with code 2: a setup error, which no fuzz input causes.
pub fn fail_setup(message: &str) -> ! {
    eprintln!("leanvm-fuzz: {message}");
    std::process::exit(2)
}
