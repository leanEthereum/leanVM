//! The `aggregation` group: random nodes through the public API must aggregate and verify, in every tier alike;
//! adversarial inputs and forged children give errors; edited hint streams make the guest refuse.

use crate::{Cost, Ctx, Finding, Source, Target};
use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims};
use lean_pcs::LeanPcsClaim;
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use std::sync::{Mutex, OnceLock};

mod api;
mod fixtures;
mod forge;
mod honest;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "aggregate-honest",
        about: "random nodes (both schemes, a leanPCS statement, blobs, children up to depth 3, every rate, a declared subset) aggregate to the expected claims and verify, with the same bytes in another tier",
        cost: Cost::Heavy,
        run: honest::run,
    },
    &Target {
        name: "aggregate-api",
        about: "adversarial aggregate calls (bad signatures and opening proofs, forged children, lying deferred claims, invalid requests): the documented error, and nothing unbacked ever verifies",
        cost: Cost::Heavy,
        run: api::run,
    },
    &Target {
        name: "aggregate-forge",
        about: "one edit to an honest node's hint streams: the guest refuses it, or the proof is the honest one",
        cost: Cost::Heavy,
        run: forge::run,
    },
];

pub type Xmss = (LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature);
pub type Sphincs = (LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature);
pub type Opening = (LeanPcsClaim, Vec<u8>);
pub type Node = (AggregateClaims, AggregateProof);

/// The inputs of one `aggregate` call.
#[derive(Clone, Default)]
pub struct Inputs {
    pub children: Vec<Node>,
    pub xmss: Vec<Xmss>,
    pub sphincs: Vec<Sphincs>,
    pub lean_pcs: Vec<Opening>,
    /// Seeds of the blobs, one each.
    pub blobs: Vec<u64>,
    pub only: Option<AggregateClaims>,
    pub rate: usize,
}

impl Inputs {
    pub fn aggregate(&self) -> Result<Node, AggregateError> {
        let matrix = blob_matrix(&self.blobs);
        let output = self.only.as_ref().map_or(OutputClaims::All, OutputClaims::Only);
        lean_vm::aggregate(
            &self.children,
            self.xmss.clone(),
            self.sphincs.clone(),
            self.lean_pcs.clone(),
            matrix.as_ref(),
            output,
            self.rate,
        )
    }

    /// `formal/`'s `nodeWeight`, as `aggregate` documents it.
    pub fn weight(&self) -> usize {
        crate::node_weight(
            &self.children,
            self.blobs.len(),
            self.xmss.len(),
            self.sphincs.len(),
            self.lean_pcs.len(),
        )
    }

    /// Whether the node fits the worker's memory limit ([`crate::node_peak_bytes`]).
    pub fn fits_memory(&self) -> bool {
        let vars = self.lean_pcs.iter().map(|(c, _)| c.n());
        crate::fits_memory(crate::node_peak_bytes(self.weight(), self.blobs.len(), vars, self.rate))
    }

    /// The claims of `OutputClaims::All`: every list's sorted union, the DA root of the blobs or the first child's.
    pub fn all_claims(&self) -> AggregateClaims {
        let mut c = AggregateClaims::default();
        for (child, _) in &self.children {
            c.lean_xmss.extend(&child.lean_xmss);
            c.lean_sphincs.extend(&child.lean_sphincs);
            c.lean_pcs.extend(&child.lean_pcs);
        }
        c.lean_xmss.extend(self.xmss.iter().map(|(pk, m, _)| (*pk, *m)));
        c.lean_sphincs.extend(self.sphincs.iter().map(|(pk, m, _)| (*pk, *m)));
        c.lean_pcs
            .extend(lean_pcs::statement(self.lean_pcs.iter().map(|(claim, _)| claim)));
        sort(&mut c);
        c.da_commitment = match blob_matrix(&self.blobs) {
            Some(matrix) => Some(matrix.commitment()),
            None => self.children.iter().find_map(|(c, _)| c.da_commitment),
        };
        c
    }

    pub fn describe(&self) -> String {
        let children: Vec<String> = (self.children.iter())
            .map(|(c, _)| format!("({},{},{})", c.lean_xmss.len(), c.lean_sphincs.len(), c.lean_pcs.len()))
            .collect();
        let vars: Vec<usize> = self.lean_pcs.iter().map(|(c, _)| c.n()).collect();
        format!(
            "rate {}, {} leanXMSS, {} leanSPHINCS, leanPCS variables {vars:?}, {} blobs, children {children:?}, only {}",
            self.rate,
            self.xmss.len(),
            self.sphincs.len(),
            self.blobs.len(),
            self.only.is_some()
        )
    }
}

pub fn sort(c: &mut AggregateClaims) {
    c.lean_xmss.sort();
    c.lean_xmss.dedup();
    c.lean_sphincs.sort();
    c.lean_sphincs.dedup();
    c.lean_pcs.sort();
    c.lean_pcs.dedup();
}

/// A blob of symbols drawn from `seed`.
pub fn blob(seed: u64) -> lean_da::Blob {
    let mut rng = crate::Rng::new(seed);
    std::array::from_fn(|_| match seed % 4 {
        0 => 0,
        1 => u128::MAX,
        _ => u128::from(rng.next_u64()) | u128::from(rng.next_u64()) << 64,
    })
}

pub fn blob_matrix(seeds: &[u64]) -> Option<lean_da::BlobMatrix> {
    (!seeds.is_empty()).then(|| {
        let blobs: Vec<_> = seeds.iter().map(|&s| blob(s)).collect();
        lean_da::BlobMatrix::build(&blobs).expect("1 to 32 blobs")
    })
}

/// An element of `E`, often on an edge.
pub fn element(src: &mut Source) -> verifier::E {
    match src.below(6) {
        0 => verifier::E::ZERO,
        1 => verifier::E::new(1, 0, 0),
        2 => verifier::E::new(src.edgy_u64(), src.edgy_u64(), src.edgy_u64()),
        _ => verifier::E::new(src.u64(), src.u64(), src.u64()),
    }
}

/// A leanPCS opening of `2^vars` drawn words at a drawn point.
pub fn opening(src: &mut Source, vars: usize) -> Opening {
    let mut rng = crate::Rng::new(src.u64());
    let words: Vec<u64> = (0..1usize << vars).map(|_| rng.next_u64()).collect();
    let point: Vec<verifier::E> = (0..vars).map(|_| element(src)).collect();
    lean_pcs::open(lean_pcs::commit(words), &point)
}

/// `n` openings: mostly from a pool of this process at `MIN_VARIABLES`, sometimes fresh at up to 20 variables.
pub fn openings(src: &mut Source, n: usize) -> Vec<Opening> {
    static POOL: Mutex<Vec<Opening>> = Mutex::new(Vec::new());
    let min = lean_pcs::MIN_VARIABLES;
    (0..n)
        .map(|_| {
            if src.chance(1, 8) {
                let vars = src.range(min, min + 4);
                return opening(src, vars);
            }
            let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
            let i = src.below(lean_pcs::MAX_CLAIMS_PER_STATEMENT);
            while pool.len() <= i {
                let o = opening(&mut Source::from_seed(pool.len() as u64), min);
                pool.push(o);
            }
            pool[i].clone()
        })
        .collect()
}

/// `k` distinct elements of `list`, in drawn order.
pub fn distinct<T: Clone>(src: &mut Source, list: &[T], k: usize) -> Vec<T> {
    let n = list.len();
    let mut order: Vec<usize> = (0..n).collect();
    for i in 0..k.min(n) {
        let j = src.range(i, n - 1);
        order.swap(i, j);
    }
    order[..k.min(n)].iter().map(|&i| list[i].clone()).collect()
}

/// A subset of `all` that `OutputClaims::Only` may ask for: each list a sorted subset, the DA root one the node can
/// publish.
pub fn subset(src: &mut Source, all: &AggregateClaims, inputs: &Inputs) -> AggregateClaims {
    fn pick<T: Clone>(src: &mut Source, list: &[T]) -> Vec<T> {
        let keep = src.below(4);
        list.iter()
            .filter(|_| keep == 0 || src.below(4) < keep)
            .cloned()
            .collect()
    }
    let da_commitment = if !inputs.blobs.is_empty() {
        all.da_commitment
    } else {
        let roots: Vec<_> = inputs.children.iter().filter_map(|(c, _)| c.da_commitment).collect();
        if roots.is_empty() || src.bool() {
            None
        } else {
            Some(*src.pick(&roots))
        }
    };
    AggregateClaims {
        lean_xmss: pick(src, &all.lean_xmss),
        lean_sphincs: pick(src, &all.lean_sphincs),
        lean_pcs: pick(src, &all.lean_pcs),
        da_commitment,
    }
}

/// The scheme signers every target draws from, and the honest children.
pub fn fixtures(ctx: &Ctx) -> Result<&'static fixtures::Fixtures, Finding> {
    static FIXTURES: OnceLock<fixtures::Fixtures> = OnceLock::new();
    if let Some(f) = FIXTURES.get() {
        return Ok(f);
    }
    let built = fixtures::Fixtures::load_or_build(ctx)?;
    Ok(FIXTURES.get_or_init(|| built))
}

/// The error's variant, for a note or a key.
pub fn kind(e: &AggregateError) -> String {
    match e {
        AggregateError::InvalidInput(why) => format!("InvalidInput({why})"),
        e => format!("{e:?}"),
    }
}
