//! `liveness-recursion`: a recursion tree drawn from a seed, its leaves over both schemes, blobs and leanPCS openings,
//! each level of up to two distinct nodes of 1 to `MAX_RECURSIONS` children, each node at its own rate. Every node
//! aggregates and verifies; the root proves to the same bytes in another tier, in the other memory mode, and in every
//! process that draws the same tree.

use super::{again, on_time};
use crate::honest::same_everywhere;
use crate::pick::other_tier;
use crate::{Ctx, Finding, Outcome, Rng, Source};
use crate::{node_peak_bytes, node_weight};
use aggregation::signers_cache::{get_lean_sphincs_signers, get_signers};
use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::time::Instant;

const N_XMSS: usize = 64;
const N_SPHINCS: usize = 16;

type Node = (AggregateClaims, AggregateProof);

/// One `aggregate` call's inputs, by index into the signers, the blobs' and openings' seeds, and the children.
#[derive(Clone, Debug, Default)]
struct Plan {
    xmss: Vec<usize>,
    sphincs: Vec<usize>,
    blobs: Vec<u64>,
    openings: Vec<u64>,
    rate: usize,
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let threads = crate::pick::threads();
    let shared = src.bool();
    let seed = if shared { src.below(8) as u64 } else { src.u64() };
    let mut g = Source::from_seed(seed ^ 0xa66_0000);
    // Few threads or a smoke test: a smaller tree, so a case stays within its timeout.
    let (max_depth, max_fan) = match (ctx.depth, threads) {
        (0, _) => (1, 2),
        (_, ..=2) => (2, 4),
        (1, _) => (3, 16),
        _ => (3, aggregation::MAX_RECURSIONS),
    };
    let depth = g.range(1, 3).min(max_depth);
    let low_memory = src.bool();
    lean_vm::set_low_memory(low_memory);
    ctx.note(format!("depth {}", depth + 1));
    ctx.note(format!("low memory {low_memory}"));

    let mut level: Vec<Node> = Vec::new();
    let mut description = Vec::new();
    for _ in 0..g.range(1, 2) {
        let plan = leaf(&mut g);
        description.push(format!("leaf {plan:?}"));
        level.push(prove(&[], &plan, &description)?);
    }
    let mut root = None;
    for height in 1..=depth {
        let distinct = if height == depth { 1 } else { g.range(1, 2) };
        let mut next = Vec::new();
        for _ in 0..distinct {
            let fan = g.size(max_fan).clamp(1, max_fan);
            let children: Vec<Node> = (0..fan).map(|_| level[g.below(level.len())].clone()).collect();
            let mut plan = if g.chance(1, 4) { leaf(&mut g) } else { Plan::default() };
            plan.rate = g.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE);
            description.push(format!("height {height}, {fan} children, {plan:?}"));
            let weight = node_weight(
                &children,
                plan.blobs.len(),
                plan.xmss.len(),
                plan.sphincs.len(),
                plan.openings.len(),
            );
            // Its openings are of the fewest variables: no commitment to count.
            if !crate::fits_memory(node_peak_bytes(weight, plan.blobs.len(), [], plan.rate)) {
                ctx.note("past the memory limit");
                return Ok(());
            }
            ctx.note(format!("fan-in {}", fan.next_power_of_two()));
            next.push(prove(&children, &plan, &description)?);
            root = Some((children, plan));
        }
        level = next;
    }
    let (children, plan) = root.expect("a level above the leaves");
    let (claims, proof) = &level[0];
    let bytes = [claims.to_bytes(), proof.to_bytes()].concat();
    let scenario = format!("depth cap {max_depth}, fan-in cap {max_fan}, seed {seed}");
    if shared {
        same_everywhere(ctx, "liveness-recursion", &scenario, &bytes)?;
    }
    let detail = |extra: &str| format!("{}\n{}: {extra}", description.join("\n"), crate::pick::case_env());
    if src.chance(1, 3) {
        let tier = other_tier(src).unwrap_or_else(dispatch::tier);
        let flip = src.bool();
        let again = again(ctx, "root again", tier, low_memory, flip, || {
            aggregate(&children, &plan)
        })?;
        if !again
            .as_ref()
            .is_ok_and(|(c, p)| c == claims && p.to_bytes() == proof.to_bytes())
        {
            return Err(Finding::high(
                "determinism: a recursion root proves differently in another tier or memory mode",
                detail(&format!(
                    "{tier:?}, low memory {}: {:?}",
                    low_memory ^ flip,
                    again.err()
                )),
            ));
        }
    }
    Ok(())
}

/// A leaf's raw inputs: some of the signers of each scheme, blobs, leanPCS openings, never none of all.
fn leaf(g: &mut Source) -> Plan {
    let run = |g: &mut Source, n: usize, max: usize| {
        let len = g.size(max);
        let start = g.below(n - len + 1);
        (start..start + len).collect::<Vec<_>>()
    };
    let mut plan = Plan {
        xmss: run(g, N_XMSS, 16),
        sphincs: run(g, N_SPHINCS, 3),
        blobs: (0..if g.chance(1, 3) { g.range(1, 3) } else { 0 })
            .map(|_| g.u64())
            .collect(),
        openings: (0..if g.chance(1, 4) { g.range(1, 2) } else { 0 })
            .map(|_| g.below(8) as u64)
            .collect(),
        rate: g.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
    };
    if plan.xmss.is_empty() && plan.sphincs.is_empty() && plan.blobs.is_empty() && plan.openings.is_empty() {
        plan.xmss.push(g.below(N_XMSS));
    }
    plan
}

/// Aggregate, verify, and time a node.
fn prove(children: &[Node], plan: &Plan, description: &[String]) -> Result<Node, Finding> {
    let detail = || format!("{}\n{}", description.join("\n"), crate::pick::case_env());
    let start = Instant::now();
    let (claims, proof) = aggregate(children, plan).map_err(|e| {
        let kind = match &e {
            AggregateError::InvalidInput(why) => format!("InvalidInput({why})"),
            e => format!("{e:?}"),
        };
        Finding::high(
            format!("liveness: an honest recursion node fails with {kind}"),
            detail(),
        )
    })?;
    let elapsed = start.elapsed();
    if !proof.verify(&claims) {
        return Err(Finding::high(
            "completeness: an honest recursion node does not verify",
            detail(),
        ));
    }
    let shape = format!(
        "children {}, leanXMSS {}, leanSPHINCS {}, blobs {}, openings {}, rate {}",
        children.len().next_power_of_two(),
        plan.xmss.len().next_power_of_two(),
        plan.sphincs.len(),
        plan.blobs.len(),
        plan.openings.len(),
        plan.rate
    );
    on_time("a recursion node", &shape, elapsed)?;
    Ok((claims, proof))
}

fn aggregate(children: &[Node], plan: &Plan) -> Result<Node, AggregateError> {
    let xmss = get_signers(N_XMSS);
    let sphincs = get_lean_sphincs_signers(N_SPHINCS);
    let blobs: Vec<lean_da::Blob> = plan.blobs.iter().map(|&s| blob(s)).collect();
    let matrix = (!blobs.is_empty()).then(|| lean_da::BlobMatrix::build(&blobs).expect("1 to 32 blobs"));
    lean_vm::aggregate(
        children,
        plan.xmss.iter().map(|&i| xmss[i].clone()).collect(),
        plan.sphincs.iter().map(|&i| sphincs[i].clone()).collect(),
        plan.openings.iter().map(|&s| opening(s)).collect(),
        matrix.as_ref(),
        OutputClaims::All,
        plan.rate,
    )
}

/// A blob of symbols drawn from `seed`, all zero or all ones for two seeds in eight.
fn blob(seed: u64) -> lean_da::Blob {
    let mut rng = Rng::new(seed);
    std::array::from_fn(|_| match seed % 8 {
        0 => 0,
        1 => u128::MAX,
        _ => u128::from(rng.next_u64()) | u128::from(rng.next_u64()) << 64,
    })
}

/// The leanPCS opening of seed `seed`, at the least variable count, made once per process.
pub(super) fn opening(seed: u64) -> (lean_pcs::LeanPcsClaim, Vec<u8>) {
    static OPENINGS: Mutex<BTreeMap<u64, (lean_pcs::LeanPcsClaim, Vec<u8>)>> = Mutex::new(BTreeMap::new());
    let mut openings = OPENINGS.lock().unwrap_or_else(|e| e.into_inner());
    openings
        .entry(seed)
        .or_insert_with(|| {
            let mut rng = Rng::new(seed);
            let words = (0..1 << lean_pcs::MIN_VARIABLES).map(|_| rng.next_u64()).collect();
            let point: Vec<verifier::E> = (0..lean_pcs::MIN_VARIABLES)
                .map(|_| verifier::E::new(rng.next_u64(), rng.next_u64(), rng.next_u64()))
                .collect();
            lean_pcs::open(lean_pcs::commit(words), &point)
        })
        .clone()
}
