//! Aggregation's liveness, from the Rust side: the guest must accept an honest child at every stack and rate and an
//! honest leanPCS opening proof at every size, and a node within the budget must run within the prover's caps.
//!
//! Signers sign many messages under one key, so a node of tens of thousands of claims costs seconds to draw, and most
//! parents are only run (`aggregation::fuzzing::execute_next`): the run succeeding is the guest accepting.

use crate::targets::aggregation::{Inputs, Node, Opening, Sphincs, Xmss, element, kind, subset};
use crate::{Cost, Ctx, Finding, Outcome, Source, Target};
use aggregation::{AggregateClaims, AggregateError, AggregateProof, MAX_RECURSIONS};
use lean_vm_core::cpu::layout_of;
use std::sync::{Mutex, OnceLock};
use verifier::layout::{N_TABLES, stacked_placements, table_log_heights};
use verifier::{MAX_LOG_MEMORY, MAX_STACKED_LOG, MAX_TABLE_LOG, MIN_LOG_MEMORY, Summary, VerifierError};

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "deep-agg-shapes",
        about: "a child of zeros announcing any sizes the native verifier walks, up to the largest stack: its scalars fit the guest's stream, and aggregation builds its witness without a panic and leaves the refusal to the guest",
        cost: Cost::Medium,
        run: shapes,
    },
    &Target {
        name: "deep-agg-children",
        about: "a node led by one kind of input (thousands of signatures of one scheme, blobs, openings, children), proved at any rate, then a parent over copies of it and earlier nodes: the child proves and verifies, and the parent's run accepts it",
        cost: Cost::Heavy,
        run: children,
    },
    &Target {
        name: "deep-agg-budget",
        about: "a node at the budget in one kind of input (leanXMSS, leanSPHINCS, openings, children carrying thousands of claims) or a mix: its run succeeds within the prover's caps",
        cost: Cost::Heavy,
        run: budget,
    },
    &Target {
        name: "deep-agg-signatures",
        about: "a leaf of leanXMSS signatures at drawn leaf indices among all 2^32, under keys, paths and messages of drawn and edge bytes, and leanSPHINCS signatures of fresh keys: the native verifier accepts each, so the run does",
        cost: Cost::Medium,
        run: signatures,
    },
    &Target {
        name: "deep-agg-openings",
        about: "a raw statement of leanPCS openings of drawn sizes, of zero, constant, sparse and random words at points on and off the cube: the leaf's run accepts every one",
        cost: Cost::Heavy,
        run: openings,
    },
    &Target {
        name: "deep-agg-ties",
        about: "a child whose queries tie in a drawn way at a drawn WHIR level, under a grind nonce chosen for it, which the native verifier accepts: the parent's run accepts it",
        cost: Cost::Heavy,
        run: ties,
    },
];

/// The most a node weighs (`NODE_BUDGET`).
const BUDGET: usize = 800_000;
/// The scalars of a child's proof the guest's stream holds (`STREAM_CAP`).
const STREAM_CAP: usize = 4096;

fn log_bytecode() -> usize {
    aggregation::unified_guest().prog.len().trailing_zeros() as usize
}

/// The first `n` of a pool of signers that `sign(i)` extends, on the prover's pool.
fn signers<T: Clone + Send>(pool: &Mutex<Vec<T>>, n: usize, sign: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let mut pool = pool.lock().unwrap_or_else(|e| e.into_inner());
    let have = pool.len();
    if have < n {
        pool.extend(lean_vm::__map_collect(n - have, |i| sign(have + i)));
    }
    pool[..n].to_vec()
}

fn message(tag: u8, i: usize) -> [u8; 40] {
    let mut message = [tag; 40];
    message[..8].copy_from_slice(&(i as u64).to_le_bytes());
    message
}

/// `n` leanXMSS claims of one key, claim `i` its message `i` signed at leaf `i % 16`.
fn xmss(n: usize) -> Vec<Xmss> {
    static KEY: OnceLock<lean_xmss::LeanXmssExpandedSecretKey> = OnceLock::new();
    static POOL: Mutex<Vec<Xmss>> = Mutex::new(Vec::new());
    let key = KEY.get_or_init(|| lean_xmss::LeanXmssExpandedSecretKey::pruned(&[7; 32], 4).expect("b = 4"));
    signers(&POOL, n, |i| {
        let message = message(0x11, i);
        (key.public_key(), message, lean_xmss::sign(key, &message, i as u32 % 16))
    })
}

/// `n` leanSPHINCS claims of one key, claim `i` its message `i`.
fn sphincs(n: usize) -> Vec<Sphincs> {
    static KEY: OnceLock<lean_sphincs::LeanSphincsExpandedSecretKey> = OnceLock::new();
    static POOL: Mutex<Vec<Sphincs>> = Mutex::new(Vec::new());
    let key = KEY.get_or_init(|| lean_sphincs::LeanSphincsExpandedSecretKey::new(&[9; 32]));
    signers(&POOL, n, |i| {
        let message = message(0x22, i);
        (key.public_key(), message, key.sign(&message))
    })
}

/// A leanPCS opening of `2^vars` words (zero, all ones, one nonzero word, the index, or random) at a drawn point, often
/// on the cube.
fn opening(src: &mut Source, vars: usize) -> Opening {
    let (kind, mut rng) = (src.below(6), src.rng());
    let words: Vec<u64> = (0..1u64 << vars)
        .map(|i| match kind {
            0 => 0,
            1 => u64::MAX,
            2 => u64::from(i == 5),
            3 => i,
            _ => rng.next_u64(),
        })
        .collect();
    let cube = src.chance(1, 4);
    let point: Vec<verifier::E> = (0..vars)
        .map(|_| match cube {
            true => verifier::E::new(src.below(2) as u64, 0, 0),
            false => element(src),
        })
        .collect();
    lean_pcs::open(lean_pcs::commit(words), &point)
}

/// A count up to `most`, its size in bits uniform.
fn log_size(src: &mut Source, most: usize) -> usize {
    let bits = src.below(most.max(1).ilog2() as usize + 1);
    ((1 << bits) + src.below(1 << bits)).min(most)
}

/// The stack's log size of a run of these table heights in `2^log_memory` cells.
fn stack_log(log_memory: usize, rows: [usize; N_TABLES]) -> usize {
    layout_of(log_bytecode(), log_memory, rows).shape.mu
}

/// Whether proving a node of `weight` at `rate` fits the worker's memory. A node of signatures peaks at several times
/// [`crate::node_peak_bytes`], which is fitted to nodes of children: up to these bytes for each unit of weight.
fn fits(weight: usize, rate: usize) -> bool {
    const PER_WEIGHT: [usize; 4] = [150 << 10, 190 << 10, 310 << 10, 440 << 10];
    crate::fits_memory((1 << 30) + weight * PER_WEIGHT[rate.clamp(1, PER_WEIGHT.len()) - 1])
}

/// The node's run in the guest: the stack it gives, or the finding that an honest node does not run or outgrows the
/// prover's caps. Notes the loops the run dispatched as parallel segments, and proves the node if one did not merge.
fn run(ctx: &Ctx, inputs: &Inputs, what: &str) -> Result<usize, Finding> {
    let detail = |why: String| format!("{}, {}: {why}", inputs.describe(), crate::pick::case_env());
    lean_vm_core::cpu::__take_segment_loops();
    aggregation::fuzzing::execute_next();
    let refused = crate::catch(|| inputs.aggregate())?;
    let (dispatched, merged, _) = lean_vm_core::cpu::__take_segment_loops();
    ctx.note(format!("segment loops {dispatched}, merged {merged}"));
    let (stats, memory) = match (refused, aggregation::fuzzing::take_run()) {
        (Err(AggregateError::ProvingFailed), Some(Ok(run))) => run,
        (outcome, run) => {
            let why = format!(
                "{:?}, run {:?}",
                outcome.err().map(|e| kind(&e)),
                run.and_then(Result::err)
            );
            return Err(Finding::high(format!("liveness: {what} does not run"), detail(why)));
        }
    };
    let (log_memory, mu) = (
        memory.trailing_zeros() as usize,
        stack_log(memory.trailing_zeros() as usize, stats.table_heights),
    );
    let within = mu <= MAX_STACKED_LOG
        && log_memory <= MAX_LOG_MEMORY
        && stats.table_heights.iter().all(|&rows| rows <= 1 << MAX_TABLE_LOG);
    if !within {
        let why = format!("stack 2^{mu}, memory 2^{log_memory}, {stats:?}");
        return Err(Finding::high(
            format!("liveness: {what} outgrows the prover's caps"),
            detail(why),
        ));
    }
    // A loop whose segments did not merge sent the run back to a serial one, which is rare: its proof must verify.
    if dispatched > merged && fits(inputs.weight(), inputs.rate) {
        prove(ctx, inputs, what)?;
    }
    Ok(mu)
}

/// The node proved: it aggregates to the claims it covers, or `only`, and verifies, in the verifier's port too.
#[cfg_attr(not(feature = "diff"), allow(unused_variables))]
fn prove(ctx: &Ctx, inputs: &Inputs, what: &str) -> Result<Node, Finding> {
    let detail = |why: &str| format!("{}, {}: {why}", inputs.describe(), crate::pick::case_env());
    let (claims, proof) = crate::catch(|| inputs.aggregate())?
        .map_err(|e| Finding::high(format!("liveness: {what} fails with {}", kind(&e)), detail("")))?;
    let want = inputs.only.clone().unwrap_or_else(|| inputs.all_claims());
    if claims != want {
        return Err(Finding::high(
            format!("liveness: {what} publishes other claims"),
            detail(""),
        ));
    }
    if !proof.verify(&claims) {
        return Err(Finding::high(
            format!("completeness: {what} does not verify"),
            detail(""),
        ));
    }
    // The port of the verifier that the Linux bindings run in its place accepts it too, at any size.
    #[cfg(feature = "diff")]
    {
        let mut ported = Ok(());
        proof.__verify_with(&claims, |_, public_input, proof| {
            let (guest, placement) = (aggregation::unified_guest(), Default::default());
            ported = crate::targets::diff::judge(ctx, guest, public_input, proof, placement, what).map(drop);
            false
        });
        ported?;
    }
    Ok((claims, proof))
}

/// What the native verifier reads of a node's proof, unchecked.
fn summary((claims, proof): &Node) -> Option<Summary> {
    let mut summary = None;
    proof.__verify_with(claims, |guest, public_input, proof| {
        summary = verifier::replay_unchecked(guest.bytecode(), public_input, proof).ok();
        false
    });
    summary
}

/// The columns' log sizes in stacking order, ties marked: the order the guest certifies and reads claims by.
fn stacking_order(summary: &Summary) -> String {
    let heights = table_log_heights(&summary.table_rows);
    let mut kappas = vec![
        ('m', summary.log_memory),
        ('b', log_bytecode()),
        ('q', heights[N_TABLES - 1] + 6),
    ];
    kappas.extend("xusdjk".chars().zip(heights));
    kappas.sort_by_key(|&(_, kappa)| std::cmp::Reverse(kappa));
    let mut order = String::new();
    for (i, &(name, kappa)) in kappas.iter().enumerate() {
        if i > 0 {
            order.push(if kappas[i - 1].1 == kappa { '=' } else { '>' });
        }
        order.push(name);
    }
    order
}

/// A WHIR level's tree as the guest walks it: its depth, the levels a query's path walks below the cap, in windows of
/// six, and its queries (`child.rs`'s `whir_levels` and `merkle_cap_depth`).
fn walk_of(config: &verifier::WhirConfig, level: usize) -> (usize, usize, usize) {
    let columns = config.log_n - config.folds[..=level].iter().sum::<usize>();
    let (depth, queries) = (columns + config.log_inv_rates[level], config.queries[level]);
    let near = (queries.next_power_of_two().ilog2() as usize)
        .saturating_sub(5)
        .max(2)
        .min(depth);
    (depth, (depth - near) / 6 * 6, queries)
}

/// How each query's path ties to the one before it by position, which the guest takes one arm for
/// (`child.rs`'s `merkle_hints`): 1 in the cap, 2 and the level they part at below it, `walked + 2` at one position.
fn ties_of(mut positions: Vec<u64>, walked: usize) -> Vec<usize> {
    positions.sort_unstable();
    let tie = |pair: &[u64]| match (pair[0] ^ pair[1]).checked_ilog2() {
        None => walked + 2,
        Some(bit) if (bit as usize) < walked => 2 + bit as usize,
        Some(_) => 1,
    };
    positions.windows(2).map(tie).collect()
}

/// Notes each (level 0 or deeper, windows, tie) of a child's Merkle openings. The low ties of a deep tree are rare: a
/// campaign's notes say which it reached.
fn note_walks(ctx: &Ctx, mu: usize, read: &Summary) {
    let Ok(config) = verifier::derive_config(mu, read.log_inv_rate) else {
        return;
    };
    for (level, paths) in read.read.openings.iter().enumerate() {
        let (_, walked, _) = walk_of(&config, level);
        let place = if level == 0 { "level 0" } else { "a deeper level" };
        for tie in ties_of(paths.iter().map(|path| path.leaf_index).collect(), walked) {
            ctx.note(format!("walk of {} windows at {place}, tie {tie}", walked / 6));
        }
    }
}

/// A "proof" of zeros announcing `log_memory`, `rows` and `rate`, of the length the unchecked walk reads, as a leaf
/// child of no claims, with what the walk read. An error if the walk refuses the sizes.
fn child_of_zeros(log_memory: u64, rows: [u64; N_TABLES], rate: u64) -> Result<(Node, Summary), VerifierError> {
    let guest = aggregation::unified_guest();
    let table = guest.stacked_bytecode();
    // A leaf's deferred claim: the zero point, where the bytecode is its first word.
    let vars = table.len().trailing_zeros() as usize;
    let mut defer = vec![0u8; (vars + 1) * 24];
    defer[vars * 24..vars * 24 + 8].copy_from_slice(&table[0].to_le_bytes());
    let claims = AggregateClaims::default();
    let leaf = |proof: &[u8]| AggregateProof::from_bytes(&[&defer, proof].concat()).expect("a deferred claim");
    let mut public_input = [0; 32];
    leaf(&[]).__verify_with(&claims, |_, statement, _| {
        public_input = *statement;
        false
    });
    let announced: Vec<u8> = ([log_memory].into_iter().chain(rows).chain([rate]))
        .flat_map(|size| [size, 0, 0])
        .flat_map(u64::to_le_bytes)
        .collect();
    // The walk reads the same bytes of every long enough string of zeros, so one length is read whole.
    let (mut short, mut long) = (announced.len(), 1 << 24);
    loop {
        let len = (short + long) / 2;
        let mut proof = announced.clone();
        proof.resize(len, 0);
        match verifier::replay_unchecked(guest.bytecode(), &public_input, &proof) {
            Ok(summary) => return Ok(((claims, leaf(&proof)), summary)),
            Err(VerifierError::ProofExhausted) if len < long => short = len + 1,
            Err(VerifierError::ProofNotConsumed) if len > short => long = len - 1,
            Err(e) => return Err(e),
        }
    }
}

fn shapes(src: &mut Source, ctx: &Ctx) -> Outcome {
    let mut log_memory = src.range(MIN_LOG_MEMORY, MAX_LOG_MEMORY);
    let mut logs: [usize; N_TABLES] = std::array::from_fn(|_| src.below(MAX_TABLE_LOG + 1));
    // Mostly a stack the verifier takes, often the largest: shrink drawn columns until it fits.
    let fit = src.chance(7, 8);
    let stack = |log_memory, logs: &[usize; N_TABLES]| {
        stacked_placements(
            log_memory,
            log_bytecode(),
            &table_log_heights(&logs.map(|log| 1 << log)),
        )
        .1
    };
    while fit && stack(log_memory, &logs) > MAX_STACKED_LOG {
        match src.below(N_TABLES + 1) {
            N_TABLES => log_memory = log_memory.max(MIN_LOG_MEMORY + 1) - 1,
            table => logs[table] = logs[table].saturating_sub(1),
        }
    }
    // A table's rows: its height, fewer, or half of it and one more.
    let rows = logs.map(|log| match src.below(3) {
        0 => 1u64 << log,
        1 => (1 << log) - (1 << log) / 3,
        _ => (1 << log >> 1) + src.below(2) as u64,
    });
    let rate = src.range(1, 4) as u64;
    let detail = format!("memory 2^{log_memory}, rows {rows:?}, rate {rate}");
    let (child, summary) = match crate::catch(|| child_of_zeros(log_memory as u64, rows, rate))? {
        Ok(child) => child,
        Err(e) => {
            ctx.note(format!("walk {e:?}"));
            return Ok(());
        }
    };
    let mu = stack_log(summary.log_memory, rows.map(|rows| rows as usize));
    ctx.note(format!("stack 2^{mu}"));
    ctx.note(format!("scalars {}", summary.read.scalars.len() / 128 * 128));
    if summary.read.scalars.len() > STREAM_CAP {
        return Err(Finding::high(
            "liveness: a child the native verifier walks has more scalars than the guest's stream",
            format!("{detail}: {} scalars", summary.read.scalars.len()),
        ));
    }
    let inputs = Inputs {
        children: vec![child],
        rate: 1,
        ..Inputs::default()
    };
    aggregation::fuzzing::execute_next();
    let refused = crate::catch(|| inputs.aggregate())?;
    match (refused, aggregation::fuzzing::take_run()) {
        (Err(AggregateError::ProvingFailed), Some(Err(_))) => Ok(()),
        (Err(AggregateError::ProvingFailed), Some(Ok(_))) => Err(Finding::critical(
            "soundness: the guest accepts a child of zeros",
            detail,
        )),
        (outcome, _) => Err(Finding::high(
            "liveness: a child the native verifier walks is refused before the guest runs",
            format!("{detail}: {:?}", outcome.err().map(|e| kind(&e))),
        )),
    }
}

/// Small nodes for a case's nodes to take as children, each drawn from its index over those before it, so that
/// every process proves the same ones and a case replays alone.
fn earlier(ctx: &Ctx) -> Result<Vec<Node>, Finding> {
    static EARLIER: Mutex<Vec<Node>> = Mutex::new(Vec::new());
    let mut earlier = EARLIER.lock().unwrap_or_else(|e| e.into_inner());
    while earlier.len() < 8 {
        let inputs = draw(&mut Source::from_seed(earlier.len() as u64), 0, &earlier);
        let node = prove(ctx, &inputs, "a small honest node")?;
        earlier.push(node);
    }
    Ok(earlier.clone())
}

/// A node led by one kind of input, over some of `proved`, its size capped by `depth`.
fn draw(src: &mut Source, depth: u8, proved: &[Node]) -> Inputs {
    let (most_xmss, most_sphincs, most_openings, vars_span) = match depth {
        0 => (32, 4, 1, 0),
        1 => (4096, 512, 8, 3),
        _ => (25_000, 4000, lean_pcs::MAX_CLAIMS_PER_STATEMENT, 8),
    };
    let lead = src.below(6);
    let count = |src: &mut Source, kind: usize, most: usize| match lead {
        l if l == kind || l == 5 => log_size(src, most),
        _ if src.chance(1, 3) => src.size(3),
        _ => 0,
    };
    let (n_xmss, n_sphincs) = (count(src, 0, most_xmss), count(src, 1, most_sphincs));
    let n_blobs = count(src, 2, lean_da::DA_MAX_ROWS);
    let n_openings = count(src, 3, most_openings);
    let n_children = if proved.is_empty() {
        0
    } else {
        count(src, 4, MAX_RECURSIONS)
    };
    // Claims from a drawn start, so that nodes overlap now and then.
    let from = |src: &mut Source| if src.bool() { 0 } else { src.below(64) };
    let (from_xmss, from_sphincs) = (from(src), from(src));
    let mut inputs = Inputs {
        children: (0..n_children).map(|_| src.pick(proved).clone()).collect(),
        xmss: xmss(from_xmss + n_xmss).split_off(from_xmss),
        sphincs: sphincs(from_sphincs + n_sphincs).split_off(from_sphincs),
        lean_pcs: (0..n_openings)
            .map(|_| {
                let vars = lean_pcs::MIN_VARIABLES + src.below(vars_span + 1);
                opening(src, vars)
            })
            .collect(),
        blobs: (0..n_blobs).map(|_| src.u64()).collect(),
        only: None,
        rate: src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
    };
    while inputs.weight() > BUDGET {
        inputs.children.truncate(inputs.children.len() / 2);
        inputs.xmss.truncate(inputs.xmss.len() / 2);
        inputs.sphincs.truncate(inputs.sphincs.len() / 2);
        inputs.lean_pcs.truncate(inputs.lean_pcs.len() / 2);
    }
    if src.chance(1, 4) {
        let all = inputs.all_claims();
        inputs.only = Some(subset(src, &all, &inputs));
    }
    inputs
}

fn children(src: &mut Source, ctx: &Ctx) -> Outcome {
    let proved = earlier(ctx)?;
    let inputs = draw(src, ctx.depth, &proved);
    if !inputs.fits_memory() || !fits(inputs.weight(), inputs.rate) {
        ctx.note("past the memory limit");
        return Ok(());
    }
    let child = prove(ctx, &inputs, "an honest node")?;
    let read = summary(&child).expect("a proof that verifies is walked");
    let mu = stack_log(read.log_memory, std::array::from_fn(|t| read.table_rows[t] as usize));
    ctx.note(format!("child stack 2^{mu} rate {}", inputs.rate));
    ctx.note(format!("child order {}", stacking_order(&read)));
    let heights = table_log_heights(&read.table_rows);
    let lanes = stacked_placements(read.log_memory, log_bytecode(), &heights).2;
    ctx.note(format!("child lanes {lanes}"));
    note_walks(ctx, mu, &read);
    // The parent: copies of the child, some earlier nodes, and a few raw claims the child may cover too.
    let claims = child.0.lean_xmss.len() + child.0.lean_sphincs.len() + child.0.lean_pcs.len();
    let copies = src
        .size(MAX_RECURSIONS)
        .clamp(1, BUDGET / (8200 + claims).max(1))
        .min(MAX_RECURSIONS);
    let mut parent = Inputs {
        children: vec![child.clone(); copies],
        xmss: xmss(src.size(8)),
        rate: 1,
        ..Inputs::default()
    };
    while parent.children.len() < MAX_RECURSIONS && !proved.is_empty() && src.chance(1, 2) {
        let at = src.below(parent.children.len() + 1);
        parent.children.insert(at, src.pick(&proved).clone());
        if parent.weight() > BUDGET {
            parent.children.remove(at);
            break;
        }
    }
    if src.chance(1, 4) {
        let all = parent.all_claims();
        parent.only = Some(subset(src, &all, &parent));
    }
    ctx.note(format!("parent of {}", parent.children.len().next_power_of_two()));
    let parent_mu = run(ctx, &parent, "a parent of honest children")?;
    ctx.note(format!("parent stack 2^{parent_mu}"));
    Ok(())
}

/// A leaf of `n` leanXMSS claims at the least rate, made once per process for each `n`: `None` if proving it does not
/// fit the worker's memory.
fn leaf_of(ctx: &Ctx, n: usize) -> Result<Option<Node>, Finding> {
    static LEAVES: Mutex<Vec<(usize, Node)>> = Mutex::new(Vec::new());
    let mut leaves = LEAVES.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, leaf)) = leaves.iter().find(|(claims, _)| *claims == n) {
        return Ok(Some(leaf.clone()));
    }
    if !fits(16 * n, 1) {
        return Ok(None);
    }
    let inputs = Inputs {
        xmss: xmss(n),
        rate: 1,
        ..Inputs::default()
    };
    let leaf = prove(ctx, &inputs, "a leaf of leanXMSS claims")?;
    leaves.push((n, leaf.clone()));
    Ok(Some(leaf))
}

fn budget(src: &mut Source, ctx: &Ctx) -> Outcome {
    // Below depth 2 the budget is a sixteenth, which costs a sixteenth of the signatures.
    let budget = if ctx.depth >= 2 { BUDGET } else { BUDGET / 16 };
    let mut inputs = Inputs {
        rate: src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
        ..Inputs::default()
    };
    let lead = src.below(5);
    ctx.note(format!("lead {lead}"));
    match lead {
        0 => {}
        1 => inputs.sphincs = sphincs(budget / 100 - src.below(2)),
        2 => {
            let n = (budget / 12500).min(lean_pcs::MAX_CLAIMS_PER_STATEMENT) - src.below(2);
            inputs.lean_pcs = (0..n).map(|_| opening(src, lean_pcs::MIN_VARIABLES)).collect();
        }
        // Children that carry as many claims as the budget lets them, all but the first's in duplicate slots.
        3 => {
            let copies = src.range(1, MAX_RECURSIONS.min(budget / 8200 - 1));
            let claims = (budget / copies - 8200).min(budget / 16 - 8);
            let Some(leaf) = leaf_of(ctx, claims)? else {
                ctx.note("past the memory limit");
                return Ok(());
            };
            inputs.children = vec![leaf; copies];
        }
        _ => {
            inputs.blobs = (0..src.below(lean_da::DA_MAX_ROWS + 1)).map(|_| src.u64()).collect();
            let left = |inputs: &Inputs| budget.saturating_sub(inputs.weight());
            let n_children = src.below(MAX_RECURSIONS + 1).min(left(&inputs) / 8202);
            inputs.children = leaf_of(ctx, 2)?.map_or(Vec::new(), |leaf| vec![leaf; n_children]);
            inputs.sphincs = sphincs(src.below(left(&inputs) / 100 + 1));
            let n = src.below((left(&inputs) / 12500).min(8) + 1);
            inputs.lean_pcs = (0..n).map(|_| opening(src, lean_pcs::MIN_VARIABLES)).collect();
        }
    }
    // leanXMSS claims fill what is left, to the budget or one claim under it.
    let fill = budget.saturating_sub(inputs.weight()) / 16;
    inputs.xmss = xmss(fill.saturating_sub(src.below(2)));
    if src.chance(1, 4) {
        let all = inputs.all_claims();
        inputs.only = Some(subset(src, &all, &inputs));
    }
    ctx.note(format!("under the budget by {}", budget - inputs.weight()));
    let mu = run(ctx, &inputs, "a node at the budget")?;
    ctx.note(format!("stack 2^{mu}"));
    Ok(())
}

fn openings(src: &mut Source, ctx: &Ctx) -> Outcome {
    let span = match ctx.depth {
        0 => 1,
        1 => 6,
        _ => 10,
    };
    let sizes: Vec<usize> = (0..src.range(1, 3))
        .map(|_| lean_pcs::MIN_VARIABLES + src.below(span + 1))
        .collect();
    let mut inputs = Inputs {
        lean_pcs: sizes.iter().map(|&vars| opening(src, vars)).collect(),
        rate: 1,
        ..Inputs::default()
    };
    // A claim repeated, as a statement may.
    if src.chance(1, 4) {
        let again = src.pick(&inputs.lean_pcs).clone();
        inputs.lean_pcs.push(again);
    }
    for &vars in &sizes {
        ctx.note(format!("variables {vars}"));
    }
    run(ctx, &inputs, "a leaf of honest leanPCS openings").map(drop)
}

/// `L` bytes, now and then all zeros or all ones.
fn bytes<const L: usize>(src: &mut Source) -> [u8; L] {
    match src.below(8) {
        0 => [0; L],
        1 => [0xff; L],
        _ => src.bulk(L).try_into().expect("L bytes"),
    }
}

/// A leanXMSS signer at leaf index `e`, which no key generation reaches in a test's time: a one-time key of drawn
/// chain starts there, under drawn siblings, whose root is the key's. `lean_xmss::verify` accepts its signature.
fn xmss_at(src: &mut Source, e: u32) -> Xmss {
    use lean_xmss::internals::*;
    let pp: PublicParam = bytes(src);
    let starts: [Digest; V] = std::array::from_fn(|_| bytes(src));
    let path: [Digest; lean_xmss::LOG_LIFETIME] = std::array::from_fn(|_| bytes(src));
    let leaf = wots_pk(&pp, e, &chain_ends(&pp, e, &[0; V], &starts));
    let root = keccak256::path_fold(leaf, e as usize, &path, |level, j, children| {
        node(&pp, level, j as u32, children)
    });
    let pk = lean_xmss::LeanXmssPublicKey::from_bytes([pp, root].as_flattened().try_into().expect("a key's bytes"));
    let message = bytes(src);
    // The first randomizer from a drawn one under which the digest is a codeword.
    let (first, fill) = (src.u64(), src.u8());
    let (randomizer, x) = (first..)
        .find_map(|trial| {
            let mut randomizer = [fill; RANDOMIZER_LEN];
            randomizer[..8].copy_from_slice(&trial.to_le_bytes());
            codeword(&message_digest(&randomizer, &pp, &root, e, &message)).map(|x| (randomizer, x))
        })
        .expect("a codeword");
    let values: [Digest; V] = std::array::from_fn(|i| chain(&pp, e, i, 0, x[i].into(), starts[i]));
    let signature = [
        &e.to_be_bytes()[..],
        &randomizer,
        values.as_flattened(),
        path.as_flattened(),
    ]
    .concat();
    let signature =
        lean_xmss::LeanXmssSignature::from_bytes(signature.as_slice().try_into().expect("a signature's bytes"));
    assert!(
        lean_xmss::verify(&pk, &message, &signature),
        "a crafted signer verifies"
    );
    (pk, message, signature)
}

fn signatures(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n_sphincs = src.below(3);
    // Now and then enough signatures for their loop to run as parallel segments.
    let most = if src.chance(1, 8) { 40 } else { 6 };
    let xmss = (0..src.range(usize::from(n_sphincs == 0), most))
        .map(|_| {
            let e = match src.below(4) {
                0 => src.edgy_u64() as u32,
                1 => src.below(1 << 16) as u32,
                _ => src.u32(),
            };
            ctx.note(format!("leaf index of {} bits", u32::BITS - e.leading_zeros()));
            xmss_at(src, e)
        })
        .collect();
    let sphincs = (0..n_sphincs)
        .map(|_| {
            let (key, message) = (lean_sphincs::LeanSphincsExpandedSecretKey::new(&bytes(src)), bytes(src));
            (key.public_key(), message, key.sign(&message))
        })
        .collect();
    let mut inputs = Inputs {
        xmss,
        sphincs,
        rate: src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
        ..Inputs::default()
    };
    // Two signers may share a claim only by drawing the same bytes: `aggregate` keeps the first.
    if src.chance(1, 4) {
        let all = inputs.all_claims();
        inputs.only = Some(subset(src, &all, &inputs));
    }
    run(ctx, &inputs, "a leaf of honest signatures")?;
    if ctx.depth >= 2 || src.chance(1, 16) {
        ctx.note("proven");
        prove(ctx, &inputs, "a leaf of honest signatures")?;
    }
    Ok(())
}

/// Leaves whose WHIR level walks one to four windows: leanXMSS claims, rate, level. The last two take 20 and 60 GiB.
const WALKS: [(usize, usize, usize); 6] = [
    (1, 1, 2),
    (1, 4, 0),
    (50, 4, 0),
    (120, 4, 1),
    (5000, 4, 0),
    (9000, 4, 1),
];

/// The positions a level's queries take from `state`, a grind's nonce bound (`verifier`'s `sample_queries`).
fn positions(mut state: fiat_shamir_prover::FiatShamirState, depth: usize, queries: usize) -> Vec<u64> {
    let mut positions = Vec::with_capacity(queries);
    while positions.len() < queries {
        let sample = state.sample();
        let limbs = [sample.c0, sample.c1, sample.c2, 0];
        for chunk in 0..(192 / depth).min(queries - positions.len()) {
            let (limb, shift) = (chunk * depth / 64, chunk * depth % 64);
            let window = (u128::from(limbs[limb]) | u128::from(limbs[limb + 1]) << 64) >> shift;
            positions.push(window as u64 & ((1 << depth) - 1));
        }
    }
    positions
}

fn ties(src: &mut Source, ctx: &Ctx) -> Outcome {
    let (claims, rate, level) = WALKS[src.below(if ctx.depth >= 2 { 6 } else { 4 })];
    let inputs = Inputs {
        xmss: xmss(claims),
        rate,
        ..Inputs::default()
    };
    if !fits(inputs.weight(), rate) {
        ctx.note("past the memory limit");
        return Ok(());
    }
    let mu = run(ctx, &inputs, "a leaf of leanXMSS claims")?;
    let config = verifier::derive_config(mu, rate).expect("a stack the prover takes");
    let (depth, walked, queries) = walk_of(&config, level);
    let tie = src.range(2, walked + 2);
    ctx.note(format!("tie {tie} of {} windows at level {}", walked / 6, level.min(1)));
    // The least nonce of the level's grind, from a drawn one, under which two queries tie so: the pool searches a
    // window of nonces per thread.
    let from = src.below(1 << 16) as u64;
    fiat_shamir_prover::tamper::arm_nonce(Box::new(move |grind, bits, state, honest| {
        if grind != level {
            return honest;
        }
        let window = |w: u64| (from + w) << 26..(from + w + 1) << 26;
        let first = |w: u64| {
            let mut nonces = window(w);
            while let Some(nonce) = state.__next_nonce(bits, nonces.start, nonces.end) {
                let mut bound = state.clone();
                bound.__bind(nonce);
                if ties_of(positions(bound, depth, queries), walked).contains(&tie) {
                    return Some(nonce);
                }
                nonces.start = nonce + 1;
            }
            None
        };
        let threads = crate::pick::threads() as u64;
        (0..)
            .find_map(|sweep| {
                let found = lean_vm::__map_collect(threads as usize, |thread| first(sweep * threads + thread as u64));
                found.into_iter().flatten().min()
            })
            .expect("a nonce")
    }));
    let child = prove(ctx, &inputs, "a leaf under a chosen grind nonce");
    fiat_shamir_prover::tamper::disarm();
    let child = child?;
    let read = summary(&child).expect("a proof that verifies is walked");
    let paths = read.read.openings[level].iter().map(|path| path.leaf_index);
    if !ties_of(paths.collect(), walked).contains(&tie) {
        return Err(Finding::low(
            "fuzzer: the chosen nonce does not give the tie",
            inputs.describe(),
        ));
    }
    let parent = Inputs {
        children: vec![child],
        rate: 1,
        ..Inputs::default()
    };
    run(ctx, &parent, "a parent of a child under a chosen grind nonce").map(drop)
}
