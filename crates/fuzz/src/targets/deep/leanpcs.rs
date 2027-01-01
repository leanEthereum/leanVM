//! Deep liveness hunts on leanPCS and LeanDA as users call them.
//!
//! `deep-leanpcs-open` commits and opens at every size up to `2^32`, on words and points built against the prover's
//! special cases: the projection's runs of equal blocks, lanes and rows that repeat, a codeword constant along its
//! domain, and a point whose coordinates are each zero, one, in `K` or a repeat. A case is its first bytes, so
//! `repro --input` of a few bytes names one: the size above [`lean_pcs::MIN_VARIABLES`], the words, the point, the
//! memory mode, then the seed.
//!
//! `deep-leanpcs-ties` hunts the query patterns an opening proof rarely has at a large size: two queries on one leaf,
//! on two leaves under one node of a low level, and each other level their paths can part at, which the guest's Merkle
//! walk takes one arm each for. The zero polynomial's opening proof costs its grinds alone ([`zero_opening`]), so the
//! target searches thousands of points for the patterns this process has not seen, at any size, and hands the guest
//! statements of them, up to 64 claims each, behind a claim at a zero, one, `K` or mixed point.

use crate::honest::same_everywhere;
use crate::pick::other_tier;
use crate::{Cost, Ctx, Finding, Outcome, Rng, Source, Target, catch};
use aggregation::{AggregateError, OutputClaims};
use dispatch::TieredProver;
use fiat_shamir_prover::ProverState;
use lean_da::{BLOB_SYMBOLS, Blob, BlobMatrix, CELL_SYMBOLS, CELLS_PER_ROW, DA_MAX_ROWS};
use lean_pcs::{Commitment, Digest, LeanPcsClaim, MAX_VARIABLES, MIN_VARIABLES, shake256_320};
use lean_vm_core::cpu::layout_of;
use primitives::field::F192;
use std::collections::BTreeSet;
use std::sync::Mutex;
use verifier::{E, INITIAL_FOLDING_FACTOR, QUERY_GRINDING_BITS};

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "deep-leanpcs-open",
        about: "leanPCS commit and open at every size to 2^32, of words that repeat by block, lane or row and points of zero, one, K and repeated coordinates: the value is the polynomial's, the proof verifies, and every tier, thread count and memory mode gives the same bytes",
        cost: Cost::Heavy,
        run: open,
    },
    &Target {
        name: "deep-leanpcs-ties",
        about: "opening proofs of the zero polynomial at every size to 2^32, searched for queries on one leaf or parting at a level not seen yet: the proof is the prover's, verifies, and the guest accepts it alone and in a statement of up to 64",
        cost: Cost::Heavy,
        run: ties,
    },
    &Target {
        name: "deep-leanda-blobs",
        about: "1 to 32 blobs of zeros, ones, one limb, one symbol, repeats and random symbols: every cell of a column opens under the commitment and no other count, a zero blob more commits apart, and the guest accepts the node",
        cost: Cost::Medium,
        run: blobs,
    },
];

const WORDS: &[&str] = &[
    "zero", "first", "last", "constant", "by lane", "by row", "by block", "runs", "row zero", "one lane", "affine",
    "bits", "random",
];
const POINTS: &[&str] = &["zero", "one", "corner", "mixed", "lanes in K", "rows in K", "random"];

/// The most variables at each depth: a case holds about `2^(n + 5)` bytes.
fn max_variables(depth: u8) -> usize {
    match depth {
        0 => MIN_VARIABLES + 2,
        1 => 24,
        2 => 28,
        _ => MAX_VARIABLES,
    }
}

fn open(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = src.range(MIN_VARIABLES, MAX_VARIABLES);
    let (words_kind, point_kind) = (src.below(WORDS.len()), src.below(POINTS.len()));
    let low_memory = src.bool();
    let seed = src.below(4) as u64;
    if n > max_variables(ctx.depth) || !crate::fits_memory(1 << (n + 5)) {
        return Ok(());
    }
    TieredProver::set_low_memory(low_memory);
    let scenario = format!(
        "n {n}, words {}, point {}, seed {seed}",
        WORDS[words_kind], POINTS[point_kind]
    );
    for note in scenario.split(", ").take(3) {
        ctx.note(note);
    }
    let detail = |extra: &str| {
        format!(
            "{scenario}, low memory {low_memory}, {}: {extra}",
            crate::pick::case_env()
        )
    };

    let point = point(&mut Rng::new(seed ^ 0x9e37), n, point_kind);
    let (claim, proof) = commit_open(n, seed, words_kind, &point).map_err(|f| {
        let f = f.in_context("liveness: leanPCS commit or open panics");
        Finding::high(f.key, detail(&f.detail))
    })?;
    if let Some(want) = value(n, seed, words_kind, &point)
        && claim.value != want
    {
        return Err(Finding::high(
            "liveness: leanPCS opens to a value other than the polynomial's",
            detail(&format!("got {:?}, want {want:?}", claim.value)),
        ));
    }
    if let Err(e) = lean_pcs::replay(&claim, &proof) {
        return Err(Finding::high(
            format!("completeness: leanPCS rejects an honest opening proof: {e:?}"),
            detail(""),
        ));
    }
    same_everywhere(
        ctx,
        "deep-leanpcs-open",
        &scenario,
        &[claim.encode(), proof.clone()].concat(),
    )?;
    if let Some(other) = other_tier(src).or(src.bool().then(dispatch::tier)) {
        // The other memory mode for the commitment, and now and then for the opening alone.
        let (flip, between) = (src.bool(), src.bool());
        ctx.note(format!(
            "again in {other:?}, memory mode flipped {flip}, then {between}"
        ));
        TieredProver::set_low_memory(low_memory ^ flip);
        let again = catch(|| {
            dispatch::__with_tier(other, || {
                let committed = lean_pcs::commit(words(n, seed, words_kind));
                TieredProver::set_low_memory(low_memory ^ flip ^ between);
                lean_pcs::open(committed, &point)
            })
        });
        TieredProver::set_low_memory(low_memory);
        if again.ok() != Some((claim.clone(), proof.clone())) {
            return Err(Finding::high(
                "determinism: leanPCS proves differently in another tier or memory mode",
                detail(&format!("{other:?}, low memory {}, then {between}", low_memory ^ flip)),
            ));
        }
    }
    // The guest takes the claim's bytes and the proof's rows as they are, whatever the words and the point.
    accept(
        ctx,
        (n, src.log_inv_rate(), false),
        vec![(claim, proof)],
        BTreeSet::new(),
        scenario,
    )
}

/// Commit to the words and open at `point`, a panic caught.
fn commit_open(n: usize, seed: u64, kind: usize, point: &[E]) -> Result<(LeanPcsClaim, Vec<u8>), Finding> {
    catch(|| lean_pcs::open(lean_pcs::commit(words(n, seed, kind)), point))
}

/// A word from `seed` and an index, nonzero.
fn mix(seed: u64, i: u64) -> u64 {
    Rng::new(seed ^ i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).next_u64() | 1
}

/// `2^n` words of the kind [`WORDS`] names at `kind`, drawn from `seed`. A lane is a block of `2^(n - 6)` words, a row
/// an index inside it, a block `2^10` words.
fn words(n: usize, seed: u64, kind: usize) -> Vec<u64> {
    let len = 1usize << n;
    let lane_vars = n - INITIAL_FOLDING_FACTOR;
    let mut rng = Rng::new(seed);
    let by = |f: &dyn Fn(usize) -> u64| -> Vec<u64> { (0..len).map(f).collect() };
    match WORDS[kind] {
        "zero" => vec![0; len],
        "first" => by(&|i| if i == 0 { mix(seed, 0) } else { 0 }),
        "last" => by(&|i| if i == len - 1 { mix(seed, 0) } else { 0 }),
        "constant" => vec![mix(seed, 0); len],
        "by lane" => by(&|i| mix(seed, (i >> lane_vars) as u64)),
        "by row" => by(&|i| mix(seed, (i & ((1 << lane_vars) - 1)) as u64)),
        "by block" => by(&|i| mix(seed, (i & 1023) as u64)),
        // Runs of equal blocks, of lengths on either side of the projection's sweeps, across lanes.
        "runs" => {
            let mut words = Vec::with_capacity(len);
            while words.len() < len {
                let block: Vec<u64> = (0..1024).map(|_| rng.next_u64()).collect();
                let run = [1, 2, 7, 8, 31, 32, 33, 64, 100][rng.index(9)];
                for _ in 0..run.min((len - words.len()) / 1024) {
                    words.extend(&block);
                }
            }
            words
        }
        // Each lane's message is its first coefficient alone, so its codeword is constant and every leaf is one.
        "row zero" => by(&|i| {
            if i & ((1 << lane_vars) - 1) == 0 {
                mix(seed, 0)
            } else {
                0
            }
        }),
        "one lane" => {
            let lane = rng.index(1 << INITIAL_FOLDING_FACTOR);
            by(&|i| if i >> lane_vars == lane { mix(seed, i as u64) } else { 0 })
        }
        // A polynomial of degree one: the XOR of a word for each set bit of the index.
        "affine" => {
            let terms: Vec<u64> = (0..=n).map(|_| rng.next_u64()).collect();
            by(&|i| {
                (0..n)
                    .filter(|b| i >> b & 1 == 1)
                    .fold(terms[n], |acc, b| acc ^ terms[b])
            })
        }
        "bits" => by(&|i| mix(seed, i as u64) >> 63),
        _ => by(&|i| mix(seed, i as u64)),
    }
}

/// A point of `n` coordinates of the kind [`POINTS`] names at `kind`.
fn point(rng: &mut Rng, n: usize, kind: usize) -> Vec<E> {
    let lane_vars = n - INITIAL_FOLDING_FACTOR;
    let mut random = || E::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
    let in_k = |x: E| E::new(x.c0, 0, 0);
    match POINTS[kind] {
        "zero" => vec![E::ZERO; n],
        "one" => vec![E::ONE; n],
        // A vertex of the cube: the value is one word.
        "corner" => (0..n).map(|_| E::new(random().c0 & 1, 0, 0)).collect(),
        // Each coordinate zero, one, in `K`, the one before it, or random.
        "mixed" => {
            let mut point: Vec<E> = Vec::with_capacity(n);
            for i in 0..n {
                let x = random();
                point.push(match x.c2 % 6 {
                    0 => E::ZERO,
                    1 => E::ONE,
                    2 => in_k(x),
                    3 if i > 0 => point[i - 1],
                    4 => E::new(0, x.c1, 0),
                    _ => x,
                });
            }
            point
        }
        "lanes in K" => (0..n)
            .map(|i| if i >= lane_vars { in_k(random()) } else { random() })
            .collect(),
        "rows in K" => (0..n)
            .map(|i| if i < lane_vars { in_k(random()) } else { random() })
            .collect(),
        _ => (0..n).map(|_| random()).collect(),
    }
}

/// `prod_i (1 + x_i + b_i)`, `b` the bits of `index`: the weight of word `index` at `point`.
fn eq(point: &[E], index: usize) -> E {
    (point.iter().enumerate())
        .map(|(i, &x)| if index >> i & 1 == 1 { x } else { E::ONE + x })
        .fold(E::ONE, |acc, x| acc * x)
}

/// The value of the polynomial of [`words`] at `point`, from the words' form where it gives one at any size, else from
/// the words up to `2^20`.
fn value(n: usize, seed: u64, kind: usize, point: &[E]) -> Option<E> {
    let word = |w: u64| E::new(w, 0, 0);
    let lane_vars = n - INITIAL_FOLDING_FACTOR;
    Some(match WORDS[kind] {
        "zero" => E::ZERO,
        "first" => word(mix(seed, 0)) * eq(point, 0),
        "last" => word(mix(seed, 0)) * eq(point, (1 << n) - 1),
        "constant" => word(mix(seed, 0)),
        "by lane" => (0..1 << INITIAL_FOLDING_FACTOR)
            .map(|lane| word(mix(seed, lane as u64)) * eq(&point[lane_vars..], lane))
            .sum(),
        "row zero" => word(mix(seed, 0)) * eq(&point[..lane_vars], 0),
        _ if n <= 20 => {
            let mut values: Vec<E> = words(n, seed, kind).into_iter().map(word).collect();
            for &x in point {
                values = values.chunks(2).map(|pair| pair[0] + x * (pair[0] + pair[1])).collect();
            }
            values[0]
        }
        _ => return None,
    })
}

/// `count` positions in a tree of depth `depth`, as the prover samples them (`pcs::whir`).
fn positions(ps: &mut ProverState, depth: usize, count: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let [c0, c1, c2] = ps.sample().to_limbs();
        let limbs = [c0, c1, c2, 0];
        for j in 0..(192 / depth).min(count - out.len()) {
            let (limb, shift) = (j * depth / 64, j * depth % 64);
            let window = (limbs[limb] as u128 | (limbs[limb + 1] as u128) << 64) >> shift;
            out.push(window as usize & ((1 << depth) - 1));
        }
    }
    out
}

/// The claim that the zero polynomial of `2^n` words is zero at `point`, and the opening proof `lean_pcs::open` gives
/// it, without the words: every message is zero and a tree has one node a level, so only the grinds cost.
fn zero_opening(n: usize, point: &[E]) -> (LeanPcsClaim, Vec<u8>) {
    let config = lean_pcs::config(n).expect("a size of leanPCS");
    let levels = config.folds.len();
    let leaf_words = |level: usize| if level == 0 { 1 } else { 3 } << config.folds[level];
    // Each level's tree: its one node at every height, leaves first.
    let mut vars = n;
    let trees: Vec<Vec<Digest>> = (0..levels)
        .map(|level| {
            vars -= config.folds[level];
            let mut nodes = vec![shake256_320(&vec![0; 8 * leaf_words(level)])];
            for height in 0..vars + config.log_inv_rates[level] {
                nodes.push(shake256_320(&[nodes[height].0, nodes[height].0].concat()));
            }
            nodes
        })
        .collect();
    let root = |level: usize| trees[level][trees[level].len() - 1];
    let claim = LeanPcsClaim {
        commitment: Commitment { root: root(0) },
        point: point.to_vec(),
        value: E::ZERO,
    };
    let mut seed = [[0u8; 32]; 2];
    seed.as_flattened_mut()[..40].copy_from_slice(&shake256_320(&claim.encode()).0);
    let [iv, public_input] = seed.map(|half| verifier::Digest(half).words());
    let mut ps = ProverState::new(iv, public_input);
    let mut vars = n;
    for level in 0..levels {
        for _ in 0..config.folds[level] {
            ps.add_scalars(&[F192::ZERO; 2]);
            ps.grind(config.fold_grinding_bits[level]).expect("a nonce");
            ps.sample();
        }
        vars -= config.folds[level];
        let last = level + 1 == levels;
        if last {
            ps.add_scalars(&vec![F192::ZERO; 1 << vars]);
        } else {
            let [w0, w1, w2, w3, w4] = root(level + 1).words();
            ps.add_scalars(&[F192::new(w0, w1, w2), F192::new(w3, w4, 0)]);
            ps.sample_vec(vars);
            ps.add_scalar(F192::ZERO);
        }
        ps.grind(QUERY_GRINDING_BITS).expect("a nonce");
        let depth = trees[level].len() - 1;
        let queries = positions(&mut ps, depth, config.queries[level]);
        if !last {
            ps.sample();
        }
        ps.add_merkle_opening(fiat_shamir_prover::merkle::open(
            1 << depth,
            &queries,
            |height, _| trees[level][height].0,
            |_| std::iter::repeat_n(0, leaf_words(level)),
        ));
        for _ in 0..if last { vars } else { 0 } {
            ps.add_scalars(&[F192::ZERO; 2]);
            ps.sample();
        }
    }
    (claim, ps.into_proof())
}

/// How each query's path meets the one before it by position, a level after another, as `(level, tie)`: `0` two
/// queries on one leaf, `1 + b` two that part at bit `b` of their positions, the guest's cap included.
fn ties_of(claim: &LeanPcsClaim, proof: &[u8]) -> Result<BTreeSet<(usize, usize)>, verifier::VerifierError> {
    let replay = lean_pcs::replay(claim, proof)?;
    let mut ties = BTreeSet::new();
    for (level, paths) in replay.paths.iter().enumerate() {
        let mut at: Vec<u64> = paths.iter().map(|path| path.leaf_index).collect();
        at.sort_unstable();
        ties.extend(
            at.windows(2)
                .map(|pair| (level, (pair[0] ^ pair[1]).checked_ilog2().map_or(0, |b| 1 + b as usize))),
        );
    }
    Ok(ties)
}

/// The ties the guest has accepted in this process, each with its size.
static SEEN: Mutex<BTreeSet<(usize, usize, usize)>> = Mutex::new(BTreeSet::new());

/// The guest runs the node of this raw leanPCS statement and these blobs at `rate`, and accepts it within the largest
/// stack. The node is proven too if `prove` and twice its estimated peak fits the worker's memory.
fn guest_accepts(
    ctx: &Ctx,
    (rate, prove): (usize, bool),
    statement: Vec<(LeanPcsClaim, Vec<u8>)>,
    blobs: Option<&BlobMatrix>,
    detail: &str,
) -> Outcome {
    // Openings weigh more on the peak than the node's estimate gives its weight.
    let n_blobs = blobs.map_or(0, BlobMatrix::n_blobs);
    let peak = crate::node_peak_bytes(
        crate::node_weight(&[], n_blobs, 0, 0, statement.len()),
        n_blobs,
        [],
        rate,
    );
    let prove = prove && crate::fits_memory(2 * peak);
    if !prove {
        aggregation::fuzzing::execute_next();
    }
    let node = lean_vm::aggregate(&[], vec![], vec![], statement, blobs, OutputClaims::All, rate);
    let refused = |why: String| {
        Finding::high(
            "completeness: the guest refuses honest leanPCS opening proofs or blobs",
            format!("rate {rate}, {detail}: {why}"),
        )
    };
    match (node, aggregation::fuzzing::take_run()) {
        (Ok((claims, proof)), _) if proof.verify(&claims) => Ok(()),
        (Err(AggregateError::ProvingFailed), Some(Ok((stats, memory)))) if !prove => {
            let guest = aggregation::unified_guest().prog.len().trailing_zeros() as usize;
            let mu = layout_of(guest, memory.trailing_zeros() as usize, stats.table_heights)
                .shape
                .mu;
            ctx.note(format!("stack 2^{mu}"));
            if std::env::var_os("LEANVM_FUZZ_SHOW_PANICS").is_some() {
                eprintln!("{detail}: stack 2^{mu}, memory {memory}, {stats:?}");
            }
            if mu > verifier::MAX_STACKED_LOG {
                return Err(refused(format!("a stack of 2^{mu}, memory {memory}, {stats:?}")));
            }
            Ok(())
        }
        (node, run) => Err(refused(format!("{:?}, {:?}", node.err(), run.map(|r| r.err())))),
    }
}

/// [`guest_accepts`] the statement of these opening proofs of `2^n` words: then their ties `found` are seen.
fn accept(
    ctx: &Ctx,
    (n, rate, prove): (usize, usize, bool),
    statement: Vec<(LeanPcsClaim, Vec<u8>)>,
    found: BTreeSet<(usize, usize)>,
    detail: String,
) -> Outcome {
    let claims = statement.len();
    ctx.note(format!("statement of {}", claims.next_power_of_two()));
    let detail = format!("n {n}, {claims} claims, {detail}, ties {found:?}");
    guest_accepts(ctx, (rate, prove), statement, None, &detail)?;
    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
    seen.extend(found.into_iter().map(|(level, tie)| (n, level, tie)));
    Ok(())
}

fn ties(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = src.range(MIN_VARIABLES, MAX_VARIABLES);
    let tries = 1u64 << src.range(0, [4, 8, 12, 16][ctx.depth.min(3) as usize]);
    let seed = src.u64();
    let shape = (n, src.log_inv_rate(), ctx.depth >= 2 && src.chance(1, 8));
    // A claim at a point of a drawn kind leads each statement, now and then of another size.
    let size = if src.chance(1, 4) {
        src.range(MIN_VARIABLES, MAX_VARIABLES)
    } else {
        n
    };
    let kind = src.below(POINTS.len());
    let lead = || zero_opening(size, &point(&mut Rng::new(seed), size, kind));
    let lead_is = format!("the first of 2^{size} at a point {}", POINTS[kind]);
    ctx.note(format!("n {n}"));
    let opening = |seed: u64| zero_opening(n, &point(&mut Rng::new(seed), n, POINTS.len() - 1));
    if n <= max_variables(ctx.depth).min(20 + 4 * usize::from(ctx.depth)) && crate::fits_memory(1 << (n + 5)) {
        let (claim, proof) = opening(seed);
        if catch(|| lean_pcs::open(lean_pcs::commit(vec![0; 1 << n]), &claim.point)).ok() != Some((claim, proof)) {
            return Err(Finding::high(
                "liveness: the zero polynomial's opening proof is not the prover's",
                format!("n {n}, point seed {seed}"),
            ));
        }
    }
    // Statements of the opening proofs that each bring a tie this process has not seen: the common ties come with
    // the first, so the later ones bring the rare ones.
    let mut statement = vec![lead()];
    let (mut found, mut seeds) = (BTreeSet::new(), Vec::new());
    for seed in (0..tries).map(|t| seed.wrapping_add(t)) {
        let (claim, proof) = opening(seed);
        let ties = ties_of(&claim, &proof).map_err(|e| {
            Finding::high(
                format!("completeness: leanPCS rejects the zero polynomial's opening proof: {e:?}"),
                format!("n {n}, point seed {seed}"),
            )
        })?;
        let new = |&(level, tie): &(usize, usize)| {
            !found.contains(&(level, tie))
                && !SEEN
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .contains(&(n, level, tie))
        };
        if ties.iter().any(new) {
            found.extend(ties);
            seeds.push(seed);
            statement.push((claim, proof));
        }
        if statement.len() == lean_pcs::MAX_CLAIMS_PER_STATEMENT {
            let detail = format!("{lead_is}, point seeds {:?}", std::mem::take(&mut seeds));
            accept(
                ctx,
                shape,
                std::mem::take(&mut statement),
                std::mem::take(&mut found),
                detail,
            )?;
            statement.push(lead());
        }
    }
    accept(
        ctx,
        shape,
        statement,
        found,
        format!("{lead_is}, point seeds {seeds:?}"),
    )
}

const BLOBS: &[&str] = &[
    "zero",
    "ones",
    "low limb",
    "high limb",
    "first",
    "last",
    "the one before",
    "random",
];

/// `deep-leanda-blobs`: 1 to 32 blobs, each zero (a padding blob), of ones, of one limb, of one symbol, a repeat or
/// random. Every cell of a column opens, another count commits apart, and the guest accepts the node of the blobs.
fn blobs(src: &mut Source, ctx: &Ctx) -> Outcome {
    let any = src.range(1, DA_MAX_ROWS);
    let n = *src.pick(&[1, 2, DA_MAX_ROWS - 1, DA_MAX_ROWS, any]);
    let mut kinds = Vec::new();
    let mut blobs: Vec<Blob> = Vec::new();
    for i in 0..n {
        let (kind, mut rng) = (BLOBS[src.below(BLOBS.len())], src.rng());
        let mut random = || u128::from(rng.next_u64()) << 64 | u128::from(rng.next_u64());
        let one = |at: usize, x: u128| std::array::from_fn(|j| if j == at { x } else { 0 });
        blobs.push(match kind {
            "zero" => [0; BLOB_SYMBOLS],
            "ones" => [u128::MAX; BLOB_SYMBOLS],
            "low limb" => std::array::from_fn(|_| random() >> 64),
            "high limb" => std::array::from_fn(|_| random() << 64),
            "first" => one(0, random()),
            "last" => one(BLOB_SYMBOLS - 1, random()),
            "the one before" if i > 0 => blobs[i - 1],
            _ => std::array::from_fn(|_| random()),
        });
        kinds.push(kind);
    }
    let (rate, column) = (src.log_inv_rate(), src.below(CELLS_PER_ROW));
    let detail = format!("{n} blobs, {kinds:?}, column {column}");
    ctx.note(format!("blobs {n}"));
    let matrix = BlobMatrix::build(&blobs).expect("1 to 32 blobs");
    let root = matrix.commitment();
    let opens = (0..n).all(|i| {
        let (cell, path) = (matrix.cell(i, column), matrix.merkle_path_for_cell(i, column));
        cell.zip(path).is_some_and(|(cell, path)| {
            cell[..] == matrix.row(i).expect("a blob")[column * CELL_SYMBOLS..][..CELL_SYMBOLS]
                && matrix.row(i).expect("a blob")[..BLOB_SYMBOLS] == blobs[i]
                && lean_da::verify_cell(&root, n, i, column, cell, &path)
                && !lean_da::verify_cell(&root, n % DA_MAX_ROWS + 1, i, column, cell, &path)
        })
    });
    // A zero blob more or less is another count, so another commitment.
    let other = if n < DA_MAX_ROWS {
        blobs.push([0; BLOB_SYMBOLS]);
        BlobMatrix::build(&blobs).expect("1 to 32 blobs").commitment()
    } else {
        BlobMatrix::build(&blobs[..n - 1]).expect("1 to 32 blobs").commitment()
    };
    if !opens || other == root || matrix.n_blobs() != n {
        return Err(Finding::high(
            "liveness: LeanDA's cells do not open, or a count commits as another",
            detail,
        ));
    }
    guest_accepts(
        ctx,
        (rate, ctx.depth >= 2 && src.chance(1, 8)),
        Vec::new(),
        Some(&matrix),
        &detail,
    )
}
