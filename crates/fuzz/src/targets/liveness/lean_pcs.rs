//! `liveness-lean-pcs`: commit and open at a drawn variable count, words and point; the claim's value is the
//! polynomial's, the opening proof verifies, and another tier or memory mode, or another process, gives the same bytes.

use super::{on_time, other_tier};
use crate::honest::same_everywhere;
use crate::{Ctx, Finding, Outcome, Rng, Source, catch};
use dispatch::TieredProver;
use lean_pcs::{LeanPcsClaim, MAX_VARIABLES, MIN_VARIABLES};
use std::time::Instant;
use verifier::E;

const WORDS: &[&str] = &["zero", "constant", "one-hot", "sparse", "all ones", "bits", "random"];
const POINTS: &[&str] = &["zero", "one", "edgy", "repeated", "in K", "random"];

/// The most variables at each depth: `2^(n + 5)` bytes of words and codeword, so `2^30` is tens of GiB.
fn max_variables(depth: u8) -> usize {
    match depth {
        0 => MIN_VARIABLES + 2,
        1 => 27,
        _ => 30,
    }
    .min(MAX_VARIABLES)
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let max = max_variables(ctx.depth);
    let n = if src.chance(1, 2) {
        src.range(MIN_VARIABLES, (MIN_VARIABLES + 4).min(max))
    } else {
        src.range(MIN_VARIABLES, max)
    };
    // Half the cases come from a small space, so that workers in other tiers and thread counts prove them too.
    let shared = src.bool();
    let seed = if shared { src.below(4) as u64 } else { src.u64() };
    let (words_kind, point_kind) = (src.below(WORDS.len()), src.below(POINTS.len()));
    let low_memory = src.bool();
    TieredProver::set_low_memory(low_memory);
    ctx.note(format!("variables {n}"));
    ctx.note(format!("words {}", WORDS[words_kind]));
    ctx.note(format!("point {}", POINTS[point_kind]));
    let scenario = format!(
        "n {n}, words {}, point {}, seed {seed}",
        WORDS[words_kind], POINTS[point_kind]
    );
    let detail = |extra: &str| {
        format!(
            "{scenario}, low memory {low_memory}, {}: {extra}",
            crate::pick::case_env()
        )
    };

    let point = point(&mut Source::from_seed(seed ^ 0x5eed), n, point_kind);
    let start = Instant::now();
    let (claim, proof) = commit_open(n, seed, words_kind, &point).map_err(|(message, location)| {
        let f = Finding::panic(&message, &location).in_context("liveness: leanPCS commit or open panics");
        Finding::high(f.key, detail(&f.detail))
    })?;
    let elapsed = start.elapsed();
    if n <= 20 {
        let want = mle(&words(n, seed, words_kind), &point);
        if claim.value != want {
            return Err(Finding::high(
                "liveness: leanPCS opens to a value other than the polynomial's",
                detail(&format!("got {:?}, want {want:?}", claim.value)),
            ));
        }
    }
    if let Err(e) = lean_pcs::replay(&claim, &proof) {
        return Err(Finding::high(
            format!("completeness: leanPCS rejects an honest opening proof: {e:?}"),
            detail(""),
        ));
    }
    on_time(
        ctx,
        "leanPCS commit and open",
        &format!("n {n} low memory {low_memory}"),
        elapsed,
    )?;
    if shared {
        same_everywhere(
            ctx,
            "liveness-lean-pcs",
            &scenario,
            &[claim.encode(), proof.clone()].concat(),
        )?;
    }
    if (ctx.depth >= 2 || src.chance(1, 2))
        && let Some(other) = other_tier(src).or(src.bool().then(dispatch::tier))
    {
        // The other tier, and now and then the other memory mode.
        let flip = src.bool();
        ctx.note(format!(
            "recheck in {other:?}{}",
            if flip { ", memory mode flipped" } else { "" }
        ));
        TieredProver::set_low_memory(low_memory ^ flip);
        let again = catch(|| dispatch::__with_tier(other, || commit_open(n, seed, words_kind, &point)));
        TieredProver::set_low_memory(low_memory);
        let same = matches!(&again, Ok(Ok((c, p))) if *c == claim && *p == proof);
        if !same {
            return Err(Finding::high(
                "determinism: leanPCS proves differently in another tier or memory mode",
                detail(&format!("{other:?}, low memory {}", low_memory ^ flip)),
            ));
        }
    }
    Ok(())
}

/// Commit to the words and open at `point`, a panic caught.
fn commit_open(n: usize, seed: u64, kind: usize, point: &[E]) -> Result<(LeanPcsClaim, Vec<u8>), (String, String)> {
    catch(|| lean_pcs::open(lean_pcs::commit(words(n, seed, kind)), point))
}

/// `2^n` words of the kind [`WORDS`] names at `kind`, drawn from `seed`.
fn words(n: usize, seed: u64, kind: usize) -> Vec<u64> {
    let mut rng = Rng::new(seed);
    let len = 1usize << n;
    let mut words = vec![0u64; len];
    match WORDS[kind] {
        "zero" => {}
        "constant" => words.fill(rng.next_u64() | 1),
        "one-hot" => words[rng.next_u64() as usize % len] = rng.next_u64() | 1,
        "sparse" => {
            for _ in 0..1 + rng.next_u64() % 64 {
                words[rng.next_u64() as usize % len] = rng.next_u64();
            }
        }
        "all ones" => words.fill(u64::MAX),
        "bits" => words.iter_mut().for_each(|w| *w = rng.next_u64() & 1),
        _ => words.iter_mut().for_each(|w| *w = rng.next_u64()),
    }
    words
}

/// A point of `n` coordinates of the kind [`POINTS`] names at `kind`.
fn point(src: &mut Source, n: usize, kind: usize) -> Vec<E> {
    let random = |src: &mut Source| E::new(src.u64(), src.u64(), src.u64());
    match POINTS[kind] {
        "zero" => vec![E::ZERO; n],
        "one" => vec![E::ONE; n],
        "edgy" => (0..n)
            .map(|_| E::new(src.edgy_u64(), src.edgy_u64(), src.edgy_u64()))
            .collect(),
        "repeated" => vec![random(src); n],
        "in K" => (0..n).map(|_| E::new(src.u64(), 0, 0)).collect(),
        _ => (0..n).map(|_| random(src)).collect(),
    }
}

/// The multilinear that takes word `i` at the bits of `i`, bit 0 first, at `point`.
fn mle(words: &[u64], point: &[E]) -> E {
    let mut values: Vec<E> = words.iter().map(|&w| E::new(w, 0, 0)).collect();
    for &x in point {
        values = values.chunks(2).map(|pair| pair[0] + x * (pair[0] + pair[1])).collect();
    }
    values[0]
}
