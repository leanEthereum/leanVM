//! Deep liveness hunts on the commitment and its opening, `pcs::whir` and `pcs::stack_open` driven directly: any lane
//! count, any claims, every stack the memory allows, and a batch of Keccak permutations proved alone for the
//! ring-switched claims. Each proof must verify, and be the proof of every other memory mode, thread count and process.
//!
//! `deep-pcs-stack` and `deep-pcs-keccak` call `pcs` as this build compiles it, not a CPU tier's copy: a build at a
//! tier's target features tests that tier's kernels. `deep-pcs-vm` proves through `dispatch::TieredProver`.
//!
//! `LEANVM_DEEP_PCS=log_n,rate,lanes` fixes `deep-pcs-stack`'s shape, `LEANVM_DEEP_PCS=n_log,rate,depth`
//! `deep-pcs-keccak`'s and `LEANVM_DEEP_PCS=log_memory,rate,log_rows` `deep-pcs-vm`'s, for the sizes past a campaign's.

use crate::honest::{self, same_everywhere};
use crate::{Cost, Ctx, Finding, Outcome, Rng, Source, Target, catch};
use dispatch::TieredProver;
use fiat_shamir_prover::{GrindFailed, ProverState};
use isa::Op;
use keccak_gkr::{OutputClaim, Shape, Witness};
use lean_vm_core::cpu::{layout_of, to_scalar};
use pcs::stack_open::{RingSwitchOpen, StackClaim, open_batch_mixed_whir_stacked};
use primitives::field::{F64, F192};
use primitives::hash::STATE_LANES;
use primitives::multilinear::mle_eval_par;
use verifier::{Digest, E, INITIAL_FOLDING_FACTOR, K, Placement, Transcript, Tree, VerifierError};

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "deep-pcs-stack",
        about: "a stack of any committed lanes (zero, repeated, sparse or random words) opened at any claims, inside a lane, across lanes and past the committed ones, at every size and rate: the proof verifies and is the same keeping no codeword, in low-memory mode and in every process",
        cost: Cost::Heavy,
        run: stack,
    },
    &Target {
        name: "deep-pcs-keccak",
        about: "a batch of Keccak permutations proved alone at every depth, size and rate: the ring-switched opening verifies and is the same keeping no codeword, in low-memory mode and in every process",
        cost: Cost::Heavy,
        run: keccak,
    },
    &Target {
        name: "deep-pcs-vm",
        about: "a straight-line program whose memory and XOR table, each at or either side of a power of two, set the stack, from the least to past the largest: it proves, verifies and proves alike in low-memory mode and in every process, or is refused past 2^32 words",
        cost: Cost::Heavy,
        run: vm,
    },
];

const LABEL: &[u8] = b"leanvm-fuzz-deep-pcs";
/// `pcs::whir`'s bound on a kept codeword.
const KEEP_CODEWORD_MAX_BYTES: usize = 1 << 32;
/// The challenges of the ring switch's map, which the stacked opening draws whatever its claims.
const MAP_CHALLENGES: usize = 16;

/// The three numbers `LEANVM_DEEP_PCS` fixes, if set.
fn fixed() -> Option<[usize; 3]> {
    let fixed = std::env::var("LEANVM_DEEP_PCS").ok()?;
    let fixed: Vec<usize> = fixed.split(',').filter_map(|x| x.parse().ok()).collect();
    fixed.try_into().ok()
}

/// Notes the proof's digest at a fixed shape, which two runs of it then compare by eye.
fn mark(ctx: &Ctx, proof: &[u8]) {
    if fixed().is_some() {
        ctx.note(format!("proof {:02x?}", &keccak256::hash(proof)[..8]));
    }
}

/// The memory mode a proof is made again in: what a commit keeps of its codeword, and low-memory mode.
struct Mode(usize, bool);

impl Mode {
    fn draw(src: &mut Source) -> Self {
        let keep = *src.pick(&[0, 1 << 16, 1 << 22, 1 << 26, KEEP_CODEWORD_MAX_BYTES]);
        Mode(keep, keep == KEEP_CODEWORD_MAX_BYTES || src.bool())
    }

    /// `f` in this mode, then the normal one again, after a panic too.
    fn run<T>(&self, f: impl FnOnce() -> T) -> Result<T, Finding> {
        struct Restore;
        impl Drop for Restore {
            fn drop(&mut self) {
                pcs::whir::__set_keep_codeword_max_bytes(KEEP_CODEWORD_MAX_BYTES);
                pcs::whir::set_low_memory(false);
            }
        }
        catch(|| {
            let _restore = Restore;
            pcs::whir::__set_keep_codeword_max_bytes(self.0);
            pcs::whir::set_low_memory(self.1);
            f()
        })
    }
}

/// `proof` must be what `again` proves in `mode`, and what every process proved for a shared `scenario`.
fn same(
    src: &mut Source,
    ctx: &Ctx,
    target: &str,
    scenario: &str,
    shared: bool,
    proof: &[u8],
    again: impl FnOnce() -> Result<Vec<u8>, GrindFailed>,
) -> Outcome {
    let mode = Mode::draw(src);
    let detail = format!(
        "{scenario}, keeping {} bytes, low memory {}, {}",
        mode.0,
        mode.1,
        crate::pick::case_env()
    );
    ctx.note(format!("keeping 2^{}, low memory {}", mode.0.max(1).ilog2(), mode.1));
    match mode.run(again) {
        Ok(Ok(again)) if again == proof => {}
        Ok(_) => {
            return Err(Finding::high(
                format!("determinism: {target} proves differently in another memory mode"),
                detail,
            ));
        }
        Err(f) => return Err(Finding::high(f.key, format!("{detail}: {}", f.detail))),
    }
    if shared {
        same_everywhere(ctx, target, scenario, proof)?;
    }
    Ok(())
}

/// The transcript's IV and public input.
fn seed() -> [Digest; 2] {
    [Digest(primitives::hash::hash(LABEL)), Digest([7; 32])]
}

/// The committed lanes of a stack of `2^log_n` words: `lanes` blocks of the kind drawn.
fn words(src: &mut Source, log_n: usize, lanes: usize) -> (Vec<F64>, &'static str) {
    let len = lanes << (log_n - INITIAL_FOLDING_FACTOR);
    let mut rng = Rng::new(src.u64());
    let mut stack = vec![F64(0); len];
    let kind = *src.pick(&["zero", "sparse", "repeated", "bits", "random", "random"]);
    match kind {
        "zero" => {}
        "sparse" => (0..64).for_each(|_| stack[rng.index(len)] = F64(rng.next_u64())),
        "bits" => stack.iter_mut().for_each(|w| *w = F64(rng.next_u64() & 1)),
        _ => stack.iter_mut().for_each(|w| *w = F64(rng.next_u64())),
    }
    if kind == "repeated" {
        // Runs of equal blocks of `2^10` words, across lanes, which the projection reads once.
        for b in (1..len >> 10).filter(|_| rng.index(4) != 0) {
            stack.copy_within((b - 1) << 10..b << 10, b << 10);
        }
    }
    (stack, kind)
}

/// Claims on slices of the stack, each with its honest value: a slice of any aligned place and size, its point drawn
/// or an earlier claim's.
fn claims(src: &mut Source, stack: &[F64], log_n: usize) -> Vec<StackClaim> {
    let lane_vars = log_n - INITIAL_FOLDING_FACTOR;
    let mut points: Vec<Vec<F192>> = Vec::new();
    (0..src.below(8))
        .map(|_| {
            let vars = match src.below(4) {
                0 => src.below(12),
                1 => src.range(lane_vars.saturating_sub(2), log_n),
                2 => *src.pick(&[0, 9, 10, 11, lane_vars, log_n]),
                _ => src.range(0, log_n),
            };
            let offset = src.below(1 << (log_n - vars)) << vars;
            let low_point: Vec<F192> = match points.iter().find(|p| p.len() >= vars) {
                Some(p) if src.bool() => p[..vars].to_vec(),
                _ => (0..vars)
                    .map(|_| match src.below(8) {
                        0 => src.f192(),
                        _ => F192::new(src.u64(), src.u64(), src.u64()),
                    })
                    .collect(),
            };
            points.push(low_point.clone());
            let held = &stack[offset.min(stack.len())..(offset + (1 << vars)).min(stack.len())];
            let value = mle_eval_par(held, &low_point);
            StackClaim::Point {
                offset,
                low_point,
                value,
            }
        })
        .collect()
}

/// Commits to `stack`, the committed lanes of `2^log_n` words, and opens it at `claims` and its OOD sample.
fn prove_stack(stack: &[F64], log_n: usize, rate: usize, claims: &[StackClaim]) -> Result<Vec<u8>, GrindFailed> {
    let [iv, statement] = seed();
    let mut ps = ProverState::new(iv.words(), statement.words());
    let (commitment, data) = pcs::whir::commit(stack, log_n, rate);
    ps.add_root(&commitment.root);
    let ood = pcs::ood::ood_sample(&mut ps, stack, log_n);
    let config = verifier::derive_config(log_n, rate).expect("a WHIR configuration");
    let claims = [claims, &[ood]].concat();
    let ring = RingSwitchOpen {
        offset: 0,
        claims: Vec::new(),
    };
    open_batch_mixed_whir_stacked(&mut ps, stack.to_vec(), data, &config, &claims, &ring)?;
    Ok(ps.into_proof())
}

struct KeccakTree;

impl Tree for KeccakTree {
    type Root = Digest;

    fn next_root(&mut self, transcript: &mut Transcript) -> Result<Digest, VerifierError> {
        transcript.next_digest()
    }

    fn open(
        &mut self,
        transcript: &mut Transcript,
        root: Digest,
        height: usize,
        queries: &[u64],
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        transcript.merkle(root, height, queries, leaf_words)
    }
}

/// `verifier`'s stacked opening on point claims alone: the root, its OOD sample, the map's challenges, the batching
/// challenge, then the WHIR opening of the batched claim.
fn verify_stack(
    proof: &[u8],
    log_n: usize,
    lanes: usize,
    rate: usize,
    claims: &[StackClaim],
) -> Result<(), VerifierError> {
    let [iv, statement] = seed();
    let mut transcript = Transcript::new(proof, iv, statement, true);
    let root = transcript.next_digest()?;
    let z = transcript.samples(log_n);
    let ood = transcript.next_scalar()?;
    transcript.samples(MAP_CHALLENGES);
    let lambda = transcript.sample();
    // Each claim's point over the whole stack, and its value.
    let mut placed: Vec<(Vec<E>, E)> = (claims.iter())
        .map(
            |StackClaim::Point {
                 offset,
                 low_point,
                 value,
             }| {
                let point: Vec<E> = low_point.iter().map(to_scalar).collect();
                let placement = Placement {
                    variables: point.len(),
                    index: *offset as u64,
                };
                (placement.stack_point(&point, log_n), to_scalar(value))
            },
        )
        .collect();
    placed.push((z, ood));
    let mut scales = vec![E::ONE; placed.len()];
    for i in 1..scales.len() {
        scales[i] = scales[i - 1] * lambda;
    }
    let target = (placed.iter().zip(&scales))
        .map(|((_, value), &s)| s * *value)
        .fold(E::ZERO, |a, b| a + b);
    let weight = |x: &[E]| {
        (placed.iter().zip(&scales))
            .map(|((point, _), &s)| s * verifier::eq_eval(point, x))
            .fold(E::ZERO, |a, b| a + b)
    };
    let config = verifier::derive_config(log_n, rate)?;
    verifier::verify_whir(&mut transcript, &mut KeccakTree, &config, lanes, target, root, &weight)?;
    transcript.finish().map(drop)
}

fn stack(src: &mut Source, ctx: &Ctx) -> Outcome {
    let max = [18, 22, 25][ctx.depth.min(2) as usize];
    let shared = src.bool();
    let seed = if shared { src.below(1024) as u64 } else { src.u64() };
    let mut shape = Source::from_seed(seed);
    let [log_n, rate, lanes] = fixed().unwrap_or_else(|| {
        let log_n = shape.range(verifier::MIN_STACKED_LOG, max);
        let lanes = match shape.below(3) {
            0 => *shape.pick(&[1, 2, 7, 8, 9, 16, 17, 32, 33, 48, 63, 64]),
            _ => shape.range(1, 64),
        };
        [log_n, shape.log_inv_rate(), lanes]
    });
    if !crate::fits_memory((32usize << rate) << log_n) {
        ctx.note("past the memory limit");
        return Ok(());
    }
    let (stack, kind) = words(&mut shape, log_n, lanes);
    let claims = claims(&mut shape, &stack, log_n);
    let scenario = format!(
        "seed {seed}, log_n {log_n}, rate {rate}, {lanes} lanes of {kind} words, claims {:?}",
        claims
            .iter()
            .map(|StackClaim::Point { offset, low_point, .. }| (offset, low_point.len()))
            .collect::<Vec<_>>()
    );
    ctx.note(format!("log_n {log_n}, rate {rate}"));
    ctx.note(format!("{lanes} lanes"));
    ctx.note(format!("{kind} words"));
    let detail = |extra: &str| format!("{scenario}, {}: {extra}", crate::pick::case_env());

    let proof = match catch(|| prove_stack(&stack, log_n, rate, &claims)) {
        Ok(Ok(proof)) => proof,
        Ok(Err(GrindFailed)) => return Err(Finding::high("liveness: an opening finds no nonce", detail(""))),
        Err(f) => {
            let f = f.in_context("liveness: a stacked opening panics");
            return Err(Finding::high(f.key, detail(&f.detail)));
        }
    };
    match catch(|| verify_stack(&proof, log_n, lanes, rate, &claims)) {
        Ok(Ok(())) => {}
        Ok(Err(e)) => {
            return Err(Finding::high(
                format!("completeness: an honest stacked opening is rejected: {e:?}"),
                detail(""),
            ));
        }
        Err(f) => return Err(Finding::high(f.key, detail(&f.detail))),
    }
    mark(ctx, &proof);
    if ctx.depth >= 2 || src.chance(1, 2) {
        same(src, ctx, "deep-pcs-stack", &scenario, shared, &proof, || {
            prove_stack(&stack, log_n, rate, &claims)
        })?;
    }
    Ok(())
}

/// Proves the batch of `inputs` at `shape` and `rate` alone, as `keccak_gkr`'s bench does.
fn prove_keccak(shape: Shape, inputs: &[[u64; STATE_LANES]], rate: usize) -> Result<Vec<u8>, GrindFailed> {
    let mu = shape.stack_log();
    let mut committed = primitives::uninit_vec::<F64>(1 << mu);
    let witness = Witness::generate(shape, inputs, &mut committed);
    // SAFETY: the witness generator writes every word.
    let mut committed = unsafe { primitives::assume_init_vec(committed) };
    let iv = Digest(primitives::hash::hash(LABEL)).words();
    let mut ps = ProverState::new(iv, [shape.n_log(), shape.depth(), rate, 0].map(|w| w as u64));
    let held = shape.committed_len();
    let (commitment, data) = pcs::whir::commit(&committed[..held], mu, rate);
    ps.add_root(&commitment.root);
    let ood = pcs::ood::ood_sample(&mut ps, &committed[..held], mu);
    let instance = ps.sample_vec(shape.n_log());
    let lanes = ps.sample_vec(verifier::keccak::LANE_BITS);
    let output = OutputClaim::of_inputs(shape, inputs, instance, &lanes);
    ps.add_scalar(output.value);
    let ring = witness.prove(&mut ps, &committed, &output).into_pcs_claims(0);
    committed.truncate(held);
    let config = verifier::derive_config(mu, rate).expect("a WHIR configuration");
    open_batch_mixed_whir_stacked(&mut ps, committed, data, &config, &[ood], &ring)?;
    Ok(ps.into_proof())
}

fn keccak(src: &mut Source, ctx: &Ctx) -> Outcome {
    let shared = src.bool();
    let seed = if shared { src.below(1024) as u64 } else { src.u64() };
    let mut draw = Source::from_seed(seed);
    let [n_log, rate, depth] = fixed().unwrap_or_else(|| {
        let n_log = draw.range(9, [11, 14, 17][ctx.depth.min(2) as usize]);
        [n_log, draw.log_inv_rate(), *draw.pick(&[1, 2, 3, 4, 6, 8, 12, 24])]
    });
    let shape = Shape::new(1 << n_log, depth);
    let mu = shape.stack_log();
    if !(verifier::MIN_STACKED_LOG..=verifier::MAX_STACKED_LOG).contains(&mu)
        || !crate::fits_memory((32usize << rate) << mu)
    {
        return Ok(());
    }
    // Inputs that repeat make equal blocks of committed states.
    let mut rng = draw.rng();
    let distinct = *draw.pick(&[1, 2, 1 << n_log, 1 << n_log]);
    let states: Vec<[u64; STATE_LANES]> = (0..distinct).map(|_| std::array::from_fn(|_| rng.next_u64())).collect();
    let inputs: Vec<[u64; STATE_LANES]> = (0..1usize << n_log).map(|i| states[i % distinct]).collect();
    let scenario = format!("seed {seed}, 2^{n_log} permutations of {distinct} states, depth {depth}, rate {rate}");
    ctx.note(format!("stack 2^{mu}, rate {rate}, depth {depth}"));
    let detail = |extra: &str| format!("{scenario}, {}: {extra}", crate::pick::case_env());

    let proof = match catch(|| prove_keccak(shape, &inputs, rate)) {
        Ok(Ok(proof)) => proof,
        Ok(Err(GrindFailed)) => return Err(Finding::high("liveness: a Keccak batch finds no nonce", detail(""))),
        Err(f) => {
            let f = f.in_context("liveness: a Keccak batch panics");
            return Err(Finding::high(f.key, detail(&f.detail)));
        }
    };
    let iv = primitives::hash::hash(LABEL);
    match catch(|| verifier::verify_keccak_batch(&iv, n_log, depth, rate, &proof)) {
        Ok(Ok(())) => {}
        Ok(Err(e)) => {
            return Err(Finding::high(
                format!("completeness: an honest Keccak batch is rejected: {e:?}"),
                detail(""),
            ));
        }
        Err(f) => return Err(Finding::high(f.key, detail(&f.detail))),
    }
    mark(ctx, &proof);
    if ctx.depth >= 2 || src.chance(1, 2) {
        same(src, ctx, "deep-pcs-keccak", &scenario, shared, &proof, || {
            prove_keccak(shape, &inputs, rate)
        })?;
    }
    Ok(())
}

fn vm(src: &mut Source, ctx: &Ctx) -> Outcome {
    let shared = src.bool();
    let seed = if shared { src.below(1024) as u64 } else { src.u64() };
    let mut draw = Source::from_seed(seed);
    let [log_memory, rate, log_rows] = fixed().unwrap_or_else(|| {
        let log_memory = draw.range(5, [14, 19, 23][ctx.depth.min(2) as usize]);
        [log_memory, draw.log_inv_rate(), draw.range(0, log_memory.min(18))]
    });
    // At or either side of a power of two.
    let near = |g: &mut Source, k: usize| ((1usize << k) + g.below(3)).saturating_sub(1);
    let rows = near(&mut draw, log_rows);
    let main_frame = near(&mut draw, log_memory).max(rows + 5) as u32;
    // Cells 2 and 3, then a chain of `XOR`s into fresh cells, and the frame's last cell.
    let set = |o: u32, v: F192| Op::Set { o, k: v.into() };
    let mut ops = vec![set(2, F192::ONE), set(3, draw.f192()), set(main_frame - 1, draw.f192())];
    ops.extend((2..2 + rows as u32).map(|a| Op::Xor { a, b: a + 1, c: a + 2 }));
    ops.resize((ops.len() + 1).next_power_of_two(), set(2, F192::ONE));
    let program = honest::program(ops, Default::default(), main_frame);
    let public_input = draw.public_input();
    let scenario = format!("seed {seed}, a frame of {main_frame} cells, {rows} XOR rows, rate {rate}");
    let detail = |extra: &str| format!("{scenario}, {}: {extra}", crate::pick::case_env());

    let exec = match honest::execute(&program, &Vec::new(), public_input)? {
        Ok(exec) if exec.unconstrained_reads.is_empty() => exec,
        _ => {
            return Err(Finding::high(
                "deep-pcs-vm: a program valid by construction does not run",
                detail(""),
            ));
        }
    };
    let log_bytecode = program.prog.len().trailing_zeros() as usize;
    let shape = layout_of(log_bytecode, exec.mem.len().trailing_zeros() as usize, exec.rows()).shape;
    drop(exec);
    ctx.note(format!("stack 2^{}, rate {rate}", shape.mu));
    ctx.note(format!("{} lanes", shape.n_lanes));
    if !crate::fits_memory((256 << 20) + ((20usize << rate) << shape.mu.min(verifier::MAX_STACKED_LOG))) {
        return Ok(());
    }
    let prove = |low_memory: bool| {
        TieredProver::set_low_memory(low_memory);
        let proved = catch(|| honest::prove(&program, &Vec::new(), public_input, rate));
        TieredProver::set_low_memory(false);
        proved
    };
    let proof = match prove(false) {
        Ok(Ok((proof, _))) if shape.mu <= verifier::MAX_STACKED_LOG => proof,
        Ok(Err(e)) if shape.mu > verifier::MAX_STACKED_LOG && e.contains("outside the verifiable") => return Ok(()),
        Ok(refused) => {
            return Err(Finding::high(
                "liveness: prove refuses a stack within the caps, or proves one past them",
                detail(&format!("stack 2^{}: {:?}", shape.mu, refused.err())),
            ));
        }
        Err(f) => {
            let f = f.in_context("liveness: prove panics on a valid run");
            return Err(Finding::high(f.key, detail(&f.detail)));
        }
    };
    if let Err(e) = honest::verify(&program, public_input, &proof) {
        return Err(Finding::high(
            format!("completeness: an honest proof is rejected: {e}"),
            detail(""),
        ));
    }
    #[cfg(feature = "diff")]
    if !port_accepts(&program, &lean_vm_core::cpu::public_input_bytes(&public_input), &proof) {
        return Err(Finding::high(
            "completeness: the verifier's port rejects an honest proof",
            detail(&format!("stack 2^{}", shape.mu)),
        ));
    }
    mark(ctx, &proof);
    if (ctx.depth >= 2 || src.chance(1, 2)) && !matches!(prove(true), Ok(Ok((again, _))) if again == proof) {
        return Err(Finding::high(
            "determinism: deep-pcs-vm proves differently in low-memory mode",
            detail(""),
        ));
    }
    if shared {
        same_everywhere(ctx, "deep-pcs-vm", &scenario, &proof)?;
    }
    Ok(())
}

/// The verdict of `formal/Bridge/rustc_vm/vm`, the port of the verifier whose assembly the Linux bindings run.
#[cfg(feature = "diff")]
fn port_accepts(program: &isa::Program, public_input: &[u8; 32], proof: &[u8]) -> bool {
    let words = native_vm::prepare(program.stacked_bytecode());
    let mut work = vec![0u64; native_vm::WORK_WORDS];
    let mut ctx = [0u64; 10];
    (ctx[0], ctx[1]) = (proof.as_ptr() as u64, proof.len() as u64);
    (ctx[2], ctx[3]) = (words.as_ptr() as u64, words.len() as u64);
    for (word, bytes) in ctx[4..8].iter_mut().zip(public_input.as_chunks::<8>().0) {
        *word = u64::from_le_bytes(*bytes);
    }
    (ctx[8], ctx[9]) = (work.as_mut_ptr() as u64, work.len() as u64);
    // SAFETY: the context `leanvm_verify` documents: the proof and the prepared words are borrowed and unchanged for
    // the call, the working area is initialized over its `WORK_WORDS` words, and the three are distinct allocations.
    unsafe { native_vm::leanvm_verify(ctx.as_mut_ptr()) == 1 }
}
