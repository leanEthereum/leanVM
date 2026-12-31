//! `soundness-keccak-batch`: a batch of Keccak permutations proved alone, as `keccak_gkr`'s hash bench does, against
//! `verifier::verify_keccak_batch`. The honest proof verifies (High otherwise); the proof with a byte edited or cut,
//! the proof checked for another shape or rate, and a proof whose prover forged a sent scalar (`fiat_shamir_prover`'s
//! hook) are rejected (Critical otherwise).

use crate::{Ctx, Finding, Outcome, Source, catch};
use fiat_shamir_prover::{GrindFailed, ProverState};
use keccak_gkr::{OutputClaim, Shape, Witness};
use primitives::field::{F64, F192};
use primitives::hash::STATE_LANES;
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use verifier::keccak::LANE_BITS;

const LABEL: &[u8] = b"leanvm-fuzz-keccak-batch";

/// Proves the batch of `inputs` at `shape` and `log_inv_rate`.
fn prove(shape: Shape, inputs: &[[u64; STATE_LANES]], log_inv_rate: usize) -> Result<Vec<u8>, GrindFailed> {
    let mu = shape.stack_log();
    let mut committed = primitives::uninit_vec::<F64>(1 << mu);
    let witness = Witness::generate(shape, inputs, &mut committed);
    // SAFETY: the witness generator writes every word.
    let mut committed = unsafe { primitives::assume_init_vec(committed) };
    let iv = verifier::Digest(primitives::hash::hash(LABEL)).words();
    let statement = [shape.n_log(), shape.depth(), log_inv_rate, 0].map(|w| w as u64);
    let mut ps = ProverState::new(iv, statement);
    let held = shape.committed_len();
    let (commitment, prover_data) = pcs::whir::commit(&committed[..held], mu, log_inv_rate);
    ps.add_root(&commitment.root);
    let ood = pcs::ood::ood_sample(&mut ps, &committed[..held], mu);
    let instance = ps.sample_vec(shape.n_log());
    let lanes = ps.sample_vec(LANE_BITS);
    let output = OutputClaim::of_inputs(shape, inputs, instance, &lanes);
    ps.add_scalar(output.value);
    let opening = witness.prove(&mut ps, &committed, &output);
    let ring = opening.into_pcs_claims(0);
    committed.truncate(held);
    let config = verifier::derive_config(mu, log_inv_rate).expect("a WHIR configuration");
    pcs::stack_open::open_batch_mixed_whir_stacked(&mut ps, committed, prover_data, &config, &[ood], &ring)?;
    Ok(ps.into_proof())
}

fn verify(
    n_log: usize,
    depth: usize,
    log_inv_rate: usize,
    proof: &[u8],
) -> Result<Result<(), verifier::VerifierError>, Finding> {
    let iv = primitives::hash::hash(LABEL);
    catch(|| verifier::verify_keccak_batch(&iv, n_log, depth, log_inv_rate, proof))
        .map_err(|(m, l)| Finding::panic(&m, &l))
}

/// The honest batch at a drawn shape and rate, proved once per process: its shape, rate, inputs and proof.
type Batch = (Shape, usize, Vec<[u64; STATE_LANES]>, Vec<u8>);

fn honest(src: &mut Source) -> Result<Option<&'static Batch>, Finding> {
    type Cache = Mutex<HashMap<(usize, usize, usize), &'static Batch>>;
    static CACHE: OnceLock<Cache> = OnceLock::new();
    let depth = *src.pick(&[1, 2, 3, 4, 6, 8, 12, 24]);
    let n_log = src.range(9, 12);
    let rate = src.log_inv_rate();
    let shape = Shape::new(1 << n_log, depth);
    if !(verifier::MIN_STACKED_LOG..=verifier::MAX_STACKED_LOG).contains(&shape.stack_log()) {
        return Ok(None);
    }
    let cache = CACHE.get_or_init(Default::default);
    if let Some(&batch) = cache.lock().unwrap().get(&(n_log, depth, rate)) {
        return Ok(Some(batch));
    }
    let mut rng = crate::source::Rng::new((n_log * 100 + depth) as u64);
    let inputs: Vec<[u64; STATE_LANES]> = (0..1 << n_log)
        .map(|_| std::array::from_fn(|_| rng.next_u64()))
        .collect();
    let context = format!("2^{n_log} permutations, depth {depth}, rate {rate}");
    let proof = catch(|| prove(shape, &inputs, rate))
        .map_err(|(m, l)| Finding::panic(&m, &l).in_context(&context))?
        .map_err(|_| Finding::high("keccak batch: the honest prover finds no nonce", context.clone()))?;
    if let Err(e) = verify(n_log, depth, rate, &proof)? {
        return Err(Finding::high(
            format!("keccak batch: an honest proof is rejected: {e:?}"),
            context,
        ));
    }
    let batch: &'static Batch = Box::leak(Box::new((shape, rate, inputs, proof)));
    cache.lock().unwrap().insert((n_log, depth, rate), batch);
    Ok(Some(batch))
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some((shape, rate, inputs, proof)) = honest(src)? else {
        return Ok(());
    };
    let (n_log, depth, rate) = (shape.n_log(), shape.depth(), *rate);
    let (mut shown, mut bytes) = ((n_log, depth, rate), proof.clone());
    let what = match src.below(4) {
        0 => {
            let at = src.below(bytes.len());
            bytes[at] ^= 1 << src.below(8);
            "a bit"
        }
        1 => {
            bytes.truncate(src.below(bytes.len()));
            "a cut"
        }
        2 => {
            // Shapes on and past the edges the verifier refuses: no step, fewer than a block, an overflowing count, a
            // depth not dividing the rounds, a rate out of range.
            let edgy = [0, 1, 7, 8, 63, 64, usize::MAX, usize::MAX / 2];
            shown = match src.below(5) {
                0 => (n_log ^ (1 << src.below(3)), depth, rate),
                1 => (n_log, *src.pick(&[1, 2, 3, 4, 6, 8, 12, 24]), rate),
                2 => (n_log, depth, src.log_inv_rate()),
                3 => (*src.pick(&edgy).max(&src.below(9)), depth, rate),
                _ => (
                    n_log,
                    *src.pick(&[0, 5, 7, 9, 25, 48, usize::MAX]),
                    *src.pick(&[0, 1, 4, 5, usize::MAX]),
                ),
            };
            if shown == (n_log, depth, rate) {
                return Ok(());
            }
            "another shape"
        }
        _ => {
            // A prover forging one sent scalar, Fiat-Shamir consistent after it.
            let (index, delta) = (src.below(256), src.f192());
            let delta = if delta == F192::ZERO { F192::ONE } else { delta };
            fiat_shamir_prover::tamper::arm(Box::new(move |i, x| if i == index { x + delta } else { x }));
            let forged = catch(|| prove(*shape, inputs, rate));
            fiat_shamir_prover::tamper::disarm();
            match forged {
                Ok(Ok(forged)) if forged != *proof => bytes = forged,
                _ => return Ok(()),
            }
            "a forged scalar"
        }
    };
    let context = format!("2^{n_log} permutations, depth {depth}, rate {rate}: {what}, checked as {shown:?}");
    match verify(shown.0, shown.1, shown.2, &bytes)? {
        Ok(()) => Err(Finding::critical(
            "soundness: an edited Keccak batch proof verifies",
            context,
        )),
        Err(e) => {
            ctx.note(format!("{what} rejected {e:?}"));
            Ok(())
        }
    }
}
