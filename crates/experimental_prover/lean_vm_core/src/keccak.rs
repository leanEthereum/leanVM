//! Bridge to the Keccak prover ([`keccak_gkr`]), single-PCS.
//!
//! The committed states of every `KECCAK` step are one column of leanVM's ONE stacked `F64`
//! witness (§sec:stacking), a lane per slot and a word per step, with no separate commitment:
//! the input and the state after every `KECCAK_DEPTH` rounds before the output. The output is not
//! committed. The VM's `KECCAK` table commits no value column of its own: a claim on an input lane is
//! a claim on its slot of that column, and the table's claims on its output and input words are the
//! reduction's claims on the permutation's output and on the committed block (`claims`). The GKR reduction proves
//! the rounds between, and its opening joins the one opening ([`::pcs::open`]): the column's bit slices at one
//! point, as a ring-switched claim.
//!
//! ## The mapping
//!
//! The VM's `KECCAK` is Keccak-f\[1600\] of a state whose rate lanes nine message cells give in one of two layouts
//! and whose capacity four more cells give (`verifier::layout::keccak_cell_lanes`). The committed input is the state the row permutes,
//! and the output is the permutation's.

use crate::cpu::{from_scalar, to_scalar};
use keccak_gkr::witness::{BLOCK, block_lanes};
use keccak_gkr::{Opening, OutputClaim, Shape, Witness};
use primitives::field::{F64, F192};
use primitives::hash::STATE_LANES;
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use std::mem::MaybeUninit;
use verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS, input_weights, output_weights};
use verifier::layout::KECCAK_DEPTH;
use verifier::{KECCAK_INPUT_BASE, KECCAK_WORD_BITS};

/// The reduction's shape at its fewest steps.
pub const MIN_SHAPE: Shape = shape(0);
/// `log2` of the slots the committed column holds per step: one per lane of each state but the
/// output, rounded up to a power of two.
pub const SLOT_LOG: usize = MIN_SHAPE.slot_log();
const _: () = assert!(1 << SLOT_LOG == verifier::layout::QKECCAK_SLOTS + verifier::layout::QKECCAK_SPARE);
/// Slots of a step the committed states occupy, one per lane of each: the ones from here to
/// `2^SLOT_LOG` carry no state, and the KECCAK table's own columns ride them
/// (`verifier::layout::keccak_column`).
pub const SLOTS: usize = MIN_SHAPE.slots();
const _: () = assert!(SLOTS == verifier::layout::QKECCAK_SLOTS);
/// The fewest steps the reduction is sized for, one of its blocks.
pub const MIN_STEPS: usize = MIN_SHAPE.n();

/// `log2` of the steps the reduction proves for `n` executed ones.
pub(crate) fn n_steps_log(n: usize) -> usize {
    shape(n).n_log()
}

const fn shape(n_steps: usize) -> Shape {
    Shape::new(n_steps, KECCAK_DEPTH)
}

/// The `KECCAK` table's claims at its point `tau` on the output words and the input words as the reduction's claims
/// there (`verifier`'s `keccak_claims`): an `eq` table over [`KECCAK_WORD_BITS`] challenges batches the words, the
/// output's by bit, the input words' by slot and bit of the committed block. The prover sends nothing: both values
/// follow from the table's evaluations, `outputs` the output words' there.
pub(crate) fn claims(ps: &mut ProverState, tau: &[F192], outputs: &[F192]) -> OutputClaim {
    assert_eq!(outputs.len(), OUTPUT_WORDS, "a value per output word");
    let weights = eq_table(&ps.sample_vec(KECCAK_WORD_BITS));
    let words = &weights[..OUTPUT_WORDS];
    OutputClaim {
        instance: tau.to_vec(),
        weights: scalars(words, output_weights),
        value: words.iter().zip(outputs).map(|(&w, &v)| w * v).sum(),
        block_weights: scalars(&weights[KECCAK_INPUT_BASE..][..INPUT_WORDS], input_weights),
    }
}

/// `weights`, a verifier helper, of the word weights `words`, in the prover's field.
fn scalars(words: &[F192], weights: fn(&[verifier::E]) -> Vec<verifier::E>) -> Vec<F192> {
    let words: Vec<_> = words.iter().map(to_scalar).collect();
    weights(&words).into_iter().map(from_scalar).collect()
}

/// What the reduction needs beside the committed column.
///
/// Its witness, every round's state of every step, is rebuilt from the column's input states.
/// Held from the run instead, it would sit beside the link's arrays, at the prover's peak.
pub(crate) struct Reduction {
    shape: Shape,
    steps: usize,
}

impl Reduction {
    /// Rebuild the witness from `q_keccak`, the whole committed block, and run the reduction.
    pub(crate) fn prove(self, ps: &mut ProverState, q_keccak: &[F64], output: &OutputClaim) -> Opening {
        let witness =
            tracing::info_span!("Witness").in_scope(|| Witness::from_committed(self.shape, self.steps, q_keccak));
        witness.prove(ps, q_keccak, output)
    }
}

/// The committed lanes of the steps a program ran, built while it ran: every block of steps,
/// slot after slot.
pub(crate) struct Blocks {
    lanes: Vec<Vec<u64>>,
    steps: usize,
}

/// Where an execution hands the lanes each `KECCAK` step reads, in step order.
pub(crate) trait Steps {
    fn step(&mut self, lanes: &[u64; STATE_LANES]);
    /// The steps of `runs`, end to end.
    fn steps(&mut self, runs: &[&[[u64; STATE_LANES]]]) {
        runs.iter().copied().flatten().for_each(|lanes| self.step(lanes));
    }
}

impl<F: FnMut(&[u64; STATE_LANES])> Steps for F {
    fn step(&mut self, lanes: &[u64; STATE_LANES]) {
        self(lanes)
    }
}

type Job = (usize, Vec<[u64; STATE_LANES]>);

/// The steps of a run as [`while_executing`] takes them: whole blocks to its workers, the last
/// one's lanes on the executing thread.
struct Sink<'a> {
    jobs: Option<&'a std::sync::mpsc::Sender<Job>>,
    pending: Vec<[u64; STATE_LANES]>,
    /// Blocks done here, by their index.
    inline: Vec<(usize, Vec<u64>)>,
    blocks: usize,
    steps: usize,
}

impl Sink<'_> {
    fn dispatch(&mut self) {
        let block = std::mem::replace(&mut self.pending, Vec::with_capacity(BLOCK));
        match self.jobs {
            Some(jobs) => jobs.send((self.blocks, block)).expect("the workers outlive the run"),
            None => self.inline.push((self.blocks, block_lanes(KECCAK_DEPTH, &block))),
        }
        self.blocks += 1;
    }
}

impl Steps for Sink<'_> {
    fn step(&mut self, lanes: &[u64; STATE_LANES]) {
        self.pending.push(*lanes);
        self.steps += 1;
        if self.pending.len() == BLOCK {
            self.dispatch();
        }
    }

    /// The whole blocks among `runs` on the pool, which their sender leaves idle.
    fn steps(&mut self, runs: &[&[[u64; STATE_LANES]]]) {
        let mut all = runs.iter().copied().flatten();
        // Fill the pending block, so that the rest starts one.
        while !self.pending.is_empty()
            && let Some(lanes) = all.next()
        {
            self.step(lanes);
        }
        let rest: Vec<_> = all.collect();
        let whole = rest.len() / BLOCK;
        let done = parallel::map_collect(whole, |b| {
            let block: Vec<_> = rest[b * BLOCK..(b + 1) * BLOCK].iter().map(|&&lanes| lanes).collect();
            block_lanes(KECCAK_DEPTH, &block)
        });
        for lanes in done {
            self.inline.push((self.blocks, lanes));
            self.blocks += 1;
        }
        self.steps += whole * BLOCK;
        rest[whole * BLOCK..].iter().for_each(|lanes| self.step(lanes));
    }
}

/// Run `run`, which reports the lanes of each step it executes, and compute the committed lanes
/// behind it: executing is one thread's work, so the others take each block of steps as it
/// completes instead of waiting for the last.
pub(crate) fn while_executing<R>(run: impl FnOnce(&mut dyn Steps) -> R) -> (R, Blocks) {
    let (jobs, queue) = std::sync::mpsc::channel::<Job>();
    let queue = std::sync::Mutex::new(queue);
    // More workers than this slow the executing thread by more than they finish early.
    let workers = parallel::num_threads() / 2;
    let (result, lanes, steps) = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let job = queue.lock().expect("a worker panicked").recv();
                        let Ok((g, steps)) = job else { break };
                        done.push((g, block_lanes(KECCAK_DEPTH, &steps)));
                    }
                    done
                })
            })
            .collect();
        let mut sink = Sink {
            jobs: (workers > 0).then_some(&jobs),
            pending: Vec::with_capacity(BLOCK),
            inline: Vec::new(),
            blocks: 0,
            steps: 0,
        };
        let result = run(&mut sink);
        sink.jobs = None;
        if !sink.pending.is_empty() {
            sink.dispatch();
        }
        let Sink { inline, steps, .. } = sink;
        drop(jobs);
        let mut lanes = inline;
        for handle in handles {
            lanes.extend(handle.join().expect("a witness worker panicked"));
        }
        lanes.sort_unstable_by_key(|&(g, _)| g);
        let lanes = lanes.into_iter().map(|(_, lanes)| lanes).collect();
        (result, lanes, steps)
    });
    (result, Blocks { lanes, steps })
}

impl Blocks {
    /// Write the committed states of the `steps` steps these blocks hold, padded with
    /// all-zero steps. `q_keccak` is the states' part of the committed block, its first [`SLOTS`]
    /// slots: the spare slots past them belong to the columns that ride there and are written by
    /// their own fill.
    pub(crate) fn place(self, steps: usize, q_keccak: &mut [MaybeUninit<F64>]) -> Reduction {
        assert_eq!(self.steps, steps, "the blocks are of another run");
        let shape = shape(self.steps);
        assert_eq!(
            q_keccak.len(),
            shape.slots() * shape.n(),
            "the committed states are the wrong size"
        );
        Witness::write_committed(shape, &self.lanes, q_keccak);
        Reduction { shape, steps }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(x: u64) -> F64 {
        F64(x)
    }

    /// The committed column for `instances`, padded with all-zero steps, and the reduction's
    /// witness.
    fn build_qkeccak(instances: &[[u64; STATE_LANES]]) -> (Vec<F64>, Witness) {
        let mut q_keccak = vec![F64::ZERO; 1 << shape(instances.len()).stack_log()];
        let states = SLOTS * (1 << n_steps_log(instances.len()));
        // SAFETY: the witness writes only words.
        let states = unsafe { primitives::as_uninit_mut(&mut q_keccak[..states]) };
        let witness = Witness::generate(shape(instances.len()), instances, states);
        (q_keccak, witness)
    }

    fn sample_instances(n: usize) -> Vec<[u64; STATE_LANES]> {
        (0..n as u64)
            .map(|i| std::array::from_fn(|l| 0x0101_0101_0101_0101u64.wrapping_mul(i + 1) ^ l as u64))
            .collect()
    }

    /// The lanes committed behind a run, handed over a step or a run of steps at a time, and the
    /// witness rebuilt from them, are what a single pass over its steps builds: the same committed column and the same reduction, whether the steps fill whole blocks, leave a
    /// partial one, or leave blocks of the batch with no step at all.
    #[test]
    fn blocks_built_while_executing_match_one_pass() {
        for n in [0, 1, 511, 512, 513, 1500, 4099] {
            let instances = sample_instances(n);
            let (expected, reference) = build_qkeccak(&instances);
            // One at a time, then in runs that start and end anywhere in a block.
            let ((), blocks) = while_executing(|steps| {
                let (first, rest) = instances.split_at(n.min(7));
                first.iter().for_each(|state| steps.step(state));
                let runs: Vec<_> = rest
                    .chunks(700)
                    .flat_map(|c| [&c[..c.len() / 3], &c[c.len() / 3..]])
                    .collect();
                steps.steps(&runs);
            });
            let mut q_keccak = vec![f(0xdead_beef); expected.len()];
            let states = SLOTS * (1 << n_steps_log(n));
            // SAFETY: the witness writes only words.
            let witness = blocks.place(n, unsafe { primitives::as_uninit_mut(&mut q_keccak[..states]) });
            assert_eq!(q_keccak[..states], expected[..states], "{n} steps");
            // What the columns riding the spare slots left there is none of the reduction's
            // business, but the opening folds it, so the two runs have to see the same.
            q_keccak[states..].fill(f(0x5151_5151));
            let point = (0..n_steps_log(n))
                .map(|i| F192::new(3 + i as u64, 5, 11 * i as u64))
                .collect();
            let lanes: Vec<F192> = (0..verifier::keccak::LANE_BITS)
                .map(|i| F192::new(7 + i as u64, 2, 13 + i as u64))
                .collect();
            let output = OutputClaim::of_inputs(shape(n), &instances, point, &lanes);
            let mut ps = ProverState::from_label(b"blocks");
            let deferred = (witness.prove(&mut ps, &q_keccak, &output), ps.into_proof());
            let mut ps = ProverState::from_label(b"blocks");
            let one_pass = (reference.prove(&mut ps, &q_keccak, &output), ps.into_proof());
            assert!(deferred == one_pass, "{n} steps");
        }
    }

    /// A padded message laid out in cells, block `k`'s nine cells from cell `17k / 2` in the layout of its parity,
    /// each block added to the previous output, hashes to its Keccak-256.
    #[test]
    fn blocks_absorb_a_message() {
        use primitives::hash::{PAD_FIRST, PAD_LAST, RATE, permutations};
        for n in [0, 1, 64, 127, 135, 136, 137, 200, 271, 272, 300, 543, 1000] {
            let msg: Vec<u8> = (0..n).map(|i| (i * 7 + 3) as u8).collect();
            let blocks = permutations(n);
            let mut padded = msg.clone();
            padded.resize(blocks * RATE + 8, 0);
            padded[n] ^= PAD_FIRST;
            padded[blocks * RATE - 1] ^= PAD_LAST;
            let limb = |c: &[u8]| u64::from_le_bytes(c.try_into().unwrap());
            let cells: Vec<isa::Limbs> = (padded.as_chunks::<16>().0.iter())
                .map(|c| [limb(&c[..8]), limb(&c[8..])])
                .collect();
            let mut state = [0; STATE_LANES];
            for k in 0..blocks {
                let block = |c: usize| if c < 9 { cells[17 * k / 2 + c] } else { [0; 2] };
                let lanes = isa::state_of_cells(k % 2 == 1, block);
                for (lane, block) in state.iter_mut().zip(lanes) {
                    *lane ^= block;
                }
                primitives::hash::keccak_f(&mut state);
            }
            let digest: Vec<u8> = state[..4].iter().flat_map(|w| w.to_le_bytes()).collect();
            assert_eq!(digest, primitives::hash::hash(&msg), "{n} bytes");
        }
    }

    /// The committed column holds every step's input lanes, a word per step. The output words
    /// have no slot.
    #[test]
    fn qkeccak_words_match_layout() {
        let instances = sample_instances(5);
        let (q_keccak, _) = build_qkeccak(&instances);
        let n = 1usize << n_steps_log(instances.len());
        for (j, input) in instances.iter().enumerate() {
            for i in 0..STATE_LANES {
                assert_eq!(q_keccak[i * n + j], f(input[i]));
            }
        }
    }
}
