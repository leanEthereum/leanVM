//! Codeword rows read back from an encode that did not write its whole codeword.

use primitives::field::F64;

use super::encode::Codeword;
use super::plan::Plan;
use super::scratch::with_scratch;
use super::source::Lanes;
use super::stage::{BATCH, Stage, octet_runs, octet_tasks};
use super::twiddles::AdditiveNttF64;

/// The rows at the sorted `positions` of a codeword kept whole, `row_words` words each, back to back.
fn gather_rows(words: &[F64], row_words: usize, positions: &[usize]) -> Vec<F64> {
    let mut out = Vec::with_capacity(positions.len() * row_words);
    for &q in positions {
        out.extend_from_slice(&words[q * row_words..][..row_words]);
    }
    out
}

/// The rows at the sorted `positions`, `n` words each, back to back.
///
/// - The rows group by the block of `2^log_block` rows that holds them, one pool task per block.
/// - `build(i, block, live, scratch)` writes block number `block`, the `i`-th one touched, into the thread's scratch.
/// - Only the rows `live` (sorted, within the block) must come out right, and only they are copied out of it.
pub(super) fn built_rows(
    n: usize,
    log_block: usize,
    positions: &[usize],
    build: impl Fn(usize, usize, &[usize], &mut [F64]) + Sync,
) -> Vec<F64> {
    debug_assert!(positions.is_sorted());
    let places: Vec<usize> = positions.iter().map(|q| q & ((1 << log_block) - 1)).collect();
    // SAFETY: the fill writes every element before it reads any.
    unsafe {
        primitives::filled_vec(positions.len() * n, |out| {
            let mut rest = out;
            let mut at = 0;
            let mut parts = positions
                .chunk_by(|a, b| a >> log_block == b >> log_block)
                .map(|run| {
                    let (head, tail) = std::mem::take(&mut rest).split_at_mut(run.len() * n);
                    rest = tail;
                    at += run.len();
                    (head, run, &places[at - run.len()..at])
                })
                .collect::<Vec<_>>();
            parallel::chunks_mut(&mut parts, 1, |i, part| {
                let (dst, run, live) = &mut part[0];
                let block = run[0] >> log_block;
                with_scratch(n << log_block, |scratch| {
                    build(i, block, live, scratch);
                    for (dst, &p) in dst.chunks_exact_mut(n).zip(live.iter()) {
                        dst.write_copy_of_slice(&scratch[p * n..][..n]);
                    }
                });
            });
        })
    }
}

/// The reads of codeword rows, from what an encode kept of its codeword.
impl AdditiveNttF64 {
    /// The rows at the sorted `positions` of `codeword`, back to back. A [`Codeword::Nothing`] is recomputed from
    /// its lane-major message `msg`, which no other codeword reads.
    pub(crate) fn rows(&self, codeword: &Codeword, msg: &[F64], positions: &[usize]) -> Vec<F64> {
        // A table transforms exactly its own domain: a smaller one has other twiddles.
        assert_eq!(codeword.plan().log_d, self.log_domain_size());
        match *codeword {
            Codeword::Whole(ref words, plan) => gather_rows(words, plan.num_ntts, positions),
            Codeword::BeforeDeep(ref words, plan) => {
                let sub_len = plan.sub_len();
                // A kept message is every sub-block: each is a replica of it.
                self.finished_rows(&plan, positions, |_, sub| {
                    &words[(sub * sub_len) % words.len()..][..sub_len]
                })
            }
            Codeword::Nothing(plan, n_lanes) => self.rebuilt_rows(&plan, Lanes::new(msg, n_lanes, &[]), positions),
            Codeword::Message(ref message, plan) => {
                let log_sub = plan.log_sub();
                let mut subs: Vec<usize> = positions.iter().map(|q| q >> log_sub).collect();
                subs.dedup();
                let built = self.rebuild_rows(&plan, message, &subs);
                let sub_len = plan.sub_len();
                self.finished_rows(&plan, positions, |i, _| &built[i * sub_len..][..sub_len])
            }
        }
    }

    /// The rows at the sorted `positions` of a [`Codeword::Nothing`] of `plan`, back to back, recomputed from its
    /// lane-major message `lanes`.
    pub(crate) fn rebuilt_rows(&self, plan: &Plan, lanes: Lanes<'_>, positions: &[usize]) -> Vec<F64> {
        let log_sub = plan.log_sub();
        let mut subs: Vec<usize> = positions.iter().map(|q| q >> log_sub).collect();
        subs.dedup();
        let built =
            tracing::info_span!("Rebuild", subs = subs.len()).in_scope(|| Rebuild::new(plan, lanes, &subs).run(self));
        let sub_len = plan.sub_len();
        tracing::info_span!("Finish")
            .in_scope(|| self.finished_rows(plan, positions, |i, _| &built[i * sub_len..][..sub_len]))
    }

    /// The rows at `positions` (sorted), back to back, from the sub-blocks before their deep layers.
    ///
    /// `src(i, sub)` is the `i`-th sub-block, number `sub` in the codeword. Each finishes into the thread's
    /// scratch, so only the queried rows are written.
    fn finished_rows<'a>(
        &self,
        plan: &Plan,
        positions: &[usize],
        src: impl Fn(usize, usize) -> &'a [F64] + Sync,
    ) -> Vec<F64> {
        let Plan {
            log_d,
            num_ntts,
            deep_start,
            ..
        } = *plan;
        let zero = plan.zero_words();
        built_rows(num_ntts, plan.log_sub(), positions, |i, sub_idx, live, sub| {
            let (src, live) = (Some(src(i, sub_idx)), Some(live));
            self.run_layers_skipping(sub, src, log_d, num_ntts, deep_start, deep_start, sub_idx, live, zero);
        })
    }

    /// The sub-blocks `subs` (sorted, distinct) of the encode of the row-major message `msg` by `plan`, back to back,
    /// before their deep layers: the re-run of its one gathered pass, a group being the message's rows `r + i * step`,
    /// as [`Rebuild`] does for a lane-major message.
    fn rebuild_rows(&self, plan: &Plan, msg: &[F64], subs: &[usize]) -> Vec<F64> {
        let Plan {
            num_ntts,
            start,
            deep_start,
            ..
        } = *plan;
        let g = deep_start - start;
        let (rows, step) = (1usize << g, 1usize << plan.log_sub());
        assert!(plan.single_gathered_pass(), "one gathered pass");
        assert_eq!(msg.len(), rows * step * num_ntts, "the message of the plan");
        let mut next = 0;
        let cosets: Vec<(usize, std::ops::Range<usize>, Vec<usize>)> = subs
            .chunk_by(|a, b| a >> g == b >> g)
            .map(|run| {
                next += run.len();
                let live = run.iter().map(|sub| sub & (rows - 1)).collect();
                (run[0] >> g, next - run.len()..next, live)
            })
            .collect();
        let (group_len, sub_len) = (rows * num_ntts, plan.sub_len());
        let mut built = primitives::uninit_vec(subs.len() * sub_len);
        let out = parallel::SendPtr(built.as_mut_ptr());
        parallel::for_each_chunk(step, |lo, hi| {
            with_scratch(2 * group_len, |all| {
                let (stage, scratch) = all.split_at_mut(group_len);
                for r in lo..hi {
                    for (i, row) in stage.chunks_exact_mut(num_ntts).enumerate() {
                        row.copy_from_slice(&msg[(r + i * step) * num_ntts..][..num_ntts]);
                    }
                    for (coset, run, live) in &cosets {
                        self.run_layers(
                            scratch,
                            Some(stage),
                            deep_start,
                            num_ntts,
                            start,
                            start,
                            *coset,
                            Some(live),
                        );
                        for (pos, &i) in run.clone().zip(live) {
                            // SAFETY: this task alone owns row `r` of every sub-block, and `built` outlives the tasks.
                            let dst = unsafe { out.slice(pos * sub_len + r * num_ntts, num_ntts) };
                            dst.write_copy_of_slice(&scratch[i * num_ntts..][..num_ntts]);
                        }
                    }
                }
            });
        });
        // SAFETY: the dispatch has returned, and its tasks wrote row `r` of every sub-block for every `r < step`, the
        // rows of a sub-block.
        unsafe { primitives::assume_init_vec(built) }
    }
}

/// The re-run of the gathered pass of an encode that kept no buffer, for the sub-blocks a query reads.
///
/// - The encode ran one gathered pass over its lane-major message: a group is one residue of one coset,
///   and its transform leaves row `i` of the group as row `r` of sub-block `coset << g | i`, `g` layers deep.
/// - So each group transforms again here, skipping the blocks that feed no row of the sub-blocks,
///   and keeps only the rows that fall in one of them.
/// - It owns the [`Stage`] of that pass and, per coset with queried sub-blocks, the rows it keeps.
pub(super) struct Rebuild<'a> {
    plan: Plan,
    stage: Stage<'a>,
    /// Each coset with queried sub-blocks: its index, those sub-blocks' places in `subs`, and their group rows.
    cosets: Vec<(usize, std::ops::Range<usize>, Vec<usize>)>,
    n_subs: usize,
}

impl<'a> Rebuild<'a> {
    /// The rebuild of the deep sub-blocks `subs` (sorted, distinct).
    ///
    /// # Panics
    ///
    /// Panics unless the encode had the plan this reads back: one lane-major gathered pass.
    pub(super) fn new(plan: &Plan, lanes: Lanes<'a>, subs: &[usize]) -> Self {
        let Plan {
            log_d,
            start,
            deep_start,
            ..
        } = *plan;
        let g = deep_start - start;
        let (rows, log_step) = (1usize << g, plan.log_sub());
        let msg_rows = 1usize << (log_d - start);
        assert!(plan.rebuilds_from_lanes(), "one gathered pass reads the lanes");
        assert_eq!(lanes.rows, msg_rows);
        let mut next = 0;
        let cosets = subs
            .chunk_by(|a, b| a >> g == b >> g)
            .map(|run| {
                next += run.len();
                (
                    run[0] >> g,
                    next - run.len()..next,
                    run.iter().map(|sub| sub & (rows - 1)).collect(),
                )
            })
            .collect();
        let stage = Stage::new(lanes, log_step, msg_rows);
        Self {
            plan: *plan,
            stage,
            cosets,
            n_subs: subs.len(),
        }
    }

    /// The sub-blocks back to back, before their deep layers.
    pub(super) fn run(&self, ntt: &AdditiveNttF64) -> Vec<F64> {
        let Plan {
            num_ntts,
            start,
            deep_start,
            ..
        } = self.plan;
        let (rows, log_step) = (1usize << (deep_start - start), self.plan.log_sub());
        let sub_len = self.plan.sub_len();
        let mut built = primitives::uninit_vec(self.n_subs * sub_len);
        // A group writes row `r` of every queried sub-block, and the groups cover every residue `r`.
        let out = parallel::SendPtr(built.as_mut_ptr());
        let (batches, octets) = ((1usize << log_step) / BATCH, num_ntts / 8);
        parallel::for_each_chunk(octet_tasks(batches, octets), |lo, hi| {
            // One octet of lanes of a batch of residues is 64 lanes of one transform.
            let stage_len = rows * BATCH * 8;
            // `built` is far larger than a node's L3 share and is read only after every task: its lines stream.
            // SAFETY: the region drops at the end of this scope, before anything else accesses what it copies.
            let stream = unsafe { primitives::stream::Stream::new() };
            with_scratch(2 * stage_len, |all| {
                let (stage, scratch) = all.split_at_mut(stage_len);
                for (t, octet_range) in octet_runs(lo, hi, batches, octets, true) {
                    for octet in octet_range {
                        self.stage.fill(stage, t * BATCH, octet);
                        for (coset, run, live) in &self.cosets {
                            let live_rows = Some(&live[..]);
                            ntt.run_layers_skipping(
                                scratch,
                                Some(stage),
                                deep_start,
                                BATCH * 8,
                                start,
                                start,
                                *coset,
                                live_rows,
                                self.plan.zero_stage_words(octet),
                            );
                            for (pos, &i) in run.clone().zip(live) {
                                for (s, line) in scratch[i * BATCH * 8..][..BATCH * 8]
                                    .as_chunks::<8>()
                                    .0
                                    .iter()
                                    .enumerate()
                                {
                                    // SAFETY: this task alone owns octet `octet` of row `t * BATCH + s` of every
                                    // sub-block, and `built` outlives the tasks.
                                    let dst =
                                        unsafe { out.slice(pos * sub_len + (t * BATCH + s) * num_ntts + 8 * octet, 8) };
                                    stream.copy(dst, line);
                                }
                            }
                        }
                    }
                }
            });
        });
        // SAFETY: the dispatch has returned, and its tasks wrote every word: `new` asserts the plan rebuilds from
        // lanes, so a row is whole octets and the `2^log_step` rows whole batches, the tasks cover every octet of every
        // batch, and the cosets' runs every queried sub-block.
        unsafe { primitives::assume_init_vec(built) }
    }
}
