//! Operators on `aggregate` recipes.

use super::common::{exec, random_xmss, vec_op};
use super::{Ctx, Log, Mutate};
use crate::recipe::aggregate::MAX_CHILDREN;
use crate::recipe::{AggRecipe, BlobPattern, Blobs, DaSel, MsgSel, OutputSel, SphincsSel};
use rand::Rng;

fn random_pattern<R: Rng>(rng: &mut R) -> BlobPattern {
    match rng.random_range(0..5) {
        0 => BlobPattern::Zero,
        1 => BlobPattern::Ones,
        2 => BlobPattern::Counter,
        3 => BlobPattern::Seeded(rng.random()),
        _ => BlobPattern::Sparse {
            seed: rng.random(),
            nonzero: rng.random(),
        },
    }
}

/// A store index, of a chosen depth when the store has one.
fn random_child<R: Rng>(ctx: &Ctx, rng: &mut R) -> u16 {
    if ctx.store.is_empty() {
        return rng.random();
    }
    let depth = rng.random_range(0..4);
    let of_depth: Vec<usize> = (0..ctx.store.len()).filter(|&i| ctx.store[i].depth == depth).collect();
    if of_depth.is_empty() {
        rng.random_range(0..ctx.store.len()) as u16
    } else {
        of_depth[rng.random_range(0..of_depth.len())] as u16
    }
}

fn next_da(da: &DaSel) -> DaSel {
    match da {
        DaSel::None => DaSel::Own,
        DaSel::Own => DaSel::Child(0),
        DaSel::Child(_) => DaSel::Wrong([0x77; 32]),
        DaSel::Wrong(_) => DaSel::None,
    }
}

impl Mutate for AggRecipe {
    fn mutate<R: Rng>(&mut self, ctx: &Ctx, rng: &mut R, log: &mut Log) {
        match rng.random_range(0..12) {
            0 => exec(&mut self.exec, rng, log),
            1 | 2 => vec_op(&mut self.xmss, 8, rng, log, random_xmss),
            3 => {
                let n = self.xmss.len();
                if n >= 2 {
                    let (a, b) = (rng.random_range(0..n), rng.random_range(0..n));
                    self.xmss[b].msg = self.xmss[a].msg.clone();
                    log.push("agg.copy_msg");
                }
            }
            4 => {
                if !self.xmss.is_empty() {
                    let i = rng.random_range(0..self.xmss.len());
                    let msg = &mut self.xmss[i].msg;
                    *msg = match msg {
                        MsgSel::Fixed(m) if rng.random() => MsgSel::Raw(crate::recipe::common::fixed_message(*m)),
                        MsgSel::Fixed(_) => MsgSel::Fixed(rng.random_range(0..16)),
                        MsgSel::Raw(bytes) if rng.random() => {
                            let mut bytes = *bytes;
                            let bit = rng.random_range(0..256);
                            bytes[bit / 8] ^= 1 << (bit % 8);
                            MsgSel::Raw(bytes)
                        }
                        MsgSel::Raw(_) => MsgSel::Fixed(rng.random_range(0..16)),
                    };
                    log.push("agg.msg");
                }
            }
            5 => vec_op(&mut self.sphincs, 3, rng, log, |rng| SphincsSel {
                key: rng.random_range(0..4),
                msg: rng.random_range(0..16),
            }),
            6 => {
                self.blobs = match self.blobs.take() {
                    Some(_) if rng.random_ratio(1, 3) => None,
                    Some(mut blobs) => {
                        if rng.random() {
                            let count = [1u8, 2, 31, 32][rng.random_range(0..4)];
                            blobs.count = count - 1;
                            blobs.big = count > 4;
                        } else {
                            let i = rng.random_range(0..blobs.patterns.len());
                            blobs.patterns[i] = random_pattern(rng);
                        }
                        Some(blobs)
                    }
                    None => Some(Blobs {
                        count: rng.random_range(0..2),
                        big: false,
                        patterns: vec![random_pattern(rng)],
                    }),
                };
                log.push("agg.blobs");
            }
            7 | 8 => {
                if !self.children.is_empty() && rng.random() {
                    let i = rng.random_range(0..self.children.len());
                    self.children[i] = random_child(ctx, rng);
                    log.push("agg.replace_child");
                } else {
                    vec_op(&mut self.children, MAX_CHILDREN, rng, log, |rng| random_child(ctx, rng));
                }
            }
            _ => {
                match &mut self.output {
                    // A node with blobs publishes their root: `Own`, else the request is refused before proving.
                    OutputSel::All => {
                        self.output = OutputSel::Only {
                            keep_xmss: u64::MAX,
                            keep_sphincs: u64::MAX,
                            da: if self.blobs.is_some() { DaSel::Own } else { DaSel::None },
                            unsorted: false,
                        }
                    }
                    OutputSel::Only { .. } if rng.random_ratio(1, 4) => self.output = OutputSel::All,
                    OutputSel::Only {
                        keep_xmss,
                        keep_sphincs,
                        da,
                        unsorted,
                    } => match rng.random_range(0..4) {
                        0 => *keep_xmss ^= 1 << rng.random_range(0..8),
                        1 => *keep_sphincs ^= 1 << rng.random_range(0..4),
                        2 => *da = next_da(da),
                        _ => *unsorted = !*unsorted,
                    },
                }
                log.push("agg.output");
            }
        }
    }

    fn crossover(&mut self, other: &Self, log: &mut Log) {
        self.xmss = other.xmss.clone();
        self.sphincs = other.sphincs.clone();
        self.children = other.children.clone();
        log.push("agg.crossover");
    }
}
