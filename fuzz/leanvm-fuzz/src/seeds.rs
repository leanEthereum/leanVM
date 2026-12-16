//! The deterministic seed recipes of each target (`leanvm-fuzz-seed corpus`).

use crate::State;
use crate::generate::bundled;
use crate::mutate;
use crate::recipe::*;
use crate::targets::guest::{self, agg, blobs, sphincs_n, xmss_n};

pub fn exec(rate: u8) -> Exec {
    Exec {
        prover: 0,
        rate: rate - 1,
    }
}

pub fn with_output(recipe: AggRecipe, output: OutputSel) -> AggRecipe {
    AggRecipe { output, ..recipe }
}

/// A `Count` of exactly `n`, which must be a power of two or one off one.
pub fn count_for(n: usize) -> Count {
    let log = |m: usize| m.trailing_zeros() as u8;
    if n.is_power_of_two() {
        Count { log: log(n), delta: 1 }
    } else if (n + 1).is_power_of_two() {
        Count {
            log: log(n + 1),
            delta: 0,
        }
    } else {
        assert!((n - 1).is_power_of_two(), "{n} is a power of two or one off one");
        Count {
            log: log(n - 1),
            delta: 2,
        }
    }
}

/// One block of each kind, at count `n` where the kind has one.
pub fn every_block(n: Count) -> Vec<Block> {
    use Value::*;
    vec![
        Block::XorLoop {
            n: n.clone(),
            init: One,
            step: Gen,
        },
        Block::MulLoop {
            n: n.clone(),
            init: Gen,
        },
        Block::KeccakChain {
            n: n.clone(),
            a: Small(5),
            b: Small(7),
        },
        Block::SetUnroll { n: n.clone(), v: Gen },
        Block::CallLoop { n: n.clone(), depth: 2 },
        Block::HintLoop {
            n,
            values: vec![One, Gen],
        },
        Block::DynAlloc {
            log_m: 1,
            values: vec![One, Gen, Small(3)],
        },
        Block::Match {
            arms: 5,
            sel: 3,
            consts: vec![10, 11, 12, 13, 14, 15],
        },
    ]
}

/// One witness edit of each kind, on stream 0 entry 0; `value` for the ones that write.
pub fn every_witness_edit(value: Value) -> Vec<WitnessEdit> {
    vec![
        WitnessEdit::SetWord {
            stream: 0,
            entry: 0,
            word: 0,
            value: value.clone(),
        },
        WitnessEdit::DropEntry { stream: 0, entry: 0 },
        WitnessEdit::DupEntry { stream: 0, entry: 0 },
        WitnessEdit::Truncate { stream: 0, entry: 0 },
        WitnessEdit::Extend {
            stream: 0,
            entry: 0,
            value,
        },
        WitnessEdit::SwapStreams { a: 0, b: 1 },
        WitnessEdit::DropStream { stream: 0 },
        WitnessEdit::DupStreamName { stream: 0 },
    ]
}

pub fn generated(blocks: Vec<Block>) -> ProgramSrc {
    ProgramSrc::Generated(GenProgram {
        blocks,
        publish: [Value::Zero, Value::Zero],
    })
}

pub fn isa_seeds() -> Vec<IsaRecipe> {
    let recipe = |rate, program, witness_edits| IsaRecipe {
        exec: exec(rate),
        program,
        witness_edits,
    };
    let mut seeds = Vec::new();
    for index in 0..bundled::PROGRAMS.len() as u8 {
        seeds.push(recipe(1, ProgramSrc::Bundled { index }, vec![]));
    }
    for name in ["fibonacci", "hash_heap_chain", "wots_walk"] {
        for rate in 2..=4 {
            seeds.push(recipe(
                rate,
                ProgramSrc::Bundled {
                    index: bundled::index_of(name),
                },
                vec![],
            ));
        }
    }
    let ns = [1, 7, 8, 9, 63, 64, 65, 255, 256, 257, 1023, 1024, 1025];
    for (kind, _) in every_block(count_for(1)).iter().enumerate() {
        let has_count = kind < 6;
        for &n in if has_count { &ns[..] } else { &ns[..1] } {
            let block = every_block(count_for(n)).swap_remove(kind);
            seeds.push(recipe(1, generated(vec![block]), vec![]));
        }
    }
    for prover in 0..8 {
        let mut all = recipe(1, generated(every_block(count_for(64))), vec![]);
        all.exec.prover = prover;
        seeds.push(all);
    }
    for edit in every_witness_edit(Value::Gen) {
        seeds.push(recipe(
            1,
            ProgramSrc::Bundled {
                index: bundled::index_of("hint"),
            },
            vec![edit],
        ));
    }
    seeds
}

pub fn aggregate_seeds() -> Vec<AggRecipe> {
    let mut seeds = Vec::new();
    let mut empty_once = false;
    for x in [0u8, 1, 2, 5] {
        for s in [0u8, 1, 2] {
            for b in [0u8, 1, 2] {
                if x == 0 && s == 0 && b == 0 {
                    if empty_once {
                        continue;
                    }
                    empty_once = true;
                }
                let blobs = (b > 0).then(|| Blobs {
                    count: b - 1,
                    big: false,
                    patterns: vec![BlobPattern::Counter, BlobPattern::Seeded(u64::from(b))],
                });
                seeds.push(agg(1, xmss_n(x), sphincs_n(s), blobs, vec![]));
            }
        }
    }
    for children in [vec![0], vec![12], vec![0, 2], vec![20]] {
        seeds.push(agg(1, xmss_n(1), vec![], None, children));
    }
    let base = || agg(1, xmss_n(2), vec![], blobs(1, vec![BlobPattern::Counter]), vec![4]);
    let only = |da, unsorted| OutputSel::Only {
        keep_xmss: u64::MAX,
        keep_sphincs: u64::MAX,
        da,
        unsorted,
    };
    seeds.push(base());
    for da in [DaSel::None, DaSel::Own, DaSel::Child(0), DaSel::Wrong([0x77; 32])] {
        seeds.push(with_output(base(), only(da, false)));
    }
    seeds.push(with_output(base(), only(DaSel::Own, true)));
    for rate in 2..=4 {
        seeds.push(agg(rate, xmss_n(1), vec![], None, vec![]));
    }
    seeds
}

pub fn child_seeds(state: &State) -> Vec<ChildRecipe> {
    let mut seeds = Vec::new();
    for (base, entry) in state.store.iter().enumerate() {
        let recipe = |proof_edits| ChildRecipe {
            exec: exec(1),
            base: base as u16,
            claim_edits: vec![],
            proof_edits,
            siblings: vec![],
            xmss: vec![],
        };
        seeds.push(recipe(vec![]));
        for region in Region::ALL {
            seeds.push(recipe(vec![ProofEdit::FlipBit { region, at: 0, bit: 0 }]));
        }
        for t in 0..6 {
            let field = AnnouncedField::Rows(t);
            let value = ScalarVal::Pow2Plus1(4);
            let pad = mutate::child::search_pad(entry, &[], &field, &value);
            seeds.push(recipe(vec![ProofEdit::Resize { field, value, pad }]));
        }
    }
    seeds
}

pub fn guest_seeds(state: &State) -> Vec<GuestRecipe> {
    let mut seeds = Vec::new();
    for base in 0..guest::BASES as u8 {
        let built = guest::base_witness(state, base);
        let mut witness = built.0.clone();
        witness.sort_by(|a, b| a.0.cmp(&b.0));
        let first = witness[0]
            .1
            .first()
            .and_then(|e| e.first())
            .copied()
            .unwrap_or(verifier::E::ZERO);
        let existing = Value::Full(u128::from(first.c0) | u128::from(first.c1) << 64);
        let recipe = |edits| GuestRecipe {
            exec: exec(guest::base(base).exec.log_inv_rate() as u8),
            base,
            edits,
        };
        seeds.push(recipe(vec![WitnessEdit::SetWord {
            stream: 0,
            entry: 0,
            word: 0,
            value: existing,
        }]));
        for edit in every_witness_edit(Value::Gen) {
            seeds.push(recipe(vec![edit]));
        }
    }
    seeds
}
