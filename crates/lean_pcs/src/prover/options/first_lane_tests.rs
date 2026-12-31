//! A commitment from a first lane, with its zero and sparse lanes told or not, its codeword kept or rebuilt, in parts,
//! its words owned or lent: the commitment and the openings are those of the whole table by
//! [`commit`](crate::commit) and [`open`](crate::open), which [`verify`] accepts.

use primitives::field::F64;
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::E;

use super::{
    CommitOptions, Committed, LaneShape, commit_leading_lent, commit_leading_with, open, open_claim, open_claim_parts,
};
use crate::{LeanPcsClaim, verify};

/// A sparse lane: `len` words from `offset` in every `2^log_period`.
fn run(log_period: u32, offset: usize, len: usize) -> LaneShape {
    LaneShape::Sparse {
        log_period,
        offset,
        len,
    }
}

/// The shapes of `lanes` held lanes in layout `layout`.
fn shapes_of(layout: usize, lanes: usize, log_rows: usize) -> Vec<LaneShape> {
    let p = (log_rows as u32).min(9);
    (0..lanes)
        .map(|l| match layout {
            0 => LaneShape::Dense,
            1 => [
                LaneShape::Dense,
                LaneShape::Zero,
                run(3, l % 8, 1),
                run(p, (37 * l) % (1 << p), 2 + l % 7),
            ][l % 4],
            // Zero lanes first (half of them), then dense and sparse, the last zero.
            2 if l < lanes / 2 || l + 1 == lanes => LaneShape::Zero,
            2 => [run(1, 0, 1), LaneShape::Dense, run(p, l, 3)][l % 3],
            // Slots of four lanes, the fourth and the eighth zero.
            3 if l / 4 == 3 || l / 4 == 7 => LaneShape::Zero,
            3 => LaneShape::Dense,
            // Every lane zero.
            _ => LaneShape::Zero,
        })
        .collect()
}

/// The lanes `first..first + lanes` of a table of `2^n` words in layout `layout`, committed every way.
fn case(n: usize, first: usize, lanes: usize, layout: usize) {
    let log_rows = n - 6;
    let lane = 1usize << log_rows;
    let shapes = shapes_of(layout, lanes, log_rows);
    let mut rng = StdRng::seed_from_u64((n * 64 + first) as u64 * 4096 + (lanes * 8 + layout) as u64);
    let held: Vec<F64> = (0..lanes * lane)
        .map(|i| {
            if shapes[i / lane].allows(i % lane) {
                F64(rng.random::<u64>() | 1)
            } else {
                F64::ZERO
            }
        })
        .collect();
    let mut table = vec![F64::ZERO; first * lane];
    table.extend_from_slice(&held);
    table.resize(1 << n, F64::ZERO);
    let mut element = || E::new(rng.random(), rng.random(), rng.random());
    let points: [Vec<E>; 2] = std::array::from_fn(|_| (0..n).map(|_| element()).collect());
    let want: Vec<(LeanPcsClaim, Vec<u8>)> = points
        .iter()
        .map(|point| crate::open(crate::commit(table.iter().map(|w| w.0).collect()), point))
        .collect();
    let context = format!("n {n}, lanes {first}.., {lanes}, layout {layout}");
    for (claim, proof) in &want {
        assert!(verify(claim, proof), "{context}");
    }
    let root = want[0].0.commitment;
    let committed = commit_leading_with(table, n, &CommitOptions::default());
    assert_eq!(open(committed, &points[0]), want[0], "{context}: the whole table");
    for (told, keep_codeword, parts) in [
        (false, true, 1),
        (true, true, 1),
        (true, false, 1),
        (false, false, 2),
        (true, false, 1 << 10),
    ] {
        let context = format!("{context}, told {told}, keep {keep_codeword}, {parts} parts");
        let options = CommitOptions {
            shapes: if told { &shapes } else { &[] },
            first_lane: first,
            keep_codeword,
            parts,
        };
        let committed = commit_leading_with(held.clone(), n, &options);
        assert_eq!(committed.commitment(), root, "{context}");
        assert_eq!(committed.first_lane(), first, "{context}");
        assert_eq!(open_claim(&committed, &want[1].0), want[1].1, "{context}");
        // Without debug assertions, a claim of a wrong value gets a proof that does not verify.
        if !cfg!(debug_assertions) {
            let wrong = LeanPcsClaim {
                value: want[1].0.value + E::ONE,
                ..want[1].0.clone()
            };
            let proof = open_claim(&committed, &wrong);
            assert!(!verify(&wrong, &proof), "{context}: a wrong value");
        }
        let (oracle, words) = committed.into_parts();
        let committed = Committed::from_parts(oracle, words);
        assert_eq!(open(committed, &points[0]), want[0], "{context}");
        // The same lanes from lane 0, the zeros before them written out and told.
        let mut from_zero = vec![F64::ZERO; first * lane];
        from_zero.extend_from_slice(&held);
        let mut all = vec![LaneShape::Zero; first];
        all.extend_from_slice(&shapes);
        let options_from_zero = CommitOptions {
            shapes: if told { &all } else { &[] },
            first_lane: 0,
            ..options
        };
        let committed = commit_leading_with(from_zero, n, &options_from_zero);
        assert_eq!(committed.commitment(), root, "{context}: from lane 0");
        assert_eq!(open_claim(&committed, &want[0].0), want[0].1, "{context}: from lane 0");
        if !keep_codeword {
            let oracle = commit_leading_lent(&held, n, &options);
            assert_eq!(oracle.commitment(), root, "{context}: lent");
            for (claim, proof) in &want {
                assert_eq!(&open_claim_parts(&oracle, &held, claim), proof, "{context}: lent");
            }
        }
    }
}

#[rustfmt::skip]
const LANES: [(usize, usize); 24] = [
    (0, 1), (0, 5), (0, 17), (0, 34), (0, 47), (0, 51), (0, 63), (0, 64),
    (1, 1), (3, 5), (7, 9), (8, 8), (16, 1), (17, 17), (17, 47), (20, 44),
    (33, 1), (34, 30), (34, 17), (50, 14), (51, 13), (52, 5), (63, 1), (5, 30),
];

/// A few first lanes and lane counts around the SHAKE256 block (17 lanes), in the dense, the mixed and the slotted
/// layout.
#[test]
fn a_first_lane_gives_the_whole_tables_proofs() {
    for (first, lanes) in [(3, 5), (17, 17), (20, 44), (63, 1)] {
        for layout in [0, 1, 3] {
            case(16, first, lanes, layout);
        }
    }
}

/// Every first lane and lane count of [`LANES`] in every layout, an uncut and a cut tree; then larger tables: the
/// plans that read the lanes through a stage, rebuild rows and encode in parts.
#[test]
#[ignore = "minutes"]
fn a_first_lane_at_larger_sizes() {
    for n in [16, 17] {
        for &(first, lanes) in &LANES {
            for layout in 0..5 {
                case(n, first, lanes, layout);
            }
        }
    }
    for n in [19, 21, 23] {
        for (first, lanes) in [(0, 37), (3, 5), (17, 47), (20, 44), (34, 17), (51, 13), (63, 1)] {
            for layout in [0, 2, 3] {
                case(n, first, lanes, layout);
            }
        }
    }
}
