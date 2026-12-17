//! Read the public draws used by the sampling rule. Start from the ordinary
//! verifier's successful read. Check cursors and the first query list against it.

use crate::hash::{STATE_LANES, keccak_f};
use verifier::{Digest, E, Summary, layout::Layout};

include!(concat!(env!("OUT_DIR"), "/sponge.rs"));

struct Reader<'a> {
    sponge: Sponge,
    read: &'a [E],
    cursor: usize,
    ordinary: bool,
    capacities: std::collections::HashSet<[u64; 8]>,
}

impl Reader<'_> {
    // Between two duplex steps only the rate changes. Check the previously
    // returned capacity, including the IV step and the successful nonce.
    fn checkpoint(&mut self) {
        let capacity: [u64; 8] = self.sponge.state[17..].try_into().unwrap();
        self.ordinary &= self.capacities.insert(capacity);
    }

    fn observe(&mut self, n: usize) {
        for &word in &self.read[self.cursor..self.cursor + n] {
            let full = self.sponge.n_pending == RATE_SCALARS;
            self.sponge.observe(word);
            if full {
                self.checkpoint();
            }
        }
        self.cursor += n;
    }

    fn draw(&mut self) -> E {
        let x = self.sponge.sample();
        self.checkpoint();
        self.ordinary &= x != E::ZERO && x != E::ONE;
        x
    }

    fn draws(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.draw()).collect()
    }

    fn rounds(&mut self, n: usize, words: usize) -> Vec<E> {
        (0..n)
            .map(|_| {
                self.observe(words);
                self.draw()
            })
            .collect()
    }
}

/// Public weights for one of the twelve pack reductions.
pub struct Layer {
    pub point: E,
    pub pack: Vec<E>,
    pub segment: E,
}

pub struct Tape {
    pub z: Vec<E>,
    pub address: [E; 2],
    pub memory_tag: E,
    pub a: [E; 3],
    pub bus: Vec<E>,
    pub chi: Vec<E>,
    pub layers: Vec<Layer>,
    pub opening: Vec<E>,
    pub ring: Vec<E>,
    pub pi: E,
    pub batch: E,
    pub t: Vec<E>,
    pub queries: Vec<u64>,
    pub ordinary: bool,
}

pub fn read(layout: &Layout, pi: [u8; 32], summary: &Summary) -> Tape {
    let (bus_bits, rows) = match (layout.stack_log, layout.log_memory, layout.log_bytecode) {
        (29, 26, 19) => (27, crate::pad::ROWS),
        (30, 27, 24) => (29, crate::wide::ROWS),
        shape => panic!("unknown shape {shape:?}"),
    };
    let width = layout.log_bytecode;
    let steps = rows[5].ilog2() as usize;
    let depth = layout.stack_log - 6 + summary.log_inv_rate;
    assert_eq!(summary.log_inv_rate, 4);
    assert_eq!(summary.table_rows, rows.map(|x| x as u64));
    let mut r = Reader {
        sponge: Sponge::new(Digest(layout.bytecode.fiat_shamir_iv()), Digest(pi)),
        read: &summary.read.scalars,
        cursor: 0,
        ordinary: true,
        capacities: std::collections::HashSet::from([[0u64; 8]]),
    };
    r.checkpoint();
    r.observe(8 + 2);
    let z = r.draws(layout.stack_log);
    r.observe(1);
    let weights = r.draws(16);
    let a = [weights[3], weights[4], weights[5]];
    let memory_tag = r.draw() + weights[0] * verifier::layout::SEP_MEM;
    r.observe(2);
    let mut bus = Vec::new();
    while bus.len() < bus_bits {
        let step = if bus.is_empty() { 1 } else { 2 };
        r.draw();
        let x = r.rounds(bus.len(), 1 << step);
        r.ordinary &= x.iter().zip(&bus).all(|(&x, &y)| E::ONE + x + y != E::ZERO);
        r.observe(3 << step);
        bus = [r.draws(step), x].concat();
    }
    r.observe(6);
    let slot = r.rounds(4, 2);
    assert_eq!(&summary.bytecode_point[..width], &bus[..width]);
    assert_eq!(&summary.bytecode_point[width..], &slot);
    r.observe(1);
    r.draw();
    let mut chi = r.rounds(rows.into_iter().max().unwrap().ilog2() as usize, 3);
    chi.reverse();
    for table in &layout.tables {
        r.observe(table.width());
    }
    let public = r.draw();
    assert_eq!(r.cursor, summary.keccak_scalars.start);
    let batching = r.draws(verifier::KECCAK_WORD_BITS);
    let mut positions = crate::profiles::joint::initial(&batching);
    r.draws(1);
    r.observe(1);
    let mut layers = Vec::new();
    for number in 0..12 {
        if steps == 22 {
            r.ordinary &= crate::profiles::joint::position_check(&positions);
        }
        r.observe(47);
        let point = verifier::keccak::layer_point(r.draw());
        let pack = r.rounds(steps - 4, 2);
        let segment = r.rounds(1, 2)[0];
        layers.push(Layer { point, pack, segment });
        let local = r.rounds(11, 3);
        r.observe(3);
        let beta = r.draw();
        if steps == 22 && number < 11 {
            positions = crate::profiles::joint::next(&local, beta);
        }
    }
    r.draw();
    let opening = r.rounds(steps + 6, 2);
    r.observe(64);
    assert_eq!(r.cursor, summary.keccak_scalars.end);
    let ring = r.draws(16);
    let batch = r.draw();
    let t = r.rounds(6, 2);
    r.observe(2);
    let first_ood = r.draws(layout.stack_log - 6);
    if steps == 22 {
        r.ordinary &= crate::filter::ood(&z, &first_ood, &t);
    }
    r.observe(1);
    let pow = r.sponge.absorb_nonce(r.read[r.cursor]);
    let config = verifier::derive_config(layout.stack_log, summary.log_inv_rate).unwrap();
    let mut cursor = r.cursor;
    let mut remaining = layout.stack_log - config.folds[0];
    for j in 0..config.folds.len() {
        if j > 0 {
            remaining -= config.folds[j];
            cursor += 2 * config.folds[j] + if j + 1 == config.folds.len() { 1 << remaining } else { 3 };
        }
        let nonce = r.read[cursor];
        r.ordinary &= nonce.c1 == 0 && nonce.c2 == 0 && nonce.c0 < 1 << 25;
        cursor += 1;
    }
    assert_eq!(cursor + 2 * remaining, r.read.len());
    assert_eq!(pow & ((1 << verifier::QUERY_GRINDING_BITS) - 1), 0);
    let queries: Vec<_> = summary.read.openings[0].iter().map(|p| p.leaf_index).collect();
    assert_eq!(queries.len(), 57);
    for group in queries.chunks(192 / depth) {
        let sample = r.sponge.sample().to_bytes();
        r.checkpoint();
        for (i, &point) in group.iter().enumerate() {
            let window = (depth * i..depth * (i + 1))
                .enumerate()
                .fold(0u64, |v, (k, j)| v | (u64::from((sample[j / 8] >> (j % 8)) & 1) << k));
            assert_eq!(window, point);
        }
    }
    if steps == 22 && r.ordinary {
        assert_eq!(r.capacities.len(), 1024);
    }
    Tape {
        z,
        address: [weights[1], weights[2]],
        memory_tag,
        a,
        bus,
        chi,
        layers,
        opening,
        ring,
        pi: public,
        batch,
        t,
        queries,
        ordinary: r.ordinary,
    }
}
