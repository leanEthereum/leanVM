//! Fixed paths for the guest's WHIR checks. Route query indices and their
//! batching weights together. Verify adjacent paths at every shared prefix.

use crate::emit::{advice, perm};
use crate::field::{boolean, equal, in_k};
use crate::transcript::Transcript;
use crate::{E, K, VerifierError};
use verifier::E as Value;

fn network(n: usize, mut f: impl FnMut(usize, usize, bool)) {
    let mut span = 2;
    while span <= n {
        let mut step = span / 2;
        while step > 0 {
            for i in 0..n {
                let j = i ^ step;
                if i < j {
                    f(i, j, i & span == 0);
                }
            }
            step /= 2;
        }
        span *= 2;
    }
}

fn swap(x: &mut [E], i: usize, j: usize, bit: E) {
    let delta = (x[i] + x[j]) * bit;
    x[i] += delta;
    x[j] += delta;
}

pub fn sample_queries(tx: &mut Transcript, depth: usize, count: usize) -> Vec<E> {
    let mut keys = Vec::new();
    while keys.len() < count {
        let bits = tx.sample().bits(192);
        for chunk in bits.chunks_exact(depth) {
            if keys.len() == count {
                break;
            }
            keys.push(chunk.iter().enumerate().map(|(i, &x)| x * K(1 << i)).sum());
        }
    }
    let sentinel = E::new(1 << depth, 0, 0);
    keys.resize(count.next_power_of_two(), sentinel);
    tx.switches.clear();
    network(keys.len(), |i, j, _| {
        let bit = advice("route", 1)[0];
        boolean(bit);
        swap(&mut keys, i, j, bit);
        tx.switches.push((i, j, bit));
    });
    for &x in &keys[count..] {
        equal(x, sentinel);
    }
    keys.truncate(count);
    tx.paths = keys.iter().map(|x| x.bits(depth)).collect();
    keys
}

fn hash_row(words: &[E]) -> [E; 2] {
    let mut state = [E::ZERO; 13];
    let mut message = words.to_vec();
    message.push(E::ONE);
    message.resize(message.len().next_multiple_of(17), E::ZERO);
    *message.last_mut().unwrap() += E::new(1 << 63, 0, 0);
    for block in message.as_chunks::<17>().0 {
        for i in 0..8 {
            state[i] += block[2 * i] + E::Y * block[2 * i + 1];
        }
        state[8] += block[16];
        state = perm(state);
    }
    [state[0], state[1]]
}

fn hash_pair(pair: [E; 4]) -> [E; 2] {
    let mut state = [E::ZERO; 13];
    state[..4].copy_from_slice(&pair);
    state[4] = E::ONE;
    state[8] = E::new(1 << 63, 0, 0);
    let y = perm(state);
    [y[0], y[1]]
}

impl Transcript {
    pub fn route(&self, mut weights: Vec<E>) -> Vec<E> {
        let n = weights.len();
        weights.resize(n.next_power_of_two(), E::ZERO);
        for &(i, j, s) in &self.switches {
            swap(&mut weights, i, j, s);
        }
        weights.truncate(n);
        weights
    }

    pub fn merkle(
        &mut self,
        root: [E; 2],
        height: usize,
        keys: &[E],
        row_words: usize,
        leaf_words: usize,
    ) -> Result<Vec<Vec<E>>, VerifierError> {
        let mut rows: Vec<Vec<E>> = vec![];
        let mut previous: Vec<[E; 4]> = Vec::new();
        let mut controls: &[E] = &[];
        assert_eq!(keys.len(), self.paths.len());
        for digits in &self.paths {
            assert_eq!(digits.len(), height);
            let cells = advice("leaf", row_words);
            for pair in cells.chunks(2) {
                in_k(pair[0], pair[pair.len() - 1]);
            }
            let mut row = vec![E::ZERO; leaf_words - row_words];
            row.extend(cells);
            let mut digest = hash_row(&row);
            let mut pairs = Vec::new();
            for &bit in digits {
                let sibling = advice("sibling", 2);
                let mut pair = [digest[0], digest[1], sibling[0], sibling[1]];
                swap(&mut pair, 0, 2, bit);
                swap(&mut pair, 1, 3, bit);
                pairs.push(pair);
                digest = hash_pair(pair);
            }
            equal(root[0], digest[0]);
            equal(root[1], digest[1]);
            if let Some(prev) = rows.last() {
                let mut same = E::ONE;
                for j in (0..height).rev() {
                    for k in 0..4 {
                        equal(same * (previous[j][k] + pairs[j][k]), E::ZERO);
                    }
                    equal(same * controls[j] * (E::ONE + digits[j]), E::ZERO);
                    same *= E::ONE + controls[j] + digits[j];
                }
                for (&x, &y) in row.iter().zip(prev) {
                    equal(same * (x + y), E::ZERO);
                }
            }
            previous = pairs;
            controls = digits;
            rows.push(row);
        }
        self.levels += 1;
        Ok(rows)
    }
}

pub type Streams = Vec<(String, Vec<Vec<Value>>)>;

pub fn witness(read: &verifier::Read, lanes: usize) -> Streams {
    let mut routes = Vec::new();
    let mut leaves = Vec::new();
    let mut siblings = Vec::new();
    for (l, level) in read.openings.iter().enumerate() {
        let mut order: Vec<usize> = (0..level.len()).collect();
        order.resize(order.len().next_power_of_two(), level.len());
        network(order.len(), |i, j, up| {
            let key = |idx| level.get(idx).map_or(u64::MAX, |p: &verifier::MerklePath| p.leaf_index);
            let a = key(order[i]);
            let b = key(order[j]);
            let flip = if up { a > b } else { a < b };
            routes.push(vec![Value::new(flip as u64, 0, 0)]);
            if flip {
                order.swap(i, j);
            }
        });
        for &idx in &order[..level.len()] {
            let path = &level[idx];
            let start = if l == 0 { 64 - lanes } else { 0 };
            assert!(path.leaf[..start].iter().all(|k| *k == verifier::K(0)));
            leaves.push(path.leaf[start..].iter().copied().map(Value::from).collect());
            for bytes in &path.siblings {
                let limbs: Vec<_> = bytes
                    .as_chunks::<8>()
                    .0
                    .iter()
                    .copied()
                    .map(u64::from_le_bytes)
                    .collect();
                siblings.push(vec![
                    Value::new(limbs[0], limbs[1], 0),
                    Value::new(limbs[2], limbs[3], 0),
                ]);
            }
        }
    }
    vec![
        ("field".into(), read.scalars[8..].iter().map(|&x| vec![x]).collect()),
        ("route".into(), routes),
        ("leaf".into(), leaves),
        ("sibling".into(), siblings),
    ]
}
