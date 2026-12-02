//! The proof's one encoding, [`Proof::to_bytes`], and its decoding, which unprunes each Merkle phase.

use std::collections::BTreeMap;

use crate::field::{E, K};
use crate::merkle::{MerklePath, hash_leaf, hash_pair};
use crate::transcript::Proof;

/// The most phases a proof, queries a phase, leaf words and tree height may have: at least the protocol's own, and few
/// enough that hostile bytes unprune to a bounded size. Encoding asserts them, so an honest proof always decodes.
pub const MAX_PHASES: usize = 8;
pub const MAX_QUERIES: usize = 256;
pub const MAX_LEAF_WORDS: usize = 64;
pub const MAX_HEIGHT: usize = 32;
/// The stream's elements under one flag byte.
const STREAM_CHUNK: usize = 8;

impl Proof {
    /// Every count and size is a little-endian `u32`, every word a little-endian `u64`.
    ///
    /// - The stream: its length, then its elements eight at a time (fewer in the last chunk): a flag byte, bit `k` set
    ///   when the chunk's element `k` lies in `K` (its high word is zero) and the bits past the chunk clear, then the
    ///   chunk's elements, one in `K` as its low word in unsigned LEB128, the shortest form, any other as its two words.
    ///   Grinding nonces lie in `K` and are small, so each takes a byte or a few instead of sixteen.
    /// - The number of phases, then each phase pruned: its queries' count and positions, in the order the verifier
    ///   samples them; the tree's height, the leaf width, and the row width; the leaf at each distinct position,
    ///   ascending, as its last row-width words, the ones before being zero in every leaf of the phase; then the
    ///   siblings no other path's node gives, bottom level first and left to right within a level.
    ///
    /// The row width is the least that drops only zeros, and the sibling count follows from the positions.
    ///
    /// # Panics
    ///
    /// On a proof no prover makes, such as one with an empty phase, or with more phases, queries, leaf words or tree
    /// levels than decoding accepts.
    pub fn to_bytes(&self) -> Vec<u8> {
        assert!(self.merkle_openings.len() <= MAX_PHASES);
        let mut out = Vec::new();
        write_u32(&mut out, self.stream.len());
        for chunk in self.stream.chunks(STREAM_CHUNK) {
            let flags = chunk.iter().enumerate();
            out.push(flags.fold(0, |flag, (k, element)| flag | u8::from(element.c1 == 0) << k));
            for element in chunk {
                if element.c1 == 0 {
                    write_leb128(&mut out, element.c0);
                } else {
                    out.extend(element.c0.to_le_bytes());
                    out.extend(element.c1.to_le_bytes());
                }
            }
        }
        write_u32(&mut out, self.merkle_openings.len());
        for phase in &self.merkle_openings {
            write_phase(&mut out, phase);
        }
        out
    }

    /// The proof `bytes` encode, or `None` unless they are exactly one proof's encoding. Nothing is verified.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut input = Reader(bytes);
        let length = input.u32()? as usize;
        // Every element takes at least a byte, so a hostile length runs out of input before it allocates much.
        let mut stream = Vec::new();
        while stream.len() < length {
            let chunk = (length - stream.len()).min(STREAM_CHUNK);
            let flag = u32::from(input.bytes(1)?[0]);
            if flag >> chunk != 0 {
                return None;
            }
            for k in 0..chunk {
                stream.push(if flag >> k & 1 == 1 {
                    E::new(input.leb128()?, 0)
                } else {
                    let [c0, c1] = input.words(2)?[..] else { unreachable!() };
                    if c1.0 == 0 {
                        return None;
                    }
                    E::new(c0.0, c1.0)
                });
            }
        }
        let phases = input.u32().filter(|&phases| phases as usize <= MAX_PHASES)?;
        let merkle_openings = (0..phases).map(|_| read_phase(&mut input)).collect::<Option<_>>()?;
        input.0.is_empty().then_some(Self {
            stream,
            merkle_openings,
        })
    }
}

/// Prune a phase into its octopus: the fewest siblings that authenticate all its paths together, a sibling being left
/// out where another path's node gives it. No hashing.
fn write_phase(out: &mut Vec<u8>, paths: &[MerklePath]) {
    assert!(!paths.is_empty(), "a Merkle phase opens at least one path");
    let (height, leaf_words) = (paths[0].siblings.len(), paths[0].leaf.len());
    assert!(paths.len() <= MAX_QUERIES && leaf_words <= MAX_LEAF_WORDS && height <= MAX_HEIGHT);
    let mut distinct: Vec<&MerklePath> = paths.iter().collect();
    distinct.sort_by_key(|path| path.leaf_index);
    distinct.dedup_by_key(|path| path.leaf_index);
    let zeros = distinct
        .iter()
        .map(|path| path.leaf.iter().take_while(|word| word.0 == 0).count())
        .min()
        .unwrap_or(0);

    write_u32(out, paths.len());
    for path in paths {
        write_u32(out, usize::try_from(path.leaf_index).expect("a position fits in usize"));
    }
    for size in [height, leaf_words, leaf_words - zeros] {
        write_u32(out, size);
    }
    for path in &distinct {
        out.extend(path.leaf[zeros..].iter().flat_map(|word| word.to_bytes()));
    }
    for level in 0..height {
        let mut nodes: Vec<(u64, [u8; 32])> = distinct
            .iter()
            .map(|path| (path.leaf_index >> level, path.siblings[level]))
            .collect();
        nodes.dedup_by_key(|&mut (node, _)| node);
        for &(node, sibling) in &nodes {
            if nodes.binary_search_by_key(&(node ^ 1), |&(node, _)| node).is_err() {
                out.extend(sibling);
            }
        }
    }
}

/// Unprune a phase's octopus back into its paths, hashing the nodes they share. Nothing is authenticated here, the
/// verifier checks every path; what is refused is anything but the one encoding of a phase within the bounds.
fn read_phase(input: &mut Reader) -> Option<Vec<MerklePath>> {
    let count = input.u32().filter(|&count| count as usize <= MAX_QUERIES)?;
    let queries: Vec<u64> = (0..count).map(|_| input.u32().map(u64::from)).collect::<Option<_>>()?;
    let (height, leaf_words, row_words) = (input.u32()? as usize, input.u32()? as usize, input.u32()? as usize);
    let mut positions = queries.clone();
    positions.sort_unstable();
    positions.dedup();
    if !(height <= MAX_HEIGHT
        && leaf_words <= MAX_LEAF_WORDS
        && row_words <= leaf_words
        && positions.last().is_some_and(|&last| last >> height == 0))
    {
        return None;
    }
    let mut distinct = Vec::with_capacity(positions.len());
    for &leaf_index in &positions {
        let mut leaf = vec![K(0); leaf_words - row_words];
        leaf.extend(input.words(row_words)?);
        distinct.push(MerklePath {
            leaf_index,
            leaf,
            siblings: Vec::new(),
        });
    }
    // The rows start where the zero words every leaf starts with end.
    if row_words > 0 && distinct.iter().all(|path| path.leaf[leaf_words - row_words].0 == 0) {
        return None;
    }

    // Level by level, the nodes the paths climb through.
    let mut nodes: BTreeMap<u64, [u8; 32]> = distinct
        .iter()
        .map(|path| (path.leaf_index, hash_leaf(&path.leaf).0))
        .collect();
    for level in 0..height {
        let mut siblings = BTreeMap::new();
        let mut parents = BTreeMap::new();
        for (&p, node) in &nodes {
            let sibling = match nodes.get(&(p ^ 1)) {
                Some(&sibling) => sibling,
                None => input.hash()?,
            };
            siblings.insert(p, sibling);
            let (left, right) = if p & 1 == 0 { (node, &sibling) } else { (&sibling, node) };
            parents.entry(p >> 1).or_insert_with(|| hash_pair(left, right).0);
        }
        for path in &mut distinct {
            path.siblings.push(siblings[&(path.leaf_index >> level)]);
        }
        nodes = parents;
    }
    let path = |query: &u64| distinct[positions.binary_search(query).expect("a query is a position")].clone();
    Some(queries.iter().map(path).collect())
}

/// `value` in unsigned LEB128: seven bits a byte, low first, the top bit set on every byte but the last.
fn write_leb128(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push((value as u8) | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

fn write_u32(out: &mut Vec<u8>, value: usize) {
    out.extend(u32::try_from(value).expect("fits in u32").to_le_bytes());
}

/// Bytes being decoded, each read refused past their end.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self, length: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(length)?;
        self.0 = rest;
        Some(head)
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(*self.bytes(4)?.as_array()?))
    }

    /// An unsigned LEB128 `u64` in its shortest form: no trailing zero byte, and nothing past 64 bits.
    fn leb128(&mut self) -> Option<u64> {
        let mut value = 0u64;
        for shift in (0..64).step_by(7) {
            let byte = self.bytes(1)?[0];
            let bits = u64::from(byte & 0x7f);
            if shift == 63 && bits > 1 {
                return None;
            }
            value |= bits << shift;
            if byte & 0x80 == 0 {
                return (shift == 0 || byte != 0).then_some(value);
            }
        }
        None
    }

    fn hash(&mut self) -> Option<[u8; 32]> {
        Some(*self.bytes(32)?.as_array()?)
    }

    fn words(&mut self, count: usize) -> Option<Vec<K>> {
        let bytes = self.bytes(count.checked_mul(8)?)?;
        Some(
            bytes
                .as_chunks()
                .0
                .iter()
                .map(|&word| K(u64::from_le_bytes(word)))
                .collect(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A proof survives its encoding, which carries each leaf without the zero words every opened leaf starts with,
    /// and nothing else decodes to it.
    #[test]
    fn proof_round_trips_through_its_one_encoding() {
        let rows = [[0, 0, 1], [0, 2, 3], [0, 0, 4], [0, 5, 0]].map(|row| row.map(K));
        let leaves = rows.map(|row| hash_leaf(&row).0);
        let parents = [hash_pair(&leaves[0], &leaves[1]).0, hash_pair(&leaves[2], &leaves[3]).0];
        let path = |q: usize| MerklePath {
            leaf_index: q as u64,
            leaf: rows[q].to_vec(),
            siblings: vec![leaves[q ^ 1], parents[(q / 2) ^ 1]],
        };
        let proof = Proof {
            stream: vec![E::new(1, 2), E::new(300, 0)],
            merkle_openings: vec![vec![path(3), path(1), path(3)]],
        };
        let bytes = proof.to_bytes();
        // The stream (its length, the flag byte, an element of E and one of K in two LEB128 bytes), then the phase: its
        // queries, three sizes, two rows of two words, and two siblings.
        assert_eq!(
            bytes.len(),
            (4 + 1 + 16 + 2) + 4 + (4 + 3 * 4) + 3 * 4 + 2 * 2 * 8 + 2 * 32
        );
        assert_eq!(Proof::from_bytes(&bytes), Some(proof));
        assert_eq!(Proof::from_bytes(&[&bytes[..], &[0]].concat()), None);
    }

    /// Stream elements in `K` take their shortest LEB128 form, and every other spelling of the stream is refused: a
    /// longer LEB128 form, an element of `K` spelled as two words, or a flag bit past the chunk.
    #[test]
    fn stream_elements_in_k_have_one_short_encoding() {
        let encode = |stream: Vec<E>| {
            Proof {
                stream,
                merkle_openings: Vec::new(),
            }
            .to_bytes()
        };
        let bytes = |values: &[E]| encode(values.to_vec());
        for value in [0, 1, 0x7f, 0x80, 1 << 22, u64::MAX] {
            let bytes = bytes(&[E::new(value, 0)]);
            let leb = (64 - value.leading_zeros()).max(1).div_ceil(7) as usize;
            assert_eq!(bytes.len(), 4 + 1 + leb + 4, "{value}");
            assert_eq!(Proof::from_bytes(&bytes).unwrap().stream, [E::new(value, 0)]);
        }
        let empty_phases = 0u32.to_le_bytes();
        let stream = |bitmap: u8, element: &[u8]| [&1u32.to_le_bytes()[..], &[bitmap], element, &empty_phases].concat();
        assert!(Proof::from_bytes(&stream(1, &[5])).is_some());
        assert_eq!(
            Proof::from_bytes(&stream(1, &[0x85, 0])),
            None,
            "a trailing zero LEB128 byte"
        );
        assert_eq!(
            Proof::from_bytes(&stream(1, &[0xff; 9].iter().chain(&[2]).copied().collect::<Vec<_>>())),
            None
        );
        assert_eq!(
            Proof::from_bytes(&stream(0, &[5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])),
            None
        );
        assert_eq!(Proof::from_bytes(&stream(3, &[5])), None, "a flag bit past the chunk");
        // Seventeen elements: three flag bytes, at elements 0, 8 and 16.
        let mixed: Vec<E> = (0..17)
            .map(|i| if i % 3 == 0 { E::new(i, 7) } else { E::new(i, 0) })
            .collect();
        let bytes = bytes(&mixed);
        assert_eq!(bytes.len(), 4 + 3 + 6 * 16 + 11 + 4);
        assert_eq!(bytes[4], 0b1011_0110);
        assert_eq!(Proof::from_bytes(&bytes).unwrap().stream, mixed);
    }
}
