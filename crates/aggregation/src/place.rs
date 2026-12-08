//! The schedule of the guest's up-front places (`place_row`): a signature's values as one run of hinted values, two
//! cells each, and the wide places that pin them, six consecutive values a permutation, each row at its window.
//!
//! A group is a run of whole segments placed at one window, six values a row. Its last row can read past it, into
//! values whose window there nothing reads, or into zero fillers past the last segment. A value in two groups is placed
//! at two windows.

const _: () = assert!(lean_xmss::internals::V.is_multiple_of(8) && lean_sphincs::internals::V.is_multiple_of(8));

/// Added to a window: its rows write Keccak's first padding byte after each value (`pad=1`), for the hashes whose
/// message the value ends.
pub(super) const PADDED: usize = 16;

/// A run of values in named segments, and its rows.
pub(super) struct Schedule {
    /// Each segment's name, first value and length, in run order.
    segments: Vec<(&'static str, usize, usize)>,
    /// Each row's first value and window.
    pub(super) rows: Vec<(usize, usize)>,
    /// The run's length: the segments, then the fillers every row reads inside of.
    pub(super) values: usize,
}

impl Schedule {
    /// The segments in run order, each a name and a length, and the groups, each the segments from `first` to `last`
    /// at a window.
    fn new(segments: &[(&'static str, usize)], groups: &[(&str, &str, usize)]) -> Self {
        let mut at = 0;
        let segments: Vec<_> = segments
            .iter()
            .map(|&(name, len)| {
                at += len;
                (name, at - len, len)
            })
            .collect();
        let rows: Vec<_> = groups
            .iter()
            .flat_map(|&(first, last, window)| {
                let (first, last) = (segment(&segments, first).1, segment(&segments, last));
                let len = last.1 + last.2 - first;
                (0..len.div_ceil(6)).map(move |r| (first + 6 * r, window))
            })
            .collect();
        let values = rows.iter().map(|r| r.0 + 6).max().unwrap().max(at);
        Self { segments, rows, values }
    }

    /// Where segment `name` starts in the run.
    pub(super) fn first(&self, name: &str) -> usize {
        segment(&self.segments, name).1
    }

    /// Where the fillers start: the end of the last segment.
    pub(super) fn fill_first(&self) -> usize {
        let last = self.segments.last().unwrap();
        last.1 + last.2
    }

    /// The fillers' cells, two a value.
    pub(super) fn fill_cells(&self) -> usize {
        2 * (self.values - self.fill_first())
    }

    /// The cell of the rows' output where value `k`'s window at `window` starts: in a row, value `v` is at cell
    /// `2 v + v / 4`, cell 8 being lane 16.
    pub(super) fn at(&self, k: usize, window: usize) -> usize {
        let row = self
            .rows
            .iter()
            .position(|&(first, w)| w == window && (first..first + 6).contains(&k))
            .unwrap_or_else(|| panic!("value {k} is placed at window {window}"));
        let v = k - self.rows[row].0;
        13 * row + 2 * v + v / 4
    }

    /// Chain `i`'s end in the run.
    pub(super) fn end_value(&self, i: usize) -> usize {
        self.first(ENDS[i % 8]) + i / 8
    }

    /// Where chain `i`'s end is placed, at its window in the one-time key's leaf.
    pub(super) fn end_at(&self, i: usize) -> usize {
        self.at(self.end_value(i), class_window(i % 8))
    }
}

/// Segment `name`: its name, first value and length.
fn segment(segments: &[(&'static str, usize, usize)], name: &str) -> (&'static str, usize, usize) {
    *segments.iter().find(|s| s.0 == name).expect("a segment")
}

/// The chain ends' segments, one a class: chain `i` is in class `i mod 8`.
const ENDS: [&str; 8] = ["ends0", "ends1", "ends2", "ends3", "ends4", "ends5", "ends6", "ends7"];

/// The window of a chain end of class `c` in its one-time key's leaf, whose payload's value `i` is at byte `2 + 18 i`.
fn class_window(c: usize) -> usize {
    (2 + 2 * c) % 16
}

/// leanXMSS: the chain ends of class 7, P, R, the chain starts, the message's halves (each a value of its 16 bytes,
/// then two zero bytes), the chain ends of class 0, the siblings, then the chain ends of classes 1 to 6. Groups: class 7
/// and P at byte 0, P to the chain starts at byte 2 padded (each ends a hash's message: the claim's digest, the message
/// digest, a chain step), the message's halves to the siblings at byte 2, the siblings and class 1 at byte 4, each
/// other class at its window.
pub(super) fn lean_xmss() -> Schedule {
    use lean_xmss::internals::V;
    let class = V / 8;
    let mut segments = vec![
        ("ends7", class),
        ("p", 1),
        ("r", 1),
        ("starts", V),
        ("m0", 1),
        ("m1", 1),
    ];
    segments.extend([("ends0", class), ("sibs", lean_xmss::LOG_LIFETIME)]);
    segments.extend(ENDS[1..7].iter().map(|&name| (name, class)));
    let mut groups = vec![
        ("ends7", "p", 0),
        ("p", "starts", 2 + PADDED),
        ("m0", "sibs", 2),
        ("sibs", "ends1", 4),
    ];
    groups.extend((2..7).map(|c| (ENDS[c], ENDS[c], class_window(c))));
    Schedule::new(&segments, &groups)
}

/// leanSPHINCS, outside its one-time keys: R, `PK.seed`, the FORS secrets, `PK.root`, the FORS siblings tree by tree
/// from the leaf up, the layers' siblings bottom first, the message's halves. Groups: R and `PK.seed` at byte 0 (`H_msg`
/// and every prefix), `PK.seed` to the siblings at byte 2, `PK.root` to the siblings at byte 4, the message at byte 6.
pub(super) fn lean_sphincs() -> Schedule {
    use lean_sphincs::internals::{FORS_HEIGHT, FORS_TREES, H};
    Schedule::new(
        &[
            ("r", 1),
            ("seed", 1),
            ("secrets", FORS_TREES),
            ("root", 1),
            ("sibs", FORS_TREES * FORS_HEIGHT + H),
            ("m0", 1),
            ("m1", 1),
        ],
        &[
            ("r", "seed", 0),
            ("seed", "sibs", 2),
            ("root", "sibs", 4),
            ("m0", "m1", 6),
        ],
    )
}

/// A leanSPHINCS one-time key's values: the chain starts, then the chain ends by class. Groups: the starts and class 0
/// at byte 2, each other class at its window.
pub(super) fn lean_sphincs_wots() -> Schedule {
    use lean_sphincs::internals::V;
    let mut segments = vec![("starts", V)];
    segments.extend(ENDS.iter().map(|&name| (name, V / 8)));
    let mut groups = vec![("starts", "ends0", 2)];
    groups.extend((1..8).map(|c| (ENDS[c], ENDS[c], class_window(c))));
    Schedule::new(&segments, &groups)
}
