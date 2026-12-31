//! Where the layer-`start` blocks of a transform come from: the message and its layout.

use primitives::field::F64;

use super::stage::transpose_lane_major;
use super::window::Window;

/// Where the layer-`start` blocks of a transform come from.
///
/// - It is a `Copy` enum of what the passes read, so a pass matches on it once per group.
/// - The first pass takes it, and every pass after that reads the buffer.
#[derive(Clone, Copy)]
pub(super) enum Source<'a> {
    /// The buffer holds them: every pass after the first, and the tests' plain transform.
    Replicas,
    /// Each is a copy of the buffer's own block 0, which the first pass overwrites last.
    InPlace,
    /// Each is a copy of this row-major message.
    Rows(&'a [F64]),
    /// Each is this lane-major message transposed; the buffer holds the cosets from its `first_row` on.
    Lanes(Lanes<'a>),
}

/// A lane-major message: `n_lanes` lane blocks of `rows` words, the first ones of `words` or the blocks `blocks` of it.
///
/// Every lane block lies inside `words`: the constructors check it, and the stage's unchecked reads rely on it.
#[derive(Clone, Copy)]
pub(crate) struct Lanes<'a> {
    pub(super) words: &'a [F64],
    pub(super) n_lanes: usize,
    pub(super) rows: usize,
    /// Empty, or the shape of each lane block, which the encode trusts.
    pub(super) shapes: &'a [LaneShape],
    /// Empty, or the block of `words` each lane block is.
    blocks: &'a [usize],
}

impl<'a> Lanes<'a> {
    /// `words` as `n_lanes` lane blocks, of `shapes` or of none.
    pub(crate) fn new(words: &'a [F64], n_lanes: usize, shapes: &'a [LaneShape]) -> Self {
        assert!(
            n_lanes > 0 && words.len().is_multiple_of(n_lanes),
            "the message is whole lane blocks"
        );
        assert!(shapes.is_empty() || shapes.len() == n_lanes, "a shape for each lane");
        let rows = words.len() / n_lanes;
        Self {
            words,
            n_lanes,
            rows,
            shapes,
            blocks: &[],
        }
    }

    /// The blocks `blocks` of `words`, `rows` words each, of `shapes` or of none.
    pub(crate) fn mapped(words: &'a [F64], rows: usize, blocks: &'a [usize], shapes: &'a [LaneShape]) -> Self {
        assert!(
            !blocks.is_empty() && blocks.iter().all(|&b| (b + 1) * rows <= words.len()),
            "lane blocks of words"
        );
        assert!(
            shapes.is_empty() || shapes.len() == blocks.len(),
            "a shape for each lane"
        );
        Self {
            words,
            n_lanes: blocks.len(),
            rows,
            shapes,
            blocks,
        }
    }

    /// The first word of lane block `b < n_lanes`, whose `rows` words lie inside `words`.
    #[inline]
    pub(super) fn start(&self, b: usize) -> usize {
        self.blocks.get(b).copied().unwrap_or(b) * self.rows
    }
}

/// Where a lane of a lane-major message may be nonzero, which an encode uses to skip transforms of zeros.
///
/// The codeword does not depend on it, as long as the lane has the stated shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaneShape {
    /// Any words.
    Dense,
    /// Every word zero.
    Zero,
    /// Zero except at the rows `r` with `(r - offset) % 2^log_period < len`: a run of `len` rows from `offset` in every
    /// period, which may wrap past its end. `offset < 2^log_period` and `1 <= len <= 2^log_period`.
    Sparse { log_period: u32, offset: usize, len: usize },
}

impl LaneShape {
    /// The shape of a lane of `2^log_rows` rows, with a period of at most `2^log_rows` rows, which allows the same
    /// rows.
    ///
    /// # Panics
    ///
    /// If an offset or a run does not fit its period.
    pub(crate) fn within(self, log_rows: usize) -> Self {
        let Self::Sparse {
            log_period,
            offset,
            len,
        } = self
        else {
            return self;
        };
        assert!(log_period < usize::BITS, "a period of a usize");
        let period = 1usize << log_period;
        assert!(
            offset < period && (1..=period).contains(&len),
            "a run inside its period"
        );
        if log_period as usize <= log_rows {
            return self;
        }
        // The rows from `offset` on, then from the lane's first row those the run reaches past the period's end: a run
        // on the cycle of the lane's rows.
        let (rows, end) = (1usize << log_rows, offset + len);
        let wrapped = end.saturating_sub(period).min(rows);
        let run = if offset < rows {
            Some((offset, (end.min(rows) - offset + wrapped).min(rows)))
        } else {
            (wrapped > 0).then_some((0, wrapped))
        };
        match run {
            None => Self::Zero,
            Some((offset, len)) => Self::Sparse {
                log_period: log_rows as u32,
                offset,
                len,
            },
        }
    }

    /// Whether the shape allows a nonzero word at row `r`.
    pub fn allows(self, r: usize) -> bool {
        match self {
            Self::Dense => true,
            Self::Zero => false,
            Self::Sparse {
                log_period,
                offset,
                len,
            } => r.wrapping_sub(offset) & ((1 << log_period) - 1) < len,
        }
    }

    /// Whether the shape allows a nonzero word at some row of `rows`: the sweeps that read a message skip the blocks
    /// it does not.
    pub(crate) fn allows_range(self, rows: std::ops::Range<usize>) -> bool {
        match self {
            Self::Dense => true,
            Self::Zero => false,
            Self::Sparse {
                log_period,
                offset,
                len,
            } => {
                let period = 1usize << log_period;
                // The range from the run's start, on the cycle of the period: it meets the run `0..len`, or wraps.
                let at = rows.start.wrapping_sub(offset) & (period - 1);
                rows.len() >= period || at < len || at + rows.len() > period
            }
        }
    }

    /// Whether the shape, [`within`](Self::within) the lane, allows a nonzero word at a row `j < rows` with
    /// `j % step` in `lo..lo + width`, where `step` divides `rows`, both powers of two, and `lo + width <= step`.
    pub(super) fn allows_residues(self, lo: usize, width: usize, step: usize, rows: usize) -> bool {
        match self {
            Self::Dense => true,
            Self::Zero => false,
            Self::Sparse {
                log_period,
                offset,
                len,
            } => {
                // The period divides `rows`, so the run's rows mod `m` are the run of `len` from `offset` on the cycle
                // of `m`, both powers of two, and so are the rows `lo..lo + width`: two runs on one cycle.
                debug_assert!(1usize << log_period <= rows);
                let m = step.min(1 << log_period);
                lo.wrapping_sub(offset) & (m - 1) < len.min(m) || offset.wrapping_sub(lo) & (m - 1) < width.min(m)
            }
        }
    }
}

impl<'a> Source<'a> {
    /// The source for the first pass, leaving [`Source::Replicas`] for the passes after it.
    pub(super) fn take(&mut self) -> Self {
        std::mem::replace(self, Source::Replicas)
    }

    /// Log of the rows of the whole domain this encode covers, with layers from `start`.
    ///
    /// A message held apart gives its own length, and any other source the buffer's.
    pub(super) fn log_d(&self, win: &Window, start: usize) -> usize {
        match self {
            Source::Lanes(lanes) => primitives::log2_strict_usize(lanes.rows) + start,
            Source::Rows(msg) => primitives::log2_strict_usize(msg.len() / win.num_ntts()) + start,
            _ => primitives::log2_strict_usize(win.len() / win.num_ntts()),
        }
    }

    /// Transpose a lane-major message into block 0 of the buffer, which then holds it in place.
    pub(super) fn transpose_into(self, win: &mut Window, log_rows: usize) -> Self {
        let Source::Lanes(lanes) = self else { return self };
        let num_ntts = win.num_ntts();
        // SAFETY: the transpose writes message words only.
        let out = &mut unsafe { win.uninit_mut() }[..num_ntts << log_rows];
        transpose_lane_major(out, &lanes, num_ntts, log_rows);
        Source::InPlace
    }

    /// Fill every replica of the buffer, if a pass cannot build them itself.
    ///
    /// - A message that is block 0 of the buffer could be overwritten by a task while others still copy it.
    /// - With no layer left to run, no deep task would write the buffer at all.
    /// - Returns [`Source::Replicas`] when it copied, and the source unchanged otherwise.
    pub(super) fn replicate(self, win: &mut Window, start: usize, has_deep: bool) -> Self {
        let msg_len = win.len() >> start;
        match self {
            Source::InPlace => replicate(win, None, msg_len),
            Source::Rows(m) if !has_deep => replicate(win, Some(m), msg_len),
            other => return other,
        }
        Source::Replicas
    }
}

/// Fill every replica of the buffer with a copy of the message.
///
/// - This is the unfused form of a gathered first pass.
/// - With no `msg`, the message is the buffer's own first replica, which is left as it is.
fn replicate(win: &mut Window, msg: Option<&[F64]>, msg_len: usize) {
    // Copy granularity: small enough to spread a short message over every worker.
    const CHUNK: usize = 1 << 14;
    let replicas = win.len() / msg_len;
    let in_place = msg.is_none();
    let chunks = msg_len.div_ceil(CHUNK);
    let dst = win.base();
    let msg = parallel::SendPtr(msg.map_or(dst.0, |m| m.as_ptr().cast_mut()));
    // Replica index innermost, so one worker copies a chunk into several replicas while it is cached.
    parallel::for_each(chunks * replicas, |t| {
        let (c, replica) = (t / replicas, t % replicas);
        // The message already occupies replica 0.
        if in_place && replica == 0 {
            return;
        }
        let start = c * CHUNK;
        let len = CHUNK.min(msg_len - start);
        // SAFETY:
        // - Only this task writes this range.
        // - The range skips replica 0, so it never overlaps a message stored there.
        unsafe {
            dst.add(replica * msg_len + start)
                .copy_from_nonoverlapping(msg.add(start), len)
        };
    });
}
