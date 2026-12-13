//! Parallel execution of a loop's iterations, as segments whose merged result is the serial run's, row for row and cell
//! for cell.
//!
//! The compiler names each `mul_range` loop whose iterations all run to the self-call (`isa::Loop`): an iteration is
//! one call of the loop's helper, in its own frame among frames reserved before the loop. The run goes serially through
//! iteration 0, predicts every later iteration's start (frame, `next_free`, stream cursors, and the arguments the
//! previous iteration wrote into its frame) as linear in its index from iterations 0 and 1, runs iterations `1..n` as one
//! segment per pool thread, the last up to the loop's return to its caller, and merges them in serial order.
//!
//! A segment owns its iterations' frames and heap at or above [`LOW`] and writes them in place. It reaches every other
//! cell through its overlay, which starts from memory as the dispatch found it, from the predicted arguments, or unwritten
//! for the next segment's first frame. The merge replays each segment against memory in serial order: it checks that the
//! segment ended where the next one was predicted to start, turns the counts it read on overlay cells into serial ones,
//! adds the links its own cells hold to memory's, replays its links and stores on overlay cells through the serial
//! `deref_cell` and `put`, and checks that no cell it saw unwritten had been written before its turn. Once every link is
//! in place, a class of linked cells holds the one value any of its cells was given, in whatever order the links and
//! stores came, so the image is the serial one; a segment gives up where its own decisions could depend on that order (a
//! read of a cell it did not see written, a test of a linked own cell).
//!
//! A segment that gave up, or that did not end where the next was predicted to start, ends the merge before it changes
//! memory: the segments before it are kept, its own cells and those of the segments after it, fresh at the dispatch,
//! are cleared, and the run goes on serially from its first iteration. A merge check that fails once memory has changed
//! (a store or a link that conflicts with another segment's), or own cells that were not fresh, send the whole run back
//! to a serial rerun, which reports any error as the serial run does.

use std::ops::Range;

use isa::Loop;

use super::execute::{
    Cell, ExecError, FastMap as HashMap, Lanes, MAX_STEPS, Machine, Mem, PAGE, PAGE_LOG, Plan, Run, State, Stop, walk,
};
use super::hints::{GPow, MAX_CELLS};
use super::trace::Table;
use crate::keccak::Steps;
use parallel::SendPtr;
use primitives::field::{F64, F128};

/// Cells a range check of a bound up to `2^16` reaches, which no segment owns. It decides how often segments merge,
/// never what a run computes.
const LOW: u32 = 1 << 16;
/// Fewest steps per segment, as iteration 0 takes them: fewer cost more to dispatch and merge than they save. The unit
/// tests' loops are short, so every one of their iterations may be a segment.
const MIN_STEPS: usize = if cfg!(test) { 1 } else { 1 << 16 };

/// An iteration's start, at the loop's entry.
#[derive(Clone, PartialEq, Eq)]
struct Start {
    fp: u32,
    next_free: u32,
    cursors: Vec<usize>,
}

fn start_of(run: &Run<'_>) -> Start {
    Start {
        fp: run.fp,
        next_free: run.next_free,
        cursors: run.streams.iter().map(|s| s.next).collect(),
    }
}

/// The loop at `pc`: every iteration's start, linear in its index from iteration 1's.
struct Prediction {
    pc: u32,
    /// Its iterations.
    n: usize,
    /// Where it returns: the pc and the frame its frames hold, the caller's.
    exit: (u32, u32),
    /// Where its reserved frames end at the latest: the heap as iteration 0 found it.
    heap0: u32,
    /// Iteration 0's frame.
    fp0: u32,
    at1: Start,
    /// The frame's size, the distance between two iterations' frames.
    stride: u32,
    dnf: u32,
    dcur: Vec<usize>,
    /// The frame cells an iteration finds written as it starts, by offset: iteration 1's cell, and the ratio of its word
    /// to iteration 0's.
    args: Vec<(u32, Cell, F64)>,
}

impl Prediction {
    fn start(&self, k: usize) -> Start {
        let j = k - 1;
        Start {
            fp: self.fp0 + k as u32 * self.stride,
            next_free: self.at1.next_free + j as u32 * self.dnf,
            cursors: self
                .at1
                .cursors
                .iter()
                .zip(&self.dcur)
                .map(|(c, d)| c + j * d)
                .collect(),
        }
    }

    /// Iteration `k`'s argument cells.
    fn args(&self, k: usize) -> HashMap<u32, Cell> {
        let fp = self.start(k).fp;
        self.args
            .iter()
            .map(|&(o, cell, ratio)| {
                (
                    fp + o,
                    Cell {
                        word: cell.word.mul_base(ratio.pow((k - 1) as u128)),
                        ..cell
                    },
                )
            })
            .collect()
    }

    /// The cells iterations `a..b` own: their frames and heap, at and above `LOW`.
    fn own(&self, a: usize, b: usize) -> [Range<u32>; 2] {
        let (start, end) = (self.start(a), self.start(b));
        [
            start.fp.max(LOW)..end.fp.max(LOW),
            start.next_free.max(LOW)..end.next_free.max(LOW),
        ]
    }

    /// Iteration `k`'s frame at and above `LOW`, which iteration `k - 1` writes its arguments into: for `k = n`, the
    /// reserved frame the last iteration's untaken self-call writes into, as far as it is reserved.
    fn frame_of(&self, k: usize) -> Range<u32> {
        let fp = self.start(k).fp;
        fp.max(LOW)..(fp + self.stride).min(self.heap0)
    }

    /// Where iteration `k` starts, or the loop returns for `k = n`.
    fn stop(&self, k: usize) -> Stop {
        match k == self.n {
            true => Stop::Frame {
                pc: self.exit.0,
                fp: self.exit.1,
            },
            false => Stop::Frame {
                pc: self.pc,
                fp: self.start(k).fp,
            },
        }
    }
}

/// Whether the cell holds anything a segment's view of it would have to agree with.
fn touched(c: &Cell) -> bool {
    c.state != State::Unwritten || c.count != 0
}

/// The prediction of the loop `l`, of `n` iterations, from iteration 0's start, its frame as it started, and
/// iteration 1's start.
fn predict(
    m: &Mem<'_>,
    l: Loop,
    n: usize,
    exit: (u32, u32),
    at0: &Start,
    frame0: &[Cell],
    at1: Start,
) -> Option<Prediction> {
    let (pc, stride) = (l.entry, l.frame);
    let dnf = at1.next_free.checked_sub(at0.next_free)?;
    let dcur: Vec<usize> = at1
        .cursors
        .iter()
        .zip(&at0.cursors)
        .map(|(b, a)| b.checked_sub(*a))
        .collect::<Option<_>>()?;
    // Iteration 0's arguments are its caller's, a later iteration's the self-call's: the counts are those of frame 1,
    // the words those of frame 1 times a ratio per iteration, which frames 0 and 1 give.
    let mut args = Vec::new();
    for o in 0..stride {
        let (c0, c1) = (frame0[o as usize], m.cell(at1.fp + o));
        if c1.state != State::Written {
            // A range check may have touched a cell below `LOW`; at or above it, only arguments.
            if at1.fp + o < LOW || !touched(&c1) {
                continue;
            }
            return None;
        }
        let ratio = if c0.state != State::Written || c0.word == c1.word {
            F64::ONE
        } else if c0.word.is_zero() {
            return None;
        } else {
            (c1.word * c0.word.inv()).as_base()?
        };
        args.push((o, c1, ratio));
    }
    Some(Prediction {
        pc,
        n,
        exit,
        heap0: at0.next_free,
        fp0: at0.fp,
        at1,
        stride,
        dnf,
        dcur,
        args,
    })
}

/// The iterations of the loop `l` whose iteration 0 runs in frame `fp`: its constant count, or the exponent its stop
/// bound is past its counter's.
fn iterations(m: &mut Mem<'_>, l: Loop, fp: u32) -> Option<usize> {
    if let Some(n) = l.count {
        return Some(n as usize);
    }
    let exponent = |m: &mut Mem<'_>, o: u32| {
        let word = m.cell(fp.checked_add(o)?).word.as_base()?;
        m.g_log(word)
    };
    let (i, stop) = (exponent(m, 2)?, exponent(m, 3)?);
    stop.checked_sub(i).map(|n| n as usize)
}

#[cfg(test)]
thread_local! {
    /// Segments this thread dispatched, and merged.
    pub(super) static SEGMENTS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

/// Run `run` to its end, every loop of the program's that qualifies as segments: `false` if a merge failed once memory
/// had changed and the run has to start over serially. An error is the serial run's own, from a part it ran serially.
pub(super) fn run(
    plan: &Plan<'_>,
    m: &mut Mem<'_>,
    run: &mut Run<'_>,
    step: &mut dyn Steps,
) -> Result<bool, ExecError> {
    // The loops whose segments did not all merge, which a run does not dispatch again: a loop whose iterations differ in
    // one call differs in the next.
    let mut unalike = Vec::new();
    while walk(plan, m, run, step, Stop::Loop)? {
        let (pc, fp0, nf0) = (run.pc, run.fp, run.next_free);
        let l = plan.loop_at(pc).expect("a loop's entry");
        let Some(n) = iterations(m, l, fp0).filter(|&n| n >= 3 && !unalike.contains(&pc)) else {
            continue;
        };
        // Iteration 0's frame as it starts: the arguments its caller wrote, the first two where every iteration returns
        // (`zkdsl_compiler`'s calling convention).
        let frame0: Vec<Cell> = (fp0..fp0 + l.frame).map(|c| m.cell(c)).collect();
        let mut ret = frame0.iter().map(|c| c.word.as_base().and_then(|w| m.g_log(w)));
        let Some((Some(ret_pc), Some(ret_fp))) = ret.next().zip(ret.next()) else {
            continue;
        };
        let (at0, steps0) = (start_of(run), run.steps);
        if !walk(plan, m, run, step, Stop::Frame { pc, fp: fp0 + l.frame })? {
            break;
        }
        let Some(pred) = predict(m, l, n, (ret_pc, ret_fp), &at0, &frame0, start_of(run)) else {
            continue;
        };
        let per_segment = MIN_STEPS.div_ceil((run.steps - steps0).max(1));
        // The segments write their own cells in place and read the shared g-power table, so both have to reach the
        // last iteration's heap before they start. A heap the loop would more than double, sampled from iteration 0
        // alone, iteration 1 confirms first: the table grown to it is work the serial run may never do.
        let reach = u64::from(pred.at1.next_free) + (n - 1) as u64 * u64::from(pred.dnf);
        let mut first = 1;
        if reach > 2 * m.used as u64 {
            if !walk(plan, m, run, step, pred.stop(2))? {
                break;
            }
            // Iteration 2's frame holds its predicted arguments and nothing else, as `predict` checks iteration 1's.
            let args = pred.args(2);
            let other = |c: &u32| !args.contains_key(c) && touched(&m.cell(*c));
            if start_of(run) != pred.start(2)
                || args.iter().any(|(&c, arg)| m.cell(c) != *arg)
                || pred.frame_of(2).any(|c| other(&c))
            {
                unalike.push(pc);
                continue;
            }
            first = 2;
        }
        let segments = ((n - first) / per_segment).min(parallel::num_threads());
        // Only a loop whose frames lie below the heap it started at, reserved before it, so that no segment's heap
        // reaches another's frames.
        let reserved = u64::from(fp0) + n as u64 * u64::from(l.frame) <= u64::from(nf0);
        // Nothing touched the heap past the first segment's start: the segments' heap is fresh.
        let fresh = m.used <= run.next_free as usize;
        if segments < 2 || !reserved || !fresh || reach >= u64::from(MAX_CELLS) {
            continue;
        }
        // Iterations `first..n`, the last segment's up to the loop's return.
        let bounds: Vec<usize> = (0..=segments).map(|c| first + c * (n - first) / segments).collect();
        if !unseen_is_empty(m, &pred, &bounds) {
            continue;
        }
        m.reserve(reach as usize);
        m.g.grow_to(reach as usize);
        match dispatch(plan, m, run, step, &pred, &bounds) {
            None => return Ok(false),
            Some(merged) if merged < segments => unalike.push(pc),
            Some(_) => {}
        }
    }
    Ok(true)
}

/// Whether memory holds nothing in a later segment's first frame, which the segment before it takes as unwritten and
/// its own predicted arguments overwrite. The segments' other own cells are fresh by the dispatch's checks.
fn unseen_is_empty(m: &Mem<'_>, pred: &Prediction, bounds: &[usize]) -> bool {
    bounds[1..bounds.len() - 1]
        .iter()
        .all(|&b| pred.frame_of(b).all(|c| !touched(&m.cell(c))))
}

/// Cell `c` among memory's `pages`, if its page exists. The segments share the pages: each writes only its own cells,
/// and reads only cells no segment writes.
#[inline(always)]
fn cell_ptr(pages: &[SendPtr<Cell>], c: u32) -> Option<*mut Cell> {
    let c = c as usize;
    pages.get(c >> PAGE_LOG).map(|p| p.0.wrapping_add(c & (PAGE - 1)))
}

type Out<'a, 'w> = (Run<'w>, Segment<'a>, Vec<Lanes>);

/// Run iterations `bounds[0]..bounds[last]` as segments from `run`, which is at the first's start, and merge them in
/// order up to the first that gave up or did not end where the next was predicted to start, the run then at that one's
/// start: how many merged, or `None` if the run has to start over serially.
fn dispatch(
    plan: &Plan<'_>,
    m: &mut Mem<'_>,
    run: &mut Run<'_>,
    step: &mut dyn Steps,
    pred: &Prediction,
    bounds: &[usize],
) -> Option<usize> {
    let segments = bounds.len() - 1;
    debug_assert!(
        start_of(run) == pred.start(bounds[0]),
        "the first segment starts where the run is"
    );
    // Where the segments' own cells begin: below it, every cell is as the dispatch found it.
    let par_lo = pred
        .own(bounds[0], bounds[segments])
        .into_iter()
        .filter(|r| !r.is_empty())
        .map(|r| r.start)
        .min();
    let pages = m.page_ptrs();
    // The segments share the table, which the merge does not use.
    let g = std::mem::replace(&mut m.g, GPow::new(0));
    // Each segment and whether it ran to its end, or `Err` if its frames past the first were not fresh, which only a
    // program that writes another iteration's frame makes: what the serial run would find there is lost once a segment
    // writes it.
    let outs: Vec<Result<(Out, bool), ()>> = crate::stage!("Run segments", || {
        parallel::map_collect(segments, |c| {
            let (a, b) = (bounds[c], bounds[c + 1]);
            let start = pred.start(a);
            let inner = (start.fp + pred.stride).max(LOW)..pred.start(b).fp.max(LOW);
            // SAFETY: the cells are this segment's own, in reserved pages, which no other segment writes.
            let cell = |c: u32| unsafe { &*cell_ptr(&pages, c).expect("a reserved page") };
            if inner.into_iter().any(|c| touched(cell(c))) {
                return Err(());
            }
            let mut seeds = pred.args(a);
            // The arguments in the segment's own first frame go in place, where the first segment's are already.
            seeds.retain(|&cell, seed| {
                if cell >= LOW && c != 0 {
                    // SAFETY: the cell is this segment's own, in a reserved page.
                    unsafe { *cell_ptr(&pages, cell).expect("a reserved page") = *seed };
                }
                cell < LOW
            });
            let mut seg = Segment {
                pages: &pages,
                own: pred.own(a, b),
                next: pred.frame_of(b),
                par_lo: par_lo.unwrap_or(u32::MAX),
                seeds,
                overlay: HashMap::default(),
                links: HashMap::default(),
                events: Vec::new(),
                fixups: Vec::new(),
                pending: Vec::new(),
                nbump: 0,
                used: 0,
                counts: 0,
                abandoned: false,
                g: &g,
                cache: HashMap::default(),
            };
            let streams = run
                .streams
                .iter()
                .zip(&start.cursors)
                .map(|(s, &next)| {
                    let mut s = s.clone();
                    s.next = next;
                    s
                })
                .collect();
            let mut r = Run::new(pred.pc, start.fp, start.next_free, streams, run.bytecode_count.len());
            let mut lanes = Vec::new();
            let walked = walk(plan, &mut seg, &mut r, &mut |l: &Lanes| lanes.push(*l), pred.stop(b));
            let ended = matches!(walked, Ok(true)) && !seg.abandoned;
            Ok(((r, seg, lanes), ended))
        })
    });
    let merged = crate::stage!("Merge segments", || {
        let mut outs: Vec<(Out, bool)> = outs.into_iter().collect::<Result<_, _>>().ok()?;
        let mut merged = 0;
        while merged < segments && outs[merged].1 {
            let ((r, seg, _), _) = &mut outs[merged];
            match merge(m, run, r, seg, pred, bounds[merged + 1], merged + 1 == segments) {
                Merge::Merged => merged += 1,
                Merge::Mispredicted => break,
                Merge::Conflict => return None,
            }
        }
        if merged < segments {
            // The segments not merged wrote their own cells, fresh at the dispatch, in place: up to the highest cell
            // each touched, and its first frame, where the dispatch put its predicted arguments. The first one's
            // arguments are what the iteration before wrote, which the merge checked or the serial run wrote.
            for (c, ((_, seg, _), _)) in outs.iter().enumerate().skip(merged) {
                let touched = (seg.used as u32).max(pred.frame_of(bounds[c]).end);
                for cells in pred.own(bounds[c], bounds[c + 1]) {
                    m.reset(cells.start..cells.end.min(touched).max(cells.start), Cell::UNWRITTEN);
                }
            }
            for (cell, arg) in pred.args(bounds[merged]).into_iter().filter(|&(cell, _)| cell >= LOW) {
                m.reset(cell..cell + 1, arg);
            }
        }
        let mut outs: Vec<Out> = outs.into_iter().take(merged).map(|(out, _)| out).collect();
        finish(run, &mut outs, step);
        #[cfg(test)]
        SEGMENTS.with(|s| s.set((s.get().0 + segments, s.get().1 + merged)));
        Some(merged)
    });
    m.g = g;
    merged
}

/// How a segment's merge ended.
enum Merge {
    Merged,
    /// It did not end where the next segment was predicted to start, or its view of memory was not memory's: memory has
    /// not changed.
    Mispredicted,
    /// A store or a link conflicted once memory had changed.
    Conflict,
}

/// Merge segment `seg`, which ran `r` up to iteration `b`, into `m` and `run`, but for its rows and Keccak steps
/// ([`finish`]). Every check that can fail before memory changes comes first.
fn merge(
    m: &mut Mem<'_>,
    run: &mut Run<'_>,
    r: &Run<'_>,
    seg: &mut Segment<'_>,
    pred: &Prediction,
    b: usize,
    last: bool,
) -> Merge {
    // The last segment merged ends the merge where it ended; the serial run goes on from there.
    let end = if last { start_of(r) } else { pred.start(b) };
    // A step limit the serial run would have reached inside the segments.
    if run.steps + r.steps > MAX_STEPS
        || start_of(r) != end
        || seg.seeds.iter().any(|(&cell, seed)| m.cell(cell) != *seed)
    {
        return Merge::Mispredicted;
    }
    // The next segment's first frame at and above `LOW` is that segment's own, already in memory: what this one wrote
    // there has to be the arguments it assumed.
    let held = if last { 0..0 } else { seg.next.clone() };
    if !last {
        let next = pred.args(b);
        let cell = |c: Option<&Cell>| c.copied().unwrap_or(Cell::UNWRITTEN);
        if held
            .clone()
            .any(|c| cell(seg.overlay.get(&c).map(|o| &o.cell)) != cell(next.get(&c)))
        {
            return Merge::Mispredicted;
        }
    }
    let skip = |c: u32| held.contains(&c);
    for (&cell, o) in &mut seg.overlay {
        if !skip(cell) {
            let Some(delta) = m.cell(cell).count.checked_sub(o.init) else {
                return Merge::Mispredicted;
            };
            o.delta = delta;
        }
    }
    run.steps += r.steps;
    // Its own cells and their links go in before its events: an event reads an own cell as written, and a value it
    // stores into one spreads through them, as serially.
    if seg.used > m.used {
        m.ensure(seg.used - 1);
    }
    for (k, v) in std::mem::take(&mut seg.links) {
        if seg.own(k) {
            m.links.entry(k).or_default().extend(v);
        }
    }
    for e in &seg.events {
        let ok = match *e {
            Event::Put(c, v) => skip(c) || m.put(c, v).is_ok(),
            // A link into the next segment's first frame (a loop argument stored through the next frame's pointer):
            // that cell already holds the argument predicted for it, which this segment was checked to agree with,
            // so serially both ends end up written with one word.
            Event::Link(a2, a3) => match (skip(a2), skip(a3)) {
                (false, false) => m.deref_cell(a2, a3).is_ok(),
                (true, true) => false,
                _ => m.is_written(a2) && m.is_written(a3) && m.cell(a2).word == m.cell(a3).word,
            },
            Event::Unwritten(c) => skip(c) || !m.is_written(c),
        };
        if !ok {
            return Merge::Conflict;
        }
    }
    for (&cell, o) in &seg.overlay {
        // An instruction's access, which covers the cell as the serial run's would.
        if o.cell.count != o.init && !skip(cell) {
            m.at(cell).count = o.cell.count + o.delta;
            m.counts = m.counts.max(o.cell.count + o.delta);
        }
    }
    m.counts = m.counts.max(seg.counts);
    (run.fp, run.next_free) = (end.fp, end.next_free);
    for (s, &next) in run.streams.iter_mut().zip(&end.cursors) {
        s.next = next;
    }
    run.pc = r.pc;
    Merge::Merged
}

/// Append the merged segments' rows to the run's in serial order, their counts made serial, and hand their Keccak
/// steps on.
fn finish(run: &mut Run<'_>, outs: &mut [Out], step: &mut dyn Steps) {
    parallel::for_each_mut(outs, |_, (r, seg, _)| {
        for f in &seg.fixups {
            *r.rows.count(f.table, f.row as usize, f.field as usize) += seg.overlay[&f.cell].delta;
        }
    });
    // Each segment's per-pc counts become the serial counts before it, its rows' offsets.
    const PCS: usize = 1 << 12;
    let counts: Vec<_> = outs
        .iter_mut()
        .map(|o| SendPtr(o.0.bytecode_count.as_mut_ptr()))
        .collect();
    parallel::chunks_mut(&mut run.bytecode_count, PCS, |i, total| {
        for (j, total) in total.iter_mut().enumerate() {
            for c in &counts {
                // SAFETY: pc `i * PCS + j` is in every segment's counts, and this task's alone.
                let c = unsafe { &mut *c.add(i * PCS + j) };
                (*c, *total) = (*total, *total + *c);
            }
        }
    });
    step.steps(&outs.iter().map(|o| o.2.as_slice()).collect::<Vec<_>>());
    let parts: Vec<_> = outs
        .iter()
        .map(|o| (&o.0.rows, o.0.bytecode_count.as_slice()))
        .collect();
    run.rows.append(&parts);
}

/// An overlay cell, the count it started from, and what that count was short of the serial one, set by the merge.
struct Over {
    cell: Cell,
    init: u32,
    delta: u32,
}

/// What a segment did to an overlay cell that the merge replays, in the segment's order.
enum Event {
    /// A store wrote it.
    Put(u32, F128),
    /// A `DEREF` equated these two cells, one an overlay cell.
    Link(u32, u32),
    /// A hint or an instruction found it unwritten.
    Unwritten(u32),
}

/// A count a row read on an overlay cell: the row, the count's place among those it read, and the cell.
struct Fixup {
    table: Table,
    row: u32,
    field: u8,
    cell: u32,
}

/// A segment's machine: its own cells in place, every other one in its overlay.
struct Segment<'a> {
    pages: &'a [SendPtr<Cell>],
    /// Its frames and heap, at and above `LOW`.
    own: [Range<u32>; 2],
    /// The next segment's first frame at and above `LOW`, which that segment writes.
    next: Range<u32>,
    /// Where the segments' own cells begin.
    par_lo: u32,
    /// Its predicted arguments below `LOW`.
    seeds: HashMap<u32, Cell>,
    overlay: HashMap<u32, Over>,
    links: HashMap<u32, Vec<u32>>,
    events: Vec<Event>,
    fixups: Vec<Fixup>,
    /// The overlay counts the current row read, by their place in it.
    pending: Vec<(u8, u32)>,
    nbump: u8,
    used: usize,
    /// One past the highest count on an own cell.
    counts: u32,
    abandoned: bool,
    g: &'a GPow,
    /// Exponents this segment announced or resolved, which the shared table does not index.
    cache: HashMap<u64, u32>,
}

impl Segment<'_> {
    #[inline(always)]
    fn own(&self, c: u32) -> bool {
        self.own[0].contains(&c) || self.own[1].contains(&c)
    }

    #[inline(always)]
    fn slot(&mut self, c: u32) -> &mut Cell {
        if self.own(c) {
            // SAFETY: an own cell, in a reserved page, which no other segment reads or writes.
            unsafe { &mut *cell_ptr(self.pages, c).expect("a reserved page") }
        } else {
            self.over(c)
        }
    }

    fn over(&mut self, c: u32) -> &mut Cell {
        let next = self.next.contains(&c);
        // Another segment's cell, or past every segment's.
        let foreign = !next && c >= LOW && c >= self.par_lo;
        self.abandoned |= foreign;
        let (seeds, pages) = (&self.seeds, self.pages);
        &mut self
            .overlay
            .entry(c)
            .or_insert_with(|| {
                let cell = match seeds.get(&c) {
                    Some(seed) => *seed,
                    None if next || foreign => Cell::UNWRITTEN,
                    // SAFETY: below `par_lo` or `LOW` and in no segment's frame: no segment writes it.
                    None => cell_ptr(pages, c).map_or(Cell::UNWRITTEN, |p| unsafe { *p }),
                };
                Over {
                    cell,
                    init: cell.count,
                    delta: 0,
                }
            })
            .cell
    }

    /// A hint or an instruction decides on cell `c`'s state.
    #[inline(always)]
    fn observe(&mut self, c: u32) -> Cell {
        let own = self.own(c);
        let cell = *self.slot(c);
        match (cell.state, own) {
            (State::Written, _) | (State::Unwritten, true) => {}
            // Whether the serial run would find a value here depends on other iterations.
            (State::Linked, true) => self.abandoned = true,
            (_, false) => self.events.push(Event::Unwritten(c)),
        }
        cell
    }

    /// `put` on one cell; whether it was linked.
    #[inline(always)]
    fn store(&mut self, cell: u32, v: F128) -> bool {
        let own = self.own(cell);
        let c = self.slot(cell);
        let s = c.state;
        if s == State::Written && c.word != v {
            // A conflict, which the serial rerun reports.
            self.abandoned = true;
            return false;
        }
        c.word = v;
        c.state = State::Written;
        if !own && s != State::Written {
            self.events.push(Event::Put(cell, v));
        }
        s == State::Linked
    }

    #[cold]
    fn spread(&mut self, cell: u32, v: F128) {
        let mut todo = vec![cell];
        while let Some(c) = todo.pop() {
            for p in self.links.remove(&c).unwrap_or_default() {
                if self.store(p, v) {
                    todo.push(p);
                }
            }
        }
    }

    fn link(&mut self, a: u32, b: u32) {
        for (x, y) in [(a, b), (b, a)] {
            self.ensure(x as usize);
            let c = self.slot(x);
            if c.state == State::Unwritten {
                c.state = State::Linked;
            }
            self.links.entry(x).or_default().push(y);
        }
    }
}

impl Machine for Segment<'_> {
    #[inline(always)]
    fn ensure(&mut self, idx: usize) {
        self.used = self.used.max(idx + 1);
    }
    #[inline(always)]
    fn written(&mut self, cell: u32) -> bool {
        self.observe(cell).state == State::Written
    }
    #[inline(always)]
    fn get(&mut self, cell: u32) -> F128 {
        self.observe(cell).word
    }
    #[inline(always)]
    fn read(&mut self, cell: u32) -> (F128, u32) {
        self.ensure(cell as usize);
        let c = *self.slot(cell);
        // An unconstrained read, which every proof refuses: the serial rerun reports it.
        self.abandoned |= c.state != State::Written;
        (c.word, self.bump(cell))
    }
    #[inline(always)]
    fn put(&mut self, cell: u32, v: F128) -> Result<(), ExecError> {
        self.ensure(cell as usize);
        if self.store(cell, v) {
            self.spread(cell, v);
        }
        Ok(())
    }
    #[inline(always)]
    fn bump(&mut self, cell: u32) -> u32 {
        self.ensure(cell as usize);
        let own = self.own(cell);
        let c = self.slot(cell);
        let count = c.count;
        c.count = count + 1;
        if own {
            self.counts = self.counts.max(count + 1);
        } else {
            self.pending.push((self.nbump, cell));
        }
        self.nbump += 1;
        count
    }
    #[inline(always)]
    fn deref_cell(&mut self, a2: u32, a3: u32) -> Result<(), ExecError> {
        if !self.own(a2) || !self.own(a3) {
            self.events.push(Event::Link(a2, a3));
        }
        let (c2, c3) = (*self.slot(a2), *self.slot(a3));
        if c2.state == State::Written {
            self.put(a3, c2.word)
        } else if c3.state == State::Written {
            self.put(a2, c3.word)
        } else {
            self.link(a2, a3);
            Ok(())
        }
    }
    #[inline(always)]
    fn row(&mut self, table: Table, row: usize) {
        for (field, cell) in self.pending.drain(..) {
            self.fixups.push(Fixup {
                table,
                row: row as u32,
                field,
                cell,
            });
        }
        self.nbump = 0;
    }
    #[inline(always)]
    fn abandoned(&self) -> bool {
        self.abandoned
    }
    fn g_note(&mut self, k: usize) {
        if self.g.covers(k) {
            self.cache.insert(self.g.pow(k).0, k as u32);
        } else {
            self.abandoned = true;
        }
    }
    #[inline(always)]
    fn g_grow(&mut self, upto: usize) {
        self.abandoned |= !self.g.covers(upto);
    }
    #[inline(always)]
    fn g_pow(&mut self, k: usize) -> F64 {
        if self.g.covers(k) {
            self.g.pow(k)
        } else {
            self.abandoned = true;
            F64::ONE
        }
    }
    #[inline(always)]
    fn g_log_below(&mut self, x: F64, bound: usize) -> Option<u32> {
        // The exponent is the discrete log whichever table finds it, so it is the serial run's.
        let k = match self.g.lookup(x).or_else(|| self.cache.get(&x.0).copied()) {
            Some(k) => k,
            None => {
                let k = self.g.find(x, bound)?;
                self.cache.insert(x.0, k);
                k
            }
        };
        ((k as usize) < bound).then_some(k)
    }
}

#[cfg(test)]
mod tests;
