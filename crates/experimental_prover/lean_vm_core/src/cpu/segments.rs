//! Parallel execution of a loop's iterations, as segments whose merged result is the serial run's, row for row and cell
//! for cell.
//!
//! The compiler names each `mul_range` loop whose iterations all run to the self-call (`isa::Loop`): an iteration is
//! one call of the loop's helper, in its own frame among frames reserved before the loop, whose every word is iteration
//! 0's times a ratio per iteration. An iteration's start is then exact once the ones before it are known: its frame a
//! stride past the last, its heap and stream cursors past what each one before used. What an iteration uses is its
//! class's: its counts of the streams of the witness's split (`isa::Split`), when the split is the loop's, or else the
//! one class every iteration is in. A class's use is learned from one iteration of it run alone and kept for every
//! later run of the program ([`run`]). The run dispatches the iterations whose starts are known as one segment per pool
//! thread, the last up to the next iteration or the loop's return, and merges them in serial order.
//!
//! A segment owns its iterations' frames and heap at or above [`LOW`] and writes them in place. It reaches every other
//! cell through its overlay, which starts from memory as the dispatch found it, from its arguments, or unwritten for
//! the next segment's first frame. The merge replays each segment against memory in serial order: it checks that the
//! segment ended where the next one starts, turns the counts it read on overlay cells into serial ones, adds the links
//! its own cells hold to memory's, replays its links and stores on overlay cells through the serial `deref_cell` and
//! `put`, and checks that no cell it saw unwritten had been written before its turn. Once every link is in place, a
//! class of linked cells holds the one value any of its cells was given, in whatever order the links and stores came,
//! so the image is the serial one; a segment gives up where its own decisions could depend on that order (a read of a
//! cell it did not see written, a test of a linked own cell).
//!
//! A segment that gave up, or that did not end where the next one starts, ends the merge before it changes memory: the
//! segments before it are kept, its own cells and those of the segments after it, fresh at the dispatch, are cleared,
//! and the run goes on serially from its first iteration. A merge check that fails once memory has changed (a store or
//! a link that conflicts with another segment's), or own cells that were not fresh, send the whole run back to a serial
//! rerun, which reports any error as the serial run does.

use std::ops::Range;
#[cfg(not(test))]
use std::sync::Mutex;

use isa::{Loop, Split};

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
/// Fewest steps per segment: fewer cost more to dispatch and merge than they save. The unit tests' loops are short, so
/// every one of their iterations may be a segment.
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

/// What an iteration uses: heap cells, entries of each stream, steps.
#[derive(Clone)]
struct Use {
    heap: u32,
    cursors: Vec<usize>,
    steps: usize,
}

impl Start {
    /// Where the iteration after one that starts here and uses `u` starts.
    fn after(&self, u: &Use, stride: u32) -> Start {
        Start {
            fp: self.fp.saturating_add(stride),
            next_free: self.next_free.saturating_add(u.heap),
            cursors: self.cursors.iter().zip(&u.cursors).map(|(c, d)| c + d).collect(),
        }
    }
}

/// What a run learns of a loop, for every later run of its program: whether the witness's split is the loop's, the
/// cells an iteration's frame starts with, and what an iteration of each class uses.
#[derive(Clone)]
struct Known {
    /// Whether the split is this loop's: its iteration 0 popped what the split's first iteration does.
    split: bool,
    /// The cells an iteration's frame holds as it starts, by offset, as the self-call before it leaves them, each with
    /// the ratio of its word to the one before's, or none for a word iteration 0's frame does not have.
    frame: Vec<(u32, Cell, Option<F64>)>,
    /// What an iteration uses, by its class: its counts of the split's streams, or one class if unsplit.
    uses: Vec<(Vec<usize>, Use)>,
}

impl Known {
    fn use_of(&self, class: &[usize]) -> Option<&Use> {
        self.uses.iter().find(|(c, _)| c == class).map(|(_, u)| u)
    }
}

type Learned = Vec<(([u8; 32], u32), Known)>;

/// What runs learned of each loop, by its program's Fiat-Shamir IV and its entry: an iteration of a class uses as much
/// in every run, so only the first run of a program runs one of each class alone.
#[cfg(not(test))]
static KNOWN: Mutex<Learned> = Mutex::new(Vec::new());

#[cfg(test)]
thread_local! {
    /// [`KNOWN`] per thread, so that the unit tests, which run at once, learn alone.
    static KNOWN: std::cell::RefCell<Learned> = const { std::cell::RefCell::new(Vec::new()) };
}

fn with_known<R>(f: impl FnOnce(&mut Learned) -> R) -> R {
    #[cfg(not(test))]
    return f(&mut KNOWN.lock().unwrap_or_else(std::sync::PoisonError::into_inner));
    #[cfg(test)]
    return KNOWN.with(|known| f(&mut known.borrow_mut()));
}

fn known(key: ([u8; 32], u32)) -> Option<Known> {
    with_known(|all| all.iter().find(|(k, _)| *k == key).map(|(_, known)| known.clone()))
}

/// Records `known` of a loop, or with `None` forgets it.
fn remember(key: ([u8; 32], u32), known: Option<Known>) {
    with_known(|all| {
        all.retain(|(k, _)| *k != key);
        all.extend(known.map(|known| (key, known)));
    });
}

/// Forgets what this thread's runs learned, so that the next run starts as a program's first.
#[cfg(test)]
pub(super) fn forget() {
    with_known(Vec::clear);
}

/// Iterations of the loop at `pc`, each one's start exact: from the run's state at iteration `first`, the frames'
/// stride and what each iteration before it uses.
struct Schedule<'k> {
    pc: u32,
    /// Its iterations.
    n: usize,
    /// Where it returns: the pc and the frame its frames hold, the caller's.
    exit: (u32, u32),
    /// Where its reserved frames end at the latest: the heap as iteration 0 found it.
    heap0: u32,
    /// The frame's size, the distance between two iterations' frames.
    stride: u32,
    /// Iteration 0's frame as it started.
    frame0: &'k [Cell],
    /// The cells a later iteration's frame starts with ([`Known::frame`]).
    frame: &'k [(u32, Cell, Option<F64>)],
    first: usize,
    /// The starts of iterations `first..`, as far as they are known.
    starts: Vec<Start>,
}

impl Schedule<'_> {
    fn start(&self, k: usize) -> Start {
        self.starts[k - self.first].clone()
    }

    /// Iteration `k`'s argument cells, for `k > 0`: each word iteration 0's times its ratio `k` times.
    fn args(&self, k: usize) -> HashMap<u32, Cell> {
        let fp = self.start(k).fp;
        self.frame
            .iter()
            .map(|&(o, cell, ratio)| {
                let word = match ratio {
                    Some(r) => self.frame0[o as usize].word.mul_base(r.pow(k as u128)),
                    None => cell.word,
                };
                (fp + o, Cell { word, ..cell })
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
        stop(self.pc, self.n, self.exit, self.start(k).fp, k)
    }
}

/// Where iteration `k` of the loop at `pc` starts, in frame `fp`, or the loop of `n` iterations returns for `k = n`.
fn stop(pc: u32, n: usize, exit: (u32, u32), fp: u32, k: usize) -> Stop {
    let (pc, fp) = if k == n { exit } else { (pc, fp) };
    Stop::Frame { pc, fp }
}

/// Whether the cell holds anything a segment's view of it would have to agree with.
fn touched(c: &Cell) -> bool {
    c.state != State::Unwritten || c.count != 0
}

/// What iteration 0 of the loop `l`, from `at0` to `at1` in `steps`, shows of every iteration: the cells its successor's
/// frame starts with, and the ratio of each word to its own (a counter's `g`, a frame's address's `g` to the stride, an
/// argument passed on's 1), whether it popped what `split`'s first iteration does, and what its class uses.
fn learn(
    m: &Mem<'_>,
    l: Loop,
    frame0: &[Cell],
    at0: &Start,
    at1: &Start,
    steps: usize,
    split: &[Vec<usize>],
) -> Option<Known> {
    let mut frame = Vec::new();
    for o in 0..l.frame {
        let (c0, c1) = (frame0[o as usize], m.cell(at1.fp + o));
        if c1.state != State::Written {
            // A range check may have touched a cell below `LOW`; at or above it, only arguments.
            if at1.fp + o < LOW || !touched(&c1) {
                continue;
            }
            return None;
        }
        let ratio = if c0.state != State::Written {
            None
        } else if c0.word == c1.word {
            Some(F64::ONE)
        } else if c0.word.is_zero() {
            return None;
        } else {
            Some((c1.word * c0.word.inv()).as_base()?)
        };
        frame.push((o, c1, ratio));
    }
    let u = used(at0, at1, steps)?;
    let bound = split
        .first()
        .is_some_and(|first| !first.is_empty() && popped(&u, first));
    let class = if bound { split[0].clone() } else { Vec::new() };
    Some(Known {
        split: bound,
        frame,
        uses: vec![(class, u)],
    })
}

/// What an iteration from `a` to `b` in `steps` used.
fn used(a: &Start, b: &Start, steps: usize) -> Option<Use> {
    Some(Use {
        heap: b.next_free.checked_sub(a.next_free)?,
        cursors: (b.cursors.iter().zip(&a.cursors))
            .map(|(b, a)| b.checked_sub(*a))
            .collect::<Option<_>>()?,
        steps,
    })
}

/// Whether `u` popped of each stream what a split's `counts` say, or `counts` are none.
fn popped(u: &Use, counts: &[usize]) -> bool {
    counts.is_empty() || u.cursors == counts
}

/// The exponent of the g-power cell `c` holds.
fn exponent(m: &mut Mem<'_>, c: u32) -> Option<u32> {
    let word = m.cell(c).word.as_base()?;
    m.g_log(word)
}

/// The iterations of the loop `l` whose iteration 0 runs in frame `fp`: its constant count, or the exponent its stop
/// bound is past its counter's.
fn iterations(m: &mut Mem<'_>, l: Loop, fp: u32) -> Option<usize> {
    let n = match l.count {
        Some(n) => n,
        None => exponent(m, fp + 3)?.checked_sub(exponent(m, fp + 2)?)?,
    };
    Some(n as usize)
}

thread_local! {
    /// Segments this thread dispatched, and merged.
    pub(super) static SEGMENTS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

/// Run `run` to its end, every loop of the program's that qualifies as segments: `false` if a merge failed once memory
/// had changed and the run has to start over serially. An error is the serial run's own, from a part it ran serially.
///
/// A loop's iterations start where the ones before them end: their frames a stride apart, their heap and stream cursors
/// past what each iteration before used. What an iteration uses depends on its class, its counts of `split`'s streams
/// when `split` is the loop's: each class's use is known once one iteration of it ran, alone, and stays known for
/// every later run of the program ([`KNOWN`]). So a run dispatches every iteration whose start is known, runs alone the
/// first of an unknown class, and dispatches the rest.
pub(super) fn run(
    plan: &Plan<'_>,
    m: &mut Mem<'_>,
    run: &mut Run<'_>,
    step: &mut dyn Steps,
    split: &Split,
) -> Result<bool, ExecError> {
    let iv = plan.program().bytecode().fiat_shamir_iv();
    // The split's counts, by the run's streams.
    let split: Vec<Vec<usize>> = split
        .iter()
        .map(|iteration| {
            let count = |s: &str| iteration.iter().filter(|(n, _)| n == s).map(|(_, c)| c).sum();
            run.streams.iter().map(|s| count(s.name())).collect()
        })
        .collect();
    // The loops whose segments did not all merge, which a run does not dispatch again.
    let mut unalike = Vec::new();
    'loops: while walk(plan, m, run, step, Stop::Loop)? {
        let (pc, fp0, nf0) = (run.pc, run.fp, run.next_free);
        let l = plan.loop_at(pc).expect("a loop's entry");
        let Some(n) = iterations(m, l, fp0).filter(|&n| n >= 2 && !unalike.contains(&pc)) else {
            continue;
        };
        // Only a loop whose frames lie below the heap it started at, reserved before it, so that no segment's heap
        // reaches another's frames.
        if u64::from(fp0) + n as u64 * u64::from(l.frame) > u64::from(nf0) {
            continue;
        }
        // Iteration 0's frame as it starts: the arguments its caller wrote, the first two where every iteration returns
        // (`isa::Loop`).
        let frame0: Vec<Cell> = (fp0..fp0 + l.frame).map(|c| m.cell(c)).collect();
        let (Some(ret_pc), Some(ret_fp)) = (exponent(m, fp0), exponent(m, fp0 + 1)) else {
            continue;
        };
        let exit = (ret_pc, ret_fp);
        let key = (iv, pc);
        let mut k = 0;
        let mut known = match known(key) {
            Some(known) => known,
            None => {
                // Iteration 0 alone, which shows what every iteration's frame starts with.
                let (at0, steps0) = (start_of(run), run.steps);
                if !walk(plan, m, run, step, stop(pc, n, exit, fp0 + l.frame, 1))? {
                    break;
                }
                let Some(known) = learn(m, l, &frame0, &at0, &start_of(run), run.steps - steps0, &split) else {
                    unalike.push(pc);
                    continue;
                };
                k = 1;
                known
            }
        };
        if known.split && split.len() != n {
            continue;
        }
        let bound = known.split;
        let class = |i: usize| if bound { split[i].clone() } else { Vec::new() };
        // The classes this run saw an iteration of, and how many: an unsplit loop's one class, seen once, is a guess.
        let mut seen: Vec<(Vec<usize>, usize)> = known.uses.iter().map(|(c, _)| (c.clone(), 2)).collect();
        if k == 1 {
            seen[0].1 = 1;
        }
        while k < n {
            // The iterations from `k` whose starts are known: each one's class used, but maybe the last's.
            let mut starts = vec![start_of(run)];
            let mut steps = 0;
            while k + starts.len() <= n {
                let Some(u) = known.use_of(&class(k + starts.len() - 1)) else {
                    break;
                };
                steps += u.steps;
                starts.push(starts.last().expect("a start").after(u, l.frame));
            }
            let e = k + starts.len() - 1;
            let segments = (e - k).min(steps / MIN_STEPS).min(parallel::num_threads());
            let reach = starts.last().expect("a start").next_free;
            // A heap a guess would more than double, one more iteration of the class confirms first: the table grown to
            // it is work the serial run may never do.
            let guess = !bound && seen.iter().any(|(_, times)| *times < 2) && reach as usize > 2 * m.used;
            // Nothing touched the heap past the first segment's start: the segments' heap is fresh.
            let fresh = m.used <= run.next_free as usize;
            if segments >= 2 && !guess && fresh && reach < MAX_CELLS {
                let sched = Schedule {
                    pc,
                    n,
                    exit,
                    heap0: nf0,
                    stride: l.frame,
                    frame0: &frame0,
                    frame: &known.frame,
                    first: k,
                    starts,
                };
                let bounds: Vec<usize> = (0..=segments).map(|c| k + c * (e - k) / segments).collect();
                m.reserve(reach as usize);
                m.g.grow_to(reach as usize);
                let end = sched.start(e);
                let merged = dispatch(plan, m, run, step, &sched, &bounds);
                // The last segment merges where it ended; ending elsewhere than where iteration `e` starts shows too
                // that what the run knew of the loop was wrong.
                let at = start_of(run);
                match merged {
                    None => return Ok(false),
                    Some(merged) if merged < segments || (at.next_free, at.cursors) != (end.next_free, end.cursors) => {
                        // The rest runs serially, and the next run learns the loop again.
                        remember(key, None);
                        unalike.push(pc);
                        continue 'loops;
                    }
                    Some(_) => k = e,
                }
            } else if e > k && !guess {
                // Too short to dispatch, or a heap no segment can own: the rest runs serially.
                if !walk(plan, m, run, step, stop(pc, n, exit, 0, n))? {
                    break 'loops;
                }
                k = n;
            } else {
                // Iteration `k` alone, the first of its class or one confirming a guess, which shows what its class uses.
                let (at, steps0) = (start_of(run), run.steps);
                if !walk(plan, m, run, step, stop(pc, n, exit, at.fp + l.frame, k + 1))? {
                    break 'loops;
                }
                let class = class(k);
                let u = used(&at, &start_of(run), run.steps - steps0).filter(|u| popped(u, &class));
                let agrees = match (&u, known.use_of(&class)) {
                    (Some(u), Some(was)) => u.heap == was.heap && u.cursors == was.cursors,
                    (Some(_), None) => true,
                    (None, _) => false,
                };
                if !agrees {
                    remember(key, None);
                    unalike.push(pc);
                    continue 'loops;
                }
                match seen.iter_mut().find(|(c, _)| *c == class) {
                    Some((_, times)) => *times += 1,
                    None => {
                        seen.push((class.clone(), 1));
                        known.uses.push((class, u.expect("agreed")));
                    }
                }
                k += 1;
            }
        }
        remember(key, Some(known));
    }
    Ok(true)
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
/// order up to the first that gave up or did not end where the next starts, the run then at that one's start: how many
/// merged, or `None` if the run has to start over serially.
fn dispatch(
    plan: &Plan<'_>,
    m: &mut Mem<'_>,
    run: &mut Run<'_>,
    step: &mut dyn Steps,
    sched: &Schedule<'_>,
    bounds: &[usize],
) -> Option<usize> {
    let segments = bounds.len() - 1;
    debug_assert!(
        start_of(run) == sched.start(bounds[0]),
        "the first segment starts where the run is"
    );
    // The first segment's first frame, which its caller or the serial run wrote: what a segment that does not merge
    // leaves of it.
    let frame: Vec<(u32, Cell)> = sched.frame_of(bounds[0]).map(|c| (c, m.cell(c))).collect();
    // Where the segments' own cells begin: below it, every cell is as the dispatch found it.
    let par_lo = sched
        .own(bounds[0], bounds[segments])
        .into_iter()
        .filter(|r| !r.is_empty())
        .map(|r| r.start)
        .min();
    let pages = m.page_ptrs();
    // The segments share the table, which the merge does not use.
    let g = std::mem::replace(&mut m.g, GPow::new(0));
    // Each segment, or `Err` if its frames were not fresh, which only a program that writes another iteration's frame
    // makes: what the serial run would find there is lost once a segment writes it. The first segment's first frame
    // holds the arguments the serial run wrote.
    let outs: Vec<Result<Out, ()>> = crate::stage!("Run segments", || {
        parallel::map_collect(segments, |c| {
            let (a, b) = (bounds[c], bounds[c + 1]);
            let start = sched.start(a);
            let frames = sched.own(a, b)[0].clone();
            let from = if c == 0 {
                (start.fp + sched.stride).max(LOW)
            } else {
                frames.start
            };
            // SAFETY: the cells are this segment's own, in reserved pages, which no other segment writes.
            let cell = |c: u32| unsafe { &*cell_ptr(&pages, c).expect("a reserved page") };
            if (from..frames.end).any(|c| touched(cell(c))) {
                return Err(());
            }
            // The first segment's first frame is in memory; a later one's arguments go in place, or, below `LOW`, in its
            // overlay.
            let mut seeds = if c == 0 { HashMap::default() } else { sched.args(a) };
            seeds.retain(|&cell, seed| {
                if cell >= LOW {
                    // SAFETY: the cell is this segment's own, in a reserved page.
                    unsafe { *cell_ptr(&pages, cell).expect("a reserved page") = *seed };
                }
                cell < LOW
            });
            let mut seg = Segment {
                pages: &pages,
                own: sched.own(a, b),
                next: sched.frame_of(b),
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
            let mut r = Run::new(sched.pc, start.fp, start.next_free, streams, run.bytecode_count.len());
            let mut lanes = Vec::new();
            let walked = walk(plan, &mut seg, &mut r, &mut |l: &Lanes| lanes.push(*l), sched.stop(b));
            seg.abandoned |= !matches!(walked, Ok(true));
            Ok((r, seg, lanes))
        })
    });
    let merged = crate::stage!("Merge segments", || {
        let mut outs: Vec<Out> = outs.into_iter().collect::<Result<_, _>>().ok()?;
        let mut merged = 0;
        while merged < segments && !outs[merged].1.abandoned {
            let (r, seg, _) = &mut outs[merged];
            match merge(m, run, r, seg, sched, bounds[merged + 1], merged + 1 == segments) {
                Merge::Merged => merged += 1,
                Merge::Unmerged => break,
                Merge::Conflict => return None,
            }
        }
        if merged < segments {
            // The segments not merged wrote their own cells, fresh at the dispatch, in place: up to the highest cell
            // each touched, and its first frame, where the dispatch put its arguments. The first one's arguments are what
            // the iteration before wrote, which the merge checked, or for the first segment its caller or the serial run.
            for (c, (_, seg, _)) in outs.iter().enumerate().skip(merged) {
                let touched = (seg.used as u32).max(sched.frame_of(bounds[c]).end);
                for cells in sched.own(bounds[c], bounds[c + 1]) {
                    m.reset(cells.start..cells.end.min(touched), Cell::UNWRITTEN);
                }
            }
            let args: Vec<(u32, Cell)> = if merged == 0 {
                frame
            } else {
                sched
                    .args(bounds[merged])
                    .into_iter()
                    .filter(|&(cell, _)| cell >= LOW)
                    .collect()
            };
            for (cell, arg) in args {
                m.reset(cell..cell + 1, arg);
            }
        }
        outs.truncate(merged);
        finish(run, &mut outs, step);
        SEGMENTS.with(|s| s.set((s.get().0 + segments, s.get().1 + merged)));
        Some(merged)
    });
    m.g = g;
    merged
}

/// How a segment's merge ended.
enum Merge {
    Merged,
    /// It did not end where the next segment starts, or its view of memory was not memory's: memory has not changed.
    Unmerged,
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
    sched: &Schedule<'_>,
    b: usize,
    last: bool,
) -> Merge {
    // The last segment ends the merge where it ended, iteration `b`'s start; the run goes on from there.
    let end = if last { start_of(r) } else { sched.start(b) };
    // A step limit the serial run would have reached inside the segments.
    if run.steps + r.steps > MAX_STEPS
        || start_of(r) != end
        || seg.seeds.iter().any(|(&cell, seed)| m.cell(cell) != *seed)
    {
        return Merge::Unmerged;
    }
    // The next segment's first frame at and above `LOW` is that segment's own, already in memory: what this one wrote
    // there has to be the arguments it assumed.
    let held = if last { 0..0 } else { seg.next.clone() };
    if !last {
        let next = sched.args(b);
        let cell = |c: Option<&Cell>| c.copied().unwrap_or(Cell::UNWRITTEN);
        if held
            .clone()
            .any(|c| cell(seg.overlay.get(&c).map(|o| &o.cell)) != cell(next.get(&c)))
        {
            return Merge::Unmerged;
        }
    }
    let skip = |c: u32| held.contains(&c);
    for (&cell, o) in &mut seg.overlay {
        if !skip(cell) {
            let Some(delta) = m.cell(cell).count.checked_sub(o.init) else {
                return Merge::Unmerged;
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
            // that cell already holds the argument computed for it, which this segment was checked to agree with,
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
    /// Its arguments below `LOW`.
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
