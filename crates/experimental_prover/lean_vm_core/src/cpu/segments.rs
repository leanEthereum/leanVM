//! Parallel execution of a loop's iterations, as segments whose merged result is the serial run's, row for row and cell
//! for cell.
//!
//! The compiler names each `mul_range` loop whose iterations all run to the self-call (`isa::Loop`): an iteration is
//! one call of the loop's helper, in its own frame among frames reserved before the loop, whose words are iteration
//! 0's, each times a ratio per iteration, or constant. An iteration's start is then exact once the ones before it are
//! known: its frame a stride past the last, its heap and stream cursors past what each one before used. What an
//! iteration uses is its class's: its pops and its shape by the witness's split (`isa::Split`), when the split is the
//! loop's, or else the one class every iteration is in. Each segment measures what each of its iterations uses, which
//! the run keeps for every later run of the program ([`run`]). Every class known, the run dispatches the iterations
//! left as one segment per pool thread, of about as many steps each. Else a dispatch runs an iteration a segment, as
//! many as there are threads: from the first left up to the first of a class not known yet, whose segment merges where
//! it ends, then the first of each other such class, from a guessed start, which only measures it.
//!
//! A segment owns its iterations' frames and heap at or above [`LOW`], the first segment also those below it that
//! nothing touched before the dispatch ([`Low`]), and writes them in place. It reaches every other cell through its
//! overlay, which starts from memory as the dispatch found it, from its arguments, or unwritten for the next segment's
//! first frame and the first segment's cells below `LOW`. The merge replays each segment against memory in serial
//! order: it checks that the segment ended where the next one starts, turns the counts it read on overlay cells into
//! serial ones, adds the links its own cells hold to memory's, replays its links and stores on overlay cells through
//! the serial `deref_cell` and `put`, and checks that no cell it saw unwritten had been written before its turn. Once
//! every link is in place, a class of linked cells holds the one value any of its cells was given, in whatever order
//! the links and stores came, so the image is the serial one; a segment gives up where its own decisions could depend
//! on that order (a read of a cell it did not see written, a test of a linked own cell).
//!
//! A segment that gave up, or that did not end where the next one starts, ends the merge before it changes memory: the
//! segments before it are kept, its own cells and those of the segments after it, fresh at the dispatch, are cleared,
//! and the run dispatches again from its first iteration. If it learned nothing, that iteration runs alone when it is
//! the first of a class not known yet, and else the rest of the loop serially. A merge check that fails once memory has
//! changed (a store or a link that conflicts with another segment's), or own cells that were not fresh, send the whole
//! run back to a serial rerun, which reports any error as the serial run does.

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
use primitives::field::{F64, F192};

/// Cells a range check of a bound up to `2^16` reaches, which no segment but the first owns ([`Low`]). It decides how
/// often segments merge, never what a run computes.
const LOW: u32 = 1 << 16;
/// Fewest steps per segment: fewer cost more to dispatch and merge than they save. The unit tests' loops are short, so
/// every one of their iterations may be a segment.
const MIN_STEPS: usize = if cfg!(test) { 1 } else { 1 << 14 };
/// Fewest steps a dispatch runs: a loop of fewer runs faster serially than its segments merge. The unit tests dispatch
/// any two iterations.
const MIN_DISPATCH: usize = if cfg!(test) { 2 } else { 1 << 16 };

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

/// An iteration's class, by the split: its pops of each of the run's streams, and its shape. One class without a split,
/// whose pops nothing declares.
#[derive(Clone, Default, PartialEq, Eq)]
struct Class {
    pops: Vec<usize>,
    shape: u64,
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
    uses: Vec<(Class, Use)>,
}

impl Known {
    fn use_of(&self, class: &Class) -> Option<&Use> {
        self.uses.iter().find(|(c, _)| c == class).map(|(_, u)| u)
    }

    /// Keep what an iteration of `class` used: whether it popped what its class does and used what the run knew of
    /// the class, if anything.
    fn learn(&mut self, class: &Class, u: Use) -> bool {
        if !class.pops.is_empty() && u.cursors != class.pops {
            return false;
        }
        match self.use_of(class) {
            Some(was) => (was.heap, &was.cursors) == (u.heap, &u.cursors),
            None => {
                self.uses.push((class.clone(), u));
                true
            }
        }
    }
}

type Learned = Vec<(([u8; 32], u32), Known)>;

/// What runs learned of each loop, by its program's Fiat-Shamir IV and its entry: an iteration of a class uses as much
/// in every run, so only the first run of a program runs its iteration 0 alone and guesses what a class uses.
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

/// Forgets what this thread's runs learned, so that the next run starts as a program's first.
#[cfg(test)]
pub(super) fn forget() {
    with_known(Vec::clear);
}

/// Iterations of the loop at `pc`, each one's start from the run's state at iteration `first`, the frames' stride and
/// what each iteration before it uses, or for a class not known yet a guess of it.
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
    /// The starts of iterations `first..`, each past a guess of what a class not known yet uses.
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

    /// The frames and heap of iterations `a..b`.
    fn cells(&self, a: usize, b: usize) -> [Range<u32>; 2] {
        let (start, end) = (self.start(a), self.start(b));
        [start.fp..end.fp, start.next_free..end.next_free]
    }

    /// The cells iterations `a..b` own: their frames and heap at and above `LOW`.
    fn own(&self, a: usize, b: usize) -> [Range<u32>; 2] {
        self.cells(a, b).map(|r| r.start.max(LOW)..r.end.max(LOW))
    }

    /// Iteration `k`'s frame at and above `LOW`, which iteration `k - 1` writes its arguments into: for `k = n`, the
    /// reserved frame the last iteration's untaken self-call writes into, as far as it is reserved.
    fn frame_of(&self, k: usize) -> Range<u32> {
        let fp = self.start(k).fp;
        fp.max(LOW)..(fp + self.stride).min(self.heap0)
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

/// What iteration 0 of the loop `l`, from `at0` to `at1` in `steps`, shows of every iteration: the cells its
/// successor's frame starts with, and the ratio of each word to its own (a counter's `g`, a frame's address's `g` to
/// the stride, an argument passed on's 1), whether it popped what `split`'s first iteration does, and what its class
/// uses.
fn learn(
    m: &Mem<'_>,
    l: Loop,
    frame0: &[Cell],
    at0: &Start,
    at1: &Start,
    steps: usize,
    split: &[Class],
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
    let class = split.first().filter(|first| first.pops == u.cursors);
    Some(Known {
        split: class.is_some(),
        frame,
        uses: vec![(class.cloned().unwrap_or_default(), u)],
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

#[cfg(test)]
thread_local! {
    /// Cells below `LOW` the first segments of this thread's dispatches owned ([`Low`]).
    pub(super) static LOW_OWNED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

thread_local! {
    /// Segments this thread dispatched, and merged.
    pub(super) static SEGMENTS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

/// Run `run` to its end, every loop of the program's that qualifies as segments, by `split` if it is the loop's:
/// `false` if a merge failed once memory had changed and the run has to start over serially. An error is the serial
/// run's own, from a part it ran serially.
pub(super) fn run(
    plan: &Plan<'_>,
    m: &mut Mem<'_>,
    run: &mut Run<'_>,
    step: &mut dyn Steps,
    split: &Split,
) -> Result<bool, ExecError> {
    let iv = plan.program.bytecode().fiat_shamir_iv();
    // The split's classes, by the run's streams.
    let split: Vec<Class> = split
        .iter()
        .map(|iteration| {
            let pops = |s: &str| iteration.pops.iter().filter(|(n, _)| n == s).map(|(_, c)| c).sum();
            Class {
                pops: run.streams.iter().map(|s| pops(s.name)).collect(),
                shape: iteration.shape,
            }
        })
        .collect();
    let unsplit = Class::default();
    // The loops that did not run as what the run knew of them says, which it does not dispatch again.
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
        // (`zkdsl_compiler`'s calling convention).
        let frame0: Vec<Cell> = (fp0..fp0 + l.frame).map(|c| m.cell(c)).collect();
        let Some(exit) = exponent(m, fp0).zip(exponent(m, fp0 + 1)) else {
            continue;
        };
        let key = (iv, pc);
        let mut k = 0;
        // The IV binds the bytecode, not the hints: what another program of the same bytecode learned is this one's
        // only if it has as many streams and a frame as large.
        let streams = run.streams.len();
        let fits = |known: &Known| {
            known.frame.iter().all(|&(o, ..)| o < l.frame)
                && (known.uses.iter())
                    .all(|(c, u)| u.cursors.len() == streams && (c.pops.is_empty() || c.pops.len() == streams))
        };
        let cached = with_known(|all| all.iter().find(|(k, _)| *k == key).map(|(_, known)| known.clone()));
        let mut known = match cached.filter(fits) {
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
        let class = |i: usize| if bound { &split[i] } else { &unsplit };
        // An unsplit loop's use, taken from its iteration 0 alone, is a guess.
        let mut guessed = !bound && k == 1;
        // Whether every iteration ran as what the run knows of the loop says.
        let mut alike = true;
        // Whether the last dispatch neither merged nor taught the run anything, its next iteration then run alone.
        let mut stuck = false;
        while alike && k < n {
            // The first iteration of each class not known yet.
            let mut unknown: Vec<usize> = Vec::new();
            for i in k..n {
                if known.use_of(class(i)).is_none() && unknown.iter().all(|&j| class(j) != class(i)) {
                    unknown.push(i);
                }
            }
            // What each iteration left uses: its class's, or for a class not known yet four times the largest heap
            // known, a margin so that its segment reaches no other's while it measures it.
            let most = known
                .uses
                .iter()
                .fold((0, 0), |(h, s), (_, u)| (u.heap.max(h), u.steps.max(s)));
            let uses: Vec<Use> = (k..n)
                .map(|i| match known.use_of(class(i)) {
                    Some(u) => u.clone(),
                    None => Use {
                        heap: most.0.saturating_mul(4),
                        cursors: class(i).pops.clone(),
                        steps: most.1,
                    },
                })
                .collect();
            let steps = |uses: &[Use]| uses.iter().map(|u| u.steps).sum::<usize>();
            // Every class known, the iterations left run as segments of about as many steps each. Else one iteration a
            // segment, as many as there are threads: those from `k` up to the first of a class not known yet, whose
            // segment merges where it ends, then the first of each other, from a guessed start, which only measures it.
            let threads = parallel::num_threads();
            let (ranges, last) = match unknown.split_first() {
                None => {
                    let segments = (n - k).min(steps(&uses) / MIN_STEPS).clamp(1, threads);
                    (balance(k, &uses, segments), segments - 1)
                }
                Some((&first, others)) => {
                    let before = (first + 1 - k).min(threads);
                    let ranges = (k..k + before).chain(others.iter().copied()).take(threads);
                    (ranges.map(|i| i..i + 1).collect(), before - 1)
                }
            };
            let dispatched: usize = ranges.iter().map(|r| steps(&uses[r.start - k..r.end - k])).sum();
            // Each iteration's start, an iteration no segment runs taking no heap, and where the last one dispatched
            // ends.
            let mut starts = vec![start_of(run)];
            for (i, u) in (k..).zip(&uses) {
                let heap = if ranges.iter().any(|r| r.contains(&i)) {
                    u.heap
                } else {
                    0
                };
                starts.push(
                    starts
                        .last()
                        .expect("a start")
                        .after(&Use { heap, ..u.clone() }, l.frame),
                );
            }
            let reach = u64::from(starts[ranges.last().expect("a segment").end - k].next_free);
            // A heap a guess would more than double, iteration 1 confirms first: the table grown to it is work the
            // serial run may never do.
            let guess = guessed && reach > 2 * m.used as u64;
            // The first segment's first frame is its own, in place, so a cell of it the serial run linked would not
            // carry the segment's stores to the cells linked to it: then that iteration runs alone.
            let frame = run.fp.max(LOW)..(run.fp + l.frame).min(nf0);
            let clean = frame.into_iter().all(|c| {
                let cell = m.cell(c);
                cell.state == State::Written || !touched(&cell)
            });
            // Nothing touched the heap past the first segment's start: the segments' heap is fresh.
            let fresh = m.used <= run.next_free as usize;
            let worth = ranges.len() >= 2 && dispatched >= MIN_DISPATCH;
            if worth && !stuck && !guess && clean && fresh && reach < u64::from(MAX_CELLS) {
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
                m.reserve(reach as usize);
                m.g.grow_to(reach as usize);
                let Some((merged, measured)) = dispatch(plan, m, run, step, &sched, &ranges, last) else {
                    return Ok(false);
                };
                // What the segments measured, merged or not: a class learned is a start known in the next dispatch.
                let mut learned = false;
                for (i, u) in measured {
                    learned |= known.use_of(class(i)).is_none();
                    alike &= known.learn(class(i), u);
                }
                // A merge that ended early without teaching the run a class shows that what it knew was wrong, unless
                // it ended at the first of a class not known yet, which used more heap than guessed and then runs
                // alone.
                stuck = merged <= last && !learned && unknown.first() == Some(&ranges[merged].start);
                alike &= merged > last || learned || stuck;
                k = if merged > last {
                    ranges[last].end
                } else {
                    ranges[merged].start
                };
            } else if !guess && clean && unknown.is_empty() {
                // Too short to dispatch, or a heap no segment can own: the rest serially.
                if !walk(plan, m, run, step, stop(pc, n, exit, 0, n))? {
                    break 'loops;
                }
                k = n;
            } else {
                // Iteration `k` alone: the one confirming a guess, the first of a class not known yet, or one whose
                // frame a link reaches.
                let (at, steps0) = (start_of(run), run.steps);
                if !walk(plan, m, run, step, stop(pc, n, exit, at.fp + l.frame, k + 1))? {
                    break 'loops;
                }
                let confirmed = used(&at, &start_of(run), run.steps - steps0).is_some_and(|u| known.learn(class(k), u));
                (guessed, alike, stuck) = (guessed && !confirmed, alike && confirmed, false);
                k += 1;
            }
        }
        // A loop that is not alike runs on serially, and the next run learns it again.
        if !alike {
            unalike.push(pc);
        }
        with_known(|all| {
            all.retain(|(k, _)| *k != key);
            all.extend(alike.then_some((key, known)));
        });
    }
    Ok(true)
}

/// `segments` segments of the iterations from `k` that use `uses`, of about as many steps each.
fn balance(k: usize, uses: &[Use], segments: usize) -> Vec<Range<usize>> {
    let total: usize = uses.iter().map(|u| u.steps).sum();
    let (mut bounds, mut done) = (vec![k], 0);
    for (i, pair) in (k..).zip(uses.windows(2)) {
        done += pair[0].steps;
        let c = bounds.len();
        // Segment `c` starts where the next iteration would take the segments before it past their share, or where
        // every iteration left has to start one.
        if c < segments && ((done + pair[1].steps) * segments > total * c || k + uses.len() - 1 - i == segments - c) {
            bounds.push(i + 1);
        }
    }
    bounds.push(k + uses.len());
    bounds.windows(2).map(|b| b[0]..b[1]).collect()
}

/// Cell `c` among memory's `pages`, if its page exists. The segments share the pages: each writes only its own cells,
/// and reads only cells no segment writes.
#[inline(always)]
fn cell_ptr(pages: &[SendPtr<Cell>], c: u32) -> Option<*mut Cell> {
    let c = c as usize;
    pages.get(c >> PAGE_LOG).map(|p| p.0.wrapping_add(c & (PAGE - 1)))
}

/// A segment's run and machine, the lanes of its `KECCAK` steps, and what each iteration it finished used, by its
/// index.
struct Out<'a, 'w> {
    run: Run<'w>,
    seg: Segment<'a>,
    lanes: Vec<Lanes>,
    uses: Vec<(usize, Use)>,
}

/// Run the iterations of each of `ranges`, in order, as a segment from `run`, which is at the first's start, and merge
/// them in order up to the first that gave up or did not end where the next starts, and at most up to `last`, which
/// merges where it ends: the run is then at the next one's start. How many merged and what each iteration a segment
/// finished used, or `None` if the run has to start over serially.
fn dispatch(
    plan: &Plan<'_>,
    m: &mut Mem<'_>,
    run: &mut Run<'_>,
    step: &mut dyn Steps,
    sched: &Schedule<'_>,
    ranges: &[Range<usize>],
    last: usize,
) -> Option<(usize, Vec<(usize, Use)>)> {
    let segments = ranges.len();
    // The first segment's first frame, which its caller or the serial run wrote: what a segment that does not merge
    // leaves of it.
    let frame: Vec<(u32, Cell)> = sched.frame_of(ranges[0].start).map(|c| (c, m.cell(c))).collect();
    // Where the segments' own cells begin: below it, every cell but the first segment's below `LOW` ([`Low`]) is as the
    // dispatch found it.
    let par_lo = sched
        .own(ranges[0].start, ranges[segments - 1].end)
        .into_iter()
        .filter(|r| !r.is_empty())
        .map(|r| r.start)
        .min();
    let low = Low::new(m, sched.cells(ranges[0].start, ranges[0].end));
    #[cfg(test)]
    LOW_OWNED.with(|n| n.set(n.get() + low.0.iter().map(|w| w.count_ones() as usize).sum::<usize>()));
    let pages = m.page_ptrs();
    // The segments share the table, which the merge does not use.
    let g = std::mem::replace(&mut m.g, GPow::new(0));
    // Each segment, or `Err` if its frames were not fresh, which only a program that writes another iteration's frame
    // makes: what the serial run would find there is lost once a segment writes it.
    let outs: Vec<Result<Out, ()>> = crate::stage!("Run segments", || {
        parallel::map_collect(segments, |c| {
            let (a, b) = (ranges[c].start, ranges[c].end);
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
            // The first segment's first frame is in memory; a later one's arguments go in place, or, below `LOW`, in
            // its overlay.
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
                low: &low,
                first: c == 0,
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
            let (mut lanes, mut uses) = (Vec::new(), Vec::new());
            // An iteration at a time, each measured, whether or not the segment started where the serial run would.
            for i in a..b {
                let (at, steps) = (start_of(&r), r.steps);
                let fp = start.fp + (i + 1 - a) as u32 * sched.stride;
                let to = stop(sched.pc, sched.n, sched.exit, fp, i + 1);
                if !matches!(
                    walk(plan, &mut seg, &mut r, &mut |l: &Lanes| lanes.push(*l), to),
                    Ok(true)
                ) {
                    seg.abandoned = true;
                    break;
                }
                uses.extend(used(&at, &start_of(&r), r.steps - steps).map(|u| (i, u)));
            }
            Ok(Out {
                run: r,
                seg,
                lanes,
                uses,
            })
        })
    });
    let merged = crate::stage!("Merge segments", || {
        let mut outs: Vec<Out> = outs.into_iter().collect::<Result<_, _>>().ok()?;
        let measured = outs.iter_mut().flat_map(|o| std::mem::take(&mut o.uses)).collect();
        // A segment not merged wrote its own cells, fresh at the dispatch, in place: up to the highest cell it touched,
        // and its first frame, where the dispatch put its arguments.
        let clear = |m: &mut Mem<'_>, c: usize, seg: &Segment<'_>| {
            let touched = (seg.used as u32).max(sched.frame_of(ranges[c].start).end);
            for cells in sched.own(ranges[c].start, ranges[c].end) {
                m.reset(cells.start..cells.end.min(touched), Cell::UNWRITTEN);
            }
            if c == 0 {
                for cell in (0..LOW.min(touched)).filter(|&cell| low.has(cell)) {
                    m.reset(cell..cell + 1, Cell::UNWRITTEN);
                }
            }
        };
        // The segments past `last` never merge, and clear first, so that `last` merges where it ends.
        for (c, o) in outs.iter().enumerate().skip(last + 1) {
            clear(m, c, &o.seg);
        }
        let mut merged = 0;
        while merged <= last && !outs[merged].seg.abandoned {
            let o = &mut outs[merged];
            match merge(m, run, &o.run, &mut o.seg, sched, ranges[merged].end, merged == last) {
                Merge::Merged => merged += 1,
                Merge::Unmerged => break,
                Merge::Conflict => return None,
            }
        }
        if merged <= last {
            for (c, o) in outs.iter().enumerate().take(last + 1).skip(merged) {
                clear(m, c, &o.seg);
            }
            // The first segment not merged takes back the arguments of its first frame: what the iteration before
            // wrote, which the merge checked, or for the first segment what its caller or the serial run wrote.
            let args: Vec<(u32, Cell)> = if merged == 0 {
                frame
            } else {
                sched
                    .args(ranges[merged].start)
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
        Some((merged, measured))
    });
    m.g = g;
    merged
}

/// The first segment's cells below `LOW` that it owns, a bit a cell: those of its frames and heap that nothing touched
/// before the dispatch. A later segment sees them unwritten, as the serial run would before the first segment's
/// iterations, and merges after it, so its counts on them follow the first segment's. No segment before the first
/// could reach them, which is why only the first owns cells there.
struct Low(Vec<u64>);

impl Low {
    fn new(m: &Mem<'_>, cells: [Range<u32>; 2]) -> Self {
        let mut bits = vec![0u64; LOW as usize / 64];
        for c in cells.into_iter().flat_map(|r| r.start.min(LOW)..r.end.min(LOW)) {
            if !touched(&m.cell(c)) {
                bits[c as usize / 64] |= 1 << (c % 64);
            }
        }
        Self(bits)
    }

    #[inline(always)]
    fn has(&self, c: u32) -> bool {
        c < LOW && self.0[c as usize / 64] >> (c % 64) & 1 == 1
    }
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
        // An instruction's access, which covers the cell as the serial run's would. A cell of the next segment's first
        // frame holds its count already, which the next segment may never raise.
        if o.cell.count != o.init {
            if !skip(cell) {
                m.at(cell).count = o.cell.count + o.delta;
            }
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
    parallel::for_each_mut(outs, |_, Out { run: r, seg, .. }| {
        for f in &seg.fixups {
            *r.rows.count(f.table, f.row as usize, f.field as usize) += seg.overlay[&f.cell].delta;
        }
    });
    // Each segment's per-pc counts become the serial counts before it, its rows' offsets.
    const PCS: usize = 1 << 12;
    let counts: Vec<_> = outs
        .iter_mut()
        .map(|o| SendPtr(o.run.bytecode_count.as_mut_ptr()))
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
    step.steps(&outs.iter().map(|o| o.lanes.as_slice()).collect::<Vec<_>>());
    let parts: Vec<_> = outs
        .iter()
        .map(|o| (&o.run.rows, o.run.bytecode_count.as_slice()))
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
    Put(u32, F192),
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
    /// Its frames and heap at and above `LOW`.
    own: [Range<u32>; 2],
    /// The next segment's first frame at and above `LOW`, which that segment writes.
    next: Range<u32>,
    /// The first segment's cells below `LOW`, which it owns, and a later one sees unwritten.
    low: &'a Low,
    /// Whether it is the first segment.
    first: bool,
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
        self.own[0].contains(&c) || self.own[1].contains(&c) || (self.first && self.low.has(c))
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
        let (seeds, pages, low) = (&self.seeds, self.pages, self.low);
        &mut self
            .overlay
            .entry(c)
            .or_insert_with(|| {
                let cell = match seeds.get(&c) {
                    Some(seed) => *seed,
                    None if next || foreign || low.has(c) => Cell::UNWRITTEN,
                    // SAFETY: below `par_lo` or `LOW`, and not the first segment's ([`Low`]): no segment writes it in
                    // place.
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
    fn store(&mut self, cell: u32, v: F192) -> bool {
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
    fn spread(&mut self, cell: u32, v: F192) {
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
    fn get(&mut self, cell: u32) -> F192 {
        self.observe(cell).word
    }
    #[inline(always)]
    fn read(&mut self, cell: u32) -> (F192, u32) {
        self.ensure(cell as usize);
        let c = *self.slot(cell);
        // An unconstrained read, which every proof refuses: the serial rerun reports it.
        self.abandoned |= c.state != State::Written;
        (c.word, self.bump(cell))
    }
    #[inline(always)]
    fn put(&mut self, cell: u32, v: F192) -> Result<(), ExecError> {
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
