//! Fixed-size thread pool for flat data-parallel kernels.
//! Workers claim ranges from one shared counter, which also balances heterogeneous cores.
//! Dispatches cannot nest: a dispatch from a pool task panics, and one from a thread a task spawned deadlocks.
//! A dispatch waits only for the workers that joined it before the dispatcher ran out of items, so a worker that has not joined by then, asleep or descheduled, never delays it.
//! Task panics are resumed on the dispatcher after those workers stop.

use std::any::Any;
use std::cell::{Cell, UnsafeCell};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::Thread;

mod topology;

pub(crate) use topology::topology;
use topology::{Qos, set_qos};
pub use topology::{num_threads, set_num_threads};

/// Idle spins before a worker parks: long enough to stay hot across back-to-back
/// dispatches, short enough to yield the core during a sequential stretch.
const SPIN_LIMIT: u32 = 1 << 12;

/// How finely guided scheduling divides the remaining work.
const CLAIM_DIVISOR: usize = 4;

/// Largest range claimed in one scheduling step.
const MAX_CLAIM_BATCH: usize = 1 << 12;

/// Chunk size for a flat fan-out: many chunks per worker, fine enough for the
/// claim counter to rebalance heterogeneous cores, coarse enough to amortize the
/// dispatch.
///
#[must_use]
#[inline]
pub fn recommended_chunk_size(n_items: usize) -> usize {
    n_items
        .div_ceil(num_threads() * CHUNK_OVERSUBSCRIBE)
        .max(CHUNK_FLOOR)
        .min(n_items.max(1))
}

/// Claims per worker that [`recommended_chunk_size`] aims for, and the smallest
/// chunk it will hand out.
const CHUNK_OVERSUBSCRIBE: usize = 32;
const CHUNK_FLOOR: usize = 64;

thread_local! {
    static WORKER_ID: Cell<usize> = const { Cell::new(0) };
    static IN_TASK: Cell<bool> = const { Cell::new(false) };
}

/// A type-erased work unit.
///
/// The closure's lifetime is erased to `'static`.
/// Only a worker that joined the open dispatch dereferences it, and the dispatcher waits for every such worker before returning, so the borrow outlives every call.
/// Range-based (`f(start, end)`) so a reduction looks up its per-worker accumulator once per claim, not per item.
struct Job {
    f: NonNull<dyn Fn(usize, usize) + Sync>,
    n_tasks: usize,
}

/// Park state for one worker (slot 0, the dispatcher, never parks).
struct Worker {
    /// "Currently parked", SeqCst-ordered against [`Pool::generation`].
    parked: AtomicBool,
    /// Handle for `unpark`, published once at worker start-up.
    handle: OnceLock<Thread>,
}

/// One atomic per cache line: the pool's atomics are hammered by different parties inside the same
/// dispatch window, so packing them together makes every completion invalidate the line every spinner
/// is reading.
/// 128 rather than 64 because x86-64 prefetches the adjacent line of a pair.
#[repr(align(128))]
struct Line(AtomicUsize);

impl std::ops::Deref for Line {
    type Target = AtomicUsize;
    #[inline]
    fn deref(&self) -> &AtomicUsize {
        &self.0
    }
}

struct Pool {
    /// The current job: written by the sole dispatcher before it opens `entry`, read only by the
    /// dispatcher and by workers whose join on `entry` succeeded (the Release open and the Acquire
    /// join supply the ordering).
    job: UnsafeCell<Option<Job>>,
    /// Bumped once per dispatch; idle workers watch it (spin, then park).
    generation: Line,
    /// Next item index to claim; reset per dispatch.
    counter: Line,
    /// Admission to the current dispatch: the count of workers that joined it, with the top bit set once it is closed.
    /// Reset to open with no worker after the job is written, closed once the counter is exhausted.
    entry: Line,
    /// Joined workers that finished draining; the dispatcher spins it up to the final joined count.
    exited: Line,
    /// Park flag and unpark handle per worker.
    workers: Vec<Worker>,
    /// Serializes dispatchers: one driver at a time.
    dispatch: Mutex<()>,
    /// The dispatch's first task-panic payload, re-raised by the dispatcher.
    /// Caught here so it cannot unwind across `worker_main`, which would skip the
    /// exit count and hang the completion spin.
    panic: Mutex<Option<Box<dyn Any + Send>>>,
}

/// The admission word's top bit, which refuses further workers.
const CLOSED: usize = 1 << (usize::BITS - 1);

// SAFETY: `job` is written only by the sole dispatcher, before it opens `entry` with a Release store,
// and read only by a worker whose Acquire join on `entry` succeeded, so the write happens before every
// read. A worker joins only while `entry` is open, and the dispatcher closes it and then waits, with
// Acquire, for the Release exit of every worker the close counted, so every read of `job`, and every
// call through the erased pointer it holds, happens before the dispatcher returns, overwrites `job`
// or drops the borrow.
unsafe impl Sync for Pool {}
unsafe impl Send for Pool {}

/// Idempotent warm-up: spawn the workers, run one empty dispatch and wait until every worker has started,
/// so the pool (and, on macOS, its lazily allocated mutex) exists before any timed work.
/// Without this the pool initializes inside whichever kernel dispatches first.
pub fn init() {
    static INIT: OnceLock<()> = OnceLock::new();
    INIT.get_or_init(|| {
        let pool = pool();
        for_each(num_threads(), |_| {});
        // The dispatch does not wait for workers that never joined it, so wait here for each to set its handle.
        while pool.workers[1..].iter().any(|w| w.handle.get().is_none()) {
            std::thread::yield_now();
        }
    });
}

fn pool() -> &'static Pool {
    static POOL: OnceLock<Pool> = OnceLock::new();
    POOL.get_or_init(|| {
        let topo = topology();
        let n = topo.total().max(1);
        // The dispatcher is worker 0 and runs on a performance core.
        set_qos(Qos::Interactive);
        let build = || Pool {
            job: UnsafeCell::new(None),
            generation: Line(AtomicUsize::new(0)),
            counter: Line(AtomicUsize::new(0)),
            entry: Line(AtomicUsize::new(CLOSED)),
            exited: Line(AtomicUsize::new(0)),
            workers: (0..n)
                .map(|_| Worker {
                    parked: AtomicBool::new(false),
                    handle: OnceLock::new(),
                })
                .collect(),
            dispatch: Mutex::new(()),
            panic: Mutex::new(None),
        };
        start_workers(n, build, |id, start| {
            let qos = if id < topo.perf { Qos::Interactive } else { Qos::Utility };
            std::thread::Builder::new()
                .name(format!("parallel-{id}"))
                .spawn(move || {
                    if started(start) {
                        worker_main(POOL.wait(), id, qos);
                    }
                })
                .map(drop)
        })
        .expect("failed to spawn a pool worker")
    })
}

type Startup = Arc<Mutex<bool>>;

fn started(start: Startup) -> bool {
    *start.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// Keep workers out of their permanent loop until the whole pool exists. Dropping the
/// unpublished gate on a launch error releases the workers that did start.
fn start_workers(
    count: usize,
    build: impl FnOnce() -> Pool,
    mut spawn: impl FnMut(usize, Startup) -> std::io::Result<()>,
) -> std::io::Result<Pool> {
    if count == 1 {
        return Ok(build());
    }
    let start = Arc::new(Mutex::new(false));
    let mut ready = start.lock().unwrap();
    for id in 1..count {
        spawn(id, Arc::clone(&start))?;
    }
    let pool = build();
    *ready = true;
    Ok(pool)
}

fn worker_main(pool: &'static Pool, id: usize, qos: Qos) {
    WORKER_ID.set(id);
    IN_TASK.set(true); // a worker only ever runs tasks
    set_qos(qos);
    let _ = pool.workers[id].handle.set(std::thread::current());
    let mut last_generation = 0usize;
    loop {
        last_generation = wait_for_dispatch(pool, id, last_generation);
        // A worker that arrives after the dispatch closed skips it: its job may already be gone.
        if join(pool) {
            drain(pool);
            pool.exited.fetch_add(1, Ordering::Release);
        }
    }
}

/// Count this worker into the open dispatch, or return `false` if it is closed.
///
/// Acquire pairs with the dispatcher's Release store that opened the dispatch after writing its job.
/// The other joins are read-modify-writes on the same word, so they extend that release sequence.
fn join(pool: &Pool) -> bool {
    pool.entry
        .try_update(Ordering::Acquire, Ordering::Relaxed, |entry| {
            (entry & CLOSED == 0).then_some(entry + 1)
        })
        .is_ok()
}

/// Block until a new job is published, returning its generation. Spins up to
/// [`SPIN_LIMIT`], then parks: publish `parked = true`, re-check `generation`,
/// both SeqCst, the same total order the dispatcher's bump and its `parked` load
/// observe, so a wakeup cannot be lost.
fn wait_for_dispatch(pool: &Pool, id: usize, last_generation: usize) -> usize {
    let mut spins = 0u32;
    loop {
        let generation = pool.generation.load(Ordering::Acquire);
        if generation != last_generation {
            return generation;
        }
        if spins < SPIN_LIMIT {
            spins += 1;
            std::hint::spin_loop();
            continue;
        }
        // Announce the intent to park, then re-check: park only if nothing
        // changed, else loop again.
        pool.workers[id].parked.store(true, Ordering::SeqCst);
        if pool.generation.load(Ordering::SeqCst) == last_generation {
            std::thread::park();
        }
        pool.workers[id].parked.store(false, Ordering::SeqCst);
        spins = 0;
    }
}

/// Claim and run item ranges until the counter is exhausted. Each claim takes
/// `remaining / (`[`CLAIM_DIVISOR`]`·workers)`, clamped to `1..=`[`MAX_CLAIM_BATCH`]: big early
/// claims cut counter contention, and the proportional shrink keeps the tail
/// balanced across cores of different speeds.
fn drain(pool: &Pool) {
    // SAFETY: the dispatcher wrote `Some(job)` before opening the dispatch this thread joined or runs,
    // and overwrites it only on the next dispatch, after every joined worker exited.
    let job = unsafe { (*pool.job.get()).as_ref().expect("drain without a published job") };
    // SAFETY: `job.f` borrows a `&dyn Fn` the blocked dispatcher keeps alive.
    let f = unsafe { job.f.as_ref() };
    let task_count = job.n_tasks;
    let worker_count = num_threads();
    // Catch a task panic so it cannot unwind across `worker_main` (skipping the
    // exit count and hanging the dispatcher) or poison the dispatch lock.
    let result = catch_unwind(AssertUnwindSafe(|| {
        loop {
            // A stale read only affects granularity: `fetch_add` tiles `0..n`
            // into disjoint claims regardless.
            let observed = pool.counter.load(Ordering::Relaxed);
            if observed >= task_count {
                break;
            }
            let batch = ((task_count - observed) / (worker_count * CLAIM_DIVISOR)).clamp(1, MAX_CLAIM_BATCH);
            let start = pool.counter.fetch_add(batch, Ordering::Relaxed);
            if start >= task_count {
                break;
            }
            f(start, (start + batch).min(task_count));
        }
    }));
    if let Err(payload) = result {
        pool.panic.lock().unwrap().get_or_insert(payload); // keep the first
    }
}

/// Marks the calling thread as inside a dispatch until dropped, unwinding included.
struct InTask;

impl InTask {
    fn enter() -> Self {
        IN_TASK.set(true);
        Self
    }
}

impl Drop for InTask {
    fn drop(&mut self) {
        IN_TASK.set(false);
    }
}

/// Run `f(start, end)` over disjoint ranges tiling `0..n_tasks`, in parallel; one
/// worker may get several (guided self-scheduling). Blocks until every range is done, with
/// the dispatcher acting as worker 0.
///
/// This is the base primitive. It is range-based rather than index-based so a
/// reduction can amortize its per-worker lookups over a whole claim.
///
/// # Panics
/// If called from inside a pool task: that would deadlock on the dispatch lock, so
/// it panics rather than silently serializing. Fan out over the outermost
/// independent unit and keep the levels below it sequential.
pub fn for_each_chunk<F: Fn(usize, usize) + Sync>(n_tasks: usize, f: F) {
    assert!(!IN_TASK.get(), "nested parallel dispatch from inside a pool task");
    // The caller runs tasks too, inline or as worker 0, so nesting panics on every path.
    let _task = InTask::enter();

    let worker_count = num_threads();
    if worker_count <= 1 || n_tasks <= 1 {
        if n_tasks > 0 {
            f(0, n_tasks);
        }
        return;
    }

    let pool = pool();
    let guard = pool.dispatch.lock().unwrap();

    // SAFETY: erase the borrow to `'static` so it fits in `Job`. The dispatcher
    // waits for every joined worker before returning, so `f` outlives every dereference.
    // `transmute` rather than a `*const dyn` cast is required: a bare cast would
    // default the trait object's lifetime to `'static` and force `F: 'static`
    // (E0310); the transmute reinterprets the same fat pointer without that bound.
    let f_ref: &(dyn Fn(usize, usize) + Sync) = &f;
    let f_erased: NonNull<dyn Fn(usize, usize) + Sync> = unsafe { std::mem::transmute(NonNull::from(f_ref)) };

    // SAFETY: sole writer: the dispatch lock excludes other dispatchers, `entry` is closed since the
    // previous dispatch, and every worker that joined that one has exited.
    unsafe { *pool.job.get() = Some(Job { f: f_erased, n_tasks }) };
    pool.counter.store(0, Ordering::Relaxed);
    pool.exited.store(0, Ordering::Relaxed);
    // Open the dispatch: Release publishes the three writes above to every worker that joins.
    pool.entry.store(0, Ordering::Release);
    pool.generation.fetch_add(1, Ordering::SeqCst); // wake; SeqCst guards the park protocol

    // Wake only the parked workers; the spinning ones see the bump for free.
    for worker in &pool.workers[1..] {
        if worker.parked.load(Ordering::SeqCst)
            && let Some(t) = worker.handle.get()
        {
            t.unpark();
        }
    }

    drain(pool); // the dispatcher runs as worker 0
    // Every item is claimed, so wait only for the workers that joined: one still asleep or descheduled is refused when it arrives.
    // The read-modify-write fixes the joined count.
    let joined = pool.entry.fetch_or(CLOSED, Ordering::Relaxed) & !CLOSED;
    while pool.exited.load(Ordering::Acquire) != joined {
        std::hint::spin_loop();
    }

    // Re-raise the first task panic after dropping the guard, so the lock
    // releases cleanly (no poison) and the pool stays usable.
    let panicked = pool.panic.lock().unwrap().take();
    drop(guard);
    if let Some(payload) = panicked {
        resume_unwind(payload);
    }
}

/// `f(i)` for every `i` in `0..n_tasks`, in parallel. `#[inline]` folds the
/// range-to-index adapter into the monomorphized [`for_each_chunk`].
#[inline]
pub fn for_each<F: Fn(usize) + Sync>(n_tasks: usize, f: F) {
    for_each_chunk(n_tasks, |start, end| {
        for i in start..end {
            f(i);
        }
    });
}

/// A base `*mut` that can cross into the task closures. Sound only because
/// callers partition the allocation by item index; every dereference site
/// restates that.
#[derive(Debug)]
pub struct SendPtr<T>(pub *mut T);

// By hand: the derives would demand `T: Clone` and `T: Copy`.
impl<T> Clone for SendPtr<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for SendPtr<T> {}

// SAFETY: `SendPtr` grants no access by itself; every dereference is inside an
// `unsafe` block whose comment establishes that the range being touched belongs
// to exactly one task, and the elements it reaches may move to that task's thread.
unsafe impl<T: Send> Send for SendPtr<T> {}
unsafe impl<T: Send> Sync for SendPtr<T> {}

impl<T> SendPtr<T> {
    /// Offset the base by `n` elements.
    ///
    /// # Safety
    /// `n` stays inside the allocation, and any write targets a slot no
    /// concurrent task touches.
    #[inline]
    pub unsafe fn add(&self, n: usize) -> *mut T {
        unsafe { self.0.add(n) }
    }

    /// Rebuild the `len`-element slice at element offset `off`.
    ///
    /// # Safety
    /// `off`/`len` are in bounds and disjoint from every other concurrent task's
    /// slice, and the underlying buffer outlives `'a`.
    #[inline]
    pub unsafe fn slice<'a>(&self, off: usize, len: usize) -> &'a mut [T] {
        unsafe { std::slice::from_raw_parts_mut(self.0.add(off), len) }
    }
}

/// Parallel `data.chunks_mut(chunk).enumerate().for_each(f)`; the final chunk may
/// be shorter.
pub fn chunks_mut<T: Send, F>(data: &mut [T], chunk: usize, f: F)
where
    F: Fn(usize, &mut [T]) + Sync,
{
    for_each_chunks_mut([data], [chunk], |i, [sub]| f(i, sub));
}

/// A `chunks_mut` view that can be handed to tasks: `chunk(i)` is item `i`'s
/// slice. Composes to any number of buffers, which the zip-based helpers do not:
/// a kernel writing four tables at two different widths builds one of these per
/// table and indexes them all by the same item.
#[derive(Debug)]
pub(crate) struct Chunks<T> {
    base: SendPtr<T>,
    width: usize,
    len: usize,
}

// By hand: the derives would demand `T: Clone` and `T: Copy`.
impl<T> Clone for Chunks<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Chunks<T> {}

impl<T> Chunks<T> {
    /// View `data` as `len.div_ceil(width)` chunks of `width` (the last shorter).
    #[must_use]
    pub fn new(data: &mut [T], width: usize) -> Self {
        assert!(width > 0, "chunk width must be non-zero");
        Self {
            base: SendPtr(data.as_mut_ptr()),
            width,
            len: data.len(),
        }
    }

    /// Number of chunks.
    #[must_use]
    pub const fn count(&self) -> usize {
        self.len.div_ceil(self.width)
    }

    /// Chunk `i`.
    ///
    /// # Safety
    /// `i < self.count()`, no other live borrow covers chunk `i`, and the
    /// underlying buffer outlives `'a`. Calling this once per `i` inside a
    /// [`for_each`] body satisfies all three.
    #[inline]
    pub unsafe fn get<'a>(&self, i: usize) -> &'a mut [T] {
        let start = i * self.width;
        debug_assert!(start < self.len);
        unsafe { self.base.slice(start, self.width.min(self.len - start)) }
    }
}

/// [`map_reduce_with_state`] over the chunks of `N` buffers: task `i` gets chunk `i` of each, so a kernel
/// writing several tables takes its slices of all of them.
///
/// Buffer `k` is cut into chunks of `widths[k]`, the last shorter. There are as many tasks as the
/// buffer with the most chunks has, and a buffer with fewer gives an empty slice to the tasks past its end.
pub fn map_reduce_chunks_mut<T, const N: usize, S, A, IS, IA, F, C>(
    bufs: [&mut [T]; N],
    widths: [usize; N],
    init_state: IS,
    init_acc: IA,
    fold: F,
    combine: C,
) -> A
where
    T: Send,
    S: Send,
    A: Send,
    IS: Fn() -> S + Sync,
    IA: Fn() -> A + Sync,
    F: Fn(&mut S, &mut A, usize, [&mut [T]; N]) + Sync,
    C: Fn(A, A) -> A,
{
    let views = chunk_views(bufs, widths);
    let n_tasks = views.iter().map(Chunks::count).max().unwrap_or(0);
    map_reduce_with_state(
        n_tasks,
        init_state,
        init_acc,
        |state, acc, i| {
            // SAFETY: the dispatch runs each task `i` once, and `bufs` stays borrowed until it returns.
            fold(state, acc, i, unsafe { task_chunks(&views, i) });
        },
        combine,
    )
}

/// [`map_reduce_chunks_mut`] without the reduction: `f(i, chunks)` for every task `i`, in parallel.
pub(crate) fn for_each_chunks_mut<T: Send, const N: usize, F>(bufs: [&mut [T]; N], widths: [usize; N], f: F)
where
    F: Fn(usize, [&mut [T]; N]) + Sync,
{
    let views = chunk_views(bufs, widths);
    let n_tasks = views.iter().map(Chunks::count).max().unwrap_or(0);
    // SAFETY: the dispatch runs each task `i` once, and `bufs` stays borrowed until it returns.
    for_each(n_tasks, |i| f(i, unsafe { task_chunks(&views, i) }));
}

fn chunk_views<T, const N: usize>(bufs: [&mut [T]; N], widths: [usize; N]) -> [Chunks<T>; N] {
    let mut widths = widths.into_iter();
    bufs.map(|buf| Chunks::new(buf, widths.next().expect("one width per buffer")))
}

/// Task `i`'s chunk of each view, or an empty slice for a view with fewer chunks.
///
/// # Safety
/// Each `i` is taken once per dispatch, inside a [`for_each`] body, and the buffers behind the views
/// stay borrowed until it returns.
unsafe fn task_chunks<'a, T, const N: usize>(views: &[Chunks<T>; N], i: usize) -> [&'a mut [T]; N] {
    // SAFETY: by the caller's contract, chunk `i` of each buffer is taken once, so the slices are disjoint.
    views.each_ref().map(|view| {
        if i < view.count() {
            unsafe { view.get(i) }
        } else {
            &mut []
        }
    })
}

/// Parallel `dst.chunks_mut(chunk).zip(src.chunks(chunk))`, for a kernel that
/// writes one table while reading another of the same length.
pub fn chunks_mut_zip<T: Send, S: Sync, F>(dst: &mut [T], src: &[S], chunk: usize, f: F)
where
    F: Fn(usize, &mut [T], &[S]) + Sync,
{
    assert_eq!(dst.len(), src.len(), "chunks_mut_zip: slices differ in length");
    chunks_mut(dst, chunk, |i, sub| {
        let start = i * chunk;
        f(i, sub, &src[start..start + sub.len()]);
    });
}

/// Parallel `data.iter_mut().enumerate().for_each(f)`, chunked by
/// [`recommended_chunk_size`]. Hands the closure each element's **global** index.
#[inline]
pub fn for_each_mut<T: Send, F>(data: &mut [T], f: F)
where
    F: Fn(usize, &mut T) + Sync,
{
    let chunk = recommended_chunk_size(data.len());
    chunks_mut(data, chunk, |chunk_index, values| {
        for (offset, slot) in values.iter_mut().enumerate() {
            f(chunk_index * chunk + offset, slot);
        }
    });
}

/// Parallel `for (i, slot) in dst.iter_mut().enumerate() { *slot = build(i) }`.
/// The in-place counterpart of [`map_collect`], which allocates.
#[inline]
pub fn fill<T: Send, F: Fn(usize) -> T + Sync>(dst: &mut [T], build: F) {
    for_each_mut(dst, |i, slot| *slot = build(i));
}

/// Parallel `(0..n_tasks).map(f).collect::<Vec<_>>()`: runs `f(i)` across the
/// pool and writes each result straight into the output at its own index: one
/// allocation, no `Option` slots, no per-worker intermediate vectors.
pub fn map_collect<T: Send, F: Fn(usize) -> T + Sync>(n_tasks: usize, f: F) -> Vec<T> {
    let mut out: Vec<T> = Vec::with_capacity(n_tasks);
    let base = SendPtr(out.as_mut_ptr());
    for_each(n_tasks, |i| {
        // SAFETY: distinct `i` write disjoint in-bounds slots, each exactly once,
        // and the dispatch blocks until every write is finished. A panic in `f`
        // leaks the slots written so far, which is acceptable: a task panic is
        // re-raised on the dispatcher and fails the proof.
        unsafe { base.add(i).write(f(i)) };
    });
    // SAFETY: every slot in `0..n_tasks` was initialized exactly once above.
    unsafe { out.set_len(n_tasks) };
    out
}

/// The smallest `i` in `0..n_tasks` with `pred(i)`, or `None`. Deterministic
/// regardless of how the claims fall, because the answer is the global minimum
/// rather than whichever hit landed first.
///
/// Workers publish hits into a shared minimum and stop a claim at any index past
/// it, so the search stops early without giving up determinism.
pub fn find_first<P: Fn(usize) -> bool + Sync>(n_tasks: usize, pred: P) -> Option<usize> {
    let best = AtomicUsize::new(usize::MAX);
    for_each_chunk(n_tasks, |start, end| {
        for i in start..end {
            if i >= best.load(Ordering::Relaxed) {
                return; // a smaller hit already exists
            }
            if pred(i) {
                best.fetch_min(i, Ordering::Relaxed);
                return; // later hits in this claim are larger
            }
        }
    });
    let index = best.load(Ordering::Relaxed);
    (index != usize::MAX).then_some(index)
}

/// One slot per cache line: a worker writes through its accumulator on the
/// per-item path, so a dense array would false-share the boundary lines. 128
/// rather than 64 for the same reason [`Line`] is, and because that is the line
/// itself on Apple silicon.
#[repr(align(128))]
struct Slot<S>(Option<S>);

/// Give each worker its own persistent `Option<S>` while it drains `0..n_tasks`:
/// `run(slot, start, end)` fires once per claim with that worker's slot, so state
/// accumulates across its claims. Returns the slots (the rest `None`) for the
/// caller to combine.
fn drain_into_slots<S: Send>(n_tasks: usize, run: impl Fn(&mut Option<S>, usize, usize) + Sync) -> Vec<Slot<S>> {
    let mut slots: Vec<Slot<S>> = (0..num_threads()).map(|_| Slot(None)).collect();
    let view = Chunks::new(&mut slots, 1);
    for_each_chunk(n_tasks, |start, end| {
        // SAFETY: `WORKER_ID.get() < num_threads()` is unique per live worker, so no other live borrow
        // covers its slot; `slots` outlives the dispatch.
        let slot = unsafe { view.get(WORKER_ID.get()) };
        run(&mut slot[0].0, start, end);
    });
    slots
}

/// Parallel map-reduce over `0..n_tasks`, i.e. `(0..n).map(map).reduce(identity,
/// reduce)`. Each worker folds its claimed indices into one local partial; the
/// partials combine on the dispatcher. Which indices a worker claims varies, so
/// `reduce` must be associative and commutative, with `identity()` neutral.
pub fn map_reduce<T, ID, M, R>(n_tasks: usize, identity: ID, map: M, reduce: R) -> T
where
    T: Send,
    ID: Fn() -> T,
    M: Fn(usize) -> T + Sync,
    R: Fn(T, T) -> T + Sync,
{
    let slots = drain_into_slots(n_tasks, |slot, start, end| {
        // Fold the claim into the worker's partial, seeded by the first `map` so
        // `identity` stays off the per-item path; touch the slot once per claim.
        *slot = (start..end).fold(slot.take(), |acc, i| {
            Some(acc.map_or_else(|| map(i), |partial| reduce(partial, map(i))))
        });
    });
    // `identity()` seeds the combine as a left identity, which makes the empty
    // and single-worker cases fall out without a special path.
    slots.into_iter().filter_map(|s| s.0).fold(identity(), &reduce)
}

/// Parallel fold-then-reduce: each worker builds one accumulator with `init`,
/// folds every index it claims into it, and the accumulators `combine` on the
/// dispatcher. Which indices a worker claims varies, so `combine` must be
/// associative and commutative, with `init()` neutral.
///
/// This is the shape for a reduction whose accumulator is itself a buffer (a
/// 64-slot bit-fold, say): the buffer is allocated once per worker rather than
/// once per item, and no two workers share a cache line.
pub fn fold_reduce<A, I, F, C>(n_tasks: usize, init: I, fold: F, combine: C) -> A
where
    A: Send,
    I: Fn() -> A + Sync,
    F: Fn(&mut A, usize) + Sync,
    C: Fn(A, A) -> A,
{
    map_reduce_with_state(n_tasks, || (), &init, |_, acc, i| fold(acc, i), combine)
}

/// Parallel reduce where each worker keeps reusable scratch beside its
/// accumulator, so the per-item body need not allocate. `(scratch, acc)` are
/// created once per worker and threaded through its claims; the accumulators
/// combine on the dispatcher. Which indices a worker claims varies, so `combine`
/// must be associative and commutative, with `init_acc()` neutral.
pub fn map_reduce_with_state<S, A, IS, IA, F, C>(n_tasks: usize, init_state: IS, init_acc: IA, fold: F, combine: C) -> A
where
    S: Send,
    A: Send,
    IS: Fn() -> S + Sync,
    IA: Fn() -> A + Sync,
    F: Fn(&mut S, &mut A, usize) + Sync,
    C: Fn(A, A) -> A,
{
    let slots = drain_into_slots(n_tasks, |slot, start, end| {
        let (state, acc) = slot.get_or_insert_with(|| (init_state(), init_acc()));
        for i in start..end {
            fold(state, acc, i);
        }
    });
    slots
        .into_iter()
        .filter_map(|s| s.0)
        .map(|(_, acc)| acc)
        .fold(init_acc(), &combine)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partial_start_releases_workers() {
        let mut first = None;
        let result = start_workers(
            3,
            || unreachable!(),
            |id, start| {
                if id == 2 {
                    return Err(std::io::ErrorKind::WouldBlock.into());
                }
                first = Some(std::thread::spawn(move || !started(start)));
                Ok(())
            },
        );
        assert!(matches!(result, Err(e) if e.kind() == std::io::ErrorKind::WouldBlock));
        assert!(first.unwrap().join().unwrap());
    }
}
