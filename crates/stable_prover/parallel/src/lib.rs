//! Fixed-size thread pool for flat data-parallel kernels.
//! Workers claim ranges from one shared counter, which also balances cores of different speeds.
//! Dispatches run on the calling thread alone until the thread count is fixed ([`set_num_threads`], [`num_threads`],
//! [`init`]); the first dispatch after starts the workers.
//! Dispatches cannot nest: a dispatch from a pool task panics, and one from a thread a task spawned can deadlock.
//! Task panics are resumed on the dispatcher after every worker has stopped.
//!
//! The pool's machinery reaches the operating system only through `os`: start a thread, wait on a 32-bit word, wake
//! its waiters. On Linux that is `pthread_create` and the futex system call.

use std::any::Any;
use std::cell::{Cell, UnsafeCell};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr::null_mut;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicUsize, Ordering};

/// Worker count including the dispatcher, `0` until fixed.
static NUM_THREADS: AtomicUsize = AtomicUsize::new(0);

/// Worker count including the dispatcher: [`set_num_threads`]'s, else fixed now to one per physical core (the logical
/// CPUs, halved where Linux says SMT is active: a second hardware thread per core slows a proof).
#[must_use]
pub fn num_threads() -> usize {
    match NUM_THREADS.load(Ordering::Relaxed) {
        0 => {
            let default = default_num_threads();
            match NUM_THREADS.compare_exchange(0, default, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => default,
                Err(set) => set,
            }
        }
        n => n,
    }
}

fn default_num_threads() -> usize {
    let logical = std::thread::available_parallelism().map_or(1, |n| n.get());
    let smt = std::fs::read_to_string("/sys/devices/system/cpu/smt/active").is_ok_and(|s| s.trim() == "1");
    if smt { (logical / 2).max(1) } else { logical }
}

/// Fixes [`num_threads`] before the pool starts; `0` fixes the default. Panics if it is already another.
pub fn set_num_threads(n: usize) {
    if n == 0 {
        let _ = num_threads();
        return;
    }
    let set = match NUM_THREADS.compare_exchange(0, n, Ordering::Relaxed, Ordering::Relaxed) {
        Ok(_) => n,
        Err(set) => set,
    };
    assert_eq!(set, n, "the thread pool already runs with {set} threads");
}

/// The tasks a partition offers the pool, enough to balance it: a constant, so that no result depends on the thread
/// count.
pub const TASKS: usize = 128;

/// How finely guided scheduling divides the remaining work.
const CLAIM_DIVISOR: usize = 4;

/// Largest range claimed in one scheduling step.
const MAX_CLAIM_BATCH: usize = 1 << 12;

/// A worker's stack, in bytes: the size `std::thread` gives by default.
const STACK: usize = 2 << 20;

thread_local! {
    static IN_TASK: Cell<bool> = const { Cell::new(false) };
}

/// A closure `f(start, end)` erased to a pointer to it and the one function that calls it. Unlike a `dyn Fn`, it
/// makes no vtable, which would hold a second copy of the closure's body, for a call by value.
#[derive(Clone, Copy)]
struct Task {
    data: *const (),
    call: unsafe fn(*const (), usize, usize),
}

impl Task {
    fn new<F: Fn(usize, usize) + Sync>(f: &F) -> Self {
        /// # Safety
        /// `data` points to a live `F`.
        unsafe fn call<F: Fn(usize, usize)>(data: *const (), start: usize, end: usize) {
            // SAFETY: the caller's contract.
            unsafe { (*data.cast::<F>())(start, end) }
        }
        Self {
            data: (f as *const F).cast(),
            call: call::<F>,
        }
    }

    /// # Safety
    /// The closure it was made from is still alive.
    unsafe fn run(self, start: usize, end: usize) {
        // SAFETY: the caller's contract.
        unsafe { (self.call)(self.data, start, end) }
    }
}

/// A work unit: its task over ranges tiling `0..n_tasks`, on `threads` workers. The dispatcher waits for every worker
/// to finish the job before it returns, so the closure outlives every call.
#[derive(Clone, Copy)]
struct Job {
    task: Task,
    n_tasks: usize,
    threads: usize,
}

/// The job before the first dispatch: no tasks.
unsafe fn no_task(_: *const (), _: usize, _: usize) {}

/// Idle spins before a worker or the dispatcher sleeps: back-to-back dispatches, the common case, then cost no
/// wake-up through the kernel, which on many cores is where the time goes.
const SPIN_LIMIT: u32 = 1 << 12;

/// Every worker takes part in every job: the dispatcher publishes a job only once each has finished the last, so a
/// worker's next generation is always one more than its last.
struct Pool {
    /// Serializes dispatchers: one driver at a time.
    lock: Lock,
    /// Whether the workers run; written under `lock`.
    started: AtomicBool,
    /// The current job, written under `lock` while every worker is between jobs.
    job: UnsafeCell<Job>,
    /// The current job's generation, the word the idle workers wait on.
    published: AtomicU32,
    /// Workers waiting on `published`, or about to.
    sleeping: AtomicU32,
    /// Workers still running the current job, the word the dispatcher waits on.
    running: AtomicU32,
    /// Next item index to claim; reset per dispatch.
    counter: AtomicUsize,
    /// The dispatch's first task-panic payload, boxed again to fit a pointer, re-raised by the dispatcher.
    panic: AtomicPtr<Box<dyn Any + Send>>,
}

// SAFETY: `job` is the only field not `Sync`. The dispatcher writes it under `lock` while every worker is between jobs
// (after `running` reached zero, before `published` moves), and a worker reads it only after seeing `published` move
// and before it decrements `running`; the closure behind its task is `Sync` and outlives those reads (see `Job`).
unsafe impl Sync for Pool {}

static POOL: Pool = Pool {
    lock: Lock(AtomicU32::new(0)),
    started: AtomicBool::new(false),
    job: UnsafeCell::new(Job {
        task: Task {
            data: std::ptr::null(),
            call: no_task,
        },
        n_tasks: 0,
        threads: 1,
    }),
    published: AtomicU32::new(0),
    sleeping: AtomicU32::new(0),
    running: AtomicU32::new(0),
    counter: AtomicUsize::new(0),
    panic: AtomicPtr::new(null_mut()),
};

/// A lock on a 32-bit word: `0` free, `1` held, `2` held and maybe waited on.
struct Lock(AtomicU32);

/// [`Lock`] held until dropped.
struct Held<'a>(&'a Lock);

impl Lock {
    fn lock(&self) -> Held<'_> {
        if self
            .0
            .compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            while self.0.swap(2, Ordering::Acquire) != 0 {
                os::wait(&self.0, 2);
            }
        }
        Held(self)
    }
}

impl Drop for Held<'_> {
    fn drop(&mut self) {
        if self.0.0.swap(0, Ordering::Release) == 2 {
            os::wake(&self.0.0);
        }
    }
}

/// Idempotent warm-up: fix the thread count, start the workers and run one empty dispatch, which waits for every
/// worker, so the pool exists before any timed work.
pub fn init() {
    for_each(num_threads(), |_| {});
}

fn worker_main() -> ! {
    let pool = &POOL;
    IN_TASK.set(true); // a worker only ever runs tasks
    // Workers start before the first job is published.
    let mut seen = 0;
    loop {
        spin_while(|| pool.published.load(Ordering::Acquire) == seen);
        while pool.published.load(Ordering::Acquire) == seen {
            // The dispatcher reads `sleeping` after it moves `published`: it wakes this worker, or the wait sees the
            // move and returns at once.
            pool.sleeping.fetch_add(1, Ordering::SeqCst);
            os::wait(&pool.published, seen);
            pool.sleeping.fetch_sub(1, Ordering::SeqCst);
        }
        seen = pool.published.load(Ordering::Acquire);
        // SAFETY: see `Pool`'s `Sync`.
        let job = unsafe { *pool.job.get() };
        drain(pool, job);
        if pool.running.fetch_sub(1, Ordering::AcqRel) == 1 {
            os::wake(&pool.running);
        }
    }
}

/// Spin while `busy` holds, at most [`SPIN_LIMIT`] times.
fn spin_while(busy: impl Fn() -> bool) {
    for _ in 0..SPIN_LIMIT {
        if !busy() {
            return;
        }
        std::hint::spin_loop();
    }
}

/// Claim and run item ranges until the counter is exhausted. Each claim takes
/// `remaining / (CLAIM_DIVISOR · workers)`, clamped to `1..=`[`MAX_CLAIM_BATCH`]: big early
/// claims cut counter contention, and the proportional shrink keeps the tail
/// balanced across cores of different speeds.
fn drain(pool: &Pool, job: Job) {
    let n = job.n_tasks;
    // Catch a task panic so it cannot unwind out of a worker, which would leave the dispatcher waiting.
    let result = catch_unwind(AssertUnwindSafe(|| {
        loop {
            let observed = pool.counter.load(Ordering::Relaxed);
            if observed >= n {
                break;
            }
            let batch = ((n - observed) / (job.threads * CLAIM_DIVISOR)).clamp(1, MAX_CLAIM_BATCH);
            let start = pool.counter.fetch_add(batch, Ordering::Relaxed);
            if start >= n {
                break;
            }
            // SAFETY: the dispatcher keeps the closure alive until every worker has finished the job.
            unsafe { job.task.run(start, (start + batch).min(n)) };
        }
    }));
    if let Err(payload) = result {
        let payload = Box::into_raw(Box::new(payload));
        if pool
            .panic
            .compare_exchange(null_mut(), payload, Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            // SAFETY: `payload` is the box just leaked, never published. Keep the first.
            drop(unsafe { Box::from_raw(payload) });
        }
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
    dispatch(n_tasks, Task::new(&f));
}

/// [`for_each_chunk`] with the closure erased: every dispatch goes through this one function, out of line, so the
/// pool's machinery stays apart from the tasks it runs.
#[inline(never)]
fn dispatch(n_tasks: usize, task: Task) {
    assert!(!IN_TASK.get(), "nested parallel dispatch from inside a pool task");
    // The caller runs tasks too, inline or as worker 0, so nesting panics on every path.
    let _task = InTask::enter();

    let threads = NUM_THREADS.load(Ordering::Relaxed);
    if threads <= 1 || n_tasks <= 1 {
        if n_tasks > 0 {
            // SAFETY: the caller's closure lives until this returns.
            unsafe { task.run(0, n_tasks) };
        }
        return;
    }

    let pool = &POOL;
    let guard = pool.lock.lock();
    if !pool.started.load(Ordering::Relaxed) {
        // The dispatcher is worker 0.
        for _ in 1..threads {
            os::spawn();
        }
        pool.started.store(true, Ordering::Relaxed);
    }

    let job = Job { task, n_tasks, threads };
    // SAFETY: see `Pool`'s `Sync`.
    unsafe { *pool.job.get() = job };
    pool.counter.store(0, Ordering::Relaxed);
    pool.running.store((threads - 1) as u32, Ordering::Relaxed);
    pool.published.fetch_add(1, Ordering::SeqCst);
    // The spinning workers see the new generation by themselves.
    if pool.sleeping.load(Ordering::SeqCst) > 0 {
        os::wake(&pool.published);
    }

    drain(pool, job); // the dispatcher runs as worker 0
    spin_while(|| pool.running.load(Ordering::Acquire) > 0);
    loop {
        let running = pool.running.load(Ordering::Acquire);
        if running == 0 {
            break;
        }
        os::wait(&pool.running, running);
    }

    // Re-raise the first task panic after releasing the lock, so the pool stays usable.
    let panicked = pool.panic.swap(null_mut(), Ordering::Acquire);
    drop(guard);
    if !panicked.is_null() {
        // SAFETY: `drain` published it from `Box::into_raw`, and the swap took it out.
        resume_unwind(*unsafe { Box::from_raw(panicked) });
    }
}

/// What the pool needs of the operating system. `wait(word, expected)` returns once `word` may differ from
/// `expected`, possibly at once; `wake(word)` wakes every thread waiting on `word`.
#[cfg(target_os = "linux")]
mod os {
    use std::sync::atomic::AtomicU32;

    /// Start a pool worker on a thread of its own, with a [`super::STACK`]-byte stack. It is never joined.
    pub fn spawn() {
        extern "C" fn start(_: *mut libc::c_void) -> *mut libc::c_void {
            super::worker_main()
        }
        // SAFETY: `attr` is initialized before its use and destroyed after, and `thread` is written by
        // `pthread_create`; `start` takes no data.
        let started = unsafe {
            let mut attr: libc::pthread_attr_t = std::mem::zeroed();
            let mut thread: libc::pthread_t = 0;
            let started = libc::pthread_attr_init(&mut attr) == 0
                && libc::pthread_attr_setstacksize(&mut attr, super::STACK) == 0
                && libc::pthread_create(&mut thread, &attr, start, std::ptr::null_mut()) == 0;
            libc::pthread_attr_destroy(&mut attr);
            started
        };
        assert!(started, "failed to spawn a pool worker");
    }

    pub fn wait(word: &AtomicU32, expected: u32) {
        // SAFETY: `word` is a live aligned 32-bit word; the kernel only reads it. Every outcome (woken, `word` not
        // `expected`, interrupted) returns, which `wait` allows.
        unsafe {
            libc::syscall(
                libc::SYS_futex,
                word.as_ptr(),
                libc::FUTEX_WAIT | libc::FUTEX_PRIVATE_FLAG,
                expected,
                std::ptr::null::<libc::timespec>(),
            )
        };
    }

    pub fn wake(word: &AtomicU32) {
        // SAFETY: `word` is a live aligned 32-bit word; waking touches no memory.
        unsafe {
            libc::syscall(
                libc::SYS_futex,
                word.as_ptr(),
                libc::FUTEX_WAKE | libc::FUTEX_PRIVATE_FLAG,
                i32::MAX,
            )
        };
    }
}

/// What the pool needs of the operating system, from the standard library: every word shares one condition variable.
#[cfg(not(target_os = "linux"))]
mod os {
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Condvar, Mutex};

    static LOCK: Mutex<()> = Mutex::new(());
    static WOKEN: Condvar = Condvar::new();

    pub fn spawn() {
        std::thread::Builder::new()
            .stack_size(super::STACK)
            .spawn(|| {
                super::worker_main();
            })
            .expect("failed to spawn a pool worker");
    }

    pub fn wait(word: &AtomicU32, expected: u32) {
        let guard = LOCK.lock().unwrap();
        if word.load(Ordering::SeqCst) == expected {
            drop(WOKEN.wait(guard).unwrap());
        }
    }

    pub fn wake(_: &AtomicU32) {
        // Taking the lock orders this wake after a waiter's check of its word.
        drop(LOCK.lock().unwrap());
        WOKEN.notify_all();
    }
}

/// `f(i)` for every `i` in `0..n_tasks`, in parallel.
pub fn for_each<F: Fn(usize) + Sync>(n_tasks: usize, f: F) {
    for_each_chunk(n_tasks, move |start, end| {
        for i in start..end {
            f(i);
        }
    });
}

/// A base `*mut` that can cross into the task closures. Sound only because
/// callers partition the allocation by item index; every dereference site
/// restates that.
struct SendPtr<T>(*mut T);

// SAFETY: `SendPtr` grants no access by itself; every dereference is inside an
// `unsafe` block whose comment establishes that the range being touched belongs
// to exactly one task, and the elements it reaches may move to that task's thread.
unsafe impl<T: Send> Send for SendPtr<T> {}
unsafe impl<T: Send> Sync for SendPtr<T> {}

impl<T> SendPtr<T> {
    /// Offset the base by `n` elements.
    ///
    /// # Safety
    /// `n` stays inside the allocation, and any write targets a slot no concurrent task touches.
    #[inline]
    unsafe fn add(&self, n: usize) -> *mut T {
        unsafe { self.0.add(n) }
    }
}

/// Parallel `data.chunks_mut(chunk).enumerate().for_each(f)`; the final chunk may
/// be shorter.
pub fn chunks_mut<T: Send, F>(data: &mut [T], chunk: usize, f: F)
where
    F: Fn(usize, &mut [T]) + Sync,
{
    let view = Chunks::new(data, chunk);
    // SAFETY: the dispatch runs each task `i` once, and `data` stays borrowed until it returns.
    for_each(view.count, move |i| f(i, unsafe { view.get(i) }));
}

/// A `chunks_mut` view that can be handed to tasks: `get(i)` is item `i`'s slice.
struct Chunks<T> {
    base: SendPtr<T>,
    width: usize,
    len: usize,
    /// Number of chunks.
    count: usize,
}

impl<T> Chunks<T> {
    /// View `data` as `len.div_ceil(width)` chunks of `width` (the last shorter).
    fn new(data: &mut [T], width: usize) -> Self {
        assert!(width > 0, "chunk width must be non-zero");
        Self {
            base: SendPtr(data.as_mut_ptr()),
            width,
            len: data.len(),
            count: data.len().div_ceil(width),
        }
    }

    /// Chunk `i`.
    ///
    /// # Safety
    /// `i < self.count`, no other live borrow covers chunk `i`, and the
    /// underlying buffer outlives `'a`. Calling this once per `i` inside a
    /// [`for_each`] body satisfies all three.
    #[inline]
    unsafe fn get<'a>(&self, i: usize) -> &'a mut [T] {
        let start = i * self.width;
        debug_assert!(start < self.len);
        unsafe { std::slice::from_raw_parts_mut(self.base.add(start), self.width.min(self.len - start)) }
    }
}

/// [`fold_reduce`] over the chunks of `N` buffers: task `i` gets chunk `i` of each, so a kernel writing several
/// tables takes its slices of all of them.
///
/// Buffer `k` is cut into chunks of `widths[k]`, the last shorter. There are as many tasks as the
/// buffer with the most chunks has, and a buffer with fewer gives an empty slice to the tasks past its end.
#[cfg_attr(leanvm_fv, inline(never))]
pub fn map_reduce_chunks_mut<T, const N: usize, A, I, F, C>(
    bufs: [&mut [T]; N],
    widths: [usize; N],
    init: I,
    fold: F,
    combine: C,
) -> A
where
    T: Send,
    A: Send,
    I: Fn() -> A + Sync,
    F: Fn(&mut A, usize, [&mut [T]; N]) + Sync,
    C: Fn(A, A) -> A,
{
    let mut widths = widths.into_iter();
    let views = bufs.map(|buf| Chunks::new(buf, widths.next().expect("one width per buffer")));
    let n_tasks = views.iter().map(|view| view.count).max().unwrap_or(0);
    fold_reduce(
        n_tasks,
        init,
        |acc, i| {
            // SAFETY: the dispatch runs each task `i` once, and `bufs` stays borrowed until it returns, so chunk `i`
            // of each buffer is taken once and the slices are disjoint.
            let chunks = views.each_ref().map(|view| {
                if i < view.count {
                    unsafe { view.get(i) }
                } else {
                    &mut []
                }
            });
            fold(acc, i, chunks);
        },
        combine,
    )
}

/// Parallel `for (i, slot) in dst.iter_mut().enumerate() { *slot = build(i) }`.
/// The in-place counterpart of [`map_collect`], which allocates.
pub fn fill<T: Send, F: Fn(usize) -> T + Sync>(dst: &mut [T], build: F) {
    chunks_mut(dst, 1, |i, slot| slot[0] = build(i));
}

/// `n` copies of `value`, written in parallel: a large buffer's first pass over memory is spread across the pool.
pub fn filled<T: Copy + Send + Sync>(n: usize, value: T) -> Vec<T> {
    map_collect(n, |_| value)
}

/// Parallel `(0..n_tasks).map(f).collect::<Vec<_>>()`: runs `f(i)` across the
/// pool and writes each result straight into the output at its own index: one
/// allocation, no `Option` slots, no per-worker intermediate vectors.
#[cfg_attr(leanvm_fv, inline(never))]
pub fn map_collect<T: Send, F: Fn(usize) -> T + Sync>(n_tasks: usize, f: F) -> Vec<T> {
    let mut out: Vec<T> = Vec::with_capacity(n_tasks);
    let base = SendPtr(out.as_mut_ptr());
    for_each(n_tasks, move |i| {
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

/// The smallest `i` in `0..n_tasks` with `pred(i)`, or `None`: each [`fold_reduce`] block tests its indices in order up
/// to its first hit.
pub fn find_first<P: Fn(usize) -> bool + Sync>(n_tasks: usize, pred: P) -> Option<usize> {
    fold_reduce(
        n_tasks,
        || None,
        |first, i| {
            if first.is_none() && pred(i) {
                *first = Some(i);
            }
        },
        Option::or,
    )
}

/// Block `b` of `0..n` cut into `blocks`, out of line: one copy for every fold.
#[inline(never)]
fn block(b: usize, n: usize, blocks: usize) -> std::ops::Range<usize> {
    b * n / blocks..(b + 1) * n / blocks
}

/// Parallel fold-then-reduce: `0..n_tasks` is cut into [`TASKS`] blocks (or `n_tasks` of one index), each block folds
/// its indices in order into an accumulator of its own, built with `init`, and the accumulators `combine` on the
/// dispatcher in block order, from `init()`.
///
/// This is the shape for a reduction whose accumulator is itself a buffer (a 64-slot bit-fold, say): the buffer is
/// allocated once per block rather than once per item. Scratch a block reuses across items rides in the accumulator
/// too, `combine` keeping either side's.
#[cfg_attr(leanvm_fv, inline(never))]
pub fn fold_reduce<A, I, F, C>(n_tasks: usize, init: I, fold: F, combine: C) -> A
where
    A: Send,
    I: Fn() -> A + Sync,
    F: Fn(&mut A, usize) + Sync,
    C: Fn(A, A) -> A,
{
    let blocks = n_tasks.min(TASKS);
    let accs = map_collect(blocks, |b| {
        let mut acc = init();
        for i in block(b, n_tasks, blocks) {
            fold(&mut acc, i);
        }
        acc
    });
    accs.into_iter().fold(init(), combine)
}

/// Parallel map-reduce over `0..n_tasks`, i.e. `(0..n).map(map).fold(identity(), reduce)`. Each block of
/// [`fold_reduce`] folds its indices into one partial from `identity()`; the partials combine on the dispatcher, so
/// `reduce` must be associative, with `identity()` neutral.
#[cfg_attr(leanvm_fv, inline(never))]
pub fn map_reduce<T, ID, M, R>(n_tasks: usize, identity: ID, map: M, reduce: R) -> T
where
    T: Copy + Send,
    ID: Fn() -> T + Sync,
    M: Fn(usize) -> T + Sync,
    R: Fn(T, T) -> T + Sync,
{
    fold_reduce(
        n_tasks,
        identity,
        |partial, i| *partial = reduce(*partial, map(i)),
        &reduce,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "already runs")]
    fn a_fixed_count_refuses_another() {
        set_num_threads(num_threads());
        set_num_threads(num_threads() + 1);
    }
}
