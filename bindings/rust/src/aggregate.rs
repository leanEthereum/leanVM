//! Recursive aggregation of leanXMSS and leanSPHINCS signatures and of leanPCS opening proofs into one
//! leanVM proof.
//!
//! It is the argument-based multi-signature of Drake, Khovratovich, Kudinov and Wagner.
//!
//! - Paper: "Hash-Based Multi-Signatures for Post-Quantum Ethereum", IACR Communications in Cryptology 2(1), 2025.
//! - Construction 4: an aggregate is a succinct argument of knowledge of every signature.
//! - Theorem 2: it is as unforgeable as the signatures, given adaptive knowledge soundness.
//!
//! An encoded aggregate is the proof alone: the claims, the leanPCS statements and the DA commitment
//! travel separately, and a receiver checks the proof against those it expects.

use std::collections::BTreeSet;
use std::fmt;
use std::mem::MaybeUninit;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::mpsc::{self, Sender};
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError, TryLockError};
use std::thread::JoinHandle;

use lean_vm::{AggregateClaims, AggregateError, AggregateProof, OutputClaims, MAX_RECURSIONS};
pub use lean_vm::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, PROTOCOL_VERSION};

use crate::da::{BlobMatrix, Commitment};
use crate::{leanpcs, sphincs, xmss, Error, Message};

/// The most children one aggregation recurses over.
pub const MAX_CHILDREN: usize = MAX_RECURSIONS;

// `Error::InvalidLogInvRate`'s message and the bindings name these bounds.
const _: () = assert!(MIN_LOG_INV_RATE == 1 && MAX_LOG_INV_RATE == 4);

/// The pool's thread count, once it runs, or why it could not start.
static POOL: OnceLock<Result<usize, String>> = OnceLock::new();

/// How long memory stays after the last aggregation, one Ethereum slot: an aggregation in that time
/// reuses it.
#[cfg(unix)]
const KEEP: std::time::Duration = std::time::Duration::from_secs(12);

/// Lets one aggregation or warm-up run at a time, and holds the release that follows the last
/// aggregation.
static MEMORY: Mutex<Option<Release>> = Mutex::new(None);

/// A release that waits [`KEEP`], unless dropping `cancel` cancels it.
pub(crate) struct Release {
    thread: JoinHandle<()>,
    cancel: Sender<()>,
}

/// Locks [`MEMORY`], after cancelling the pending release, or waiting for it to end if it already
/// runs.
pub(crate) fn memory() -> MutexGuard<'static, Option<Release>> {
    let mut memory = lock(&MEMORY);
    cancel_release(&mut memory);
    memory
}

/// Cancels the pending release, or waits for it to end if it already runs. Returns whether there
/// was one.
fn cancel_release(memory: &mut Option<Release>) -> bool {
    let Some(Release { thread, cancel }) = memory.take() else {
        return false;
    };
    drop(cancel);
    let _ = thread.join();
    true
}

/// Starts the release again once memory was freed outside a prover call, as when a leanPCS
/// commitment is dropped unopened. It never waits for a prover call.
pub(crate) fn release_freed() {
    // A forked child has none of the parent's threads, and its own memory only.
    if unclaimed_or_ours(&POOL_OWNER).is_err() {
        return;
    }
    let mut memory = match MEMORY.try_lock() {
        Ok(memory) => memory,
        Err(TryLockError::Poisoned(memory)) => memory.into_inner(),
        // A prover call runs: its end starts the release.
        Err(TryLockError::WouldBlock) => return,
    };
    // No release after `warm_memory`: the memory stays for the next prover call.
    if cancel_release(&mut memory) {
        *memory = release_later();
    }
}

/// The process that started the pool, and the one building the guest (`BUILT` once built), each
/// set before it starts: a child forked since inherits their state but not the threads running them.
static POOL_OWNER: AtomicU32 = AtomicU32::new(0);
static GUEST_OWNER: AtomicU32 = AtomicU32::new(0);
const BUILT: u32 = u32::MAX;

/// Starts the prover pool with `threads` threads (0: one per physical core) and builds the aggregation
/// guest, once per process.
///
/// # Errors
///
/// - Fails when `threads` exceeds the machine's parallelism.
/// - Fails when the pool already runs with another thread count.
/// - Fails in a process forked while or after its parent started the pool.
/// - Fails when the library's thread or the prover's threads do not start.
pub fn setup(threads: usize) -> Result<(), Error> {
    let max = std::thread::available_parallelism().map_or(1, usize::from);
    if threads > max {
        return Err(Error::TooManyThreads { threads, max });
    }
    let running = on_library_thread(move || start(threads))?;
    if running != threads {
        return Err(Error::SetupThreads { running, threads });
    }
    Ok(())
}

/// When `on`, lower peak memory, slower proving. Off by default.
pub fn set_low_memory(on: bool) {
    lean_vm::set_low_memory(on);
}

/// Prepares `bytes` of memory so that the next aggregation runs faster. The memory stays until 12
/// seconds after the next aggregation or leanPCS `commit` or `open` ends. Call [`setup`] first to
/// choose the thread count. Does nothing on Windows.
///
/// # Errors
///
/// Fails when `bytes` is too large to reserve, in a process forked after the prover started, or
/// when the library's thread or the prover's threads do not start. A size above `isize::MAX`
/// fails before the library's thread starts; a smaller one the allocator refuses fails on that
/// thread, after which a process forked from this one cannot prove, as after [`setup`].
pub fn warm_memory(bytes: usize) -> Result<(), Error> {
    if cfg!(not(unix)) {
        return Ok(());
    }
    // No vector holds more: refused here, the call leaves the pool unclaimed.
    isize::try_from(bytes).map_err(|_| Error::WarmMemory { bytes })?;
    // On the thread that allocates an aggregation's buffers.
    on_library_thread(move || {
        let mut buffer: Vec<u8> = Vec::new();
        // Reserved before `start` fixes the thread count.
        buffer
            .try_reserve_exact(bytes)
            .map_err(|_| Error::WarmMemory { bytes })?;
        start(0)?;
        let _memory = memory();
        touch(&mut buffer.spare_capacity_mut()[..bytes]);
        Ok(())
    })
}

pub(crate) fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Writes one byte per 4 KiB page of `buffer`, on the prover's threads.
fn touch(buffer: &mut [MaybeUninit<u8>]) {
    // Left uninitialized: zeroing it would write it all on one thread.
    let chunks: Vec<Mutex<&mut [MaybeUninit<u8>]>> =
        buffer.chunks_mut(2 << 20).map(Mutex::new).collect();
    lean_vm::__map_collect(chunks.len(), |i| {
        for page in lock(&chunks[i]).chunks_mut(4096) {
            page[0] = MaybeUninit::new(0);
        }
    });
    // Keeps the compiler from dropping the writes.
    std::hint::black_box(&chunks);
}

/// Holds [`MEMORY`] during a prover call (an aggregation, a leanPCS `commit` or `open`), and starts
/// the release when it ends, even on failure.
pub(crate) struct Proving(pub(crate) MutexGuard<'static, Option<Release>>);

impl Drop for Proving {
    fn drop(&mut self) {
        *self.0 = release_later();
    }
}

/// Returns freed memory to the kernel [`KEEP`] from now, on another thread, unless cancelled.
#[cfg(unix)]
fn release_later() -> Option<Release> {
    let (cancel, cancelled) = std::sync::mpsc::channel();
    let spawned = std::thread::Builder::new()
        .name("lean-pq-release".to_owned())
        .spawn(move || {
            if cancelled.recv_timeout(KEEP) == Err(std::sync::mpsc::RecvTimeoutError::Timeout) {
                allocator::release();
            }
        });
    spawned
        .map(|thread| Release { thread, cancel })
        .inspect_err(|_| allocator::release())
        .ok()
}

/// Windows keeps the system allocator.
#[cfg(not(unix))]
fn release_later() -> Option<Release> {
    None
}

/// Builds the guest and starts the pool, on the library's thread: the pool's dispatcher.
pub(crate) fn start(threads: usize) -> Result<usize, Error> {
    build_guest()?;
    POOL.get_or_init(|| lean_vm::setup(threads).map(|()| threads))
        .clone()
        .map_err(|reason| Error::Thread { reason })
}

/// Builds the aggregation guest, which decoding, verifying and proving read, unless another process
/// is building it. Runs on a thread with a [`STACK`] stack.
fn build_guest() -> Result<(), Error> {
    claim(&GUEST_OWNER)?;
    if GUEST_OWNER.load(Ordering::Acquire) != BUILT {
        aggregation::unified_guest();
        GUEST_OWNER.store(BUILT, Ordering::Release);
    }
    Ok(())
}

#[cfg(all(
    target_os = "linux",
    target_pointer_width = "64",
    target_endian = "little",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
/// The aggregation guest's program, prepared once for the proved verifier (`proved_vm::prepare`),
/// unless another process is preparing it.
fn prepared_guest() -> Result<&'static proved_vm::Prepared, Error> {
    static OWNER: AtomicU32 = AtomicU32::new(0);
    static PREPARED: OnceLock<proved_vm::Prepared> = OnceLock::new();
    claim(&OWNER)?;
    let prepared = PREPARED
        .get_or_init(|| proved_vm::prepare(aggregation::unified_guest().stacked_bytecode()));
    OWNER.store(BUILT, Ordering::Release);
    Ok(prepared)
}

/// Fails in a process forked from the one that claimed `owner`.
fn unclaimed_or_ours(owner: &AtomicU32) -> Result<(), Error> {
    match owner.load(Ordering::Acquire) {
        0 | BUILT => Ok(()),
        pid if pid == std::process::id() => Ok(()),
        _ => Err(Error::ForkedAfterSetup),
    }
}

fn claim(owner: &AtomicU32) -> Result<(), Error> {
    let pid = std::process::id();
    match owner.compare_exchange(0, pid, Ordering::AcqRel, Ordering::Acquire) {
        Err(other) if other != pid && other != BUILT => Err(Error::ForkedAfterSetup),
        _ => Ok(()),
    }
}

/// Proves raw signatures, raw leanPCS opening proofs and child aggregates together as one aggregate.
///
/// ```text
///     claims(result)     = claims(children) + claims(raw inputs)
///                          sorted, one entry per (public key, message)
///     statements(result) = statements(children) + the statement of the raw opening proofs' claims
///                          sorted, one entry per statement
/// ```
///
/// - `leanpcs_opening_proofs` holds the claims of at most one statement, in order, each with its
///   opening proof. The result proves their [`leanpcs::statement`], not the claims. To prove several
///   statements, aggregate each on its own and pass the aggregates as children.
/// - With `blobs`, the result proves them encoded and carries their DA commitment. Without, it
///   carries the first child's that has one, if any.
/// - `log_inv_rate` (1 to 4) sets the proof's rate to `2^-log_inv_rate`: higher gives a smaller
///   proof but slower proving and more memory.
/// - Raw signatures and raw opening proofs are verified first, so a bad one is named by its index.
/// - The proof re-verifies each child.
/// - Proofs run one at a time per process, on a thread of the library's own. The caller's stack
///   holds the raw signatures' verification, as [`xmss::PublicKey::verify`] and
///   [`sphincs::PublicKey::verify`] run it: leanSPHINCS's needs more.
///
/// # Errors
///
/// - Fails when `log_inv_rate` is not 1 to 4.
/// - Fails when more than 32 children are given, or when the node is past the size budget.
/// - Fails when `leanpcs_opening_proofs` holds more than
///   [`leanpcs::MAX_CLAIMS_PER_STATEMENT`](crate::leanpcs::MAX_CLAIMS_PER_STATEMENT) opening proofs.
/// - Fails when a raw signature does not verify, naming its list and index.
/// - Fails when a raw leanPCS opening proof does not verify, naming its index.
/// - Fails in a process forked while or after its parent started the pool.
/// - Fails when the library's thread or the prover's threads do not start.
pub fn aggregate(
    children: &[&Aggregate],
    xmss: &[(xmss::PublicKey, Message, xmss::Signature)],
    sphincs: &[(sphincs::PublicKey, Message, sphincs::Signature)],
    leanpcs_opening_proofs: &[(leanpcs::Claim, Vec<u8>)],
    blobs: Option<&BlobMatrix>,
    log_inv_rate: usize,
) -> Result<Aggregate, Error> {
    prove(
        children,
        xmss,
        sphincs,
        leanpcs_opening_proofs,
        blobs,
        None,
        log_inv_rate,
    )
}

/// [`aggregate`], but the result proves exactly these claims and these leanPCS statements, in any
/// order, a repeat counting once, and carries `da_commitment`. Raw signatures and raw opening proofs
/// whose claims and statements it drops are still verified and proven.
///
/// # Errors
///
/// As [`aggregate`]'s, and the prover rejects a claim or a statement the inputs do not cover, a DA
/// commitment other than the blobs' when there are blobs, and otherwise one no child carries.
#[allow(clippy::too_many_arguments)] // the public API's inputs
pub fn aggregate_only(
    children: &[&Aggregate],
    xmss: &[(xmss::PublicKey, Message, xmss::Signature)],
    sphincs: &[(sphincs::PublicKey, Message, sphincs::Signature)],
    xmss_claims: &[(xmss::PublicKey, Message)],
    sphincs_claims: &[(sphincs::PublicKey, Message)],
    leanpcs_opening_proofs: &[(leanpcs::Claim, Vec<u8>)],
    leanpcs_statements: &[leanpcs::Statement],
    blobs: Option<&BlobMatrix>,
    da_commitment: Option<&Commitment>,
    log_inv_rate: usize,
) -> Result<Aggregate, Error> {
    prove(
        children,
        xmss,
        sphincs,
        leanpcs_opening_proofs,
        blobs,
        Some(exact_claims(
            xmss_claims,
            sphincs_claims,
            leanpcs_statements,
            da_commitment,
        )),
        log_inv_rate,
    )
}

fn prove(
    children: &[&Aggregate],
    xmss: &[(xmss::PublicKey, Message, xmss::Signature)],
    sphincs: &[(sphincs::PublicKey, Message, sphincs::Signature)],
    leanpcs_opening_proofs: &[(leanpcs::Claim, Vec<u8>)],
    blobs: Option<&BlobMatrix>,
    only: Option<AggregateClaims>,
    log_inv_rate: usize,
) -> Result<Aggregate, Error> {
    if !(MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(Error::InvalidLogInvRate { log_inv_rate });
    }
    // A forked child fails before verifying anything; `on_library_thread` claims the pool once the
    // inputs pass.
    unclaimed_or_ours(&POOL_OWNER)?;
    if children.len() > MAX_CHILDREN {
        return Err(Error::TooManyChildren {
            count: children.len(),
            max: MAX_CHILDREN,
        });
    }
    let leanpcs_statement = (!leanpcs_opening_proofs.is_empty())
        .then(|| leanpcs::statement_of(leanpcs_opening_proofs.iter().map(|(claim, _)| claim)))
        .transpose()?;
    // An invalid signature would otherwise surface as a failed proof; checking first names it.
    for (index, (public_key, message, signature)) in xmss.iter().enumerate() {
        public_key
            .verify(message, signature)
            .map_err(|_| Error::InvalidXmssInput {
                index,
                leaf_index: signature.leaf_index(),
            })?;
    }
    for (index, (public_key, message, signature)) in sphincs.iter().enumerate() {
        public_key
            .verify(message, signature)
            .map_err(|_| Error::InvalidSphincsInput { index })?;
    }
    leanpcs::verify_opening_proofs(leanpcs_opening_proofs)?;
    let children: Vec<_> = children
        .iter()
        .map(|child| (child.claims.clone(), child.proof.clone()))
        .collect();
    let xmss: Vec<_> = xmss
        .iter()
        .map(|(public_key, message, signature)| (public_key.0, *message, signature.0.clone()))
        .collect();
    let sphincs: Vec<_> = sphincs
        .iter()
        .map(|(public_key, message, signature)| (public_key.0, *message, signature.0.clone()))
        .collect();
    let leanpcs_opening_proofs: Vec<_> = leanpcs_opening_proofs
        .iter()
        .map(|(claim, opening_proof)| (claim.0.clone(), opening_proof.clone()))
        .collect();
    // `start` fixes the thread count, so a request the prover refuses for its claims fails first.
    covered(
        xmss.iter().map(|(key, message, _)| (*key, *message)),
        children.iter().map(|(claims, _)| &claims.lean_xmss[..]),
        only.as_ref().map(|claims| &claims.lean_xmss[..]),
    )?;
    covered(
        sphincs.iter().map(|(key, message, _)| (*key, *message)),
        children.iter().map(|(claims, _)| &claims.lean_sphincs[..]),
        only.as_ref().map(|claims| &claims.lean_sphincs[..]),
    )?;
    covered(
        leanpcs_statement.into_iter(),
        children.iter().map(|(claims, _)| &claims.lean_pcs[..]),
        only.as_ref().map(|claims| &claims.lean_pcs[..]),
    )?;
    if let Some(only) = &only {
        carried(blobs, &children, only.da_commitment)?;
    }
    let blobs = blobs.map(|matrix| matrix.0.clone());
    on_library_thread(move || {
        start(0)?;
        let _proving = Proving(memory());
        let output = only.as_ref().map_or(OutputClaims::All, OutputClaims::Only);
        let (claims, proof) = lean_vm::aggregate(
            &children,
            xmss,
            sphincs,
            leanpcs_opening_proofs,
            blobs.as_deref(),
            output,
            log_inv_rate,
        )
        .map_err(|reason| Error::Aggregation {
            reason: reason.to_string(),
        })?;
        Ok(Aggregate { claims, proof })
    })
}

/// The stack of the library's threads: Linux's default for a main thread, far more than building
/// the guest, proving or verifying an aggregate uses.
const STACK: usize = 8 << 20;

/// A call that [`on_library_thread`] runs.
type Job = Box<dyn FnOnce() + Send>;

/// Sends calls to the library's thread, once started. The thread lives as long as the process: as
/// the pool's dispatcher it keeps its allocator arena's memory, its thread-local buffers and the
/// scheduling class the pool gives it from one aggregation to the next.
static LIBRARY: Mutex<Option<Sender<Job>>> = Mutex::new(None);

/// Runs `f` on the library's thread, with a [`STACK`] stack, and waits for it, so that the caller's
/// stack may be small, as a JVM's or a musl thread's. A panic resumes on the caller.
///
/// Claims the pool first, so that a process forked since, which has no such thread, fails.
pub(crate) fn on_library_thread<T: Send + 'static>(
    f: impl FnOnce() -> Result<T, Error> + Send + 'static,
) -> Result<T, Error> {
    claim(&POOL_OWNER)?;
    let (reply, result) = mpsc::sync_channel(1);
    let jobs = library()?;
    let stopped = || Error::Thread {
        reason: "the library's thread stopped".to_owned(),
    };
    jobs.send(Box::new(move || {
        let _ = reply.send(catch_unwind(AssertUnwindSafe(f)));
    }))
    .map_err(|_| stopped())?;
    result
        .recv()
        .map_err(|_| stopped())?
        .unwrap_or_else(|panic| resume_unwind(panic))
}

/// Starts the library's thread unless it runs.
fn library() -> Result<Sender<Job>, Error> {
    let mut library = lock(&LIBRARY);
    if let Some(jobs) = &*library {
        return Ok(jobs.clone());
    }
    let (jobs, received) = mpsc::channel::<Job>();
    std::thread::Builder::new()
        .name("lean-pq".to_owned())
        .stack_size(STACK)
        .spawn(move || received.into_iter().for_each(|job| job()))
        .map_err(|error| Error::Thread {
            reason: error.to_string(),
        })?;
    Ok(library.insert(jobs).clone())
}

/// Runs `f` on a thread of its own, with a [`STACK`] stack, and waits for it, so that the caller's
/// stack may be small. A panic resumes on the caller. Verifications run there, not on the library's
/// thread, so that they run in parallel and never wait for an aggregation.
pub(crate) fn on_own_thread<T: Send>(
    f: impl FnOnce() -> Result<T, Error> + Send,
) -> Result<T, Error> {
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new()
            .name("lean-pq".to_owned())
            .stack_size(STACK)
            .spawn_scoped(scope, f)
            .map_err(|error| Error::Thread {
                reason: error.to_string(),
            })?;
        thread.join().unwrap_or_else(|panic| resume_unwind(panic))
    })
}

/// Fails as the prover does unless the inputs cover every claim, or statement, of `only`.
fn covered<'a, T: Ord + Copy + 'a>(
    raw: impl Iterator<Item = T>,
    children: impl Iterator<Item = &'a [T]>,
    only: Option<&[T]>,
) -> Result<(), Error> {
    let Some(only) = only else {
        return Ok(());
    };
    let inputs: BTreeSet<_> = raw.chain(children.flatten().copied()).collect();
    if !only.iter().all(|claim| inputs.contains(claim)) {
        return Err(invalid_input(
            "a requested claim is not covered by the inputs",
        ));
    }
    Ok(())
}

/// Fails as the prover does unless the result can carry `da_commitment`: the blobs' one when there
/// are blobs, and otherwise none or a child's.
fn carried(
    blobs: Option<&BlobMatrix>,
    children: &[(AggregateClaims, AggregateProof)],
    da_commitment: Option<Commitment>,
) -> Result<(), Error> {
    match blobs {
        Some(matrix) if da_commitment != Some(matrix.commitment()) => {
            Err(invalid_input("a node with blobs publishes their root"))
        }
        None if da_commitment.is_some()
            && !children
                .iter()
                .any(|(claims, _)| claims.da_commitment == da_commitment) =>
        {
            Err(invalid_input("the requested DA root is not a child's"))
        }
        _ => Ok(()),
    }
}

/// The error the prover returns for a request it refuses.
fn invalid_input(reason: &'static str) -> Error {
    Error::Aggregation {
        reason: AggregateError::InvalidInput(reason).to_string(),
    }
}

/// A verified recursive proof that each listed public key signed its message, that each listed
/// leanPCS statement is the statement of a list of claims whose opening proofs all verified, and,
/// with a DA commitment, that it commits to blobs proven encoded.
///
/// - Every value was either proven here or decoded and verified against the claims and the
///   statements it lists.
/// - A claim names a public key and a message, never the leaf index used.
/// - Its encoding is the proof alone: send the claims, the statements and the DA commitment
///   alongside, or let the receiver rebuild them.
#[derive(Clone)]
pub struct Aggregate {
    claims: AggregateClaims,
    proof: AggregateProof,
}

impl Aggregate {
    /// Verifies that a proof proves exactly these claims, these leanPCS statements and this DA
    /// commitment, and returns it as an aggregate.
    ///
    /// The claims and the statements may come in any order, and a repeated one counts once. The proof
    /// is verified on a thread of its own: the caller's stack does not matter.
    ///
    /// # Errors
    ///
    /// - Fails when the bytes are not a proof of exactly these claims and statements.
    /// - Fails in a process forked while its parent was building the aggregation guest.
    /// - Fails with [`Error::Thread`] when the verifying thread does not start: a resource failure,
    ///   not an invalid aggregate.
    pub fn from_bytes(
        bytes: &[u8],
        xmss_claims: &[(xmss::PublicKey, Message)],
        sphincs_claims: &[(sphincs::PublicKey, Message)],
        leanpcs_statements: &[leanpcs::Statement],
        da_commitment: Option<&Commitment>,
    ) -> Result<Self, Error> {
        let claims = exact_claims(
            xmss_claims,
            sphincs_claims,
            leanpcs_statements,
            da_commitment,
        );
        on_own_thread(|| {
            build_guest()?;
            let proof = AggregateProof::from_bytes(bytes).ok_or(Error::MalformedAggregate)?;
            // On Linux `x86_64` and `aarch64` the proved machine code of the verifier checks the stark
            // proof; elsewhere `crates/verifier` does.
            #[cfg(all(
                target_os = "linux",
                target_pointer_width = "64",
                target_endian = "little",
                any(target_arch = "x86_64", target_arch = "aarch64")
            ))]
            let accepted = {
                let guest = prepared_guest()?;
                proof.__verify_with(&claims, |_, public_input, bytes| {
                    proved_vm::verify_execution(guest, public_input, bytes)
                })
            };
            #[cfg(not(all(
                target_os = "linux",
                target_pointer_width = "64",
                target_endian = "little",
                any(target_arch = "x86_64", target_arch = "aarch64")
            )))]
            let accepted = proof.verify(&claims);
            if !accepted {
                return Err(Error::AggregateRejected);
            }
            Ok(Self { claims, proof })
        })
    }

    /// Encodes the proof, without its claims, statements or DA commitment.
    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        self.proof.to_bytes()
    }

    /// Returns the proven leanXMSS claims, strictly sorted by public key then message.
    #[must_use]
    pub fn xmss_claims(&self) -> Vec<(xmss::PublicKey, Message)> {
        self.claims
            .lean_xmss
            .iter()
            .map(|&(key, message)| (xmss::PublicKey(key), message))
            .collect()
    }

    /// Returns the proven leanSPHINCS claims, strictly sorted by public key then message.
    #[must_use]
    pub fn sphincs_claims(&self) -> Vec<(sphincs::PublicKey, Message)> {
        self.claims
            .lean_sphincs
            .iter()
            .map(|&(key, message)| (sphincs::PublicKey(key), message))
            .collect()
    }

    /// Returns the proven leanPCS statements, strictly sorted by their bytes.
    #[must_use]
    pub fn leanpcs_statements(&self) -> Vec<leanpcs::Statement> {
        self.claims.lean_pcs.clone()
    }

    /// Returns the proven DA commitment, if any.
    #[must_use]
    pub fn da_commitment(&self) -> Option<Commitment> {
        self.claims.da_commitment
    }
}

impl fmt::Debug for Aggregate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Claim counts identify an aggregate in a log.
        // The proof bytes would drown it.
        f.debug_struct("Aggregate")
            .field("xmss_claims", &self.claims.lean_xmss.len())
            .field("sphincs_claims", &self.claims.lean_sphincs.len())
            .field("leanpcs_statements", &self.claims.lean_pcs.len())
            .field("da_commitment", &self.claims.da_commitment.is_some())
            .finish_non_exhaustive()
    }
}

/// Exactly these claims, statements and DA commitment: each list strictly sorted, as a proof lists
/// them.
fn exact_claims(
    xmss_claims: &[(xmss::PublicKey, Message)],
    sphincs_claims: &[(sphincs::PublicKey, Message)],
    leanpcs_statements: &[leanpcs::Statement],
    da_commitment: Option<&Commitment>,
) -> AggregateClaims {
    AggregateClaims {
        lean_xmss: sorted_claims(xmss_claims.iter().map(|(key, message)| (key.0, *message))),
        lean_sphincs: sorted_claims(
            sphincs_claims
                .iter()
                .map(|(key, message)| (key.0, *message)),
        ),
        lean_pcs: sorted_claims(leanpcs_statements.iter().copied()),
        da_commitment: da_commitment.copied(),
    }
}

fn sorted_claims<T: Ord>(claims: impl Iterator<Item = T>) -> Vec<T> {
    let mut claims: Vec<_> = claims.collect();
    claims.sort_unstable();
    claims.dedup();
    claims
}
