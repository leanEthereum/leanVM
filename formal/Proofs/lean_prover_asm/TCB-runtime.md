# What the prover's proofs trust about the runtime

This section of the prover's `TCB.md` lists the contracts that the end theorem on the pinned `x86v3clmul` prover (`formal/Bridge/rustc_prover/`) takes as hypotheses about code its proofs do not cover. The statements are in [`Bridge/ProverAsm/Statement/Runtime.lean`](../../Bridge/ProverAsm/Statement/Runtime.lean) and its modules `Runtime/Basic.lean`, `Runtime/Libc.lean`, `Runtime/Alloc.lean` and `Runtime/Pool.lean`. `ProverAsm.Runtime.Contracts rt S tb cell` collects them. **Proved** means a Lean theorem under `propext`, `Classical.choice` and `Quot.sound`. **Trusted** means that the theorems assume it.

## The framework

Each contract is a `NativeRustcX64.Spec` (`Bridge/Elf/X64/Basic.lean`) at the callee's label: from the entry, in any state that meets the precondition, the machine inevitably returns to the address at RSP, with RSP 8 above, in a state that the postcondition relates to the entry state. This is the form that the signature verifiers' and the leanVM verifier's proofs use, and that their symbolic executor (`Sym`) applies at a call (`Spec.apply`). An external function is called through its global offset table slot (`callq *memcpy@GOTPCREL(%rip)`), so `label "memcpy"` is the address that `GotAt` puts in the slot; the C library's code at that address is part of the host the theorem quantifies over.

A contract is a hypothesis of the end theorem, never an axiom: the theorem holds for every host whose code meets the contracts.

## Trusted contracts

| Contract | Callee (label) | What it assumes |
| --- | --- | --- |
| `MemcpySpec S` | `memcpy` | The signature verifiers' `MemcpyPre` and `MemcpyPost`, with `S` bytes of scratch stack below RSP (`UpToScratch`). |
| `MemsetSpec S` | `memset` | The signature verifiers' `MemsetPre` and `MemsetPost`, with the scratch stack. |
| `MemmoveSpec S` | `memmove` | As `memcpy`, with overlapping strings allowed. |
| `BcmpSpec S` | `bcmp` | EAX is `0` exactly when the two strings are equal; memory is unchanged but for the scratch stack. |
| `MallocSpec rt S` | `malloc` | Fails with `0`, or hands out a block of the requested size from the runtime's memory or from unmapped memory, aligned to each power of two up to 16 that is at most the size, and records it as live. |
| `CallocSpec rt S` | `calloc` | As `malloc` of the product, which fails on overflow; the block holds zeros. |
| `ReallocSpec rt S` | `realloc` | Of a live block to a nonzero size: fails and keeps the block, or hands out a block holding the old block's first bytes, which replaces it among the live blocks. |
| `PosixMemalignSpec rt S` | `posix_memalign` | With an alignment that is a power of two and a multiple of 8: on success writes an aligned handed-out block to the output word. |
| `FreeSpec rt S` | `free` | Of a null pointer, or of a live block, which the runtime may take back. |
| `FutexWakeSpec S` | `syscall` | `SYS_futex` with `FUTEX_WAKE`: no effect on memory. The pool's dispatch wakes parked workers so. |
| `TlsGetAddrSpec rt S tb` | `__tls_get_addr` | Returns the thread's block of thread-local storage `tb` plus the offset in the `tls_index`; may allocate in the runtime's memory. |
| `Log10Spec S` | `log10` | No effect on memory; the result is not stated. |
| `TopologyInitSpec rt S` | `OnceLock<Topology>::initialize` | Writes `TOPOLOGY` with some `T ≥ 1` workers. It covers `sched_getaffinity`, `sysconf`, the files under `/proc` and `/sys`, the environment and the hash map's random keys. |
| `PoolInitSpec rt S` | `OnceLock<&Pool>::initialize` | Creates the pool between two dispatches (`PoolAt`: free and unpoisoned locks, no pending panic, `T` workers) in fresh memory, and writes `POOL`. It covers the threads' creation (`pthread_*`) and their names. |
| `DrainSpec S cell` | `parallel::drain` | The thread pool's dispatch, below: two admissible kinds of job, `DrainSpecRaceFree` and `DrainSpecLinearizable`. |

Every call into the runtime is framed by `RtPre` and `RtPost` (`Runtime/Basic.lean`): the runtime owns some memory (`RtState.own`) and keeps an invariant on it (`Runtime.Inv`) that every write outside it keeps, the live heap blocks are apart from it, a call changes memory only in the runtime's memory, on the scratch stack, in what the caller gives it and where memory was unmapped, and the runtime never takes the caller's memory. The contracts hold for every runtime `rt`: the C library is one.

### The pool's dispatch

A call site of `for_each_chunk`, inlined, publishes a type-erased job in the pool (`JobAt`: the closure's environment, its vtable and the task count), opens the dispatch and calls `drain`. `DrainSpec` states the concurrent run of every joined worker as a sequential run: for some tiling of the tasks into claims (`Tiles`), each claim run by one of the `T` workers, and some order of the claims that keeps each worker's claims in index order (`Reorder`), memory after `drain` is the trampoline's effect on the claims in that order (`DrainPost`), up to `Same`, but for the scratch stack and the pool's counter. The trampoline's machine contract (`JobSpec`) gives that effect, up to `Same`. The contract requires that the claims' effects stay in their footprints (`Confined`), that concurrent claims do not race but on aligned 8-byte words (`RaceFree`, `AtomicWords`), and that concurrent claims commute up to `Same` (`CommuteUpTo`).

`Same` is the job's renaming of the heap blocks that the allocator hands out during the dispatch (`UpToBlocks`): the workers call the allocator concurrently, so the blocks a claim gets depend on the order of the calls, and two orders end in states that differ in where the new blocks are and in the pointers to them. `Same` is an equivalence that the claims respect, and it relates only states that agree outside those blocks and the pointer words into them. For claims that do not allocate it is equality (`upToBlocks_eq`). A call site's model of memory must not depend on where the blocks are (`DrainPost.inOrder_model`).

A job whose claims synchronize through atomics (one claim reads what another wrote, and an atomic counter says which claim arrives last, as `pcs::merkle`'s `Progress::arrive`) is neither race-free nor commuting. It takes the second route, `DrainSpecLinearizable`. The job cuts each claim into steps (`steps`), each ending at an atomic read-modify-write of one of the aligned words `L` (`fetch_add` with `AcqRel`); the steps run one after the other are the claim's effect. The job proves `Linearizable Pre`: from every memory state with `Pre`, every interleaving of the workers' steps (`Interleaving`, `workerSteps`), for every tiling, ends, up to `Same`, where the whole claims run in some order end. `Pre` is what the job needs of the memory it starts from (a fresh builder, whose arrival counters are zero, for `pcs::merkle`), and `drain`'s precondition on this route adds `Pre` of the entry memory. `drain` then leaves the claims' run in some order up to `Same` (`DrainPostAnyOrder`), and a model of memory that does not depend on the order sees the run in index order (`DrainPost.ofLinearizable`).

What this trusts:

- **The memory model for linearizable jobs.** The concurrent run of a linearizable job is some interleaving of its claims' steps, with each worker's steps in order. This holds when the steps' atomics are `lock`-prefixed read-modify-writes on the words `L`, which x86-64 orders totally (each is a full barrier under x86-TSO), and every non-atomic access of a claim to a byte that another claim also accesses (one of the two writing) is ordered with it by the chain of those read-modify-writes (the `AcqRel` release-acquire order: the earlier access is before a read-modify-write that the later access's step follows). The second condition is the job's: the Lean statement does not state it, and each site that uses this route must justify it from its source (`Progress::arrive`: the last arrival reads the nodes that the others wrote before their `fetch_add`). `Linearizable` itself is proved per site.
- **The pool's code.** `drain`, the dispatch sequence that each call site inlines (the dispatch lock, the job's publication, the counter's reset, the wake of parked workers, the wait for the joined workers, the panic payload) and `worker_main` behave as `crates/prover/parallel/src/lib.rs` says: the joined workers claim disjoint ranges that tile `[0, n)` by an atomic add on the counter, each worker runs its claims in increasing order, and the dispatcher returns only after every joined worker has finished.
- **The memory model.** On x86-64, claims that do not race but on aligned 8-byte words, which they access only by `lock`-prefixed read-modify-writes and aligned loads (`find_first`'s `fetch_min`), and that commute, end in the memory of some sequential run that keeps each worker's order. The proofs read `DrainSpec` alone, so what they prove holds for every tiling, assignment of workers and order.
- **The sequential view of the dispatcher.** From the call of `drain` to the end of the wait for the joined workers, the dispatcher accesses only the pool's own words (`Pool::entry`, `Pool::exited`), whose values in the real run differ from the sequential run's. The proofs say nothing about those words after a dispatch.
- **The renaming.** A job's `Same` relates every two states that differ only by where the allocator put the blocks it handed out during the dispatch, with the pointers to them renamed: the job's layout says which words are pointers, and the trust is that `Same` names them all.
- **Thread-local storage.** A claim reads its worker's `WORKER_ID` from its thread's block. In the sequential view every claim runs with the dispatcher's block, whose `WORKER_ID` word (`cell`) holds the claim's worker on entry (`ClaimPre`). `Confined` requires the claim's effect not to read or write that word, so the claim's effect depends on the worker only through the claim.

Under Kraken's sequential semantics `drain`'s own code meets `DrainSpec`, as worker `0`, so the hypothesis is not vacuous; `jobHyps` and `drainPre` (`ProverAsm/Runtime/Witness.lean`) show that its preconditions hold together.

What is proved from it (`ProverAsm/Runtime/`):

- `linearizable_one`: a job on one worker is linearizable from every state, in index order; `not_linearizable` (`ProverAsm/Runtime/Witness.lean`): a job whose claims read a counter that the others bump is not.
- `DrainPost.ofLinearizable`: a linearizable dispatch, seen by a model of memory that does not depend on where the blocks are or on the claims' order, is its claims run in index order.
- `runClaims_reorder`, `runClaims_reorder_upTo`, `DrainPost.inOrder`, `DrainPost.inOrder_model`: a dispatch whose concurrent claims commute up to `Same` is its claims run in index order up to `Same`, and a model of memory that `Same` does not change sees that run.
- `commute_of_footprints`, `commute_of_raceFree`: claims with disjoint footprints commute (the schema for `chunks_mut`, `map_collect`, `fill`, `for_each*`).
- `forEach_deterministic`: a loop body that commutes at different tasks gives the sequential loop over `[0, n)`.
- `reduce_deterministic`: per-worker slots folded by an associative and commutative operation with a neutral element (XOR) combine to the fold of every task's value (the schema for `map_reduce`, `fold_reduce`, `map_reduce_with_state`, `map_reduce_chunks_mut`).
- `findFirst_deterministic`: `find_first`'s shared word ends at the first task that satisfies the predicate.
- `gPowers_deterministic`: on `primitives::field::g_powers`'s model, every tiling and order fill slot `j` with `g^j`.

## What needs no contract

- **Panics and aborts.** The end theorem's runs may end at a stop entry (`stopEntries`, `SpecOrStop`): the panic and abort entries that the pinned code calls, each a Rust function of type `!` or a C function that does not return (`abort`, `_Unwind_Resume`). Trusted: a run that reaches one fails (the process aborts, or the unwinding ends at the C entry point's error path); it never returns to its caller. This covers the backtrace and the C library's file and environment calls under the panic machinery, and `handle_alloc_error` after a failed allocation.
- **`tracing`.** The pinned assembly holds no dispatcher code: every span it creates is `Span::none()`, and the drop of such a span calls nothing. A pin built with a subscriber would need a contract on the subscriber's methods: no effect on the prover's memory.
- **Rust's allocation entries.** `__rust_alloc`, `__rust_alloc_zeroed` and `__rust_realloc` are code in the pinned assembly. Their contracts in the shape of `GlobalAlloc` (`RustAllocSpec`, `RustAllocZeroedSpec`, `RustReallocSpec`) are to be proved from the C library's contracts, not assumed. `__rust_dealloc` is inlined as a call of `free`, and most calls of `__rust_alloc` as a call of `malloc`.
