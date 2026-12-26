module

public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Machine
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.Runtime.Setup
public import Bridge.ProverAsm.Statement.Runtime.Tls
public import Bridge.ProverAsm.Statement.Runtime.Once

/-!
# The runtime's contracts, together

`Contracts rt S tb cell off` is the hypothesis that the prover's end theorem takes about the code
its proofs do not cover, for the runtime `rt` (the C library), a stack budget of `S` bytes for each
callee, and the dispatcher thread's block of thread-local storage at `tb`, whose `WORKER_ID` word is
at `cell`; `off` is the `@DTPOFF` of the NTT's `SCRATCH` in every thread's block:

- the C library's memory functions: `memcpy`, `memmove`, `memset`, `bcmp`;
- the allocator: `malloc`, `calloc`, `realloc`, `posix_memalign`, `free`;
- a futex wake by `syscall`, `__tls_get_addr` and its procedure linkage table entry (`PltJmp`),
  `log10`, and the registration of a thread-local's destructor, `__cxa_thread_atexit_impl`;
- the thread pool: its setup (`TOPOLOGY`, `POOL`) and its dispatch (`drain`);
- std's `Once::call`, for a closure meeting its own contract (`OnceCallSpec`);
- `S` is at least the stack that the runtime's functions may use (`Runtime.budget`), which a call taken as one step
  has (`LeafCallIn`, `RtCallIn`, `FreeIn`, `ReallocIn`), and `cell` is at `WORKER_ID`'s `@DTPOFF` in the block `tb`.

`RuntimeContracts rt S Sw tb cell off` is what the end statements take: `Contracts` at the budget
`S`, `drain`'s contract at every budget from `S` to `Sw`, the stack a worker thread gives a job,
and `Once::call`'s at every budget. A dispatch's jobs run on the workers' own stacks, so `drain`'s
contract holds only up to `Sw`; `Once::call` runs the closure on its caller's stack, whose
`S + onceFrame` bytes its precondition asks for, so its contract holds at every budget. The other
contracts hold at every budget above `S` from their instance at `S`: their preconditions ask more and
their postconditions allow more as the budget grows.

The panic and abort entries need no contract: the end theorem's runs may end at one
(`SpecOrStop`), and such a run fails. So no thread is panicking in a run that returns (`NoPanic`,
part of `PoolAt`), and `panic_count::is_zero_slow_path`, which a mutex guard calls only when a
thread is, is never reached. `tracing` needs none in the pinned prover: its assembly has no
dispatcher code, every span it creates is `Span::none()`, and the drop of such a span calls nothing.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- The `@DTPOFF` operand of std's thread-local `CURRENT`, a thread's own handle. -/
def currentDtpoffLabel : Label := "_RNvNtNtCs8ZKwes1zzDd_3std6thread7current7CURRENT@DTPOFF"

/-- The runtime `rt` fits the budget `S` and the pinned code: its functions need at most `S` bytes of stack, and its law on the threads' records (`Runtime.inv_rec`) speaks of
the pinned code's `CURRENT`. It narrows no caller's state (`Runtime.pre`). -/
def RuntimeFits [Kraken.Labels] (rt : Runtime) (S : Nat) : Prop := rt.budget ≤ S ∧ rt.current = addrOf currentDtpoffLabel ∧ ∀ σ, rt.pre σ

/-- **The runtime's contracts.** -/
def Contracts [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeFits rt S ∧ cell = tb + addrOf workerIdDtpoffLabel ∧ MemcpySpec S ∧ MemmoveSpec S ∧ MemsetSpec S ∧ BcmpSpec S ∧
    MallocSpec rt S ∧ CallocSpec rt S ∧ ReallocSpec rt S ∧ PosixMemalignSpec rt S ∧
    FreeSpec rt S ∧
    FutexWakeSpec S ∧ TlsGetAddrSpec rt S tb ∧ PltJmp "__tls_get_addr" ∧ Log10Spec S ∧
    CxaThreadAtexitSpec rt S ∧
    TopologyInitSpec rt S tb ∧ PoolInitSpec rt S tb off ∧ DrainSpec rt S cell off ∧ OnceCallSpec rt S

/-- **The runtime's contracts at the end statements**: `Contracts` at the budget `S`, `drain`'s at
every budget from `S` to the workers' `Sw`, and `Once::call`'s at every budget. -/
def RuntimeContracts [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) :
    Prop :=
  Contracts rt S tb cell off ∧ (∀ S', S ≤ S' → S' ≤ Sw → DrainSpec rt S' cell off) ∧
    ∀ S', OnceCallSpec rt S'

end

end ProverAsm.Runtime
