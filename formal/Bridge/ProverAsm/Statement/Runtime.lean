module

public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Pool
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
- std's `Once::call`, for a closure meeting its own contract (`OnceCallSpec`).

The panic and abort entries need no contract: the end theorem's runs may end at one
(`SpecOrStop`), and such a run fails. So no thread is panicking in a run that returns (`NoPanic`,
part of `PoolAt`), and `panic_count::is_zero_slow_path`, which a mutex guard calls only when a
thread is, is never reached. `tracing` needs none in the pinned prover: its assembly has no
dispatcher code, every span it creates is `Span::none()`, and the drop of such a span calls nothing.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- **The runtime's contracts.** -/
def Contracts [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  MemcpySpec S ∧ MemmoveSpec S ∧ MemsetSpec S ∧ BcmpSpec S ∧
    MallocSpec rt S ∧ CallocSpec rt S ∧ ReallocSpec rt S ∧ PosixMemalignSpec rt S ∧
    FreeSpec rt S ∧
    FutexWakeSpec S ∧ TlsGetAddrSpec rt S tb ∧ PltJmp "__tls_get_addr" ∧ Log10Spec S ∧
    CxaThreadAtexitSpec rt S ∧
    TopologyInitSpec rt S ∧ PoolInitSpec rt S off ∧ DrainSpec rt S cell off ∧ OnceCallSpec rt S

end

end ProverAsm.Runtime
