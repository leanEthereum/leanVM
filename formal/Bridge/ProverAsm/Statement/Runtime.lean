module

public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The runtime's contracts, together

`Contracts rt S tb cell` is the hypothesis that the prover's end theorem takes about the code its
proofs do not cover, for the runtime `rt` (the C library), a stack budget of `S` bytes for each
callee, and the dispatcher thread's block of thread-local storage at `tb`, whose `WORKER_ID` word is
at `cell`:

- the C library's memory functions: `memcpy`, `memmove`, `memset`, `bcmp`;
- the allocator: `malloc`, `calloc`, `realloc`, `posix_memalign`, `free`;
- a futex wake by `syscall`, `__tls_get_addr` and `log10`;
- the thread pool: its setup (`TOPOLOGY`, `POOL`) and its dispatch (`drain`).

The panic and abort entries need no contract: the end theorem's runs may end at one
(`SpecOrStop`), and such a run fails. `tracing` needs none in the pinned prover: its assembly has no
dispatcher code, every span it creates is `Span::none()`, and the drop of such a span calls nothing.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- **The runtime's contracts.** -/
def Contracts [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) : Prop :=
  MemcpySpec S ∧ MemmoveSpec S ∧ MemsetSpec S ∧ BcmpSpec S ∧
    MallocSpec rt S ∧ CallocSpec rt S ∧ ReallocSpec rt S ∧ PosixMemalignSpec rt S ∧
    FreeSpec rt S ∧
    FutexWakeSpec S ∧ TlsGetAddrSpec rt S tb ∧ Log10Spec S ∧
    TopologyInitSpec rt S ∧ PoolInitSpec rt S ∧ DrainSpec S cell

end

end ProverAsm.Runtime
