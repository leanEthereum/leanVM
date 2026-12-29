module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.X64.BcmpDf

/-!
# The library's contracts for a claim that runs alone

A function that dispatches a job can also call the job's trampoline itself: with fewer than two tasks or one thread, one claim of all tasks runs on the
caller's thread. `LoneLib` has the contracts of the C library's functions that such a claim can call. They are hypotheses: this module proves none.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The contracts of the C library's functions**, with the runtime's budget of stack, on the thread whose block of
thread-local storage is at `tb`. -/
structure LoneLib [Host] (rt : Runtime) (tb : BitVec 64) : Prop where
  mem : MemSpecs rt.budget
  plt : PltJmp "__tls_get_addr"
  tls : TlsGetAddrSpec rt rt.budget tb
  cxa : CxaThreadAtexitSpec rt rt.budget
  memalign : PosixMemalignSpec rt rt.budget
  malloc : MallocSpec rt rt.budget
  calloc : CallocSpec rt rt.budget
  free : FreeSpec rt rt.budget
  realloc : ReallocSpec rt rt.budget

end

end ProverAsm.Runtime
