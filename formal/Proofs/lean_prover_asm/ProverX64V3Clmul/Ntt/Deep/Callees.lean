module

public import ProverX64V3Clmul.Ntt.Deep.Task
public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverX64V3Clmul.Runtime.Register

/-!
# `DeepPass::in_place`'s closure: its callees' contracts

`DeepCallees`: the contracts the closure's claim calls, with stack budgets inside the claim's `S` (as `tlm_spec`'s
`TlmCallees`), proof-side: `deepInPlace_spec`'s caller (`transform`'s deep segment, through `ValDpLin.jobSpec`) gives
them. The offsets are the pinned assembly's (lines 250735 to 251078): six pushes and `subq $104` put RSP `152` below
the entry's, so a call from the frame (`__tls_get_addr`, `register`, `do_reserve_and_handle`, `memset`, the sink) runs
`160` below it; `run_layers`' call first pushes its six stack words (`subq $8` and five pushes), so it runs `208`
below it. `register` keeps `56` bytes of frame inside its caller's budget (`RegisterPre`).

`DeepCallees.of`: the bundle from its providers, `register` by its machine proof (`register_spec`) under
`__cxa_thread_atexit_impl`'s contract. `Budget.deep_budget` states the budgets at an instance.

The thread-local access is the assembly host's interface: the pinned `.s` reaches `SCRATCH` by the unrelaxed
local-dynamic `leaq …@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT`, which the walk takes as the call leaf
`__tls_get_addr@PLT` (`Prologue.to_c16`), discharged by `TlsGetAddrSpec.plt` from `PltJmp "__tls_get_addr"` and
`TlsGetAddrSpec`. This says nothing about the linked ELF, whose linker relaxes the access; that host's thread-local
accesses are a separate obligation (`TlsAccesses`), not stated here.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.RawVec (ReserveSpecFor)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)

@[expose] public section

/-- **The deep closure's callees**, a claim with `S` bytes of stack: `__tls_get_addr` and its PLT entry, `memset` and
`pcs`'s `do_reserve_and_handle` on `Vec<Line>` (`Sc` bytes, called `160` below the entry's RSP), `register` (`Srg`
bytes for `__cxa_thread_atexit_impl`, its `56` bytes of frame inside `Sc`), `run_layers` (`Sr` bytes, called `208`
below, with the direction flag clear at its return). -/
def DeepCallees [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∃ Sc Sr Srg, Sc + 160 ≤ S ∧ Sr + 208 ≤ S ∧ Srg + 56 ≤ Sc ∧
    TlsGetAddrSpec rt Sc tb ∧ PltJmp "__tls_get_addr" ∧ MemsetSpec Sc ∧
    ProverX64V3Clmul.Runtime.Register.RegisterSpec rt Srg ∧
    ReserveSpecFor pcsReserveSym lineBytes lineBytes true rt Sc ∧ RunLayersSpecD Sr

/-- **The callees' bundle from its providers**: `register`'s contract from its machine proof (`register_spec`, its
code placed, the direction flag kept by every step) under `__cxa_thread_atexit_impl`'s contract with `Srg` bytes;
the others as given, at budgets that fit the claim's `S`. -/
theorem DeepCallees.of [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {Sc Sr Srg kr : Nat}
    (hSc : Sc + 160 ≤ S) (hSr : Sr + 208 ≤ S) (hSrg : Srg + 56 ≤ Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hset : MemsetSpec Sc)
    (hpr : Placed ProverX64V3Clmul.Runtime.Register.code kr) (hdk : DfKept) (hcxa : CxaThreadAtexitSpec rt Srg)
    (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true rt Sc) (hrl : RunLayersSpecD Sr) :
    DeepCallees rt S tb :=
  ⟨Sc, Sr, Srg, hSc, hSr, hSrg, htls, hplt, hset,
    fun σ ↦ ProverX64V3Clmul.Runtime.Register.register_spec hpr hdk hcxa σ, hres, hrl⟩

end

end ProverX64V3Clmul.Ntt.Deep
