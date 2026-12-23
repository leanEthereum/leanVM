module

public import ProverAsm.Layout.X64.GPowInit.Init
public import ProverAsm.Layout.X64.GPowInit.FromIter.Spec

/-!
# `g_pow`'s `TABLES` initializer's contract

`gpow_init`: the three ingested functions placed on the host (`OnceLock::initialize`, its closure and
`spec_from_iter`) meet `GPowInitSpec` (`Contract/Layout/GPowInit.lean`), given `clmul`'s, `malloc`'s, `isa`'s
`do_reserve_and_handle`'s (`RawVec.ReserveSpecFor`, `reserve_isa_spec`) and `Once::call`'s (`OnceCallSpec`) contracts.
With `Sc` bytes of stack for the runtime's functions, `spec_from_iter` takes `Sc + 96`, the closure `128` more,
`Once::call` `112` more and `initialize` `48`.
-/

namespace ProverAsm.Layout.X64.GPowInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout.GPowInit
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec)
open ProverAsm.Runtime.X64.Reserve (isaReserveSym)
open ProverAsm.Statement.RawVec

public section

/-- **`g_pow`'s `TABLES` initializer meets `GPowInitSpec`.** -/
theorem gpow_init [Host] {kI kC kF : Nat} (hpI : Placed ProverX64V3Clmul.Isa.FieldKClosure0.code kI)
    (hpC : Placed ProverX64V3Clmul.Isa.FieldKClosure05.code kC)
    (hpF : Placed ProverX64V3Clmul.Isa.FieldKFromIter.code kF) (hdk : DfKept) {rt : Runtime} {Sc : Nat}
    (hc : ClmulSpec Sc) (hmal : MallocSpec rt Sc) (hres : ReserveSpecFor isaReserveSym 8 8 true rt Sc)
    (honce : OnceCallSpec rt (Sc + 96 + Closure.gFrame)) :
    GPowInitSpec rt (Sc + 96 + Closure.gFrame + onceFrame + 48) :=
  ProverAsm.Layout.X64.GPowInit.Init.gpow_init_spec hpI hdk honce
    (Closure.closure_spec hpC hdk (FromIter.from_iter_spec hpF hc hmal hres le_rfl))

end

#guard_axioms gpow_init

end ProverAsm.Layout.X64.GPowInit
