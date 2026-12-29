module

public import ProverAsm.Bus.X64.LayoutTables.Contract
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormGrowOne
public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
import ProverAsm.Heavy

/-!
# `RawVec<Vec<Form>>::grow_one` of the verifier

`forms_spec`: the verifier's copy of `grow_one` for elements of 24 bytes meets `GrowOneSpecFor`, the contract that
`Flushes::pair` takes. It is `grow_one_fg`, which holds for each copy, at this copy's code.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.GrowOne ProverAsm.Runtime.X64.FinishGrow
open ProverX64V3Clmul.Verifier

set_option Elab.async false

@[expose] public section

sym_walk formsWE := run LayoutFormGrowOne.code (jumpTable LayoutFormGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk formsWP := run LayoutFormGrowOne.code (jumpTable LayoutFormGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

end

public section

/-- **`RawVec<Vec<Form>>::grow_one` of the verifier meets its contract.** Open: the placement of its code and of the
verifier's `finish_grow`, the contracts of `malloc` and `realloc`, and the stack. -/
theorem forms_spec [Host] {k kf : Nat} (hp : NativeRustcX64.Placed LayoutFormGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) :
    ProverAsm.Statement.RawVec.GrowOneSpecFor formsGrowOneLabel 24 8 rt S :=
  grow_one_fg hp rfl (formsWE.trans (rfl : _ = some [callLeaf verifierFgSym 8 (some 24) 16])) (formsWP.trans rfl)
    (fg_spec_verifier hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (by omega) (by decide) (by decide) (by decide)
    (by decide)

end

#guard_axioms forms_spec

end ProverAsm.Bus.X64.LayoutTables.Pair
