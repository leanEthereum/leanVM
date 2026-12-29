module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Prod1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.FormAdd
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W2

/-!
# `tables`' phase G: `prod(b, v_pc, 0) + prod(b, pc, 1)`

From `gP`, `<Form as Add>::add` takes the two `prod`s at the frame's 200 and 408 and writes their sum at the
frame's 24 (`gP_step`, `g_formAdd`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- G's records at `gA1`: JUMP's columns, its empty `Flushes`, `prod(b, v_pc, 0) + prod(b, pc, 1)` at the frame's
24. -/
abbrev rA1 : GRecs := { rJ with fs := [(24, (prod 13 6 0).add (prod 13 0 1))] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`prod(b, v_pc, 0) + prod(b, pc, 1)`**, from `gP` to `gA1`: the sum at the frame's 24. -/
theorem gP_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gP (GFacts rt σ0 m0 14 rP []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gA1
      (GFacts rt σ0 m0 14 rA1 []) g' st') st := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGP ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gP_regs
  have hA0 : Std0 gP = true := by decide
  have hw := callOk2_within gP_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rP.recs.all fun q => untouched wGP.S0 0 q.1 q.2) = true := gP_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  exact g_formAdd (rk := rJ) hadd hSr hpre hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide)
    (prod_sorted _ _ _) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide) (by decide)
    gP_call (by decide) hr1 hr2 hr3 hr4 (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
