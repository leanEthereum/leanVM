module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MW0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Phase1

/-!
# `tables`' phase B: to the message cells' loop

`bBC_step`: from `bytecode`'s return to the loop's head at cell `0` (`mH 0`), the lanes on the frame, KECCAK's
`Flushes` `flMsg 0 = flBB`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- B's records in the message cells' loop, its first `n` cells read. -/
abbrev rBM (n : Nat) : GRecs := { rBSt with fl := some (flMsg n) }

/-- `rBM n` with the address at the frame's 280 of height `0`, from `prod` to `memory`. -/
abbrev rBMz (n : Nat) : GRecs := { rBM n with hz := [280] }

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The lanes on the frame**, from `bBC` to `mH 0`. -/
theorem bBC_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 bBC (GFacts rt σ0 m0 12 rBB []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (mH 0) (GFacts rt σ0 m0 12 (rBM 0) []) g' st') st := by
  have hA0 : Std0 bBC = true := by decide +kernel
  refine walkB (cs := cutsBM) hp hpre hS hA hA0 (by decide +kernel) cutB_labs (fun w hw => (List.mem_filter.mp hw).1)
    wBBC ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hF : GFacts rt σ0 m0 12 rBB [] g st1.data :=
    GFacts.leaf hpre hS hA hA0 hm bBC_within (fun h => .inl h) (all_of_eq bBC_writes rfl) (by decide)
  exact g_drop (B := mH 0) (p := 50) hpre hS hA0 (by decide +kernel) rfl (by decide) (by decide +kernel)
    (by decide +kernel) rfl rfl hA hA.p (cutG_born (fun h => absurd h (by decide)) (by simp [blksAt])) hm hpc
    bBC_edge bBC_cov hF

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
