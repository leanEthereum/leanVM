module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Main1
public import ProverAsm.Bus.X64.LayoutTables.Arith.SD

/-!
# `flushes_arith`: `state_derived`

From `d5`: `Flushes::state_derived(pc, fp, col(pc, 1), col(fp, 0))`, the `Flushes`' first rows (`d5_step`), at `c5`:
`Flushes::default().state_step(pc, fp)`, the model's first step.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

@[expose] public section

/-- The `Flushes` after `state_derived`: the model's `state_step(pc, fp)`. -/
abbrev flS : FlushesRs := ({} : FlushesRs).stateStep cPc cFp

/-- The records at `c5`: the `Flushes` with its first rows. -/
abbrev rC5 : GRecs := { rA with fl := some flS }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-- **`state_derived(pc, fp, col(pc, 1), col(fp, 0))`**, from `d5` to `c5`. -/
theorem d5_step (hp : Placed code k) (hsd : StateDerivedSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 d5 (Held rt σ0 m0 688 (GA 15) rD5 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 c5 (Held rt σ0 m0 688 (GA 15) rC5 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wD5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := d5_regs
  have hrsi : (reg st1.data .rsi).toNat = cPc := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 31).toNat = _
    rw [hA.p.2.1 0 (by omega)]
    decide
  have hrdx : (reg st1.data .rdx).toNat = cFp := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 32).toNat = _
    rw [hA.p.2.1 1 (by omega)]
    decide
  exact a_stateDerived (A := d5) (B := c5) (r0 := rA) (fs0 := []) hsd hSr h (by decide) (by decide) (p := 9)
    (by decide) rfl rfl rfl rfl hA (blkIn_short (by decide) (by decide)) hm hpc (by decide) (by decide) d5_call
    (by decide) (by decide) (by decide) hr1 hr2 hr5 hr6 hrsi hrdx d5_writes (by decide) (by decide) (by decide)
    fun d2 => hA.p.2.1.gC fun i hi => ⟨by simp [exOf], rfl⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
