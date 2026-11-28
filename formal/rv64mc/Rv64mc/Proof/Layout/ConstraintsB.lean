/-
  Rv64mc.Proof.Layout.ConstraintsB

  `Table::constraints` (145) never aborts on a jump table with at least fourteen columns where the heap at entry
  holds `jump_constraints`' budget (`SpecB`): opcode `4` (`OP_JUMP`) tail-calls `jump_constraints` under its second
  contract (`JumpConstraintsB`), any other opcode stores the empty vector. The proof is `ConstraintsT.total`'s.

  ## Main definitions

  * `PreB`, `SpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.ConstraintsT
import Rv64mc.Proof.Layout.JumpConstraintsB

namespace Rv64mc.Proof.Layout.ConstraintsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.JumpConstraintsB (jcBudget)
open Rv64mc.Proof.Layout.ConstraintsT (PreT PostT)
open Rv64mc.Gen.Verifier.Layout.Table.Constraints (Link tmpl)

/-- The precondition with no abort: `PreT`, at least fourteen columns for the jump table (opcode `4`), the columns
    `Placed`, and `Fits` of `jump_constraints`' budget. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ((regs .x11).toNat = 4 → 14 ≤ (regs .x13).toNat) ∧
    Placed env m (regs .x12) (16 * (regs .x13).toNat) ∧ Fits env jcBudget regs m

/-- **`Table::constraints` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

set_option rv_sym.heap true in
/-- **`Table::constraints` with no abort**, with no stack beyond `jump_constraints`'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hjc : JumpConstraintsB.SpecB env p L.jumpConstraints.idx need) : SpecB env p i need := by
  rv_autoT hp with [hL] using [hjc]
  all_goals try
    have h0 : ((((m.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64)
        0#64).getMem (rvCapAt (regs .x10))) = 0#64 := by
      simp only [rvCapAt, Layouts.RawVecInner.cap, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne (Ne.symm (Tactic.add_ne (by decide))),
        MachineState.getMem_setMem_ne (Ne.symm (Tactic.add_ne (by decide))), MachineState.getMem_setMem_eq]
    rw [h0]
  · exact .inl rfl
  · decide
  · exact hpre_11 (by rw [hc]; rfl)
  · rwa [Runtime.ReserveT.vecLen_eq, Runtime.ReserveT.vecCap_eq] at hret1_21
  · exact .inr ⟨hret1_22, hret1_23⟩

/-- `PreB` at the heap end `hE = NEXT + 39`: the result's slot `Owned`, the columns `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + jcBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, hsl⟩, h14, hpl, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw ?_ hn hge, ha, ?_⟩, h14, hpl, ?_⟩
  · rcases hp.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · rcases hsl with h0 | ⟨hw', ha'⟩
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw' hpl hn hge, ha'⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`Table::constraints`' heap use**: `NEXT` at most `39` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + jcBudget regs m)
      SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.ConstraintsB

/-- info: 'Rv64mc.Proof.Layout.ConstraintsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ConstraintsB.total
