/-
  Rv64mc.Proof.Layout.ConstraintsW

  `Table::constraints(columns)` returns `Model.TableRust.constraints`: a total contract with the constraints in its
  postcondition (`ConstraintsF`), from which the windowed partial contract follows (`specW`). The opcode is in `a1`;
  for the jump table's (`4`) the columns must hold `cs` as `jump_constraints` asks (`JumpConstraintsW.PreF`'s
  conjuncts), and the result is `jump_constraints`' (through `JumpConstraintsW.JumpF`); for any other opcode the
  result is the empty vector. `ConstraintsOwnT` gives the empty result's pointer.

  ## Main definitions

  * `constraintsLimbs`, `PreF`, `PostF`, `ConstraintsF`, `specW`

  ## Main results

  * `constraintsLimbs_eq`, `total`, `ofT`
-/

import Rv64mc.Proof.Layout.ConstraintsT
import Rv64mc.Proof.Layout.JumpConstraintsW

namespace Rv64mc.Proof.Layout.ConstraintsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Layout.ConstraintsT (PreT)
open Rv64mc.Gen.Verifier.Layout.Table.Constraints (Link tmpl)

/-- `TableRust.constraints` in limbs, for opcode `op`. -/
def constraintsLimbs (op : Nat) (cs : List Model.Limbs) : List Model.Limbs :=
  if op = 4 then JumpConstraintsW.jumpLimbs cs else []

theorem constraintsLimbs_eq (t : Model.TableRust) (cs : List E) :
    constraintsLimbs t.opcode (cs.map Model.limbs) = (t.constraints cs).map Model.limbs := by
  unfold constraintsLimbs Model.TableRust.constraints
  split_ifs
  · exact JumpConstraintsW.jumpLimbs_eq cs
  · rfl

/-- The functional precondition: `ConstraintsT`'s, and for the jump table's opcode the columns `(a2, a3)` holding
    `cs`, owned. -/
def PreF (env : Env) (cs : List Model.Limbs) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ((regs .x11).toNat = 4 → EListAt m (regs .x12) cs ∧ (regs .x13).toNat = cs.length ∧
    env.Owned m (regs .x2) (regs .x12) (16 * cs.length))

/-- The constraints, a new vector at `sret`. -/
def PostF (env : Env) (cs : List Model.Limbs) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  NewVecE env m m' (regs .x10) (constraintsLimbs (regs .x11).toNat cs)

/-- **The functional total contract**, or the guest's abort. -/
def ConstraintsF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs, HoldsT env p i need (PreF env cs) (PostF env cs) SretVecOut AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs, HoldsW env p i need (PreF env cs) (PostF env cs) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ConstraintsF env p i need) :
    specW env p i need :=
  fun cs => (h cs).holds_abort_code

set_option rv_sym.heap true in
/-- **`Table::constraints` returns `TableRust.constraints`**, with no stack beyond `jump_constraints`'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hjc : JumpConstraintsW.JumpF env p L.jumpConstraints.idx need) : ConstraintsF env p i need := by
  intro cs
  rv_autoT hp with [hL] using [hjc cs]
  · have h4 : (regs .x11).toNat ≠ 4 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have h7 : (regs .x10).toNat + 24 < 2 ^ 64 := hpre_7
    have t8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have t16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    simp only [constraintsLimbs, h4, ↓reduceIte]
    refine ⟨8#64, ⟨?_, ?_, ?_, le_rfl, by decide, ⟨by simp, fun k hk => absurd hk (by simp)⟩⟩, .inl rfl⟩
    · simp only [vecPtr, Layouts.Vec.ptr]
      rw [KeccakCellLanesW.getMem_setMem_toNat (by rw [t16, t8]; omega), MachineState.getMem_setMem_eq]
    · simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero]
      rw [KeccakCellLanesW.getMem_setMem_toNat (by omega), KeccakCellLanesW.getMem_setMem_toNat (by omega),
        MachineState.getMem_setMem_eq]; rfl
    · simp only [vecLen, Layouts.Vec.len]
      rw [MachineState.getMem_setMem_eq]; rfl
  all_goals have h4 : (regs .x11).toNat = 4 := by rw [hc]; rfl
  · exact (hpre_11 h4).1
  · exact (hpre_11 h4).2.1
  · rw [← hpre_2]; exact (hpre_11 h4).2.2.1
  · exact (hpre_11 h4).2.2.2
  · simp only [constraintsLimbs, h4, ↓reduceIte]; exact hret1_16

end Rv64mc.Proof.Layout.ConstraintsW
