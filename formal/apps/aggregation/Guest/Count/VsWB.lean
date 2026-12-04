/-
  Guest.Count.VsWB

  `verify_tables`' and the terminal's weight bounds at the deployed instance (`Functions.VerifySub.vtWB`,
  `termWB` at `Count.vsWords`), by the kernel, through the lookups by index: `kcVtW`,
  `kcTermW` (`Count/VsCountData`).
-/

module

public import Guest.CoreRef
public import Guest.Count.VsWords
public import Guest.Count.Fast
public import Guest.Count.StaticV
public import Guest.Count.VsCountData
public import Guest.Data.NameStrings

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- `kuSB`, by core index. -/
noncomputable def kuSBFast (op : Opcode) (f : FnId) : ℕ :=
  match wNameIdx f with
  | some j => kuSBJ op j
  | none => kuSB op f

/-- `kuSK`, by core index. -/
noncomputable def kuSKFast (op : Opcode) (f : FnId) : ℕ :=
  match wNameIdx f with
  | some j => kuSKJ op j
  | none => kuSK op f

theorem kuSBFast_eq : kuSBFast = kuSB := by
  funext op f
  unfold kuSBFast
  rcases h : wNameIdx f with _ | j
  · rfl
  · dsimp only; rw [kuSB_idx (wNameIdx_spec h)]

theorem kuSKFast_eq : kuSKFast = kuSK := by
  funext op f
  unfold kuSKFast
  rcases h : wNameIdx f with _ | j
  · rfl
  · dsimp only; rw [kuSK_idx (wNameIdx_spec h)]

/-- The xmss arm's frame weights, by the frame's core index (`main_loop2` aside). -/
noncomputable def ωArmFast (op : Opcode) (f : FnId) : ℕ :=
  match wNameIdx f with
  | some j => if f = fn_idx% main_loop2 then BytecodeLevel.ωArm BytecodeLevel.xmssArmC op f
      else (BytecodeLevel.plumbOf (j + 1)).pmax.getD (BytecodeLevel.opIdx op) 0
  | none => BytecodeLevel.ωArm BytecodeLevel.xmssArmC op f

theorem ωArmFast_eq : ωArmFast = BytecodeLevel.ωArm BytecodeLevel.xmssArmC := by
  funext op f
  unfold ωArmFast
  rcases h : wNameIdx f with _ | j
  · rfl
  · dsimp only
    split_ifs with hx
    · rfl
    · rw [ωArm_idx (wNameIdx_spec h) hx]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **`verify_tables`' weight bound at the deployed instance**: its closed form (`vtWeightB_form`) at the
lookups by index. -/
theorem vtWB_eq (op : Opcode) : Functions.VerifySub.vtWB vsWords op = kcVtW op := by
  refine (vtWeightB_form op).trans ?_
  rw [← ωArmFast_eq, ← kuSBFast_eq, ← kuSKFast_eq]
  cases op <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **The terminal's weight bound at the deployed instance**: its closed form (`termW_form`) at the search
tree's lookups. -/
theorem termWB_eq (op : Opcode) : Functions.VerifySub.termWB vsWords op = kcTermW op := by
  refine (termW_form op).trans ?_
  rw [← ωArmFast_eq, ← kuSBFast_eq, ← fsFast_eq]
  cases op <;> decide +kernel

end
end LeanVM.Guest.Count
