/-
  LeanVM.Guest.Count.VsWB

  `verify_tables`' and the terminal's weight bounds at the deployed instance (`B1.VerifySub.vtWB`,
  `termWB` at `Count.vsWords`), by the kernel, through the lookups by index: `kcVtW`,
  `kcTermW` (`Count/VsCountData`).
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Count.VsWords
import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.Count.StaticV
public import LeanVM.Guest.Count.VsCountData
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest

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

set_option maxRecDepth 100000 in
/-- `verify_tables`' closed form at the lookups by index, every opcode in one decision: the opcodes' forms share
their callees' bounds. -/
theorem vtWForm_all : [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].all
    (fun op => Nat.beq (vtWForm (ωArmFast op) (kuSBFast op) (kuSKFast op)) (kcVtW op)) = true := by
  decide +kernel

/-- **`verify_tables`' weight bound at the deployed instance**: its closed form (`vtWeightB_form`) at the
lookups by index. -/
theorem vtWB_eq (op : Opcode) : B1.VerifySub.vtWB vsWords op = kcVtW op := by
  refine (vtWeightB_form op).trans ?_
  rw [← ωArmFast_eq, ← kuSBFast_eq, ← kuSKFast_eq]
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp vtWForm_all op (by cases op <;> simp))

/-- The terminal's closed form at the lookups by index equals `kcTermW` for every opcode. -/
private theorem termWForm_all : [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].all
    (fun op => Nat.beq (termWForm (ωArmFast op) (kuSBFast op) fsFast (krVl15A op) (krVrswA op))
      (kcTermW op)) = true := by
  decide +kernel

/-- **The terminal's weight bound at the deployed instance**: its closed form (`termW_form`) at the search
tree's lookups. -/
theorem termWB_eq (op : Opcode) : B1.VerifySub.termWB vsWords op = kcTermW op := by
  refine (termW_form op).trans ?_
  rw [← ωArmFast_eq, ← kuSBFast_eq, ← fsFast_eq]
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp termWForm_all op (by cases op <;> simp))

end
end LeanVM.Guest.Count
