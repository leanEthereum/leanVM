/-
  LeanVM.Guest.CoreMode.Fam.RefPlain

  The guest's instances' frame runs fit their frames (`RunsFitAt`), every deployed run fitting its function's.
-/

module

public import LeanVM.Guest.Memory.RetokPlain
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.B2C.Table

/-!
# The guest's runs, instance by instance

`Lift.RunsFit fs cert` bounds the runs of each function's body; a path's atoms are its body's (`B2C.walk_blockAtoms`),
so every instance of every tree of the guest has its runs in its frame (`every_runsFitAt`), as `plainIn_node` and
`runAddrs_reg` take it.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

mutual
theorem stmtAtoms_lift : ∀ s : Stmt, B2C.stmtAtoms s = Lift.stmtAtoms s
  | .atom a => by rw [B2C.stmtAtoms, Lift.stmtAtoms]
  | .ite c z n => by rw [B2C.stmtAtoms, Lift.stmtAtoms, blockAtoms_lift z, blockAtoms_lift n]
  | .match_ x arms => by rw [B2C.stmtAtoms, Lift.stmtAtoms, armsAtoms_lift arms]
  | .call .. => rfl
  | .callIf .. => rfl
  | .dispatch .. => rfl
  | .ret _ => rfl

theorem blockAtoms_lift : ∀ ss : List Stmt, B2C.blockAtoms ss = Lift.blockAtoms ss
  | [] => by rw [B2C.blockAtoms, Lift.blockAtoms]
  | s :: ss => by rw [B2C.blockAtoms, Lift.blockAtoms, stmtAtoms_lift s, blockAtoms_lift ss]

theorem armsAtoms_lift : ∀ arms : List (List Stmt), B2C.armsAtoms arms = Lift.armsAtoms arms
  | [] => by rw [B2C.armsAtoms, Lift.armsAtoms]
  | a :: as => by rw [B2C.armsAtoms, Lift.armsAtoms, blockAtoms_lift a, armsAtoms_lift as]
end

@[expose] public section

/-- **Every instance's runs fit its frame**, every deployed run fitting its function's frame. -/
theorem every_runsFitAt {fs : FnId → ℕ} {cert : FnId → V → ℕ} (hrf : Lift.RunsFit fs cert) (t : Tree) :
    t.Every (RunsFitAt coreProgram fs cert) := by
  refine (Tree.every_true t).mono fun f σ _ p r rs he => ?_
  simp only [Tree.events, Tree.name, Tree.val] at he
  split at he
  · rename_i fn hf
    split at he
    · rename_i es vs hw
      have hm : Ev.atom (.frameAddr p (r :: rs)) ∈ (walk σ fn.body).evs := by rw [hw]; exact he
      exact hrf f fn hf p r rs (by rw [← blockAtoms_lift]; exact B2C.walk_blockAtoms fn.body hm)
    · exact (List.not_mem_nil he).elim
  · exact (List.not_mem_nil he).elim

end
end LeanVM.Guest.Memory
