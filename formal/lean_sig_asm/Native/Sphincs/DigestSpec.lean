module

public import Native.Bytes
public import Statement.LeanSphincs
public import Mathlib.Tactic.Ring

/-!
# `sequenceFin` in `Id`

`sequenceFin` in `Id` runs each computation (`sequenceFin_id`).
-/

@[expose] public section

namespace Native.SphincsVerifier

open LeanVM.Protocol.KeccakHash HashSig HashSig.OverPermutation _root_.Sphincs Keccak

/-- `sequenceFin` in `Id` runs each computation. -/
theorem sequenceFin_id {α : Type} : ∀ {n : Nat} (f : Fin n → Id α),
    Id.run (sequenceFin f) = fun i ↦ Id.run (f i)
  | 0, _ => funext fun i ↦ i.elim0
  | n + 1, f => by
    funext i
    have ih := sequenceFin_id fun j : Fin n ↦ f j.succ
    simp only [sequenceFin, Id.run_bind, Id.run_pure] at ih ⊢
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrFun ih j

end Native.SphincsVerifier
