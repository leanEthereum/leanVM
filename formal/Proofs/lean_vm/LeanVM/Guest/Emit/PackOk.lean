/-
  LeanVM.Guest.Emit.PackOk

  A pack's emitter check (`Pack/*/Emit*`, `scripts/emit/packs.py`) from `emitOkK` and its further
  tests.
-/

module

public import LeanVM.Guest.Emit.EmitK

namespace LeanVM.Guest.Emit

open LeanVM.Core LeanVM.Guest.Exec

@[expose] public section

/-- **A pack's check**: the code and tables by `emitOkK` (one run), the further tests by their own
`decide`. -/
theorem emitOk_and_of {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {s r a : Bool} (h : emitOkK X jt cf A code fresh = true) (h' : (s && r && a) = true) :
    (emitOk X cf A code && tablesOk X jt cf A && s && r && a) = true := by
  have h1 := (emitOkK_spec h).1
  simp only [Bool.and_eq_true] at h1 h' ⊢
  exact ⟨⟨⟨h1, h'.1.1⟩, h'.1.2⟩, h'.2⟩

end
end LeanVM.Guest.Emit
