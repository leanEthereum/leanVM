/-
  LeanVM.Guest.Emit.EmitK3

  A pack's emitter check and the certificate's static checks in one kernel declaration.
-/

module

public import LeanVM.Guest.Emit.EmitK2
public import LeanVM.Guest.CheckStatic

/-!
# The pack's check with the static checks

`emitOkK3` is `emitOkK2` and `staticFast` (`CheckStatic.lean`) in one `Bool`, so one `decide`
evaluates the certificate's data once for both; `emitOkK3_spec` gives `emitOkK2_spec`'s four facts
and `StaticOk`.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- **A pack's emitter check and the static checks**, one `Bool`. -/
noncomputable def emitOkK3 (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) (C : Cert) (ss : List Sig) : Bool :=
  emitOkK2 X jt cf A code fresh C ss && staticFast cf C

theorem emitOkK3_spec {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} (h : emitOkK3 X jt cf A code fresh C ss = true)
    (hl : A.locs = C.locs) :
    emitOkK X jt cf A code fresh = true ∧ retOk cf C = true ∧ arityOk cf ss = true ∧ entryOk cf C A = true ∧
      StaticOk cf C := by
  simp only [emitOkK3, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := emitOkK2_spec h.1 hl
  exact ⟨h1, h2, h3, h4, staticOk_of_fast h.2⟩

end
end LeanVM.Guest.Emit
