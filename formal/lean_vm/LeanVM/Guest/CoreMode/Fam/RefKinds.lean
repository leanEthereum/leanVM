/-
  LeanVM.Guest.CoreMode.Fam.RefKinds

  The guest's core IR typed by its token values (`coreProgram_tokTyped`) and using them affinely
  (`coreProgram_tokAffine`): the kernel's checks of its ranges joined; its `KECCAK`s create and continue token values
  (`coreProgram_keccakKinds`) and name only defined tokens (`coreProgram_keccakUses`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKindsA
public import LeanVM.Guest.CoreMode.Fam.RefKindsB
public import LeanVM.Guest.CoreMode.Fam.RefKindsC
public import LeanVM.Guest.CoreMode.Fam.RefRank
public import LeanVM.Guest.CoreMode.Fam.RefKSpecNamed

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **Every function of the guest passes the token check.** -/
theorem tokOk_all : ∀ fn ∈ coreProgram, fn.tokOk core_count% tokBits sigOf = true := by
  have e : coreProgram.length = 41 + 259 + 300 + 300 + (core_count% - 900) := by
    rw [coreProgram_length]
  have h : tokOkFrom 0 coreProgram.length = true := by
    rw [e]
    repeat rw [tokOkFrom_append]
    rw [tokOk_0, tokOk_41, tokOk_300, tokOk_600, tokOk_900]
    rfl
  unfold tokOkFrom at h
  rw [List.drop_zero, List.take_length] at h
  intro fn hfn
  rw [← tokOkK_eq]
  exact List.all_eq_true.mp h fn hfn

/-- **The guest's core IR is typed by its token values.** -/
theorem coreProgram_tokTyped : TokTyped coreProgram guestTk guestTr := tokTyped_of_check coreProgram_ids tokOk_all

/-- **The guest's core IR uses its token values affinely.** -/
theorem coreProgram_tokAffine : TokAffine coreProgram guestTk := tokAffine_of_check coreProgram_ids tokOk_all

/-- **The guest's `KECCAK`s create and continue token values.** -/
theorem coreProgram_keccakKinds : KeccakKinds coreProgram guestTk := by
  intro fn hfn σ es vs hw msgs tok outs imm fl he
  obtain ⟨D, ht⟩ := pathTyped_mem (coreProgram_tokTyped.path fn hfn σ es vs hw) _ he
  exact ⟨ht.1, ht.2.1⟩

/-- A typed path's `KECCAK`s name only defined tokens. -/
theorem kUses_of_pathTyped {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {f : FnId} :
    ∀ {D : List V} {es : List Ev} {vs : List V}, PathTyped P tk tr f D es vs → KUses (tk f) D es
  | _, [], _, _ => trivial
  | _, e :: _, _, ht => ⟨fun msgs tok outs imm fl he => by
      subst he
      exact ⟨ht.1.2.1, ht.1.2.2.1⟩, kUses_of_pathTyped ht.2⟩

/-- **The guest's `KECCAK`s name only defined tokens.** -/
theorem coreProgram_keccakUses : KeccakUsesTyped coreProgram guestTk :=
  fun fn hfn σ es vs hw => kUses_of_pathTyped (coreProgram_tokTyped.path fn hfn σ es vs hw)

end

end LeanVM.Guest.EndExec
