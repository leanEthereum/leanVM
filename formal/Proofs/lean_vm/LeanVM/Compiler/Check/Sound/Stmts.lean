/-
  LeanVM.Compiler.Check.Sound.Stmts

  What the soundness of the check of statements uses.
-/

module

public import LeanVM.Compiler.Check.Sound.Walk
public import LeanVM.Compiler.Check.Sound.Parts
import all LeanVM.Compiler.Check.Sound.Parts

/-!
# The check is sound: statements

The meaning of a statement passed (`NodeP`), blocks one after the other (`MeansF.append`), and the parts of the check
of a call, a loop's next frame and the facts a function starts with.
-/

namespace LeanVM.Compiler.CheckS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler

@[expose] public section

variable {κ : ℕ} {Γ : Site κ} {fp : K} {G : VMap Loc} {ctx : Ctx} {C : CallRel}
  {U : FnId → List E → Prop} {slots : Array KVal} {B : ℕ}

theorem oblList_append {rd : Reader} {σ : Val} (xs ys : List Stmt) (g : Prop) :
    OblList C U rd σ (xs ++ ys) g = OblList C U rd σ xs (OblList C U rd σ ys g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, OblList, ih]

/-- A block, then the rest of a block. -/
theorem MeansF.append {f f' f'' : Facts} {a b : List PStmt} {xs ys : List Stmt}
    (h : MeansF Γ fp ctx slots B f f' a (OB Γ fp G C U xs) (HB Γ fp G C xs))
    (h' : MeansF Γ fp ctx slots B f' f'' b (OB Γ fp G C U ys) (HB Γ fp G C ys)) :
    MeansF Γ fp ctx slots B f f'' (a ++ b) (OB Γ fp G C U (xs ++ ys)) (HB Γ fp G C (xs ++ ys)) := by
  intro pos N kj kretP khalt g next kret hf hB hfill hsem hG hnext hret
  rw [semList_append] at hsem
  rw [blockFills_append] at hfill
  rw [blockSize_append] at hB
  show Stmt.HoldsList _ _ _ _ _ _
  rw [holdsList_append]
  rw [OB, oblList_append] at hG
  exact h pos _ kj kretP khalt _ _ kret hf (by omega) hfill.left hsem hG
    (fun h1 hs hg => h' _ N kj kretP khalt g next kret h1 (by omega) hfill.right hs hg hnext hret)
    hret

/-- What the check of a statement gives: the statements passed mean it, and `K` goes on. -/
def NodeP (Γ : Site κ) (fp : K) (G : VMap Loc) (ctx : Ctx) (C : CallRel) (U : FnId → List E → Prop)
    (slots : Array KVal) (B : ℕ) (s : Stmt) (ss : List Stmt) (ps : List PStmt) (f : Facts)
    (K : Cont) : Prop :=
  ∃ ps' f', K ps' f' = true ∧ ∃ qs, ps = qs ++ ps' ∧
    MeansF Γ fp ctx slots B f f' qs (Obl C U Γ.L.read (valP Γ.L fp G) s)
      (StmtS C Γ.L.read (valP Γ.L fp G) s ss)

theorem callOk_ok {g : FnId} {n r : ℕ} {c : CallSite} (h : callOk ctx g n r c = true) :
    c.callee = g ∧ isCallee ctx.sigs n r g = true ∧
      ((ctx.loops[g]?).any (·.registered) = true → c.loop.isSome = true) := by
  simp only [callOk, registered, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  refine ⟨h.1, h.2.1, fun hr => ?_⟩
  rcases h.2.2 with h | h
  · exact h
  · rw [hr] at h; cases h

theorem bareRet_ok {ss : List Stmt} (h : bareRet ss = true) : ss = [.ret []] := by
  unfold bareRet at h
  split at h
  · rfl
  · cases h

theorem isNext_ok {f : Facts} (env : PlaceEnv Γ fp ctx C U slots B) {x : Cell} (h : isNext ctx f x = true)
    (hf : Ok Γ fp f) : wd Γ.L fp x = ofK (fp * addressOfIndex Γ.frame) := by
  unfold isNext at h
  split at h
  · next a b hx =>
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · next hb =>
      have e1 : wd Γ.L fp x = wd Γ.L fp a * wd Γ.L fp b := hf.defs _ _ hx
      have e2 : wd Γ.L fp b = ofK (addressOfIndex Γ.frame) := hf.defs _ _ hb
      rw [e1, e2, isSelf_ok env.main h1 hf, ofK_mul]
    · cases h2
  · cases h

/-! ## The function -/

theorem initFacts_ok {ctx : Ctx} (h : (ctx.loops[ctx.id]?).any (·.registered) = true →
    wd Γ.L fp (2 + ctx.argCells) = ofK fp) : Ok Γ fp (initFacts ctx) := by
  have e : Ok Γ fp {} := ⟨fun _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩
  unfold initFacts
  cases hr : registered ctx ctx.id with
  | false => exact e
  | true =>
    refine ⟨fun o x hx => ?_, e.loads⟩
    simp only [Trie.get_set, Bool.cond_true] at hx
    split at hx
    · next he => cases hx; subst he; exact h hr
    · simp at hx

end
end LeanVM.Compiler.CheckS
