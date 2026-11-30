/-
  Guest.BytecodeLevel.CompletenessCerts.SkelClose

  How the skeleton closes arms: the arms ending at a position close at the next position the
  walk visits, innermost first, so a block's walk leaves its arms to close, and its next
  statement's walk starts once they have.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.Skel

/-!
# Closing arms

`skFold` closes, before each position `q`, every arm ending at or before `q` (`closeTo`); a
walk's state between positions may so hold arms already ended. `Closes X q st st'`: `st'` is `st`
with some of them closed, innermost first. `closeTo` from `st` closes the same arms first, then
goes on (`closeTo_closes`), and ends with none left (`closeTo_spec`). A block's walk is the same
from a state and from any state its arms close to, once it has a position (`foldL_closes`): its
first step closes them.
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

variable (X : SX)

/-- No arm of `st` ends at or before `q`. -/
def Clean (q : ℕ) (st : SkSt) : Prop := ∀ p ∈ st.stk.head?, q < p.e

/-- **`st` closes to `st'` at `q`**: by closing arms ending at or before `q`, each the innermost. -/
inductive Closes (q : ℕ) : SkSt → SkSt → Prop
  | refl (st : SkSt) : Closes q st st
  | step {st st1 st' : SkSt} {p : Pend} {ps : List Pend} : st.stk = p :: ps → p.e ≤ q →
      closeArm X st p ps = some st1 → Closes q st1 st' → Closes q st st'

variable {X}

theorem Closes.trans {q : ℕ} {a b c : SkSt} (h1 : Closes X q a b) (h2 : Closes X q b c) : Closes X q a c := by
  induction h1 with
  | refl => exact h2
  | step hs he hc _ ih => exact .step hs he hc (ih h2)

theorem closeTo_zero (q : ℕ) (st : SkSt) :
    closeTo X q 0 st = match st.stk with
      | [] => some st
      | p :: _ => bif Nat.ble p.e q then none else some st := by
  obtain ⟨_, _, _, _, _, stk, _⟩ := st; cases stk <;> rfl

theorem closeTo_succ (q m : ℕ) (st : SkSt) :
    closeTo X q (m + 1) st = match st.stk with
      | [] => some st
      | p :: ps => bif Nat.ble p.e q then Local.bindO (closeArm X st p ps) (closeTo X q m) else some st := by
  obtain ⟨_, _, _, _, _, stk, _⟩ := st; cases stk <;> rfl

theorem ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun h' ↦ absurd (Nat.le_of_ble_eq_true h') (by omega)

theorem ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem clean_cons {q : ℕ} {st : SkSt} {p : Pend} {ps : List Pend} (hs : st.stk = p :: ps) (h : q < p.e) :
    Clean q st := fun p' hp ↦ by rw [hs] at hp; cases hp; exact h

theorem clean_nil {q : ℕ} {st : SkSt} (hs : st.stk = []) : Clean q st := fun p hp ↦ by rw [hs] at hp; cases hp

theorem closeTo_of_clean {q : ℕ} {st : SkSt} (h : Clean q st) (m : ℕ) : closeTo X q m st = some st := by
  cases hs : st.stk with
  | nil => cases m <;> simp only [closeTo_zero, closeTo_succ, hs]
  | cons p ps =>
    have hb := ble_false (h p (by rw [hs]; rfl))
    cases m <;> simp only [closeTo_zero, closeTo_succ, hs, hb, Bool.cond_false]

/-- **What `closeTo` does**: closes arms to a state with none left ending at or before `q`. -/
theorem closeTo_spec {q : ℕ} : ∀ (m : ℕ) {st f : SkSt}, closeTo X q m st = some f → Closes X q st f ∧ Clean q f := by
  intro m
  induction m with
  | zero =>
    intro st f h
    cases hs : st.stk with
    | nil => simp only [closeTo_zero, hs, Option.some.injEq] at h; subst h; exact ⟨.refl _, clean_nil hs⟩
    | cons p ps =>
      cases hb : Nat.ble p.e q
      · simp only [closeTo_zero, hs, hb, Bool.cond_false, Option.some.injEq] at h; subst h
        exact ⟨.refl _, clean_cons hs (Nat.lt_of_not_le fun h' ↦ by rw [ble_true h'] at hb; cases hb)⟩
      · simp only [closeTo_zero, hs, hb, Bool.cond_true, reduceCtorEq] at h
  | succ m ih =>
    intro st f h
    cases hs : st.stk with
    | nil => simp only [closeTo_succ, hs, Option.some.injEq] at h; subst h; exact ⟨.refl _, clean_nil hs⟩
    | cons p ps =>
      cases hb : Nat.ble p.e q
      · simp only [closeTo_succ, hs, hb, Bool.cond_false, Option.some.injEq] at h; subst h
        exact ⟨.refl _, clean_cons hs (Nat.lt_of_not_le fun h' ↦ by rw [ble_true h'] at hb; cases hb)⟩
      · simp only [closeTo_succ, hs, hb, Bool.cond_true] at h
        obtain ⟨st1, h1, h2⟩ := Local.bindO_eq_some h
        obtain ⟨hc, hf⟩ := ih h2
        exact ⟨.step hs (Nat.le_of_ble_eq_true hb) h1 hc, hf⟩

theorem closeTo_mono {q : ℕ} : ∀ (m : ℕ) {st f : SkSt}, closeTo X q m st = some f → closeTo X q (m + 1) st = some f := by
  intro m
  induction m with
  | zero =>
    intro st f h
    cases hs : st.stk with
    | nil => simp only [closeTo_zero, closeTo_succ, hs] at h ⊢; exact h
    | cons p ps =>
      cases hb : Nat.ble p.e q
      · simp only [closeTo_zero, closeTo_succ, hs, hb, Bool.cond_false] at h ⊢; exact h
      · simp only [closeTo_zero, hs, hb, Bool.cond_true, reduceCtorEq] at h
  | succ m ih =>
    intro st f h
    cases hs : st.stk with
    | nil => simp only [closeTo_succ, hs] at h ⊢; exact h
    | cons p ps =>
      cases hb : Nat.ble p.e q
      · simp only [closeTo_succ, hs, hb, Bool.cond_false] at h ⊢; exact h
      · simp only [closeTo_succ, hs, hb, Bool.cond_true] at h ⊢
        obtain ⟨st1, h1, h2⟩ := Local.bindO_eq_some h
        rw [h1]
        exact ih h2

theorem closeTo_le {q m m' : ℕ} {st f : SkSt} (h : closeTo X q m st = some f) (hm : m ≤ m') :
    closeTo X q m' st = some f := by
  induction hm with
  | refl => exact h
  | step _ ih => exact closeTo_mono _ ih

/-- **`closeTo` closes what `st` closes to first**: from any state `st` closes to, it ends the same. -/
theorem closeTo_closes {q : ℕ} {st st' : SkSt} (hc : Closes X q st st') :
    ∀ {m : ℕ} {f : SkSt}, closeTo X q m st = some f → closeTo X q m st' = some f := by
  induction hc with
  | refl => exact id
  | @step st st1 st' p ps hs he h1 _ ih =>
    intro m f h
    cases m with
    | zero => simp only [closeTo_zero, hs, ble_true he, Bool.cond_true, reduceCtorEq] at h
    | succ m =>
      simp only [closeTo_succ, hs, ble_true he, Bool.cond_true, h1, Local.bindO_some] at h
      exact closeTo_mono m (ih h)

/-- A state that closes to `st'` closes like `st'`. -/
theorem closeTo_eq {q m : ℕ} {st st' : SkSt} (hc : Closes X q st st') (h : ∃ f, closeTo X q m st = some f) :
    closeTo X q m st = closeTo X q m st' := by
  obtain ⟨f, hf⟩ := h
  rw [hf, closeTo_closes hc hf]

/-- One arm closed by `closeTo`, its top: then the rest. -/
theorem closeTo_top {q m : ℕ} {st f : SkSt} {p : Pend} {ps : List Pend} (hs : st.stk = p :: ps) (he : p.e ≤ q)
    (h : closeTo X q m st = some f) : ∃ st1, closeArm X st p ps = some st1 ∧ closeTo X q m st1 = some f := by
  cases m with
  | zero => simp only [closeTo_zero, hs, ble_true he, Bool.cond_true, reduceCtorEq] at h
  | succ m =>
    simp only [closeTo_succ, hs, ble_true he, Bool.cond_true] at h
    obtain ⟨st1, h1, h2⟩ := Local.bindO_eq_some h
    exact ⟨st1, h1, closeTo_mono m h2⟩

/-! ## A block's walk from a state with arms to close -/

section Fold

variable {n : ℕ}

/-- The skeleton's step at `q` reads its state through `closeTo` alone. -/
theorem skFold_closes {q : ℕ} {A B : SkSt} (h : closeTo X q n A = closeTo X q n B) (s : Stmt) (c : Local.Ctx) :
    skFold X n A q s c = skFold X n B q s c := by
  unfold skFold; rw [h]

theorem foldS_closes {p : ℕ} {A B : SkSt} (h : closeTo X p n A = closeTo X p n B) (s : Stmt) (c : Local.Ctx)
    (es : List ℕ) : Local.foldS (skFold X n) s c p A es = Local.foldS (skFold X n) s c p B es := by
  cases s with
  | ite x z m =>
    show Local.iteF _ x z m (Local.foldL _ z) (Local.foldL _ m) c p A es =
      Local.iteF _ x z m (Local.foldL _ z) (Local.foldL _ m) c p B es
    simp only [Local.iteF, skFold_closes h]
  | match_ x arms =>
    show Local.matchF _ x arms (Local.foldA _ arms) c p A es = Local.matchF _ x arms (Local.foldA _ arms) c p B es
    simp only [Local.matchF, skFold_closes h]
  | _ => show Local.leafF _ _ c p A es = Local.leafF _ _ c p B es; simp only [Local.leafF, skFold_closes h]

/-- **A block with a position walks the same from a state and from one it closes to.** -/
theorem foldL_closes {p : ℕ} {A B : SkSt} (h : closeTo X p n A = closeTo X p n B) {s : Stmt} {ss : List Stmt}
    (c : Local.Ctx) (es : List ℕ) :
    Local.foldL (skFold X n) (s :: ss) c p A es = Local.foldL (skFold X n) (s :: ss) c p B es := by
  rw [Local.foldL_cons]
  unfold Local.consF
  rw [foldS_closes h]

end Fold

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
