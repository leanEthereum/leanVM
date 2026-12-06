/-
  LeanVM.Guest.CoreMode.ResTabK

  The body's range checks' and constants' tries (`rcTK`, `constTS`) built for the kernel: one walk of the body by the
  recursors.
-/

module

public import LeanVM.Guest.CoreMode.ResTab
public import LeanVM.Guest.CoreMode.ResSplit

/-!
# The residuals' tries, for the kernel

`firstGo` stores each key's first atom of `Res.topAtoms body` by structural recursion: the
kernel goes through its `brecOn` encoding and `match`es at every atom, and through the instances of `+` and `^` at
every key. `firstK` is the same walk over the body's statements by `List.rec`, `Stmt.casesOn` and `Option.casesOn`, the
key bound a literal (`firstK_eq`). `rcTK` builds the range checks' trie by it, and `constTS` the constants' at the
keys of a bitset only (`keyIn`): the range checks' bounds a function's residuals read, which the generator names,
not every constant of the body. Both are first-atom tries (`TabOk`), which is all `resFamT`'s soundness asks
(`all_of_TK`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Exec (Trie)
open LeanVM.Guest.Check (getF setF)

@[expose] public section

/-- `firstGo`'s step at atom `a`, the rest `k`. -/
noncomputable def firstStep {β : Type} (f : Atom → Option (ℕ × β)) (a : Atom) (k : Trie β → Trie β)
    (t : Trie β) : Trie β :=
  Option.casesOn (motive := fun _ ↦ Trie β) (f a) (k t) fun p ↦
    Prod.casesOn (motive := fun _ ↦ Trie β) p fun i b ↦
    Bool.rec (motive := fun _ ↦ Trie β) (k t)
      (Option.casesOn (motive := fun _ ↦ Trie β) (getF t i) ((setF b Exec.indexDepth t i).seq k)
      fun _ ↦ k t) (Nat.blt (Nat.succ i) 1048576)

/-- **`firstGo f (Res.topAtoms body)`, by the recursors** (`firstK_eq`). -/
noncomputable def firstK {β : Type} (f : Atom → Option (ℕ × β)) (body : List Stmt) : Trie β → Trie β :=
  List.rec (motive := fun _ ↦ Trie β → Trie β) (fun t ↦ t)
    (fun s _ ih t ↦ Stmt.casesOn (motive_1 := fun _ ↦ Trie β) s (fun a ↦ firstStep f a ih t)
      (fun _ _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ _ _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))) body

theorem firstStep_eq {β : Type} (f : Atom → Option (ℕ × β)) (a : Atom) (l : List Atom) (t : Trie β) :
    firstStep f a (firstGo f l) t = firstGo f (a :: l) t := by
  unfold firstStep
  rw [firstGo]
  rcases f a with _ | ⟨i, b⟩
  · rfl
  · have h : (2 : ℕ) ^ Exec.indexDepth = 1048576 := rfl
    simp only [h]
    cases Nat.blt (Nat.succ i) 1048576 <;> cases getF t i <;> rfl

theorem firstK_eq {β : Type} (f : Atom → Option (ℕ × β)) :
    ∀ (body : List Stmt) (t : Trie β), firstK f body t = firstGo f (Res.topAtoms body) t
  | [], _ => rfl
  | s :: ss, t => by
    have ih := firstK_eq f ss
    by_cases ha : ∃ a, s = .atom a
    · obtain ⟨a, rfl⟩ := ha
      exact (congrArg (firstStep f a · t) (funext ih)).trans (firstStep_eq f a _ t)
    · have hs : ∀ a, s ≠ .atom a := fun a h ↦ ha ⟨a, h⟩
      have e1 : firstK f (s :: ss) t = Bool.rec (motive := fun _ ↦ Trie β) t (firstK f ss t) (Memory.noRetR s) := by
        cases s <;> first | exact absurd rfl (hs _) | rfl
      have e2 : Res.topAtoms (s :: ss) = if Memory.noRetR s then Res.topAtoms ss else [] := by
        cases s <;> first | exact absurd rfl (hs _) | rfl
      rw [e1, e2]
      cases Memory.noRetR s
      · rfl
      · exact ih t

/-- `f` at the keys of the bitset `S` only. -/
noncomputable def keyIn {β : Type} (S : ℕ) (f : Atom → Option (ℕ × β)) (a : Atom) : Option (ℕ × β) :=
  Option.casesOn (motive := fun _ ↦ Option (ℕ × β)) (f a) none fun p ↦
    Bool.rec (motive := fun _ ↦ Option (ℕ × β)) none (some p) (Nat.testBit S p.1)

theorem FirstIn.of_keyIn {β : Type} {S x : ℕ} {f : Atom → Option (ℕ × β)} {b : β} {l : List Atom}
    (h : FirstIn (keyIn S f) x b l) : FirstIn f x b l := by
  obtain ⟨pre, a, post, rfl, ha, hpre⟩ := h
  have hk : ∀ a' p, keyIn S f a' = some p → f a' = some p ∧ Nat.testBit S p.1 = true := fun a' p h ↦ by
    unfold keyIn at h
    cases hf : f a' with
    | none => rw [hf] at h; cases h
    | some q =>
      rw [hf] at h
      change Bool.rec (motive := fun _ ↦ Option (ℕ × β)) none (some q) (Nat.testBit S q.1) = some p at h
      cases hb : Nat.testBit S q.1
      · rw [hb] at h; cases h
      · rw [hb] at h; cases h; exact ⟨rfl, hb⟩
  obtain ⟨hfa, hx⟩ := hk a _ ha
  have hx' : Nat.testBit S x = true := hx
  refine ⟨pre, a, post, rfl, hfa, fun a' ha' b' hf ↦ hpre a' ha' b' ?_⟩
  simp only [keyIn, hf]
  rw [hx']

/-- **The body's range checks' trie, by the recursors** (`tabOk_rcTK`). -/
noncomputable def rcTK (body : List Stmt) : Trie V := firstK rcKey body .nil

/-- **The body's constants' trie at the values of the bitset `S`**, by the recursors (`tabOk_constTS`): the bounds
of the range checks a check reads, not every constant of the body. -/
noncomputable def constTS (S : ℕ) (body : List Stmt) : Trie E := firstK (keyIn S constKey) body .nil

theorem tabOk_rcTK (body : List Stmt) : TabOk rcKey (Res.topAtoms body) (rcTK body) := by
  rw [rcTK, firstK_eq]
  exact tabOk_firstGo _ _

theorem tabOk_constTS (S : ℕ) (body : List Stmt) : TabOk constKey (Res.topAtoms body) (constTS S body) := by
  rw [constTS, firstK_eq]
  exact fun x b hx h ↦ (tabOk_firstGo _ _ x b hx h).of_keyIn

/-- `resOk`'s residuals by `resFamT` at `rcTK` and `constTS`. -/
theorem all_of_TK {fn : Fn} {xc : List ℕ} {gw : List (CCell × ℕ)} {l : List CRes} {S : ℕ}
    (h : l.all (resFamT (rcTK fn.body) (constTS S fn.body) fn xc gw) = true) : l.all (resFamG fn xc gw) = true :=
  all_of_T' (tabOk_rcTK _) (tabOk_constTS _ _) h

/-- `all_of_TK` with `resFamTH`'s hints from `hs`. -/
theorem all_of_THK {fn : Fn} {xc : List ℕ} {gw : List (CCell × ℕ)} {l : List CRes} {S : ℕ} {hs : List ℕ}
    (h : allH (resFamTH (rcTK fn.body) (constTS S fn.body) fn xc gw) hs l = true) : l.all (resFamG fn xc gw) = true :=
  all_of_TK (all_of_allH (q := resFamTH (rcTK fn.body) (constTS S fn.body) fn xc gw) resFamTH_sound hs l h)

end

end LeanVM.Guest.CoreMode
