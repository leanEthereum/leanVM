/-
  LeanVM.Guest.CoreMode.HeapPost

  The heap check of a function from its guarantees' check, which runs the same pass. A call, a conditional call or a
  dispatch fails `postGo`, so only a function without them takes this route; the core route's generator
  (`scripts/core-mode/route.py`) selects straight-line functions only.
-/

module

public import LeanVM.Guest.CoreMode.Post

/-!
# The heap check from the guarantees' pass

`postOk` runs `heapOk`'s pass (`chkL`) to the body's `ret` and checks the promised cells there; a pass that reaches
the `ret` is one that `chkL` completes (`chkL_of_postGo`). A function with a promised cell thus has its heap check
from `postOk` and the signature's shape (`heapOk_of_postOk`), one pass where the two checks would run it twice.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Exec (Trie PowTree)

@[expose] public section

theorem chkL_of_postGo {X : HX} {post : List (CCell × Wit)} :
    ∀ (ss : List Stmt) (st : HSt), postGo X post ss st = true → (chkL X ss st).isSome = true
  | [], _, h => by simp [postGo] at h
  | .atom a :: ss, st, h => by
    simp only [postGo] at h
    cases ha : atomH X st a with
    | none => simp [ha] at h
    | some st' =>
      simp only [ha, HSt.seq_eq] at h
      simp only [chkL, ha, HSt.seq_eq]
      exact chkL_of_postGo ss st' h
  | .ite _ z n :: ss, st, h => by
    simp only [postGo, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    cases h1 : chkL X z st with
    | none => simp [h1] at h
    | some s1 =>
      cases h2 : chkL X n (st.withN s1.n) with
      | none => simp [h1, h2] at h
      | some s2 =>
        simp only [h1, h2, HSt.seq_eq] at h
        simp only [chkL, h1, h2, HSt.seq_eq]
        exact chkL_of_postGo ss _ h
  | .match_ _ arms :: ss, st, h => by
    simp only [postGo, Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    cases h1 : chkArms X arms st with
    | none => simp [h1] at h
    | some n =>
      simp only [h1, HSt.seq_eq] at h
      simp only [chkL, h1, HSt.seq_eq]
      exact chkL_of_postGo ss _ h
  | .ret _ :: _, _, _ => by simp [chkL]
  | .call .. :: _, _, h => by simp [postGo] at h
  | .callIf .. :: _, _, h => by simp [postGo] at h
  | .dispatch .. :: _, _, h => by simp [postGo] at h

/-- **The heap check from the guarantees' check**, for a function with a promised cell: the same pass, to its `ret`. -/
theorem heapOk_of_postOk {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {post : List (CCell × Wit)}
    (h1 : (paramsN f.params 0 && preOver f.params.length H.sig.pre && H.sig.pointsOnly) = true)
    (hp : post.isEmpty = false) (h : postOk pows H post f.body = true) : heapOk pows sigOf f H = true := by
  rw [postOk, hp, Bool.false_or, Trie.seq_eq, Trie.seq_eq] at h
  rw [heapOk, h1, Bool.true_and, Trie.seq_eq, Trie.seq_eq]
  exact chkL_of_postGo _ _ h

end

end LeanVM.Guest.CoreMode
