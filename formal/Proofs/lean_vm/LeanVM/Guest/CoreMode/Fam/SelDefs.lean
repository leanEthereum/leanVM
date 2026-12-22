/-
  LeanVM.Guest.CoreMode.Fam.SelDefs

  The residual families' checks over the core IR: a table dispatch's selector below its count of
  arms, on every path through it.
-/

module

import LeanVM.Core.Memory.StaticSound
public import LeanVM.Guest.CoreMode.Fam.ParamRef
public import LeanVM.Guest.CoreMode.Gen.FnData
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef

/-!
# The selectors' checks

An order residual at a table jump (`[o]`'s exponent, or `[[q]·g^k]`'s, below `N`) bounds the
selector of a `match` or `dispatch`: a path that passes one takes an arm, so its selector is
`g^e`, `e` below the count of arms (`walkArms_sel`, `pick_sel`), and the path of an instance that
returns passes every top-level statement once those before it have no `ret`.

`splits`: the frame's splits `[n] = [s]^S·[r]`, `[s]` and `[r]` powers of `g`. `allV p t`: every value stored in
`t` satisfies `p`.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Exec (Trie)

@[expose] public section

/-! ## The scans -/

/-- A selector statement's value and its count of arms or callees. -/
def selOf : Stmt → Option (V × ℕ)
  | .match_ x arms => some (x, arms.length)
  | .dispatch x fs _ _ => some (x, fs.length)
  | _ => none

/-- **Exponent facts at listed parameters**: function, parameter, offset (`none`: its word; `some k`: the word read at
`[parameter]·g^k`), bound; each function's own (`FnReg.expFacts`, `CoreMode/Fn/<f>/Data.lean`). -/
abbrev expFacts : List (FnId × ℕ × Option ℕ × ℕ) := CoreMode.FnReg.expFacts

/-! ## Soundness -/

section

variable {σ : Val}

theorem pick_sel {x : V} {a r : List V} : ∀ (fs : List FnId) (j : ℕ), pick σ x a r j fs ≠ .stuck →
    ∃ e < fs.length, σ x = ofK (addressOfIndex (j + e))
  | [], _, h => absurd rfl h
  | f :: fs, j, h => by
    unfold pick at h
    split_ifs at h with hx
    · exact ⟨0, by simp, by simpa using hx⟩
    · obtain ⟨e, he, hx'⟩ := pick_sel fs (j + 1) h
      exact ⟨e + 1, by simpa using he, by rw [hx']; congr 2; omega⟩

theorem walkArms_sel' {x : V} : ∀ (arms : List (List Stmt)) (j : ℕ), walkArms σ x j arms ≠ .stuck →
    ∃ e < arms.length, σ x = ofK (addressOfIndex (j + e))
  | [], _, h => absurd rfl h
  | a :: as, j, h => by
    unfold walkArms at h
    split_ifs at h with hx
    · exact ⟨0, by simp, by simpa using hx⟩
    · obtain ⟨e, he, hx'⟩ := walkArms_sel' as (j + 1) h
      exact ⟨e + 1, by simpa using he, by rw [hx']; congr 2; omega⟩

/-- A selector statement a path passes picks an arm. -/
theorem selOf_walk {s : Stmt} {x : V} {n : ℕ} (hs : selOf s = some (x, n)) (h : walk1 σ s ≠ .stuck) :
    ∃ e < n, σ x = ofK (addressOfIndex e) := by
  cases s with
  | match_ y arms =>
    simp only [selOf, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨e, he, hx⟩ := walkArms_sel' (σ := σ) arms 0 h
    exact ⟨e, he, by simpa using hx⟩
  | dispatch y fs a r =>
    simp only [selOf, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨e, he, hx⟩ := pick_sel (σ := σ) fs 0 h
    exact ⟨e, he, by simpa using hx⟩
  | _ => simp [selOf] at hs

/-- A returning path past a statement free of `ret`: its events, then the rest's. -/
theorem walk_cons_noRet {s : Stmt} {ss : List Stmt} {es : List Ev} {vs : List V}
    (hn : Memory.Stmt.noRet s = true) (h : walk σ (s :: ss) = .ret es vs) :
    ∃ es1 es2, walk1 σ s = .fall es1 ∧ walk σ ss = .ret es2 vs ∧ es = es1 ++ es2 := by
  rw [walk] at h
  rcases Memory.walk1_noRet (σ := σ) s hn with ⟨es1, h1⟩ | h1
  · rw [h1] at h
    cases h2 : walk σ ss with
    | fall _ => rw [h2] at h; simp [Out.seq, Out.pre] at h
    | ret es2 vs2 =>
      rw [h2] at h
      simp only [Out.seq, Out.pre, Out.ret.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨es1, es2, h1, rfl, rfl⟩
    | stuck => rw [h2] at h; simp [Out.seq, Out.pre] at h
  · rw [h1] at h; simp [Out.seq] at h

theorem walk1_ne_stuck {s : Stmt} {ss : List Stmt} {es : List Ev} {vs : List V}
    (h : walk σ (s :: ss) = .ret es vs) : walk1 σ s ≠ .stuck := by
  intro h1
  rw [walk, h1] at h
  simp [Out.seq] at h

end

end

end LeanVM.Guest.Res
