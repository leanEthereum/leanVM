/-
  LeanVM.Guest.Bridge.FnChk

  A compiled function's allocation, witness and computed hints' checks together, from one kernel decision.
-/

module

public import LeanVM.Guest.Bridge.AllocFast
public import LeanVM.Guest.Bridge.CalRows
public import LeanVM.Guest.Bridge.PairFast
public import LeanVM.Guest.Bridge.WitDefs

/-!
# A function's bridge checks together

`FnChk X n cf P code d cs extra locs`: function `cf`, of context `X`, frame size `n`, plumbing `P`, code
`code` and advice `d`, passes the allocation hints' checks (`allocShape`, `allocRest`, `curBody`, `frChk`
with callees `cs`), the witness hints' (`witChk`) and the computed hints' (`pairChk` over the hint-only cells
`extra` and cells `locs`).

The kernel shares nothing between declarations, and the checks read the same context, body and code, so the
generated checks (`Bridge/AllocChk/`, `Bridge/ChkLit.lean`'s `bridge_chk%`) decide their kernel forms in one
conjunction, `fnChkK`, and `fnChk_of_K` gives `FnChk` from it: the allocation hints' (`Bridge/AllocFast.lean`,
`frChkT` over the callees' rows by index, the loop flag read by index, `loop_of_idx`), the witness atoms'
(`witChk_eq_K`) and the computed hints', by a trie when `fast` (`pairChk_of_K`, `pairChk_of_fast`).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Guest.Core
open LeanVM.Guest.Check (getF)

@[expose] public section

/-- **A function passes the allocation, witness and computed hints' checks.** -/
structure FnChk (X : AlignCtx) (n : ℕ) (cf : Core.Fn) (P : B2C.Plumb) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (cs : List ℕ) (extra : List (ℕ × ℕ)) (locs : List ℕ) : Prop where
  shape : allocShape cf.body = true
  rest : allocRest X n cf.loop P cf.body code d = true
  body : curBody X P cf.body code d = true
  fr : frChk X n cs cf.params cf.body d = true
  wit : witChk X n cf.body = true
  pair : pairChk extra locs n cf.body = true

/-- The computed hints' kernel form: by a trie when `fast`. -/
noncomputable def pairChkKF (fast : Bool) (extra : List (ℕ × ℕ)) (locs : List ℕ) (n : ℕ) (body : List Stmt) : Bool :=
  bif fast then pairChkF extra locs n body else pairChkK extra (locs.getD · 0) n body

/-- **The checks' kernel forms**, of function `c` by index. -/
noncomputable def fnChkK (fast : Bool) (c : ℕ) (X : AlignCtx) (n : ℕ) (cf : Core.Fn) (P : B2C.Plumb)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (cs : List ℕ)
    (extra : List (ℕ × ℕ)) (locs : List ℕ) : Bool :=
  allocShapeK cf.body && ((Nat.ble 1 c && Nat.blt c nFns) &&
    (allocRestK X n (Data.loopsJ (c - 1)).1 P cf.body code d && (curBodyK X P cf.body code d &&
    (frChkT X n cs (calRowsOf cs) cf.params cf.body d && (blockAll (witAtomK X n) cf.body &&
    pairChkKF fast extra locs n cf.body)))))

end

public section

/-- **The checks from their kernel forms**, function `cf` entry `c` of `idxCores`. -/
theorem fnChk_of_K {fast : Bool} {c : ℕ} {X : AlignCtx} {n : ℕ} {cf : Core.Fn} {P : B2C.Plumb}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {cs : List ℕ}
    {extra : List (ℕ × ℕ)} {locs : List ℕ} (hc : (getF idxCores c).getD default = cf)
    (h : fnChkK fast c X n cf P code d cs extra locs = true) : FnChk X n cf P code d cs extra locs := by
  simp only [fnChkK, Bool.and_eq_true] at h
  obtain ⟨hs, ⟨hi1, hi2⟩, hr, hb, hf, hw, hp⟩ := h
  have hr' : allocRest X n cf.loop P cf.body code d = true := by
    rw [loop_of_idx hc (by rw [hi1, hi2]; rfl)]
    exact allocRest_of_K hr
  refine ⟨allocShape_of_K hs, hr', curBody_of_K (allocShape_of_K hs) hr' hb, frChk_of_rows hf, ?_, ?_⟩
  · rw [witChk_eq_K]; exact hw
  · cases fast
    · exact pairChk_of_K hp
    · exact pairChk_of_fast hp

end

end LeanVM.Guest.Bridge
