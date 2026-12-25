/-
  LeanVM.Guest.CoreMode.Fn.pcs_open.Loop0Ret

  The return set of `pcs_open`'s loop over the levels between the first and the final one
  (`CoreMode.SemF.ret`).
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.pcs_open.Line
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.Site
public import LeanVM.Guest.CoreMode.Fam.FamDefs
public import LeanVM.Guest.B1.Pcs.OpenBody
public import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Core.Value.FieldBits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_open_loop0»
import Mathlib.Tactic.Ring

/-!
# `pcs_open_loop0`: the levels' cells at return

An iteration at `xl = g^l` calls `pcs_level__L0_L5` on level `l`'s records, `chain·xl^PCS_LV` and
`levels·xl^PCS_LS`, and its place in the point, `pt·g·xl^PCS_FOLD`, then the next iteration unless
`xl·g = last`. Its return set (`levelLoopPost`) is a level's (`levelPost PCS_FOLD`) at each level
`k` from `l` to its bound:

* level `l`'s is the return set of the iteration's call, by the body's products (`loop0_scan`);
* a later level's is the tail call's return set, the call taken as `l + 1` is below the bound.

`open_loop0_ret`: the field, for core data of the deployed function, the two contracts' return sets
as named.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_open

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanVM.Guest.CoreMode.Own.opening_queries (callS_mem_walk)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `pcs_open_loop0`'s values the obligation names: its parameters, the counter `xl` first; the
level's record `lv`, shape `ls` and point; the loop's condition and its next counter. -/
abbrev l0Xl : V := .n (val% «pcs_open_loop0» "xl")
abbrev l0Bound : V := .n (val% «pcs_open_loop0» "bound")
abbrev l0Chain : V := .n (val% «pcs_open_loop0» "chain")
abbrev l0Levels : V := .n (val% «pcs_open_loop0» "levels")
abbrev l0Pt : V := .n (val% «pcs_open_loop0» "pt")
abbrev l0Tabs : V := .n (val% «pcs_open_loop0» "tabs")
abbrev l0Lv : V := .n (val% «pcs_open_loop0» "lv")
abbrev l0Ls : V := .n (val% «pcs_open_loop0» "ls")
abbrev l0LevelPt : V := .n (val% «pcs_open_loop0» "level_pt")
abbrev l0Cond1 : V := .n (val% «pcs_open_loop0» "cond~1")
abbrev l0Cond : V := .n (val% «pcs_open_loop0» "cond")
abbrev l0Next : V := .n (val% «pcs_open_loop0» "next")

/-- The values the loop calls the level on. -/
abbrev levelArgs : List ℕ :=
  [val% «pcs_open_loop0» "lv", val% «pcs_open_loop0» "ls", val% «pcs_open_loop0» "level_pt",
    val% «pcs_open_loop0» "tabs"]

/-- Those of its next call. -/
abbrev tailArgs : List ℕ :=
  [val% «pcs_open_loop0» "next", val% «pcs_open_loop0» "bound", val% «pcs_open_loop0» "chain",
    val% «pcs_open_loop0» "levels", val% «pcs_open_loop0» "pt", val% «pcs_open_loop0» "tabs"]

/-- The loop's next call. -/
def loop0If : Stmt → Bool := isIf (val% «pcs_open_loop0» "cond") fn_idx% «pcs_open_loop0» tailArgs

end

public section

theorem loop0If_sound (s : Stmt) (h : loop0If s = true) :
    s = .callIf l0Cond fn_idx% «pcs_open_loop0» (tailArgs.map V.n) := isIf_sound h

/-- **What the kernel reads off the loop's body**: its next call, after statements free of `ret`,
among them the level's call; the level's records `chain·xl^PCS_LV` and `levels·xl^PCS_LS` and its
place `pt·g·xl^PCS_FOLD`; the next counter `xl·g`, and the next call's condition `xl·g + last`. -/
theorem loop0_scan :
    openLoop0Body.any loop0If = true ∧ (before loop0If openLoop0Body).all Memory.Stmt.noRet = true ∧
    (before loop0If openLoop0Body).any
    (isCall fn_idx% «pcs_level__L0_L5» levelArgs []) = true ∧
    prodIs (Res.topAtoms openLoop0Body) l0Lv l0Chain l0Xl pcsLv 0 = true ∧
    prodIs (Res.topAtoms openLoop0Body) l0Ls l0Levels l0Xl pcsLs 0 = true ∧
    prodIs (Res.topAtoms openLoop0Body) l0LevelPt l0Pt l0Xl pcsFold 1 = true ∧
    prodIs (Res.topAtoms openLoop0Body) l0Cond1 l0Xl l0Xl 0 1 = true ∧
    prodIs (Res.topAtoms openLoop0Body) l0Next l0Xl l0Xl 0 1 = true ∧
    (Res.topAtoms openLoop0Body).any (Digest.isAddAt l0Cond l0Cond1 l0Bound) = true := by
  decide +kernel

/-- A level's return set reads its first three words. -/
theorem levelPost_congr {folds : ℕ} {rd : Reader} {ws ws' : List E}
    (h0 : ws.getD 0 0 = ws'.getD 0 0) (h1 : ws.getD 1 0 = ws'.getD 1 0)
    (h2 : ws.getD 2 0 = ws'.getD 2 0) {y : K} (h : levelPost folds rd ws y) :
    levelPost folds rd ws' y := by
  unfold levelPost at h ⊢
  rw [← h0, ← h1, ← h2]
  exact h

/-- **The loop's return set on a path of its template**: a level's cells from its counter on are in
the return set of the iteration's level or of its tail call. -/
theorem loop0_ret_of {rd : Reader} {Cf : CFun} {σ : Val} (hbody : Cf.fn.body = openLoop0Body)
    (hpar : Cf.fn.params = osParams 6) {S0 SL : SemC}
    (hlevel : Cf.sm fn_idx% «pcs_level__L0_L5» = some S0) (hpost0 : S0.post = levelPost pcsFold)
    (hloop : Cf.sm fn_idx% «pcs_open_loop0» = some SL) (hpostL : SL.post = levelLoopPost)
    {es : List Ev} {vs : List V} (hw : walk σ Cf.fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ)
    {y : K} (hy : levelLoopPost rd (Cf.fn.params.map σ ++ vs.map σ) y) : SemW Cf rd σ es y := by
  obtain ⟨hany, hnr, hcall, pLv, pLs, pLevelPt, pCond1, pNext, aCond⟩ := loop0_scan
  rw [hbody] at hw
  have hat := atoms_hold hw hh
  obtain ⟨esP, esR, hP, rfl⟩ := walk_before loop0If_sound hany hnr hw
  have hps :
      (osParams 6).map σ = [σ l0Xl, σ l0Bound, σ l0Chain, σ l0Levels, σ l0Pt, σ l0Tabs] := rfl
  rw [hpar, hps] at hy
  obtain ⟨l, m, k, hl, hm, hm32, hlk, hkm, hy⟩ := hy
  have h0 : σ l0Xl = gen ^ l := hl
  have h1 : σ l0Bound = gen ^ m := hm
  rcases Nat.eq_or_lt_of_le hlk with rfl | hlt
  · -- level `l`: the iteration's call
    have hev : Ev.call fn_idx% «pcs_level__L0_L5» (levelArgs.map V.n)
        (([] : List ℕ).map V.n) ∈ esP :=
      callS_mem_walk hP (mem_of_any (fun _ ↦ isCall_sound) hcall)
    refine .inr ⟨_, _, _, S0, List.mem_append_left _ hev, hlevel, ?_⟩
    rw [hpost0]
    have aLv : σ l0Chain * gen ^ (pcsLv * l) = σ l0Lv := by
      rw [prodIs_sound pLv hat, h0]
      ring
    have aLs : σ l0Levels * gen ^ (pcsLs * l) = σ l0Ls := by
      rw [prodIs_sound pLs hat, h0]
      ring
    have aLevelPt : σ l0Pt * gen ^ (1 + pcsFold * l) = σ l0LevelPt := by
      rw [prodIs_sound pLevelPt hat, h0]
      ring
    exact levelPost_congr
      (ws := [σ l0Chain * gen ^ (pcsLv * l), σ l0Levels * gen ^ (pcsLs * l), σ l0Pt * gen ^
          (1 + pcsFold * l)])
      (ws' := (levelArgs.map V.n ++ ([] : List ℕ).map V.n).map σ) aLv aLs aLevelPt hy
  · -- a later level: the tail call's, taken
    have eCond1 : σ l0Cond1 = gen ^ (l + 1) := by
      rw [prodIs_sound pCond1 hat, h0]
      ring
    have eNext : σ l0Next = gen ^ (l + 1) := by
      rw [prodIs_sound pNext hat, h0]
      ring
    have hne : σ l0Cond ≠ 0 := by
      rw [Digest.add_sound aCond hat, eCond1, h1, ne_eq, Value.e_add_eq_zero_iff]
      intro h
      have := exp_inj (by omega) hm32 h
      omega
    have hev : Ev.call fn_idx% «pcs_open_loop0» (tailArgs.map V.n) [] ∈
        slEvs σ (.callIf l0Cond fn_idx% «pcs_open_loop0» (tailArgs.map V.n)) :=
      opening_queries.callIf_mem hne
    refine .inr ⟨_, _, _, SL, List.mem_append_right _ (List.mem_append_left _ hev), hloop, ?_⟩
    rw [hpostL]
    exact ⟨l + 1, m, k, eNext, h1, hm32, hlt, hkm, hy⟩

/-- **`pcs_open_loop0`'s return set** (`SemF.ret`'s last part), for core data of the deployed
function whose context gives `pcs_level__L0_L5` the return set `levelPost PCS_FOLD` and the loop
itself `levelLoopPost`, on a path whose events hold. -/
theorem open_loop0_ret {rd : Reader} {Cf : CFun} {σ : Val}
    (hfind : coreProgram.find? fn_idx% «pcs_open_loop0» = some Cf.fn) {S0 SL : SemC}
    (hlevel : Cf.sm fn_idx% «pcs_level__L0_L5» = some S0) (hpost0 : S0.post = levelPost pcsFold)
    (hloop : Cf.sm fn_idx% «pcs_open_loop0» = some SL) (hpostL : SL.post = levelLoopPost)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) :
    ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ y,
      levelLoopPost rd (Cf.fn.params.map σ ++ vs.map σ) y →
        WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y ∨ SemW Cf rd σ es y ∨
          (faNeed Cf = true ∧ FAW σ Cf.H.fas es y) := by
  intro es vs hw y hy
  obtain ⟨fn, hfn, hpar, hbody⟩ := openLoop0_body
  obtain rfl : fn = Cf.fn := Option.some.inj (hfn.symm.trans hfind)
  exact .inr (.inl (loop0_ret_of hbody hpar hlevel hpost0 hloop hpostL hw (hholds es vs hw) hy))

end

end LeanVM.Guest.CoreMode.Own.pcs_open
