/-
  LeanVM.Guest.CoreMode.Fam.LeanPcsGluedLoop

  `lean_pcs_open_loop1`'s semantic obligations (`CoreMode.SemF`), on its contract and `lean_pcs_glued`'s.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.LeanPcsGluedDefs
public import LeanVM.Guest.B1.LeanPcs.OpenBody
public import LeanVM.Core.Memory.Straight
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_open_loop1»
import Mathlib.Tactic.Ring

/-!
# `lean_pcs_open_loop1`: the glued claims' loop

An iteration at `xl = g^l` of `last = g^m` calls `lean_pcs_glued` on level `l`'s records and on the
closing point past the level's challenges, then the next iteration. Its entry set is `lean_pcs_glued`'s
at every level from `l` to `m` (`gluedLoopPre`), so `lean_pcs_glued`'s entry set at the iteration's
arguments is the loop's at `k = l` (`call`), and the next iteration's entry set is the loop's at
`k > l` (`tail`).

* `ev_call_mem`: a call event of a straight-line block is a call of it, or a taken `callIf`;
* `gluedLoop_semF`: the loop's obligations.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.LeanPcs LeanVM.Core.Value
open LeanVM.Guest.B1.Whir (osParams)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `lean_pcs_open_loop1`'s values: its parameters, the counter `xl` first; `after`, the coordinates past
the level's folds; the level's record `lv` and shape `ls`; what `lean_pcs_glued` is called on; the
loop's condition and its next counter. -/
abbrev gvXl : V := .n (val% «lean_pcs_open_loop1» "xl")
abbrev gvBound : V := .n (val% «lean_pcs_open_loop1» "bound")
abbrev gvChain : V := .n (val% «lean_pcs_open_loop1» "chain")
abbrev gvLevels : V := .n (val% «lean_pcs_open_loop1» "levels")
abbrev gvPt : V := .n (val% «lean_pcs_open_loop1» "pt")
abbrev gvPt1 : V := .n (val% «lean_pcs_open_loop1» "pt1")
abbrev gvAcc : V := .n (val% «lean_pcs_open_loop1» "acc")
abbrev gvAfter0 : V := .n (val% «lean_pcs_open_loop1» "after~0")
abbrev gvAfter1 : V := .n (val% «lean_pcs_open_loop1» "after~1")
abbrev gvAfter2 : V := .n (val% «lean_pcs_open_loop1» "after~2")
abbrev gvAfter3 : V := .n (val% «lean_pcs_open_loop1» "after~3")
abbrev gvAfter : V := .n (val% «lean_pcs_open_loop1» "after")
abbrev gvLv0 : V := .n (val% «lean_pcs_open_loop1» "lv~0")
abbrev gvLv1 : V := .n (val% «lean_pcs_open_loop1» "lv~1")
abbrev gvLv2 : V := .n (val% «lean_pcs_open_loop1» "lv~2")
abbrev gvLv3 : V := .n (val% «lean_pcs_open_loop1» "lv~3")
abbrev gvLv : V := .n (val% «lean_pcs_open_loop1» "lv")
abbrev gvLs0 : V := .n (val% «lean_pcs_open_loop1» "ls~0")
abbrev gvLs1 : V := .n (val% «lean_pcs_open_loop1» "ls~1")
abbrev gvLs2 : V := .n (val% «lean_pcs_open_loop1» "ls~2")
abbrev gvLs3 : V := .n (val% «lean_pcs_open_loop1» "ls~3")
abbrev gvLs : V := .n (val% «lean_pcs_open_loop1» "ls")
abbrev gvPtAfter : V := .n (val% «lean_pcs_open_loop1» "pt_after")
abbrev gvPt1After : V := .n (val% «lean_pcs_open_loop1» "pt1_after")
abbrev gvAccAt0 : V := .n (val% «lean_pcs_open_loop1» "acc_at~0")
abbrev gvAccAt : V := .n (val% «lean_pcs_open_loop1» "acc_at")
abbrev gvCond0 : V := .n (val% «lean_pcs_open_loop1» "cond~0")
abbrev gvCond1 : V := .n (val% «lean_pcs_open_loop1» "cond~1")
abbrev gvCond : V := .n (val% «lean_pcs_open_loop1» "cond")
abbrev gvNext0 : V := .n (val% «lean_pcs_open_loop1» "next~0")
abbrev gvNext : V := .n (val% «lean_pcs_open_loop1» "next")

/-- The loop's statements before its `ret`. -/
def gluedLoopP : List Stmt :=
  [.atom (.const gvAfter0 (word (2 ^ leanPcsFold0) 0)),
    .atom (.mul gvAfter1 gvXl gvXl), .atom (.mul gvAfter2 gvAfter1 gvAfter1),
    .atom (.mul gvAfter3 gvAfter2 gvXl), .atom (.mul gvAfter gvAfter0 gvAfter3),
    .atom (.mul gvLv0 gvXl gvXl), .atom (.mul gvLv1 gvLv0 gvLv0),
    .atom (.mul gvLv2 gvLv1 gvXl), .atom (.mul gvLv3 gvLv2 gvLv2),
    .atom (.mul gvLv gvChain gvLv3),
    .atom (.mul gvLs0 gvXl gvXl), .atom (.mul gvLs1 gvLs0 gvLs0),
    .atom (.mul gvLs2 gvLs1 gvXl), .atom (.mul gvLs3 gvLs2 gvLs2),
    .atom (.mul gvLs gvLevels gvLs3),
    .atom (.mul gvPtAfter gvPt gvAfter), .atom (.mul gvPt1After gvPt1 gvAfter),
    .atom (.mul gvAccAt0 gvXl gvXl), .atom (.mul gvAccAt gvAcc gvAccAt0),
    .call fn_idx% «lean_pcs_glued» [gvLv, gvLs, gvPtAfter, gvPt1After, gvAccAt] [],
    .atom (.const gvCond0 (word 2 0)), .atom (.mul gvCond1 gvXl gvCond0),
    .atom (.add gvCond gvCond1 gvBound), .atom (.const gvNext0 (word 2 0)),
    .atom (.mul gvNext gvXl gvNext0),
    .callIf gvCond fn_idx% «lean_pcs_open_loop1»
      [gvNext, gvBound, gvChain, gvLevels, gvPt, gvPt1, gvAcc]]

end

public section

variable {σ : Val}

theorem gluedLoop_body : openLoop1Body = gluedLoopP ++ [.ret []] := rfl

theorem gluedLoopP_straight : gluedLoopP.all Stmt.straight = true := rfl

/-- **A call event of a straight-line block**: a call of the block, or a `callIf` of it, taken. -/
theorem ev_call_mem {ss : List Stmt} {g : FnId} {args rets : List V}
    (h : Ev.call g args rets ∈ ss.flatMap (slEvs σ)) :
    Stmt.call g args rets ∈ ss ∨ ∃ c, Stmt.callIf c g args ∈ ss ∧ rets = [] ∧ σ c ≠ 0 := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp h
  cases s with
  | atom a => simp [slEvs] at he
  | call f a r =>
    simp only [slEvs, List.mem_singleton, Ev.call.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact .inl hs
  | callIf c f a =>
    simp only [slEvs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he
    · cases he
    · by_cases hc : σ c = 0
      · simp [hc] at he
      · simp only [hc, ite_false, Ev.call.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact .inr ⟨c, hs, rfl, hc⟩
  | ite c z nz => cases z <;> cases nz <;> simp [slEvs] at he
  | _ => simp [slEvs] at he

/-- **The loop's obligations**, at an iteration `l` of `m`: for core data whose body is the
template, whose contract is `gluedLoopSem`, `lean_pcs_glued`'s `gluedSem`. -/
theorem gluedLoop_semF {rd : Reader} {Cf : CFun} (hbody : Cf.fn.body = openLoop1Body)
    (hpar : Cf.fn.params = osParams 7) (hid : Cf.fn.id = fn_idx% «lean_pcs_open_loop1»)
    (hsm : Cf.sm Cf.fn.id = some gluedLoopSem) (hsg : Cf.sm fn_idx% «lean_pcs_glued» = some gluedSem)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) {l m : ℕ}
    (hl : σ gvXl = gen ^ l) (hm : σ gvBound = gen ^ m) (hlm : l < m) (hm32 : m < 2 ^ 32) :
    SemF Cf rd σ := by
  have hw : walk σ Cf.fn.body = .ret (gluedLoopP.flatMap (slEvs σ)) [] := by
    rw [hbody, gluedLoop_body]
    exact walk_straight σ [] gluedLoopP gluedLoopP_straight
  have hps : Cf.fn.params.map σ =
      [σ gvXl, σ gvBound, σ gvChain, σ gvLevels, σ gvPt, σ gvPt1, σ gvAcc] := by
    rw [hpar]; rfl
  -- the block's atoms hold
  have hat : ∀ a, Stmt.atom a ∈ gluedLoopP → a.Holds rd σ := fun a ha ↦
    hholds _ _ hw _ (atom_mem_slEvs ha)
  have cAfter0 : σ gvAfter0 = word (2 ^ leanPcsFold0) 0 := hat (.const _ _) (by simp [gluedLoopP])
  have mAfter1 : σ gvAfter1 = σ gvXl * σ gvXl := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mAfter2 : σ gvAfter2 = σ gvAfter1 * σ gvAfter1 := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mAfter3 : σ gvAfter3 = σ gvAfter2 * σ gvXl := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mAfter : σ gvAfter = σ gvAfter0 * σ gvAfter3 := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLv0 : σ gvLv0 = σ gvXl * σ gvXl := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLv1 : σ gvLv1 = σ gvLv0 * σ gvLv0 := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLv2 : σ gvLv2 = σ gvLv1 * σ gvXl := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLv3 : σ gvLv3 = σ gvLv2 * σ gvLv2 := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLv : σ gvLv = σ gvChain * σ gvLv3 := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLs0 : σ gvLs0 = σ gvXl * σ gvXl := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLs1 : σ gvLs1 = σ gvLs0 * σ gvLs0 := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLs2 : σ gvLs2 = σ gvLs1 * σ gvXl := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLs3 : σ gvLs3 = σ gvLs2 * σ gvLs2 := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mLs : σ gvLs = σ gvLevels * σ gvLs3 := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mPtAfter : σ gvPtAfter = σ gvPt * σ gvAfter := hat (.mul _ _ _) (by simp [gluedLoopP])
  have mPt1After : σ gvPt1After = σ gvPt1 * σ gvAfter := hat (.mul _ _ _) (by simp [gluedLoopP])
  have cNext0 : σ gvNext0 = word 2 0 := hat (.const _ _) (by simp [gluedLoopP])
  have mNext : σ gvNext = σ gvXl * σ gvNext0 := hat (.mul _ _ _) (by simp [gluedLoopP])
  have hgen : word 2 0 = gen ^ 1 := word_two_pow (a := 1) (by decide)
  -- the iteration's arguments are level `l`'s
  have hargs : [σ gvLv, σ gvLs, σ gvPtAfter, σ gvPt1After] =
      gluedWords (σ gvChain) (σ gvLevels) (σ gvPt) (σ gvPt1) l := by
    have hAfter0 : σ gvAfter0 = gen ^ leanPcsFold0 := by rw [cAfter0, word_two_pow (by decide)]
    simp only [gluedWords, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mLv, mLv3, mLv2, mLv1, mLv0, hl, show leanPcsLv = 10 from rfl]; ring
    · rw [mLs, mLs3, mLs2, mLs1, mLs0, hl, show leanPcsLs = 10 from rfl]; ring
    · rw [mPtAfter, mAfter, hAfter0, mAfter3, mAfter2, mAfter1, hl, show leanPcsFold = 5 from rfl]
      ring
    · rw [mPt1After, mAfter, hAfter0, mAfter3, mAfter2, mAfter1, hl, show leanPcsFold = 5 from rfl]
      ring
  have hnext : σ gvNext = gen ^ (l + 1) := by rw [mNext, cNext0, hgen, hl, ← pow_add]
  -- a call event is `lean_pcs_glued`'s, or the next iteration's
  have hcall : ∀ {g args rets}, Ev.call g args rets ∈ gluedLoopP.flatMap (slEvs σ) →
      (g = fn_idx% «lean_pcs_glued» ∧ args = [gvLv, gvLs, gvPtAfter, gvPt1After, gvAccAt] ∧ rets = []) ∨
      (g = fn_idx% «lean_pcs_open_loop1» ∧ args =
          [gvNext, gvBound, gvChain, gvLevels, gvPt, gvPt1, gvAcc] ∧ rets = []) :=
    fun {g args rets} he ↦ by
      rcases ev_call_mem he with h | ⟨c, h, hr, -⟩
      · simp [gluedLoopP] at h
        exact .inl h
      · simp [gluedLoopP] at h
        exact .inr ⟨h.2.1, h.2.2, hr⟩
  have hne : fn_idx% «lean_pcs_glued» ≠ fn_idx% «lean_pcs_open_loop1» := by decide
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ hng pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S hwk hS ↦ ?_
      ret := fun es vs S _ hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨by rw [hpar]; rfl, fun es vs hwk ↦ ?_⟩
    rw [hw, Out.ret.injEq] at hwk
    rw [← hwk.2]
    rfl
  · -- `lean_pcs_glued`'s entry set is the loop's, at its own level
    rw [hw, Out.ret.injEq] at hwk
    have he : Ev.call g args rets ∈ gluedLoopP.flatMap (slEvs σ) := by
      rw [hwk.1]; exact List.mem_append_right _ List.mem_cons_self
    rcases hcall he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩
    · rw [hsg, Option.some.injEq] at hS
      subst hS
      refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl ⟨_, hsm, ?_⟩)⟩
      show gluedLoopPre rd (Cf.fn.params.map σ) y
      rw [hps]
      refine ⟨l, m, l, hl, hm, hm32, le_refl _, hlm, ?_⟩
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← hargs]
      change gluedEntry rd _ y at hy
      exact hy
    · exact absurd hid.symm hng
  · -- the next iteration's entry set is the loop's, at the levels after its own
    rw [hsm, Option.some.injEq] at hS
    subst hS
    rw [hw, Out.ret.injEq] at hwk
    have he : Ev.call Cf.fn.id args [] ∈ gluedLoopP.flatMap (slEvs σ) := by
      rw [hwk.1]; exact List.mem_append_right _ List.mem_cons_self
    rcases hcall he with ⟨h, -, -⟩ | ⟨-, rfl, -⟩
    · exact absurd (hid.symm.trans h).symm hne
    · refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl (.inl ⟨_, hsm, ?_⟩))⟩
      show gluedLoopPre rd (Cf.fn.params.map σ) y
      rw [hps]
      change gluedLoopPre rd _ y at hy
      obtain ⟨l', m', k, hl', hm', hm'32, hlk, hkm, hy⟩ := hy
      simp only [List.map_cons, List.map_nil, List.getD_cons_succ,
          List.getD_cons_zero] at hl' hm' hy
      obtain rfl : m' = m := exp_inj hm'32 hm32 (hm'.symm.trans hm)
      obtain rfl : l' = l + 1 := exp_inj (by omega) (by omega) (hl'.symm.trans hnext)
      exact ⟨l, m', k, hl, hm, hm32, by omega, hkm, hy⟩
  · -- no return set
    rw [hsm, Option.some.injEq] at hS
    subst hS
    exact hy.elim

end

end LeanVM.Guest.CoreMode
