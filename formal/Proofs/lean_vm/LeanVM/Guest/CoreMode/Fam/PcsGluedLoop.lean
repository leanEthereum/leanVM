/-
  LeanVM.Guest.CoreMode.Fam.PcsGluedLoop

  `pcs_open_loop1`'s semantic obligations (`CoreMode.SemF`), on its contract and `pcs_glued`'s.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
public import LeanVM.Guest.B1.Pcs.OpenBody
public import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# `pcs_open_loop1`: the glued claims' loop

An iteration at `xl = g^l` of `last = g^m` calls `pcs_glued` on level `l`'s records and on the
closing point past the level's challenges, then the next iteration. Its entry set is `pcs_glued`'s
at every level from `l` to `m` (`gluedLoopPre`), so `pcs_glued`'s entry set at the iteration's
arguments is the loop's at `k = l` (`call`), and the next iteration's entry set is the loop's at
`k > l` (`tail`).

* `ev_call_mem`: a call event of a straight-line block is a call of it, or a taken `callIf`;
* `gluedLoop_semF`: the loop's obligations.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs LeanVM.Guest.Value
open LeanVM.Guest.B1.Whir (osParams)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The loop's statements before its `ret`. -/
def gluedLoopP : List Stmt :=
  [.atom (.const (.n 7) (word (2 ^ pcsFold0) 0)),
    .atom (.mul (.n 8) (.n 0) (.n 0)), .atom (.mul (.n 9) (.n 8) (.n 8)),
    .atom (.mul (.n 10) (.n 9) (.n 0)), .atom (.mul (.n 11) (.n 7) (.n 10)),
    .atom (.mul (.n 12) (.n 0) (.n 0)), .atom (.mul (.n 13) (.n 12) (.n 12)),
    .atom (.mul (.n 14) (.n 13) (.n 0)), .atom (.mul (.n 15) (.n 14) (.n 14)),
    .atom (.mul (.n 16) (.n 2) (.n 15)),
    .atom (.mul (.n 17) (.n 0) (.n 0)), .atom (.mul (.n 18) (.n 17) (.n 17)),
    .atom (.mul (.n 19) (.n 18) (.n 0)), .atom (.mul (.n 20) (.n 19) (.n 19)),
    .atom (.mul (.n 21) (.n 3) (.n 20)),
    .atom (.mul (.n 22) (.n 4) (.n 11)), .atom (.mul (.n 23) (.n 5) (.n 11)),
    .atom (.mul (.n 24) (.n 0) (.n 0)), .atom (.mul (.n 25) (.n 6) (.n 24)),
    .call fn_idx% «pcs_glued» [.n 16, .n 21, .n 22, .n 23, .n 25] [],
    .atom (.const (.n 26) (word 2 0)), .atom (.mul (.n 27) (.n 0) (.n 26)),
    .atom (.add (.n 28) (.n 27) (.n 1)), .atom (.const (.n 29) (word 2 0)),
    .atom (.mul (.n 30) (.n 0) (.n 29)),
    .callIf (.n 28) fn_idx% «pcs_open_loop1» [.n 30, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]]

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
  | _ => simp [slEvs] at he

/-- **The loop's obligations**, at an iteration `l` of `m`: for core data whose body is the
template, whose contract is `gluedLoopSem`, `pcs_glued`'s `gluedSem`. -/
theorem gluedLoop_semF {rd : Reader} {Cf : CFun} (hbody : Cf.fn.body = openLoop1Body)
    (hpar : Cf.fn.params = osParams 7) (hid : Cf.fn.id = fn_idx% «pcs_open_loop1»)
    (hsm : Cf.sm Cf.fn.id = some gluedLoopSem) (hsg : Cf.sm fn_idx% «pcs_glued» = some gluedSem)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = [])
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) {l m : ℕ}
    (hl : σ (.n 0) = gen ^ l) (hm : σ (.n 1) = gen ^ m) (hlm : l < m) (hm32 : m < 2 ^ 32) :
    SemF Cf rd σ := by
  have hw : walk σ Cf.fn.body = .ret (gluedLoopP.flatMap (slEvs σ)) [] := by
    rw [hbody, gluedLoop_body]
    exact walk_straight σ [] gluedLoopP gluedLoopP_straight
  have hps : Cf.fn.params.map σ =
      [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6)] := by
    rw [hpar]; rfl
  -- the block's atoms hold
  have hat : ∀ a, Stmt.atom a ∈ gluedLoopP → a.Holds rd σ := fun a ha ↦
    hholds _ _ hw _ (atom_mem_slEvs ha)
  have c7 : σ (.n 7) = word (2 ^ pcsFold0) 0 := hat (.const _ _) (by simp [gluedLoopP])
  have m8 : σ (.n 8) = σ (.n 0) * σ (.n 0) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m9 : σ (.n 9) = σ (.n 8) * σ (.n 8) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m10 : σ (.n 10) = σ (.n 9) * σ (.n 0) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m11 : σ (.n 11) = σ (.n 7) * σ (.n 10) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m12 : σ (.n 12) = σ (.n 0) * σ (.n 0) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m13 : σ (.n 13) = σ (.n 12) * σ (.n 12) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m14 : σ (.n 14) = σ (.n 13) * σ (.n 0) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m15 : σ (.n 15) = σ (.n 14) * σ (.n 14) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m16 : σ (.n 16) = σ (.n 2) * σ (.n 15) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m17 : σ (.n 17) = σ (.n 0) * σ (.n 0) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m18 : σ (.n 18) = σ (.n 17) * σ (.n 17) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m19 : σ (.n 19) = σ (.n 18) * σ (.n 0) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m20 : σ (.n 20) = σ (.n 19) * σ (.n 19) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m21 : σ (.n 21) = σ (.n 3) * σ (.n 20) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m22 : σ (.n 22) = σ (.n 4) * σ (.n 11) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have m23 : σ (.n 23) = σ (.n 5) * σ (.n 11) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have c29 : σ (.n 29) = word 2 0 := hat (.const _ _) (by simp [gluedLoopP])
  have m30 : σ (.n 30) = σ (.n 0) * σ (.n 29) := hat (.mul _ _ _) (by simp [gluedLoopP])
  have hgen : word 2 0 = gen ^ 1 := word_two_pow (a := 1) (by decide)
  -- the iteration's arguments are level `l`'s
  have hargs : [σ (.n 16), σ (.n 21), σ (.n 22), σ (.n 23)] =
      gluedWords (σ (.n 2)) (σ (.n 3)) (σ (.n 4)) (σ (.n 5)) l := by
    have h7 : σ (.n 7) = gen ^ pcsFold0 := by rw [c7, word_two_pow (by decide)]
    simp only [gluedWords, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [m16, m15, m14, m13, m12, hl, show pcsLv = 10 from rfl]; ring
    · rw [m21, m20, m19, m18, m17, hl, show pcsLs = 10 from rfl]; ring
    · rw [m22, m11, h7, m10, m9, m8, hl, show pcsFold = 5 from rfl]; ring
    · rw [m23, m11, h7, m10, m9, m8, hl, show pcsFold = 5 from rfl]; ring
  have hnext : σ (.n 30) = gen ^ (l + 1) := by rw [m30, c29, hgen, hl, ← pow_add]
  -- a call event is `pcs_glued`'s, or the next iteration's
  have hcall : ∀ {g args rets}, Ev.call g args rets ∈ gluedLoopP.flatMap (slEvs σ) →
      (g = fn_idx% «pcs_glued» ∧ args = [.n 16, .n 21, .n 22, .n 23, .n 25] ∧ rets = []) ∨
      (g = fn_idx% «pcs_open_loop1» ∧ args =
          [.n 30, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6] ∧ rets = []) :=
    fun {g args rets} he ↦ by
      rcases ev_call_mem he with h | ⟨c, h, hr, -⟩
      · simp [gluedLoopP] at h
        exact .inl h
      · simp [gluedLoopP] at h
        exact .inr ⟨h.2.1, h.2.2, hr⟩
  have hne : fn_idx% «pcs_glued» ≠ fn_idx% «pcs_open_loop1» := by decide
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
  · -- `pcs_glued`'s entry set is the loop's, at its own level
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
