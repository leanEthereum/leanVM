/-
  LeanVM.Guest.CoreMode.Fn.level_repeats.Sound

  `level_repeats`'s own routing facts, sound (`CoreMode/FnReg.lean`): its exponent facts, carried down from its callers
  (`EndExec.expOk_of_carry`); its semantic contracts' obligations (`lrp_semAt`, `lrpLoop_semAt`).

  `level_repeats`' semantic contracts' obligations at its honest instances, from the level's marks there (`LmQ`).

  `level_repeats`' semantic contracts' obligations (`CoreMode.SemF`), from the level's marks.
-/

module

import LeanVM.Guest.CoreMode.Fam.ResExpC
public import LeanVM.Guest.CoreMode.Fn.level_repeats.Data
import LeanVM.Guest.CoreMode.Fn.level_repeats.LmQ
import LeanVM.Guest.CoreMode.Fam.SemReg
public import LeanVM.Guest.EndExecCoreFn
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop
public import LeanVM.Guest.CoreMode.Fn.level_repeats.LmQDefs
public import LeanVM.Guest.CoreMode.CoreRes
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.B1.Whir.Facts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.level_repeats_loop0
public import LeanVM.Guest.CoreMode.Core
import LeanVM.Guest.CoreMode.HeapCRun
public import LeanVM.Guest.CoreMode.Fam.FoldDefs
import LeanVM.Guest.B1.Whir.LrpComplete
public import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.FieldBits
public import LeanVM.Guest.B1.Opening.Marks
public import LeanVM.Guest.B1.Whir.Flat
public import LeanVM.Guest.B1.Whir.HelperT
import LeanVM.Guest.B1.Whir.LrpSound
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.NormNum

/-!
# `level_repeats` and its loop: the folds written

`level_repeats(queries, repeats_g, n_last)` needs the opened queries' folds written (`Opened`) and leaves every
query's written, its mode signature's guarantee, which its heap signature does not give (`CFun.xpost`). Its loop at
`xd = g^d` needs the same and guarantees the folds of the repeats from `d` on (`Repeated`); it reads its opener's fold
in a one-cell run at a ghost, the hinted slot (`CFun.xpre`).

Both follow from the level's marks (`B1.LevelMarks`: every query is marked `1` or some repeat's `g^(d+1)`, and a
repeat's mark is one query's only), a fact of the level carried to their frames by parameter.

* `lrpLoop_semF`: the loop's obligations. Its tail call asks its own entry set again. Its return set: the query marked
  `g^(d+1)` is this iteration's repeat, whose fold its last load writes; a later repeat's is the tail call's, taken
  since `d + 1 < R`. Its exempt run's cell is the opener's fold, marked `1` by the iteration's own load.
* `lrp_semF`: `level_repeats`' obligations. Its exempt run: a query marked `1` is in its own entry set, one marked
  `g^(d+1)` in the loop's return set.
-/

namespace LeanVM.Guest.CoreMode.Own.level_repeats

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 (qMark qFold LevelMarks ordG)
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

public section

/-- The events of a block of atoms are its atoms. -/
theorem slEvs_atoms {σ : Val} {ss : List Stmt} (h : ∀ s ∈ ss, ∃ a, s = .atom a) {e : Ev}
    (he : e ∈ ss.flatMap (slEvs σ)) : ∃ a, e = .atom a ∧ Stmt.atom a ∈ ss := by
  obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
  obtain ⟨a, rfl⟩ := h s hs
  rw [slEvs, List.mem_singleton] at hes
  exact ⟨a, hes, hs⟩

/-- A block of atoms whose events hold is `AllOk`. -/
theorem allOk_of_evs {C : CallRel} {rd : Reader} {σ : Val} {ss : List Stmt} (h : ∀ s ∈ ss, ∃ a, s = .atom a)
    (he : ∀ e ∈ ss.flatMap (slEvs σ), e.Holds rd σ) : AllOk C rd σ ss := by
  intro s hs
  obtain ⟨a, rfl⟩ := h s hs
  exact he _ (atom_mem_slEvs hs)

/-! ## The loop -/

/-- The loop's atoms. -/
def lrpAtoms : List Stmt := lrpLoopA ++ osLoopTailA 19

/-- The loop's tail call's arguments. -/
def lrpTailArgs : List V := .n (19 + 4) :: (List.range (4 - 1)).map fun i ↦ .n (i + 1)

theorem lrpAtoms_atoms : ∀ s ∈ lrpAtoms, ∃ a, s = .atom a := by
  simp [lrpAtoms, lrpLoopA, osLoopTailA, osMul, osLd, osCst, osAdd]

/-- **The loop's path**: its atoms, then its tail call, taken or not. -/
theorem lrpLoop_walk (σ : Val) (name : FnId) :
    walk σ (lrpLoopBody name) = .ret (lrpAtoms.flatMap (slEvs σ) ++
      slEvs σ (.callIf (.n (19 + 2)) name lrpTailArgs)) [] := by
  have hs : lrpLoopBody name = (lrpAtoms ++ [.callIf (.n (19 + 2)) name lrpTailArgs]) ++ [.ret []] := by
    simp only [lrpLoopBody_split, lrpAtoms, lrpTailArgs, List.append_assoc, List.cons_append, List.nil_append]
  have hst : (lrpAtoms ++ [Stmt.callIf (.n (19 + 2)) name lrpTailArgs]).all Stmt.straight = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨List.all_eq_true.mpr fun s hs ↦ by obtain ⟨a, rfl⟩ := lrpAtoms_atoms s hs; rfl, rfl⟩
  rw [hs, walk_straight σ [] _ hst, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **The loop's obligations** at a frame of repeat `d < R` of a level of `n` queries with the level's marks: for core
data whose body is the template, whose contract is `lrpLoopSem`, whose one run exempt at entry is `lrpLoopXpre` at the
ghost word the hinted opener's slot, none at return. -/
theorem lrpLoop_semF {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader} (hrd : rd.read = L.read)
    {Cf : CFun} {σ : Val} {n R d : ℕ}
    (hbody : Cf.fn.body = lrpLoopBody Cf.fn.id) (hpar : Cf.fn.params = osParams 4)
    (hsm : Cf.sm Cf.fn.id = some lrpLoopSem) (hxpre : ∀ q ∈ Cf.xpre, q = lrpLoopXpre)
    (hxpost : Cf.xpost = []) (hwo : Cf.H.wordOnly = true) (hgh : Cf.H.sig.ghosts = 1) (hg : σ (.n GB) = σ (.n 5))
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ κ) (hn32 : n ≤ 2 ^ 32) (hd : d < R) (hR : R < 2 ^ 32)
    (h0 : σ (.n 0) = gen ^ d) (h1 : σ (.n 1) = gen ^ R) (h2 : σ (.n 2) = gen ^ (n - 1))
    (hM : LevelMarks rd (σ (.n 3)) n R) : SemF Cf rd σ := by
  have hw := lrpLoop_walk σ Cf.fn.id
  rw [← hbody] at hw
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3)] := by rw [hpar]; rfl
  have hta : lrpTailArgs.map σ = [σ (.n (19 + 4)), σ (.n 1), σ (.n 2), σ (.n 3)] := rfl
  -- the iteration's values
  have hA : AllOk (fun _ _ _ ↦ False) rd σ (lrpLoopA ++ osLoopTailA 19) :=
    allOk_of_evs lrpAtoms_atoms fun e he ↦ hholds _ _ hw e (List.mem_append_left _ he)
  obtain ⟨hA1, hA2⟩ := allOk_append.mp hA
  obtain ⟨r, hr, o, ho, -, e5, e12, -, hmo, hmr⟩ :=
    lrpLoop_slots hκ L hn1 hn hrd σ (σ (.n 0)) (σ (.n 1)) (σ (.n 3)) (by rw [← h2]; rfl) hA1
  have hmr := hmr d h0
  obtain ⟨t2, t4⟩ := osLoopTailA_val hA2
  have h23 : σ (.n (19 + 4)) = gen ^ (d + 1) := by rw [t4, h0, ← pow_succ]
  -- the own entry set is the level's opened queries' folds
  have hopen : ∀ y, Opened rd (σ (.n 3)) n y → OpenedAt 3 2 rd (Cf.fn.params.map σ) y := fun y h ↦ by
    rw [hps]
    exact ⟨n - 1, by omega, h2, by rw [show n - 1 + 1 = n by omega]; exact h⟩
  -- an event of the path that is a call is the tail call, taken
  have hcall : ∀ {g : FnId} {args rets : List V} {es : List Ev} {vs : List V},
      walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
        g = Cf.fn.id ∧ args = lrpTailArgs ∧ rets = [] := fun {g args rets es vs} h he ↦ by
    rw [hw, Out.ret.injEq] at h
    rw [← h.1] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨a, ha, -⟩ := slEvs_atoms lrpAtoms_atoms he
      cases ha
    · rw [slEvs] at he
      rcases List.mem_cons.mp he with he | he
      · cases he
      · rw [List.mem_singleton] at he
        by_cases hc : σ (.n (19 + 2)) = 0
        · simp only [hc, ↓reduceIte, reduceCtorEq] at he
        · simp only [hc, ↓reduceIte] at he
          exact Ev.call.inj he
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ hne pre args rets es vs S hwk _ ↦
        absurd (hcall hwk (List.mem_append_right _ List.mem_cons_self)).1 hne
      tail := fun pre args es vs S hwk hS ↦ ?_
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq y hy ↦ ?_
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨by rw [hpar]; rfl, fun es vs hwk ↦ ?_⟩
    rw [hw, Out.ret.injEq] at hwk
    rw [← hwk.2]
    rfl
  · -- the tail call: its entry set is the own one
    obtain ⟨-, rfl, -⟩ := hcall hwk (List.mem_append_right _ List.mem_cons_self)
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl (.inl ⟨_, hsm, ?_⟩))⟩
    rw [hps]
    rw [hta] at hy
    exact hy
  · -- the return set
    rw [hsm, Option.some.injEq] at hS
    subst hS
    have hes := hwk
    rw [hw, Out.ret.injEq] at hes
    obtain ⟨rfl, rfl⟩ := hes
    rw [hps] at hy
    obtain ⟨m, d0, R0, hm, hd0, hR0, em, ed, eR, hrep⟩ := hy
    have em : σ (.n 2) = gen ^ m := em
    have ed : σ (.n 0) = gen ^ d0 := ed
    have eR : σ (.n 1) = gen ^ R0 := eR
    have hrep : Repeated rd (σ (.n 3)) (m + 1) d0 R0 y := hrep
    obtain rfl : m = n - 1 := exp_inj hm (by omega) (em.symm.trans h2)
    obtain rfl : d = d0 := exp_inj (by omega) hd0 (h0.symm.trans ed)
    obtain rfl : R = R0 := exp_inj hR hR0 (h1.symm.trans eR)
    rw [show n - 1 + 1 = n by omega] at hrep
    obtain ⟨j, hj, d', hd1, hd2, hmj, rfl⟩ := hrep
    rcases Nat.eq_or_lt_of_le hd1 with rfl | hlt
    · -- this iteration's repeat: its last load's cell
      obtain rfl : j = r := hM.2 d hd j hj r hr hmj hmr
      refine .inl (.inr ⟨.atom (.load (.n 18) (.n 12) qFold), List.mem_append_left _
        (atom_mem_slEvs (by simp [lrpAtoms, lrpLoopA, osLd])), HCert.kindOk_of_wordOnly hwo _, ?_⟩)
      change foldAddr (σ (.n 3)) j = cellAt σ (.n 12) qFold
      rw [cellAt, e12, limb_mul_gen_pow, foldAddr, Nat.add_comm]
    · -- a later repeat: the tail call's return set, the call taken
      have hne : σ (.n (19 + 2)) ≠ 0 := by
        rw [t2, h0, h1, ne_eq, B1.gen_pow_add_eq_zero_iff]
        intro h
        have := exp_inj hR (by omega) h
        omega
      refine .inr (.inl (.inr ⟨Cf.fn.id, lrpTailArgs, [], lrpLoopSem, List.mem_append_right _ ?_, hsm, ?_⟩))
      · rw [slEvs]
        simp only [hne, ↓reduceIte]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.append_nil, hta]
        refine ⟨n - 1, d + 1, R, by omega, by omega, hR, h2, h23, h1, j, ?_, d', hlt, hd2, hmj, rfl⟩
        rw [show n - 1 + 1 = n by omega]
        exact hj
  · -- the exempt run: the opener's fold, a query marked `1`
    obtain rfl := hxpre q hq
    refine .inl ⟨_, hsm, hopen y ⟨o, ho, hmo, ?_⟩⟩
    obtain ⟨ylo, yhi, j, hlo, hhi, hj0, hj1, rfl⟩ := hy
    change rep ((⟨[], 0⟩ : CCell).valW _) = some ylo at hlo
    change rep ((⟨[], 1⟩ : CCell).valW _) = some yhi at hhi
    rw [rep_const (by decide), Option.some.injEq] at hlo hhi
    obtain rfl : j = 0 := by omega
    have hw3 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 3 = σ (.n 3) := by rw [hps]; rfl
    have hw4 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 4 = gen ^ o := by
      rw [hps, ownG, hgh]
      exact hg.trans e5
    change ((⟨[(3, 1), (4, 1)], qFold⟩ : CCell).valW _ * ofK (addressOfIndex (1 * 0))).limb 0 = _
    simp only [CCell.valW, prodW, pow_one, mul_one, hw3, hw4]
    rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, limb_mul_gen_pow, foldAddr, Nat.add_comm,
      show addressOfIndex (1 * 0) = 1 from pow_zero _, mul_one]

/-! ## `level_repeats` -/

/-- `level_repeats`' atoms. -/
def lrpHead : List Stmt := [osCst 3 (gw 0), osAdd (3 + 1) 3 1, osCst (3 + 2) (gw 0)]

/-- Its call's arguments. -/
def lrpArgs : List V := .n (3 + 2) :: .n 1 :: [2, 0].map V.n

/-- **`level_repeats`' path**: its atoms, then its loop's call, taken or not. -/
theorem lrp_walk (σ : Val) (loop : FnId) :
    walk σ (lrpBody loop) = .ret (lrpHead.flatMap (slEvs σ) ++
      slEvs σ (.callIf (.n (3 + 1)) loop lrpArgs)) [] := by
  have hs : lrpBody loop = (lrpHead ++ [.callIf (.n (3 + 1)) loop lrpArgs]) ++ [.ret []] := rfl
  rw [hs, walk_straight σ [] _ rfl, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **`level_repeats`' obligations** at a frame of a level of `n` queries with `R` repeats and the level's marks: for
core data whose body is the template over the loop `loop`, another function, whose contract is `lrpSem` and its loop's `lrpLoopSem`,
whose one run exempt at return is `lrpXpost`, none at entry. -/
theorem lrp_semF {rd : Reader} {Cf : CFun} {σ : Val} {loop : FnId} {n R : ℕ}
    (hbody : Cf.fn.body = lrpBody loop) (hpar : Cf.fn.params = osParams 3) (hne : loop ≠ Cf.fn.id)
    (hsm : Cf.sm Cf.fn.id = some lrpSem) (hsml : Cf.sm loop = some lrpLoopSem) (hxpre : Cf.xpre = [])
    (hxpost : ∀ q ∈ Cf.xpost, q = lrpXpost)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    (hn1 : 1 ≤ n) (hn32 : n ≤ 2 ^ 32) (hR : R < 2 ^ 32)
    (h1 : σ (.n 1) = gen ^ R) (h2 : σ (.n 2) = gen ^ (n - 1))
    (hM : LevelMarks rd (σ (.n 0)) n R) : SemF Cf rd σ := by
  have hw := lrp_walk σ loop
  rw [← hbody] at hw
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2)] := by rw [hpar]; rfl
  have hla : lrpArgs.map σ = [σ (.n (3 + 2)), σ (.n 1), σ (.n 2), σ (.n 0)] := rfl
  -- the head's values
  have hat : ∀ a, Stmt.atom a ∈ lrpHead → a.Holds rd σ := fun a ha ↦
    hholds _ _ hw _ (List.mem_append_left _ (atom_mem_slEvs ha))
  have hg0 : gw 0 = 1 := by rw [gw_eq (by decide), pow_zero]
  have e3 : σ (.n 3) = 1 := (hat (.const (.n 3) (gw 0)) (by simp [lrpHead, osCst])).trans hg0
  have e4 : σ (.n (3 + 1)) = σ (.n 3) + σ (.n 1) :=
    hat (.add (.n (3 + 1)) (.n 3) (.n 1)) (by simp [lrpHead, osAdd])
  have e5 : σ (.n (3 + 2)) = 1 := (hat (.const (.n (3 + 2)) (gw 0)) (by simp [lrpHead, osCst])).trans hg0
  have hopen : ∀ y, Opened rd (σ (.n 0)) n y → OpenedAt 0 2 rd (Cf.fn.params.map σ) y := fun y h ↦ by
    rw [hps]
    exact ⟨n - 1, by omega, h2, by rw [show n - 1 + 1 = n by omega]; exact h⟩
  -- an event of the path that is a call is the loop's
  have hcall : ∀ {g : FnId} {args rets : List V} {es : List Ev} {vs : List V},
      walk σ Cf.fn.body = .ret es vs → Ev.call g args rets ∈ es →
        g = loop ∧ args = lrpArgs ∧ rets = [] := fun {g args rets es vs} h he ↦ by
    rw [hw, Out.ret.injEq] at h
    rw [← h.1] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨a, ha, -⟩ := slEvs_atoms (by simp [lrpHead, osCst, osAdd]) he
      cases ha
    · rw [slEvs] at he
      rcases List.mem_cons.mp he with he | he
      · cases he
      · rw [List.mem_singleton] at he
        by_cases hc : σ (.n (3 + 1)) = 0
        · simp only [hc, ↓reduceIte, reduceCtorEq] at he
        · simp only [hc, ↓reduceIte] at he
          exact Ev.call.inj he
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ _ pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S hwk _ ↦
        absurd (hcall hwk (List.mem_append_right _ List.mem_cons_self)).1.symm hne
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq ↦ (by rw [hxpre] at hq; cases hq)
      xpost := fun es vs hwk q hq y hy ↦ ?_ }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨by rw [hpar]; rfl, fun es vs hwk ↦ ?_⟩
    rw [hw, Out.ret.injEq] at hwk
    rw [← hwk.2]
    rfl
  · -- the loop's call: its entry set is the own one
    obtain ⟨rfl, rfl, rfl⟩ := hcall hwk (List.mem_append_right _ List.mem_cons_self)
    rw [hsml, Option.some.injEq] at hS
    subst hS
    refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl ⟨_, hsm, ?_⟩)⟩
    rw [hps]
    rw [hla] at hy
    exact hy
  · -- no return set
    rw [hsm, Option.some.injEq] at hS
    subst hS
    exact hy.elim
  · -- the exempt run: every query's fold, an opened one's or a repeat's
    obtain rfl := hxpost q hq
    have hes := hwk
    rw [hw, Out.ret.injEq] at hes
    obtain ⟨rfl, rfl⟩ := hes
    obtain ⟨ylo, yhi, j, hlo, hhi, -, hj1, hyeq⟩ := hy
    have hw0 : slotW (Cf.fn.params.map σ ++ ([] : List V).map σ) 0 = σ (.n 0) := by rw [hps]; rfl
    have hw2 : slotW (Cf.fn.params.map σ ++ ([] : List V).map σ) 2 = gen ^ (n - 1) := by rw [hps]; exact h2
    change rep ((⟨[(2, 1)], 1⟩ : CCell).valW _) = some yhi at hhi
    have hhv : (⟨[(2, 1)], 1⟩ : CCell).valW (slotW (Cf.fn.params.map σ ++ ([] : List V).map σ)) =
        ofK (addressOfIndex n) := by
      simp only [CCell.valW, prodW, pow_one, mul_one, hw2]
      rw [← gen_eq_ofK, ← pow_succ, show n - 1 + 1 = n by omega, gen_pow_eq_ofK]
    rw [hhv, rep_of (lt_of_le_of_lt hn32 (by decide)), Option.some.injEq] at hhi
    subst hhi
    have hyf : (((⟨[(0, 1)], qFold⟩ : CCell).valW (slotW (Cf.fn.params.map σ ++ ([] : List V).map σ)) *
        ofK (addressOfIndex (1 * j))).limb 0) = foldAddr (σ (.n 0)) j := by
      simp only [CCell.valW, prodW, pow_one, mul_one, hw0, one_mul]
      rw [B1.limb0_mul_ofK, B1.limb0_mul_ofK, mul_assoc, foldAddr, addressOfIndex, addressOfIndex, addressOfIndex,
        ← pow_add]
    obtain rfl : y = foldAddr (σ (.n 0)) j := hyeq.trans hyf
    rcases hM.1 j hj1 with h | ⟨d, hd, h⟩
    · exact .inr (.inl ⟨_, hsm, hopen _ ⟨j, hj1, h, rfl⟩⟩)
    · -- a repeat: the loop's return set, the call taken
      have hne : σ (.n (3 + 1)) ≠ 0 := by
        rw [e4, e3, h1, ne_eq, e_add_eq_zero_iff]
        intro h1R
        have := (gen_pow_eq_one_iff (a := R) (by omega)).mp h1R.symm
        omega
      refine .inr (.inr ⟨loop, lrpArgs, [], lrpLoopSem, List.mem_append_right _ ?_, hsml, ?_⟩)
      · rw [slEvs]
        simp only [hne, ↓reduceIte]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.append_nil, hla]
        refine ⟨n - 1, 0, R, by omega, by norm_num, hR, h2, e5.trans (pow_zero _).symm, h1, j, ?_, d, Nat.zero_le _,
          hd, h, rfl⟩
        rw [show n - 1 + 1 = n by omega]
        exact hj1

end

end LeanVM.Guest.CoreMode.Own.level_repeats

/-!
# `level_repeats` and its loop at their honest instances

`lrp_semAt`, `lrpLoop_semAt`: the obligations (`lrp_semF`, `lrpLoop_semF`) at an honest instance with the level's
marks (`EndExec.LmQ`), for core data of the deployed function: its body is the template (`B1.Whir.lrp_fn`), its
contracts the registry's, its exempt runs those the registry's entry allows; at a valuation agreeing with the
instance's below `GB`, the loop's ghost word its hinted opener's slot.
-/

namespace LeanVM.Guest.CoreMode.Own.level_repeats

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Whir

public section

/-- **`level_repeats`' obligations at an honest instance.** -/
theorem lrp_semAt {r : Ref} {I : Inst} (hLm : LmQ r I) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node (fn_idx% «level_repeats») σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? (fn_idx% «level_repeats») = some Cf.fn)
    (hsm : Cf.sm (fn_idx% «level_repeats») = some lrpSem)
    (hsml : Cf.sm (fn_idx% «level_repeats_loop0») = some lrpLoopSem)
    (hxpre : ∀ q ∈ Cf.xpre, false = true) (hxpost : ∀ q ∈ Cf.xpost, (q == lrpXpost) = true) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v)
    (hholds : ∀ es vs, walk σ' Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds r.img.read σ') :
    SemF Cf r.img.read σ' := by
  obtain ⟨fn, hf, hps, hb⟩ := lrp_fn.1
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hid : Cf.fn.id = fn_idx% «level_repeats» := Program.id_of_find? hfind
  obtain ⟨n, R, hn1, hn11, hRn, e1, e2, hM⟩ := hLm.1 σ bufs kids hIt
  refine lrp_semF (n := n) (R := R) hb hps (by rw [hid]; decide) (by rw [hid]; exact hsm) hsml
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq))
    (fun q hq ↦ beq_iff_eq.mp (hxpost q hq)) hholds hn1 (by omega) (by omega)
    ((hag _ (by decide)).trans e1) ((hag _ (by decide)).trans e2) ?_
  rw [hag (.n 0) (by decide)]
  exact hM

/-- **Its loop's obligations at an honest instance.** -/
theorem lrpLoop_semAt {r : Ref} (hr : r.Ok) {I : Inst} (hLm : LmQ r I) {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (hIt : I.t = .node (fn_idx% «level_repeats_loop0») σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? (fn_idx% «level_repeats_loop0») = some Cf.fn)
    (hsm : Cf.sm (fn_idx% «level_repeats_loop0») = some lrpLoopSem)
    (hvk : vgK Cf.fn = some [val% «level_repeats_loop0» "pair[1]"])
    (hxpre : ∀ q ∈ Cf.xpre, (q == lrpLoopXpre) = true) (hxpost : ∀ q ∈ Cf.xpost, false = true)
    (hwo : Cf.H.wordOnly = true) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v)
    (hvg : ∀ vs, vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
      ∀ j v, vs[j]? = some v → σ' (.n (GB + j)) = σ (.n v))
    (hholds : ∀ es vs, walk σ' Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds r.img.read σ') :
    SemF Cf r.img.read σ' := by
  obtain ⟨fn, hf, hps, hb⟩ := lrp_fn.2
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hid : Cf.fn.id = fn_idx% «level_repeats_loop0» := Program.id_of_find? hfind
  obtain ⟨n, R, d, hn1, hn11, hd, hRn, e0, e1, e2, hM⟩ := hLm.2 σ bufs kids hIt
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  have h23 : 23 ≤ r.κ := twentyThree_le_logMem _
  have hnκ : n ≤ 2 ^ r.κ := le_trans hn11 (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨hgh, hσg⟩ := hvg _ hvk
  refine lrpLoop_semF (n := n) (R := R) (d := d) (by omega) r.img rfl (by rw [hid]; exact hb) hps
    (by rw [hid]; exact hsm) (fun q hq ↦ beq_iff_eq.mp (hxpre q hq))
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)) hwo hgh
    ((hσg 0 _ rfl).trans (hag (.n 5) (by decide)).symm) hholds hn1 hnκ (by omega) hd (by omega)
    ((hag _ (by decide)).trans e0) ((hag _ (by decide)).trans e1) ((hag _ (by decide)).trans e2) ?_
  rw [hag (.n 3) (by decide)]
  exact hM

end

end LeanVM.Guest.CoreMode.Own.level_repeats

namespace LeanVM.Guest.CoreMode.Own.level_repeats

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

public section

theorem expFacts_eq : expFacts = expCarry.map fun c ↦ (c.1, c.2.1, none, c.2.2.2) := by
  simp [expFacts, expCarry]

/-- **Its exponent facts** (`expOk_of_carry`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := by
  intro c hc
  rw [expFacts_eq] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact expOk_of_carry (FnReg.expCarry_of_level_repeats _ hc')

/-- **Its semantic contracts' obligations** (`lrp_semAt`, `lrpLoop_semAt`), with the level's marks at its instances
(`lmQ_all`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false] at hc
  have hs : FnReg.semOf (fn_idx% «level_repeats») = some lrpSem ∧
      FnReg.semOf (fn_idx% «level_repeats_loop0») = some lrpLoopSem :=
    ⟨semOf_of_mem (FnReg.sems_of_level_repeats _ (by simp [sems])),
      semOf_of_mem (FnReg.sems_of_level_repeats _ (by simp [sems]))⟩
  rcases hc with rfl | rfl
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' hag _ hB
    exact lrp_semAt (lmQ_all hr I hI) hIt hfind (by rw [hsm]; exact hs.1) (by rw [hsm]; exact hs.2) hxpre hxpost
      hag hB.holds
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ hwo σ' hag hvg hB
    exact lrpLoop_semAt hr (lmQ_all hr I hI) hIt hfind (by rw [hsm]; exact hs.2)
      (by rw [CoreMode.vgK, Program.id_of_find? hfind]; rfl) hxpre hxpost
      (hwo (FnReg.semWo_of_level_repeats _ (by simp [semWo]))) hag hvg hB.holds

end

end LeanVM.Guest.CoreMode.Own.level_repeats
