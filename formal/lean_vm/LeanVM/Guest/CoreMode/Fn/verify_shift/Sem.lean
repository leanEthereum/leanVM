/-
  LeanVM.Guest.CoreMode.Fn.verify_shift.Sem

  `verify_shift_loop0`'s semantic contract's obligations (`CoreMode.SemF`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.verify_shift.Data
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.Pack.P6.Core
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.CoreMode.Fam.SemReg
public import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.StmtsAppend
import Mathlib.Tactic.Ring
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_shift_loop0»

/-!
# `verify_shift_loop0`: the stream words of the rounds still to run

The loop `(xk, bound, rounds, chi, rho, tabs)` calls `shift_round` on the record `rounds·xk^6`, then calls itself at
`xk·g` unless `xk·g = bound`. Its contract (`vshLoopSem`) asks the stream words at the cursor of each record it still
runs written at entry. `shift_round`'s entry set is the one at `j = 0`; the tail call's, at `j`, is the own one at
`j + 1`, the tail call being taken (`xk·g ≠ bound`). It has no return set and no run exempt.
-/

namespace LeanVM.Guest.CoreMode.Own.verify_shift

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.CoreMode.Own.shift_round (CurWords srSem)

@[expose] public section

/-- The loop's body before its tail call. -/
noncomputable def vlA : List Stmt := (Fn.«verify_shift_loop0».core).body.take (pos% «verify_shift_loop0» "s2#4+1")

/-- The tail call's arguments. -/
def vlTail : List V := [.n 16, .n 1, .n 2, .n 3, .n 4, .n 5]

theorem vl_body : (Fn.«verify_shift_loop0».core).body =
    (vlA ++ [Stmt.callIf (.n (val% «verify_shift_loop0» "s2#2")) fn_idx% «verify_shift_loop0» vlTail]) ⧺ [.ret []] := rfl

theorem vl_straight : (vlA ++ [Stmt.callIf (.n (val% «verify_shift_loop0» "s2#2")) fn_idx% «verify_shift_loop0» vlTail]).all Stmt.straight = true := by
  decide +kernel

/-- Its statements before the tail: atoms but one call of `shift_round`. -/
theorem vlA_calls : vlA.all (fun s ↦ match s with
    | .atom _ => true
    | .call f args rets => f == fn_idx% «shift_round» && args == [.n (val% «verify_shift_loop0» "s0#3"), .n (val% «verify_shift_loop0» "s0#5"), .n (val% «verify_shift_loop0» "rho"), .n (val% «verify_shift_loop0» "xk"), .n (val% «verify_shift_loop0» "tabs")] && rets.isEmpty
    | _ => false) = true := by decide +kernel

/-- The atoms of the loop's body before its tail call. -/
noncomputable def vlAtoms : List Atom := vlA.filterMap fun s ↦ match s with
  | .atom a => some a
  | _ => none

theorem mem_vlA {a : Atom} (h : a ∈ vlAtoms) : Stmt.atom a ∈ vlA := by
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.mp h
  cases s with
  | atom b => simp only [Option.some.injEq] at e; rw [← e]; exact hs
  | _ => simp at e

theorem vl_find : coreProgram.find? (fn_idx% «verify_shift_loop0») = some Fn.«verify_shift_loop0».core :=
  coreProgram_find?_at (j := idx% «verify_shift_loop0») rfl

theorem semOf_vl : FnReg.semOf (fn_idx% «verify_shift_loop0») = some vshLoopSem :=
  semOf_of_mem (FnReg.sems_of_verify_shift _ (by simp [sems]))

theorem semOf_sr' : FnReg.semOf (fn_idx% «shift_round») = some srSem :=
  semOf_of_mem (FnReg.sems_of_shift_round _ (by simp [shift_round.sems]))

/-- **The loop's path's calls**: `shift_round` on its record, or its tail call, taken. -/
theorem vl_call {σ : Val} {g : FnId} {args rets : List V}
    (he : Ev.call g args rets ∈ vlA.flatMap (slEvs σ) ++
      slEvs σ (Stmt.callIf (.n (val% «verify_shift_loop0» "s2#2")) fn_idx% «verify_shift_loop0» vlTail)) :
    (g = fn_idx% «shift_round» ∧ args = [.n (val% «verify_shift_loop0» "s0#3"), .n (val% «verify_shift_loop0» "s0#5"), .n (val% «verify_shift_loop0» "rho"), .n (val% «verify_shift_loop0» "xk"), .n (val% «verify_shift_loop0» "tabs")] ∧ rets = []) ∨
      (g = fn_idx% «verify_shift_loop0» ∧ args = vlTail ∧ rets = [] ∧ σ (.n (val% «verify_shift_loop0» "s2#2")) ≠ 0) := by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
    have hc := List.all_eq_true.mp vlA_calls s hs
    cases s with
    | atom a => simp [slEvs] at hes
    | call f a r =>
      simp only [slEvs, List.mem_singleton, Ev.call.injEq] at hes
      obtain ⟨rfl, rfl, rfl⟩ := hes
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
      exact .inl ⟨hc.1.1, hc.1.2, hc.2⟩
    | _ => simp at hc
  · rw [slEvs] at he
    rcases List.mem_cons.mp he with he | he
    · cases he
    · rw [List.mem_singleton] at he
      by_cases h14 : σ (.n (val% «verify_shift_loop0» "s2#2")) = 0
      · simp only [h14, ↓reduceIte, reduceCtorEq] at he
      · simp only [h14, ↓reduceIte, Ev.call.injEq] at he
        exact .inr ⟨he.1, he.2.1, he.2.2, h14⟩

/-- **The loop's obligations.** -/
theorem vshLoop_semFnOk : SemFnOk (fn_idx% «verify_shift_loop0», (fun _ ↦ false), fun _ ↦ false) := by
  intro r _ I _ σ bufs kids _ Cf hfind hsm hxpre hxpost _ _ _ σ' _ _ hB
  have e : Cf.fn = Fn.«verify_shift_loop0».core := (Option.some.inj (vl_find.symm.trans hfind)).symm
  have hid : Cf.fn.id = fn_idx% «verify_shift_loop0» := Program.id_of_find? hfind
  have hw : walk σ' Cf.fn.body = .ret ((vlA ++
      [Stmt.callIf (.n (val% «verify_shift_loop0» "s2#2")) fn_idx% «verify_shift_loop0» vlTail]).flatMap (slEvs σ')) [] := by
    rw [e, vl_body]; exact walk_straight σ' [] _ vl_straight
  have hS : Cf.sm Cf.fn.id = some vshLoopSem := by rw [hsm, hid]; exact semOf_vl
  have hSr : Cf.sm (fn_idx% «shift_round») = some srSem := by rw [hsm]; exact semOf_sr'
  have hev : ∀ {es : List Ev}, (vlA ++ [Stmt.callIf (.n (val% «verify_shift_loop0» "s2#2")) fn_idx% «verify_shift_loop0» vlTail]).flatMap (slEvs σ') =
      es → ∀ e ∈ es, e.Holds (rdOf r.img) σ' := fun h e he ↦ hB.holds _ _ hw e (h ▸ he)
  -- the atoms' values
  have hat : ∀ a, a ∈ vlAtoms → a.Holds (rdOf r.img) σ' := fun a ha ↦
    hev rfl (.atom a) (List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (mem_vlA ha), by
      rw [slEvs]; exact List.mem_singleton_self _⟩)
  have e6 : σ' (.n (val% «verify_shift_loop0» "s0#0")) = σ' (.n (val% «verify_shift_loop0» "xk")) * σ' (.n (val% «verify_shift_loop0» "xk")) := hat (.mul (.n (val% «verify_shift_loop0» "s0#0")) (.n (val% «verify_shift_loop0» "xk")) (.n (val% «verify_shift_loop0» "xk"))) (by decide +kernel)
  have e7 : σ' (.n (val% «verify_shift_loop0» "s0#1")) = σ' (.n (val% «verify_shift_loop0» "s0#0")) * σ' (.n (val% «verify_shift_loop0» "xk")) := hat (.mul (.n (val% «verify_shift_loop0» "s0#1")) (.n (val% «verify_shift_loop0» "s0#0")) (.n (val% «verify_shift_loop0» "xk"))) (by decide +kernel)
  have e8 : σ' (.n (val% «verify_shift_loop0» "s0#2")) = σ' (.n (val% «verify_shift_loop0» "s0#1")) * σ' (.n (val% «verify_shift_loop0» "s0#1")) := hat (.mul (.n (val% «verify_shift_loop0» "s0#2")) (.n (val% «verify_shift_loop0» "s0#1")) (.n (val% «verify_shift_loop0» "s0#1"))) (by decide +kernel)
  have e9 : σ' (.n (val% «verify_shift_loop0» "s0#3")) = σ' (.n (val% «verify_shift_loop0» "rounds")) * σ' (.n (val% «verify_shift_loop0» "s0#2")) := hat (.mul (.n (val% «verify_shift_loop0» "s0#3")) (.n (val% «verify_shift_loop0» "rounds")) (.n (val% «verify_shift_loop0» "s0#2"))) (by decide +kernel)
  have e12 : σ' (.n (val% «verify_shift_loop0» "s2#0")) = word 2 0 := hat (.const (.n (val% «verify_shift_loop0» "s2#0")) (word 2 0)) (by decide +kernel)
  have e13 : σ' (.n (val% «verify_shift_loop0» "s2#1")) = σ' (.n (val% «verify_shift_loop0» "xk")) * σ' (.n (val% «verify_shift_loop0» "s2#0")) := hat (.mul (.n (val% «verify_shift_loop0» "s2#1")) (.n (val% «verify_shift_loop0» "xk")) (.n (val% «verify_shift_loop0» "s2#0"))) (by decide +kernel)
  have e14 : σ' (.n (val% «verify_shift_loop0» "s2#2")) = σ' (.n (val% «verify_shift_loop0» "s2#1")) + σ' (.n (val% «verify_shift_loop0» "bound")) := hat (.add (.n (val% «verify_shift_loop0» "s2#2")) (.n (val% «verify_shift_loop0» "s2#1")) (.n (val% «verify_shift_loop0» "bound"))) (by decide +kernel)
  have e15 : σ' (.n (val% «verify_shift_loop0» "s2#3")) = word 2 0 := hat (.const (.n (val% «verify_shift_loop0» "s2#3")) (word 2 0)) (by decide +kernel)
  have e16 : σ' (.n (val% «verify_shift_loop0» "s2#4")) = σ' (.n (val% «verify_shift_loop0» "xk")) * σ' (.n (val% «verify_shift_loop0» "s2#3")) := hat (.mul (.n (val% «verify_shift_loop0» "s2#4")) (.n (val% «verify_shift_loop0» "xk")) (.n (val% «verify_shift_loop0» "s2#3"))) (by decide +kernel)
  have hps : Cf.fn.params.map σ' =
      [σ' (.n (val% «verify_shift_loop0» "xk")), σ' (.n (val% «verify_shift_loop0» "bound")), σ' (.n (val% «verify_shift_loop0» "rounds")), σ' (.n (val% «verify_shift_loop0» "chi")), σ' (.n (val% «verify_shift_loop0» "rho")), σ' (.n (val% «verify_shift_loop0» "tabs"))] := by rw [e]; rfl
  have hcall : ∀ {pre es : List Ev} {g : FnId} {args rets : List V},
      (vlA ++ [Stmt.callIf (.n (val% «verify_shift_loop0» "s2#2")) fn_idx% «verify_shift_loop0» vlTail]).flatMap (slEvs σ') =
        pre ++ Ev.call g args rets :: es →
      (g = fn_idx% «shift_round» ∧ args = [.n (val% «verify_shift_loop0» "s0#3"), .n (val% «verify_shift_loop0» "s0#5"), .n (val% «verify_shift_loop0» "rho"), .n (val% «verify_shift_loop0» "xk"), .n (val% «verify_shift_loop0» "tabs")] ∧ rets = []) ∨
        (g = fn_idx% «verify_shift_loop0» ∧ args = vlTail ∧ rets = [] ∧ σ' (.n (val% «verify_shift_loop0» "s2#2")) ≠ 0) :=
    fun {pre es g args rets} h ↦ vl_call (by
      have hm : Ev.call g args rets ∈
          (vlA ++ [Stmt.callIf (.n (val% «verify_shift_loop0» "s2#2")) fn_idx% «verify_shift_loop0» vlTail]).flatMap (slEvs σ') := by
        rw [h]; exact List.mem_append_right _ List.mem_cons_self
      simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hm)
  refine
    { own := fun S h ↦ ?_
      call := fun t g _ hne pre args rets es vs S hwk h ↦ ?_
      tail := fun pre args es vs S hwk h ↦ ?_
      ret := fun es vs S _ h y hy ↦ ?_
      xpre := fun q hq ↦ absurd (hxpre q hq) Bool.false_ne_true
      xpost := fun es vs _ q hq ↦ absurd (hxpost q hq) Bool.false_ne_true }
  · rw [hS, Option.some.injEq] at h
    subst h
    refine ⟨by rw [e]; rfl, fun es vs hwk ↦ ?_⟩
    rw [hw, Out.ret.injEq] at hwk
    rw [← hwk.2]; rfl
  · -- `shift_round`'s entry set: the own one at `j = 0`
    rw [hw, Out.ret.injEq] at hwk
    rcases hcall hwk.1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩
    · rw [hSr, Option.some.injEq] at h
      subst h
      refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl ⟨vshLoopSem, hS, 0, fun i hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩)⟩
      rw [hps]
      have h9 : σ' (.n (val% «verify_shift_loop0» "s0#3")) = σ' (.n (val% «verify_shift_loop0» "rounds")) * (σ' (.n (val% «verify_shift_loop0» "xk")) * gen ^ 0) ^ guest_const% SHIFT_SLOTS := by
        rw [e9, e8, e7, e6, pow_zero, mul_one]
        ring
      change CurWords _ (σ' (.n (val% «verify_shift_loop0» "rounds")) * (σ' (.n (val% «verify_shift_loop0» "xk")) * gen ^ 0) ^ guest_const% SHIFT_SLOTS) y
      rw [← h9]
      exact hy
    · exact absurd hid (fun h ↦ hne h.symm)
  · -- the tail call's entry set at `j`: the own one at `j + 1`
    rw [hw, Out.ret.injEq] at hwk
    rcases hcall hwk.1 with ⟨hg, -⟩ | ⟨-, rfl, -, h14⟩
    · rw [hid] at hg; exact absurd hg (by decide)
    · rw [hS, Option.some.injEq] at h
      subst h
      have hg16 : σ' (.n (val% «verify_shift_loop0» "s2#4")) = σ' (.n (val% «verify_shift_loop0» "xk")) * gen := by rw [e16, e15, B1.word_gen]
      refine ⟨rfl, rfl, fun y hy ↦ .inr (.inl (.inl ⟨vshLoopSem, hS, ?_⟩))⟩
      obtain ⟨j, hj, hc⟩ := hy
      rw [hps]
      refine ⟨j + 1, fun i hi ↦ ?_, ?_⟩
      · rcases i with _ | i
        · intro he
          apply h14
          change σ' (.n (val% «verify_shift_loop0» "xk")) * gen ^ (0 + 1) = σ' (.n (val% «verify_shift_loop0» "bound")) at he
          rw [e14, e13, e12, B1.word_gen, ← he, zero_add, pow_one]
          exact Value.e_add_self _
        · have := hj i (by omega)
          change σ' (.n (val% «verify_shift_loop0» "s2#4")) * gen ^ (i + 1) ≠ σ' (.n (val% «verify_shift_loop0» "bound")) at this
          rw [hg16] at this
          change σ' (.n (val% «verify_shift_loop0» "xk")) * gen ^ (i + 1 + 1) ≠ σ' (.n (val% «verify_shift_loop0» "bound"))
          intro he
          apply this
          rw [← he]
          ring
      · have hx : σ' (.n (val% «verify_shift_loop0» "s2#4")) * gen ^ j = σ' (.n (val% «verify_shift_loop0» "xk")) * gen ^ (j + 1) := by rw [hg16]; ring
        change CurWords _ (σ' (.n (val% «verify_shift_loop0» "rounds")) * (σ' (.n (val% «verify_shift_loop0» "s2#4")) * gen ^ j) ^ guest_const% SHIFT_SLOTS) y at hc
        change CurWords _ (σ' (.n (val% «verify_shift_loop0» "rounds")) * (σ' (.n (val% «verify_shift_loop0» "xk")) * gen ^ (j + 1)) ^ guest_const% SHIFT_SLOTS) y
        rwa [← hx]
  · rw [hS, Option.some.injEq] at h
    subst h
    exact hy.elim

end

end LeanVM.Guest.CoreMode.Own.verify_shift
