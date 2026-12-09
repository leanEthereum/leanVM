/-
  LeanVM.Guest.CoreMode.Fn.shift_round.Sem

  `shift_round`'s semantic contract's obligations (`CoreMode.SemF`).
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.CoreMode.Fn.shift_round.Data
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.shift_round
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.Pack.P0.Core
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.CoreMode.Fam.SemReg
public import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.CoreMode.HeapCRun
import Mathlib.Data.List.GetD

/-!
# `shift_round`: the stream words at its record's cursor

`shift_round(rd, chi_k, rho, xk, tabs)` is straight-line: it loads its record's words, calls `opening_tail_round` on
them, which reads the two stream words at the cursor `rd[ROUND_CURSOR]`, and stores the next record. Its contract
(`srSem`) asks those two words written at entry; its heap signature reads them as runs of one cell at the ghost word
the cursor (`srXpre`), which its entry set gives, the cursor being its own first load (`sr_semF`). It calls no function
with a contract and has no return set.
-/

namespace LeanVM.Guest.CoreMode.Own.shift_round

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- Its body before its `ret`. -/
noncomputable def srA : List Stmt := (Fn.«shift_round».core).body.take 33

theorem sr_body : (Fn.«shift_round».core).body = srA ⧺ [.ret []] := rfl

theorem srA_straight : srA.all Stmt.straight = true := by decide +kernel

/-- Its statements are atoms but one call of `opening_tail_round`. -/
theorem srA_calls : srA.all (fun s ↦ match s with
    | .atom _ => true
    | .call f _ _ => f == fn_idx% «opening_tail_round»
    | _ => false) = true := by decide +kernel

/-- Its cursor is its load of its record's word `ROUND_CURSOR`. -/
theorem srA_cur : Stmt.atom (.load (.n (val% «shift_round» "f~5")) (.n 0) (guest_const% ROUND_CURSOR)) ∈ srA := by
  have h : Atom.load (.n (val% «shift_round» "f~5")) (.n 0) (guest_const% ROUND_CURSOR) ∈
      srA.filterMap (fun s ↦ match s with | .atom a => some a | _ => none) := by decide +kernel
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.mp h
  cases s with
  | atom b => simp only [Option.some.injEq] at e; rw [← e]; exact hs
  | _ => simp at e

theorem sr_find : coreProgram.find? (fn_idx% «shift_round») = some Fn.«shift_round».core :=
  coreProgram_find?_at (j := idx% «shift_round») rfl

theorem semOf_sr : FnReg.semOf (fn_idx% «shift_round») = some srSem :=
  semOf_of_mem (FnReg.sems_of_shift_round _ (by simp [sems]))

theorem semOf_otr : (FnReg.semOf (fn_idx% «opening_tail_round»)).isNone = true := by decide +kernel

/-- **Its path's calls** are of `opening_tail_round`. -/
theorem sr_call {σ : Val} {g : FnId} {args rets : List V} (he : Ev.call g args rets ∈
    srA.flatMap (slEvs σ)) : g = fn_idx% «opening_tail_round» := by
  obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
  have hc := List.all_eq_true.mp srA_calls s hs
  have hst := List.all_eq_true.mp srA_straight s hs
  cases s with
  | atom a => simp [slEvs] at hes
  | call f a r =>
    simp only [slEvs, List.mem_singleton, Ev.call.injEq] at hes
    obtain ⟨rfl, -, -⟩ := hes
    exact beq_iff_eq.mp hc
  | _ => simp at hc

/-- **Its obligations.** -/
theorem sr_semFnOk : SemFnOk (fn_idx% «shift_round», (fun q ↦ q.eqK (srXpre 0) || q.eqK (srXpre 1)),
    fun _ ↦ false) := by
  intro r _ I _ σ bufs kids _ Cf hfind hsm hxpre hxpost _ _ _ σ' hag hvg hB
  have e : Cf.fn = Fn.«shift_round».core := (Option.some.inj (sr_find.symm.trans hfind)).symm
  have hid : Cf.fn.id = fn_idx% «shift_round» := Program.id_of_find? hfind
  have hw : walk σ' Cf.fn.body = .ret (srA.flatMap (slEvs σ')) [] := by
    rw [e, sr_body]; exact walk_straight σ' [] srA srA_straight
  have hS : Cf.sm Cf.fn.id = some srSem := by rw [hsm, hid]; exact semOf_sr
  have hnone : Cf.sm (fn_idx% «opening_tail_round») = none := by
    rw [hsm]; exact Option.isNone_iff_eq_none.mp semOf_otr
  refine
    { own := fun S h ↦ ?_
      call := fun t g _ _ pre args rets es vs S hwk h ↦ ?_
      tail := fun pre args es vs S hwk _ ↦ ?_
      ret := fun es vs S _ h y hy ↦ ?_
      xpre := fun q hq y hy ↦ ?_
      xpost := fun es vs _ q hq ↦ ?_ }
  · rw [hS, Option.some.injEq] at h
    subst h
    refine ⟨by rw [e]; rfl, fun es vs hwk ↦ ?_⟩
    rw [hw, Out.ret.injEq] at hwk
    rw [← hwk.2]; rfl
  · rw [hw, Out.ret.injEq] at hwk
    have := sr_call (σ := σ') (hwk.1 ▸ List.mem_append_right _ List.mem_cons_self)
    rw [this, hnone] at h
    cases h
  · rw [hw, Out.ret.injEq] at hwk
    have := sr_call (σ := σ') (hwk.1 ▸ List.mem_append_right _ List.mem_cons_self)
    rw [hid] at this
    exact absurd this (by decide)
  · rw [hS, Option.some.injEq] at h
    subst h
    exact hy.elim
  · -- a word at the cursor: the own entry set at the record's cursor
    have hq' := hxpre q hq
    obtain ⟨o, ho, rfl⟩ : ∃ o < 2, q = srXpre o := by
      rcases Bool.or_eq_true_iff.mp hq' with h | h
      · exact ⟨0, by decide, CRun.eqK_iff.mp h⟩
      · exact ⟨1, by decide, CRun.eqK_iff.mp h⟩
    refine .inl ⟨srSem, hS, σ' (.n (val% «shift_round» "f~5")), ?_, o, ho, ?_⟩
    · have hl := hB.holds _ _ hw _ (atom_mem_slEvs srA_cur)
      rw [show (Cf.fn.params.map σ').getD 0 0 = σ' (.n 0) by rw [e]; rfl]
      exact hl
    · obtain ⟨ylo, yhi, j, hlo, hhi, hj0, hj1, rfl⟩ := hy
      change rep ((⟨[], 0⟩ : CCell).valW _) = some ylo at hlo
      change rep ((⟨[], 1⟩ : CCell).valW _) = some yhi at hhi
      rw [rep_const (by decide), Option.some.injEq] at hlo hhi
      obtain rfl : j = 0 := by omega
      obtain ⟨hgh, hσg⟩ := hvg _ (by rw [vgK, hid]; rfl)
      have hw5 : slotW (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ') 5 =
          σ' (.n (val% «shift_round» "f~5")) := by
        have hpl : (Cf.fn.params.map σ').length = 5 := by rw [e]; rfl
        rw [slotW, List.getD_append_right _ _ _ _ (by omega), hpl, ownG, hgh]
        exact (hσg 0 _ rfl).trans (hag _ (by decide)).symm
      change ((⟨[(5, 1)], o⟩ : CCell).valW _ * ofK (addressOfIndex (1 * 0))).limb 0 = _
      simp only [CCell.valW, prodW, pow_one, mul_one, hw5]
      rw [show addressOfIndex (1 * 0) = 1 from pow_zero _, ofK_one, mul_one, B1.limb0_mul_ofK]
  · exact absurd (hxpost q hq) Bool.false_ne_true

end

end LeanVM.Guest.CoreMode.Own.shift_round
