/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_pack.Sem

  `lean_pcs_pack`'s semantic contract's obligations (`CoreMode.SemF`): the lanes its loop reads are its
  entry set.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_pack.Data
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.SiteX
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shake.Sem
import LeanVM.Guest.CoreMode.Fam.SemReg
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import Clean.Circuit.Explicit

/-!
# `lean_pcs_pack`: the lanes it reads

`lean_pcs_pack` calls its loop over the cells and nothing else. Its contract needs the lanes it reads at
entry (`packLanes`): its two runs exempt at entry (`packXpre`), the strands its loop's static
contract reads.

* `packBodyB`, `pack_body`: the kernel's check of its body: its call sites its loop's, no returned
  word, its three parameters.
* `pack_semF`: its obligations. Its loop has no contract, and an exempt run's cells are lanes of the
  entry set.
* `sem_pack`: its contract in the registry, which a caller cites.
* `pack_semFnOk`: its obligations at every honest instance.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_pack

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.EndExec
open LeanVM.Guest.CoreMode.Own.lean_pcs_shake (runSet_slot)
open LeanVM.Core.Value (gen_pow_eq_ofK)

@[expose] public section

/-- **The kernel's check of a body of `lean_pcs_pack`'s shape**: every call site `loop`'s, no returned
word, three parameters `lanes, cells, n_g`. -/
noncomputable def packBodyB (loop : FnId) (fn : Fn) : Bool :=
  sitesXB (fun _ g _ _ ↦ Nat.beq g loop) fn.body && stmtsAll (retIs 0) fn.body &&
    decide (fn.params = [.n 0, .n 1, .n 2])

end

public section

/-- **`lean_pcs_pack`'s obligations**, for core data whose body the kernel checked (`packBodyB`), with
the contract `leanPcsPackSem`, its loop another function with none; its runs exempt at entry the two
strands of the lanes (`packXpre`), none at return. -/
theorem pack_semF {rd : Reader} {σ : Val} {Cf : CFun} {loop : FnId}
    (hbody : packBodyB loop Cf.fn = true) (hne : Cf.fn.id ≠ loop)
    (hsm : Cf.sm Cf.fn.id = some leanPcsPackSem) (hlp : Cf.sm loop = none)
    (hxpre : ∀ q ∈ Cf.xpre, packXpre q = true) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  simp only [packBodyB, Bool.and_eq_true, decide_eq_true_eq] at hbody
  obtain ⟨⟨hsites, hret⟩, hpar⟩ := hbody
  have hsite :
      ∀ {pre es vs g args rets}, walk σ Cf.fn.body = .ret (pre ++ Ev.call g args rets :: es) vs →
      g = loop := fun h ↦ by
    obtain ⟨o, ho, -⟩ :=
        calls_sitesX hsites h _ (mem_calls_of_call (List.mem_append_right _ List.mem_cons_self))
    exact Nat.eq_of_beq_eq_true ho
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2)] := by
    simp only [hpar, List.map_cons, List.map_nil]
  refine
    { own := fun S hS ↦ ?_
      call := fun t g _ _ pre args rets es vs T hwk hT ↦ ?_
      tail := fun pre args es vs T hwk _ ↦ (hne (hsite hwk)).elim
      ret := fun es vs T _ hT y hy ↦ ?_
      xpre := fun q hq y hy ↦ ?_
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    exact ⟨by rw [hpar]; rfl, fun es vs hw ↦ (retIs_len hret hw).symm⟩
  · -- its loop has no contract
    obtain rfl := hsite hwk
    rw [hlp] at hT
    cases hT
  · -- no return set
    rw [hsm, Option.some.injEq] at hT
    subst hT
    exact hy.elim
  · -- the exempt runs: strands of the lanes
    have hq' := hxpre q hq
    obtain ⟨⟨bs, off⟩, st', lo, hi⟩ := q
    simp only [packXpre, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, CIdx.eqK_iff,
        basesEqK_iff] at hq'
    obtain ⟨⟨⟨⟨rfl, hoff⟩, rfl⟩, rfl⟩, rfl⟩ := hq'
    obtain ⟨yhi, j, hhi, hj, rfl⟩ := runSet_slot hy
    obtain ⟨hcap, hv⟩ := rep_spec hhi
    have h0 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 0 = σ (.n 0) := by rw [hps]; rfl
    have h2 : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) 2 = σ (.n 2) := by rw [hps]; rfl
    simp only [idxC, baseC, CCell.valW, prodW, pow_one, mul_one] at hv
    rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, h2] at hv
    have hw0 : (Cf.fn.params.map σ).getD 0 0 = σ (.n 0) := by rw [hps]; rfl
    have hw2 : (Cf.fn.params.map σ).getD 2 0 = σ (.n 2) := by rw [hps]; rfl
    refine .inl ⟨leanPcsPackSem, hsm, ?_⟩
    show packLanes ((Cf.fn.params.map σ).getD 0 0) ((Cf.fn.params.map σ).getD 2 0) _
    rw [hw0, hw2]
    exact ⟨yhi, off + 2 *
        j, by unfold capE at hcap; omega, by rw [hv, gen_pow_eq_ofK], by omega, by rw [h0]⟩

/-- **The kernel's check of `lean_pcs_pack`'s body.** -/
theorem pack_body : packBodyB fn_idx% «lean_pcs_pack_loop0» (fn% «lean_pcs_pack») = true := by decide +kernel

/-- `lean_pcs_pack`'s contract in the registry. -/
theorem sem_pack : FnReg.semOf fn_idx% «lean_pcs_pack» = some leanPcsPackSem :=
  semOf_of_mem (FnReg.sems_of_lean_pcs_pack _ List.mem_cons_self)

/-- Its loop has no semantic contract. -/
theorem loop_noSem : FnReg.semOf fn_idx% «lean_pcs_pack_loop0» = none := by
  have h : semsBits.testBit fn_idx% «lean_pcs_pack_loop0» = false := by decide +kernel
  have h2 := semOf_isNone fn_idx% «lean_pcs_pack_loop0»
  rw [h] at h2
  exact Option.isNone_iff_eq_none.mp h2

/-- **Its semantic contract's obligations hold** at every honest instance (`pack_semF`). -/
theorem pack_semFnOk : ∀ c ∈ semFns, SemFnOk c := by
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' _ _ _
  have hfn : Cf.fn = fn% «lean_pcs_pack» := Option.some.inj (hfind.symm.trans (find% «lean_pcs_pack»))
  have hid : Cf.fn.id = fn_idx% «lean_pcs_pack» := Program.id_of_find? hfind
  exact pack_semF (loop := fn_idx% «lean_pcs_pack_loop0») (by rw [hfn]; exact pack_body)
      (by rw [hid]; decide)
    (by rw [hsm, hid]; exact sem_pack) (by rw [hsm]; exact loop_noSem) hxpre
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq))

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_pack
