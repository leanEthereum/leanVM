/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.StreamSem

  The semantic contracts' obligations (`CoreMode.SemF`) of the functions that read a leanPCS opening's stream and
  of `pcs_open`, which enters them.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.Data
public import LeanVM.Guest.CoreMode.Gen.FnData
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.SemSites
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fam.SemReg
import LeanVM.Guest.B1.Common.Find
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The linked functions' contracts meet

The levels' loop, the two levels and the final level have a contract with no entry set, the stream's link and a
return set (`streamSem`); `pcs_open` has none and calls three of them. A contract in sight of a row's body is a
row's (`rowKnown`), so nothing is asked written before a call, and a row's obligations are the slot counts and its
own return set (`row_semF`, the set as a hypothesis). Each call site's callee has no contract or is listed with the
site's counts (`stream_sites`, the kernel's check of the five bodies), and each of the four has its parameters'
count and its `ret` statements' (`stream_own`). `pcs_open`'s body sees the rows and `calleeKnown`, the callees with
a contract registered elsewhere: such a registration makes `stream_sites` false until the callee is listed there.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- The linked functions' rows with their slot counts, each `(g, np, nr)`: the contracts in sight of a row's body. -/
def rowKnown : List (FnId × ℕ × ℕ) := sems.map fun e ↦ (e.1, e.2.np, e.2.nr)

/-- **The callees of `pcs_open`'s body that have a contract of another function's registry**, each `(g, np, nr)`:
none today. A row registered for such a callee is listed here, with its case in `callee_known` and in `pcs_open`'s
case of `streamSem_ok`. -/
def calleeKnown : List (FnId × ℕ × ℕ) := []

/-- The contracts in sight of `pcs_open`'s body, with their slot counts: the rows, then `calleeKnown`. -/
def streamKnown : List (FnId × ℕ × ℕ) := rowKnown ++ calleeKnown

end

public section

/-- A row's contract is its function's in the registry. -/
theorem sem_entry {e : FnId × SemC} (he : e ∈ sems) : FnReg.semOf e.1 = some e.2 :=
  semOf_of_mem (FnReg.sems_of_pcs_shape e he)

/-- A row's contract has no entry set. -/
theorem sem_pre {e : FnId × SemC} (he : e ∈ sems) : ∀ rd ws y, ¬ e.2.pre rd ws y := by
  simp only [sems, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact fun _ _ _ h ↦ h

/-- **The rows' contracts**: the registry's have those counts and no entry set. -/
theorem row_known : ∀ k ∈ rowKnown, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 ∧
    ∀ rd ws y, ¬ S.pre rd ws y := by
  intro k hk S hS
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  obtain rfl : e.2 = S := Option.some.inj ((sem_entry he).symm.trans hS)
  exact ⟨rfl, rfl, sem_pre he⟩

/-- **The contracts on `calleeKnown`**: the registry's have those counts. -/
theorem callee_known : ∀ k ∈ calleeKnown, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 := by
  intro k hk
  cases hk

/-- **The contracts on `streamKnown`**: the registry's have those counts. -/
theorem stream_known : ∀ k ∈ streamKnown, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 := by
  intro k hk S hS
  rcases List.mem_append.mp hk with hk | hk
  · exact ⟨(row_known k hk S hS).1, (row_known k hk S hS).2.1⟩
  · exact callee_known k hk S hS

/-- **The call sites of the five bodies meet the contracts' slot counts**: a row's body sees rows only. -/
theorem stream_sites : sitesXB (semSiteB rowKnown) (fn% «pcs_open_loop0»).body = true ∧
    sitesXB (semSiteB rowKnown) (fn% «pcs_level__L1_L6»).body = true ∧
    sitesXB (semSiteB rowKnown) (fn% «pcs_level__L0_L5»).body = true ∧
    sitesXB (semSiteB rowKnown) (fn% «pcs_final»).body = true ∧
    sitesXB (semSiteB streamKnown) (fn% «pcs_open»).body = true := by
  decide +kernel

/-- **A row's counts are its function's**: its parameters, and the values of each of its `ret` statements; and
`pcs_open` has no contract. -/
theorem stream_own : (∀ e ∈ sems, (coreProgram.find? e.1).any fun fn ↦
      Nat.beq e.2.np fn.params.length && stmtsAll (retIs e.2.nr) fn.body) ∧
    semsBits.testBit fn_idx% «pcs_open» = false := by
  decide +kernel

/-- **The obligations of a function with a row**, its contract's return set as given (`hret`): a contract in
sight of its body is a row's, which asks nothing written. -/
theorem row_semF {e : FnId × SemC} (he : e ∈ sems) {Cf : CFun} (hfind : coreProgram.find? e.1 = some Cf.fn)
    (hsm : Cf.sm = FnReg.semOf) (hsites : sitesXB (semSiteB rowKnown) Cf.fn.body = true)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) {rd : Reader} {σ : Val}
    (hret : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ y, e.2.post rd (Cf.fn.params.map σ ++ vs.map σ) y →
      WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y ∨ SemW Cf rd σ es y ∨
        (faNeed Cf = true ∧ FAW σ Cf.H.fas es y)) : SemF Cf rd σ := by
  have hown : ∀ S, Cf.sm Cf.fn.id = some S → e.2 = S := fun S hS ↦ by
    rw [hsm, Program.id_of_find? hfind] at hS
    exact Option.some.inj ((sem_entry he).symm.trans hS)
  refine semF_sites hsm hsites (fun k hk S hS ↦ ⟨(row_known k hk S hS).1, (row_known k hk S hS).2.1⟩)
    (fun S hS ↦ ?_) (fun g _ pre args rets es vs S hw hS y hy ↦ ?_) (fun pre args es vs S _ hS y hy ↦ ?_)
    (fun es vs S hw hS y hy ↦ ?_) (fun q hq ↦ by rw [hxpre] at hq; cases hq) hxpost
  · obtain rfl := hown S (by rw [hsm]; exact hS)
    have h := stream_own.1 e he
    rw [hfind, Option.any_some, Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, h.2⟩
  · have hS' : FnReg.semOf g = some S := by rw [← hsm]; exact hS
    exact ((row_known _ (site_known hsites hw hS') S hS').2.2 _ _ _ hy).elim
  · obtain rfl := hown S hS
    exact (sem_pre he _ _ _ hy).elim
  · obtain rfl := hown S hS
    exact hret es vs hw y hy

/-- **Their semantic contracts' obligations**: the four with a row (`row_semF`, no return set today), and
`pcs_open`, whose callees with a contract are rows. -/
theorem streamSem_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨h0, h1, h2, h3, h4⟩ := stream_sites
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals
    intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' _ _ _
    have hxpre' : Cf.xpre = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq)
    have hxpost' : Cf.xpost = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)
  · have hfn : Cf.fn = fn% «pcs_open_loop0» := Option.some.inj (hfind.symm.trans (find% «pcs_open_loop0»))
    exact row_semF (e := (_, streamLoopSem)) (by simp [sems]) hfind hsm (by rw [hfn]; exact h0) hxpre' hxpost'
      fun _ _ _ _ hy ↦ False.elim hy
  · have hfn : Cf.fn = fn% «pcs_level__L1_L6» :=
      Option.some.inj (hfind.symm.trans (find% «pcs_level__L1_L6»))
    exact row_semF (e := (_, streamFirstSem)) (by simp [sems]) hfind hsm (by rw [hfn]; exact h1) hxpre' hxpost'
      fun _ _ _ _ hy ↦ False.elim hy
  · have hfn : Cf.fn = fn% «pcs_level__L0_L5» :=
      Option.some.inj (hfind.symm.trans (find% «pcs_level__L0_L5»))
    exact row_semF (e := (_, streamLevelSem)) (by simp [sems]) hfind hsm (by rw [hfn]; exact h2) hxpre' hxpost'
      fun _ _ _ _ hy ↦ False.elim hy
  · have hfn : Cf.fn = fn% «pcs_final» := Option.some.inj (hfind.symm.trans (find% «pcs_final»))
    exact row_semF (e := (_, streamFinalSem)) (by simp [sems]) hfind hsm (by rw [hfn]; exact h3) hxpre' hxpost'
      fun _ _ _ _ hy ↦ False.elim hy
  · -- `pcs_open`: no contract of its own; a callee with one is a row, which asks nothing written
    have hfn : Cf.fn = fn% «pcs_open» := Option.some.inj (hfind.symm.trans (find% «pcs_open»))
    have hs4 : sitesXB (semSiteB streamKnown) Cf.fn.body = true := by rw [hfn]; exact h4
    have hnone : ∀ S, FnReg.semOf Cf.fn.id = some S → False := fun S hS ↦ by
      rw [Program.id_of_find? hfind] at hS
      have h := semOf_isNone fn_idx% «pcs_open»
      rw [hS, stream_own.2] at h
      cases h
    refine semF_sites hsm hs4 stream_known (fun S hS ↦ (hnone S hS).elim)
      (fun g _ pre args rets es vs S hw hS y hy ↦ ?_)
      (fun pre args es vs S _ hS ↦ (hnone S (by rw [← hsm]; exact hS)).elim)
      (fun es vs S _ hS ↦ (hnone S (by rw [← hsm]; exact hS)).elim)
      (fun q hq ↦ by rw [hxpre'] at hq; cases hq) hxpost'
    have hS' : FnReg.semOf g = some S := by rw [← hsm]; exact hS
    rcases List.mem_append.mp (site_known hs4 hw hS') with hk | hk
    · exact ((row_known _ hk S hS').2.2 _ _ _ hy).elim
    · cases hk

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
