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

The levels' loop, the two levels and the final level have a contract that names no set, only the stream's link
(`streamSem`); `pcs_open` has none and calls three of them. So no contract in sight asks anything written, and
their obligations are the slot counts alone: each call site's callee has no contract or is on `streamKnown` with
the site's counts (`stream_sites`, the kernel's check of the five bodies), and each of the four has its
parameters' count and its `ret` statements' (`stream_own`). `streamKnown` is the four rows and `calleeKnown`, the
callees with a contract registered elsewhere: such a registration makes `stream_sites` false until the callee is
listed there.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- **The callees of the five bodies that have a contract of another function's registry**, each `(g, np, nr)`:
none today. A row registered for a callee of `pcs_open`, its levels' loop, a level or the final level is listed
here, with its case in `callee_known`. -/
def calleeKnown : List (FnId × ℕ × ℕ) := []

/-- The contracts in sight of the five bodies, with their slot counts: the linked functions' rows, then
`calleeKnown`. -/
def streamKnown : List (FnId × ℕ × ℕ) := (sems.map fun e ↦ (e.1, e.2.np, e.2.nr)) ++ calleeKnown

end

public section

/-- A row's contract is its function's in the registry. -/
theorem sem_entry {e : FnId × SemC} (he : e ∈ sems) : FnReg.semOf e.1 = some e.2 :=
  semOf_of_mem (FnReg.sems_of_pcs_shape e he)

/-- A row's contract names no set. -/
theorem sem_quiet {e : FnId × SemC} (he : e ∈ sems) :
    (∀ rd ws y, ¬ e.2.pre rd ws y) ∧ ∀ rd ws y, ¬ e.2.post rd ws y := by
  simp only [sems, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩

/-- **The contracts on `calleeKnown`**: the registry's have those counts and no entry set. -/
theorem callee_known : ∀ k ∈ calleeKnown, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 ∧
    ∀ rd ws y, ¬ S.pre rd ws y := by
  intro k hk
  cases hk

/-- **The contracts on `streamKnown`**: the registry's have those counts and no entry set. -/
theorem stream_known : ∀ k ∈ streamKnown, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 ∧
    ∀ rd ws y, ¬ S.pre rd ws y := by
  intro k hk S hS
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    obtain rfl : e.2 = S := Option.some.inj ((sem_entry he).symm.trans hS)
    exact ⟨rfl, rfl, (sem_quiet he).1⟩
  · exact callee_known k hk S hS

/-- **The call sites of the five bodies meet the contracts' slot counts.** -/
theorem stream_sites : sitesXB (semSiteB streamKnown) (fn% «pcs_open_loop0»).body = true ∧
    sitesXB (semSiteB streamKnown) (fn% «pcs_level__L1_L6»).body = true ∧
    sitesXB (semSiteB streamKnown) (fn% «pcs_level__L0_L5»).body = true ∧
    sitesXB (semSiteB streamKnown) (fn% «pcs_final»).body = true ∧
    sitesXB (semSiteB streamKnown) (fn% «pcs_open»).body = true := by
  decide +kernel

/-- **A row's counts are its function's**: its parameters, and the values of each of its `ret` statements; and
`pcs_open` has no contract. -/
theorem stream_own : (∀ e ∈ sems, (coreProgram.find? e.1).any fun fn ↦
      Nat.beq e.2.np fn.params.length && stmtsAll (retIs e.2.nr) fn.body) ∧
    semsBits.testBit fn_idx% «pcs_open» = false := by
  decide +kernel

/-- **The obligations of a function with a row.** -/
theorem row_semF {e : FnId × SemC} (he : e ∈ sems) {Cf : CFun} (hfind : coreProgram.find? e.1 = some Cf.fn)
    (hsm : Cf.sm = FnReg.semOf) (hsites : sitesXB (semSiteB streamKnown) Cf.fn.body = true)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) {rd : Reader} {σ : Val} : SemF Cf rd σ := by
  refine semF_quiet hsm hsites stream_known (fun S hS ↦ ?_) hxpre hxpost
  rw [Program.id_of_find? hfind] at hS
  obtain rfl : e.2 = S := Option.some.inj ((sem_entry he).symm.trans hS)
  have h := stream_own.1 e he
  rw [hfind, Option.any_some, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, h.2, sem_quiet he⟩

/-- **Their semantic contracts' obligations** (`semF_quiet`): the four with a row, and `pcs_open`. -/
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
    exact row_semF (e := (_, streamSem 6 0 1)) (by simp [sems]) hfind hsm (by rw [hfn]; exact h0) hxpre' hxpost'
  · have hfn : Cf.fn = fn% «pcs_level__L1_L6» :=
      Option.some.inj (hfind.symm.trans (find% «pcs_level__L1_L6»))
    exact row_semF (e := (_, streamSem 4 0 1)) (by simp [sems]) hfind hsm (by rw [hfn]; exact h1) hxpre' hxpost'
  · have hfn : Cf.fn = fn% «pcs_level__L0_L5» :=
      Option.some.inj (hfind.symm.trans (find% «pcs_level__L0_L5»))
    exact row_semF (e := (_, streamSem 4 0 2)) (by simp [sems]) hfind hsm (by rw [hfn]; exact h2) hxpre' hxpost'
  · have hfn : Cf.fn = fn% «pcs_final» := Option.some.inj (hfind.symm.trans (find% «pcs_final»))
    exact row_semF (e := (_, streamSem 5 2 1)) (by simp [sems]) hfind hsm (by rw [hfn]; exact h3) hxpre' hxpost'
  · -- `pcs_open`: no contract of its own
    have hfn : Cf.fn = fn% «pcs_open» := Option.some.inj (hfind.symm.trans (find% «pcs_open»))
    refine semF_quiet hsm (by rw [hfn]; exact h4) stream_known (fun S hS ↦ ?_) hxpre' hxpost'
    rw [Program.id_of_find? hfind] at hS
    have h := semOf_isNone fn_idx% «pcs_open»
    rw [hS, stream_own.2] at h
    cases h

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
