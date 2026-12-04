/-
  Guest.Functions.Place.ArmNamedE

  An arm of `open_stacked`'s named callees within the bounds of their trees, by trees satisfying `armXT`.
-/

module

public import Guest.Functions.Place.ArmXT
public import Guest.Exact.Free
public import Guest.Memory.LiftPure
public import Guest.Data.NameStrings
public import Guest.Functions.Place.OsSpec
public import Guest.Functions.Place.OsMean
public import Guest.Functions.Place.SqAt
public import Guest.CompletenessBounds.LiftB
public import Guest.CompletenessBounds.Bounded

/-!
# The named callees within their bounds

**`kindDB`**: a named callee whose valid trees total at most `B` words (`TotalLe`) is complete
placed on its meaning and regions within `B`, by `completeRelRegDB_of_iff`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir (AllOk StmtOk)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-! ## The named callees within their bounds -/

/-- **A named callee is complete placed on its meaning and regions, within its bound.** -/
theorem kindDB {B : ℕ} {f : FnId} (hb : TotalLe coreProgram fs f (fun _ ↦ B))
    {K : OsKind} (hK : osKindOf f = some K) :
    CompleteRelRegDB fs cert κ f K.Pre (RegPtrs K.spec) (fun _ ↦ B) := by
  have he := osKindEntry_ok hK
  cases K with
  | tail =>
    simp only [osKindEntryOk, beq_iff_eq] at he
    subst he
    exact completeRelRegDB_of_iff (leafSpecOk_of tail_leafSpec) opening_tail_round_holds κ hb
  | msg n nonce =>
    simp only [osKindEntryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    obtain ⟨hm, rfl⟩ := he
    exact completeRelRegDB_of_iff (leafSpecOk_allP msg_leafSpec _ hm) (opening_message_holds _ hm)
      κ hb
  | spf n =>
    simp only [osKindEntryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    obtain ⟨hm, rfl⟩ := he
    exact completeRelRegDB_of_iff (leafSpecOk_allP spf_leafSpec _ hm)
      (squeeze_point_from_holds _ hm) κ hb
  | cap d =>
    simp only [osKindEntryOk, decide_eq_true_eq] at he
    exact completeRelRegDB_of_iff (leafSpecOk_all merkleCap_leafSpec _ he)
      (verify_merkle_cap_holds _ he) κ hb
  | ffm n =>
    simp only [osKindEntryOk, decide_eq_true_eq] at he
    exact completeRelRegDB_of_iff (leafSpecOk_all foldFinal_leafSpec _ he)
      (fold_final_msg_holds _ he) κ hb
  | iz =>
    simp only [osKindEntryOk, beq_iff_eq] at he
    subst he
    exact completeRelRegDB_of_iff iz_leafSpec (fun rd a r ↦ is_zero_iff rd a r) κ hb

end
end LeanVM.Guest.Functions
/-!
# `is_zero`, exact

`is_zero`'s body hints the low limb of its word `w` and checks both it and `(w + lo)·y⁻¹` in `K`
(`split_iff`), so on a valid path the hint is `w`'s low limb: what the executor writes.
`isZero_every_exact`: every valid tree of `is_zero` is exact at every node.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Lift (anyAtom walk_leafOk calls_nil_of_leafOk)

@[expose] public section

theorem find_is_zero : coreProgram.find? fn_idx% «is_zero» = some Fn.«is_zero».core :=
  coreProgram_find?_at (j := idx% «is_zero») rfl

/-- `is_zero`'s limbs hint. -/
def izHint : Atom := .hint (.limbs (.n 0) [.n 1])

theorem iz_pinned : Stmt.blockNextOk (fun a => isComputed a && !decide (a = izHint)) pinsInverse
    Fn.«is_zero».core.body = true := by
  decide +kernel

theorem iz_leaf : Lift.Stmt.leafOkList anyAtom Fn.«is_zero».core.body = true := by decide +kernel

/-- **A valid path of `is_zero` is exact**: its limbs hint is its word's low limb. -/
theorem iz_events_exact {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ Fn.«is_zero».core.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    ∀ e ∈ es, e.Exact rd σ := by
  refine exact_of_pinned_except iz_pinned hw hes fun a _ ha ↦ ?_
  obtain rfl : a = izHint := of_decide_eq_true ha
  have e : ∃ es', es = .atom izHint :: .atom (.add (.n 2) (.n 0) (.n 1)) ::
      .atom (.const (.n 3) (word 2 1)) :: .atom (.mul (.n 4) (.n 2) (.n 3)) ::
      .atom (.assertInK (.n 1) (.n 4)) :: es' := by
    rw [show Fn.«is_zero».core.body = .atom izHint :: .atom (.add (.n 2) (.n 0) (.n 1)) ::
        .atom (.const (.n 3) (word 2 1)) :: .atom (.mul (.n 4) (.n 2) (.n 3)) ::
        .atom (.assertInK (.n 1) (.n 4)) :: (Fn.«is_zero».core.body.drop 5) from rfl,
      walk, walk, walk, walk, walk] at hw
    simp only [walk1, Out.seq] at hw
    generalize walk σ (Fn.«is_zero».core.body.drop 5) = o at hw
    cases o with
    | fall _ => simp [Out.pre] at hw
    | stuck => simp [Out.pre] at hw
    | ret es' _ =>
      simp only [Out.pre, Out.ret.injEq, List.cons_append, List.nil_append] at hw
      exact ⟨es', hw.1.symm⟩
  obtain ⟨es', rfl⟩ := e
  have h2 : σ (.n 2) = σ (.n 0) + σ (.n 1) := hes (.atom (.add (.n 2) (.n 0) (.n 1))) (by simp)
  have h3 : σ (.n 3) = word 2 1 := hes (.atom (.const (.n 3) (word 2 1))) (by simp)
  have h4 : σ (.n 4) = σ (.n 2) * σ (.n 3) := hes (.atom (.mul (.n 4) (.n 2) (.n 3))) (by simp)
  have h5 : IsInK (σ (.n 1)) ∧ IsInK (σ (.n 4)) := hes (.atom (.assertInK (.n 1) (.n 4))) (by simp)
  rw [h4, h2, h3, word_y_inv] at h5
  have hlo := (split_iff (σ (.n 0)) (σ (.n 1))).mp h5
  show [σ (.n 1)] =
    (List.range 1).map fun j ↦ ofK (if j = 0 then (σ (.n 0)).limb 0 else (σ (.n 0)).limb 1)
  simp [hlo]

/-- **Every valid tree of `is_zero` is exact at every node.** -/
theorem isZero_every_exact {rd : Reader} {t : Tree} {args rets : List E} (hn : t.name = fn_idx% «is_zero»)
    (hv : t.Valid coreProgram rd args rets) : t.Every (ExactAt coreProgram rd) := by
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs kids =>
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, -, es, vs, hw, -, hes, hkv⟩ := hv
    rw [find_is_zero, Option.some.injEq] at hf
    subst hf
    rw [Tree.every_node]
    refine ⟨exactAt_of_walk find_is_zero hw (iz_events_exact hw hes), ?_⟩
    have hL : (Out.ret es vs).All (Lift.EvLeafOk anyAtom) := hw ▸ walk_leafOk (σ := σ) _ iz_leaf
    rw [calls_nil_of_leafOk hL] at hkv
    match kids, hkv with
    | [], _ => trivial

end
end LeanVM.Guest.Functions
/-!
# The named callees, exact

`kindDBE`: `kindDB` by trees satisfying `armXT`: `is_zero`'s (`isZero_every_exact`) exact at every node, the
others' for free (`armExactS_kind`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- **`CompleteAtDTBR.mono` knowing the tree's name and validity.** -/
theorem CompleteAtDTBR.monoNV {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    {T T' : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert κ f Lin args Out T B)
    (hT : ∀ rd t rets, t.name = f → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDTBR fs cert κ f Lin args Out T' B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT'⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets ht.1 ht.2.1 hT'⟩⟩

/-- **A named callee is complete placed on its meaning and regions, within its bound, by a tree satisfying
`armXT`.** -/
theorem kindDBE {B : ℕ} {f : FnId} (hb : TotalLe coreProgram fs f (fun _ ↦ B))
    {K : OsKind} (hK : osKindOf f = some K) (args rets : List E) (Lin : Layout)
    (hreg : RegPtrs K.spec args (RegionL Lin)) (hpre : ∀ rd, LowDef κ rd → MemL rd Lin → K.Pre rd args rets) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets) Arm.armXT B := by
  cases hx : K.exactS
  · exact (kindDB (cert := cert) hb hK args rets Lin hreg hpre).toR.monoN le_rfl
      fun _ _ hn _ ↦ Arm.armXT_of_not (by rw [hn]; exact Arm.armExactS_kind hK hx)
  · have he := osKindEntry_ok hK
    cases K with
    | iz =>
      simp only [osKindEntryOk, beq_iff_eq] at he
      subst he
      exact (kindDB (cert := cert) hb hK args rets Lin hreg hpre).toR.monoNV
        fun _ _ _ hn hv _ _ ↦ isZero_every_exact hn hv
    | _ => simp [OsKind.exactS] at hx

end
end LeanVM.Guest.Functions
