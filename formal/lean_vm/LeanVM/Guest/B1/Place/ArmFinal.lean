/-
  LeanVM.Guest.B1.Place.ArmFinal

  `open_stacked` complete placed at every stack log and rate, from the body's honest data and the
  helpers' placed statements.
-/

module

public import LeanVM.Guest.B1.Place.ArmLift
import LeanVM.Guest.B1.Place.LpProof
import LeanVM.Guest.B1.Place.LqProof
import LeanVM.Guest.B1.Whir.Sound
public import LeanVM.Guest.B1.Place.ArmKids
import LeanVM.Guest.B1.Place.LsTable
public import LeanVM.Guest.B1.Place.ArmXT
import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.Memory.LiftPure
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Place.OsSpec
public import LeanVM.Guest.B1.Place.OsMean
public import LeanVM.Guest.Budget.LiftB
public import LeanVM.Guest.Budget.Bounded
import LeanVM.Guest.B1.Place.LpBound
public import LeanVM.Guest.B1.Place.LpAtE
public import LeanVM.Guest.B1.Place.LqProofP
public import LeanVM.Guest.B1.Place.LqK
import LeanVM.Guest.B1.Opening.QueriesPlacedDPAll
import LeanVM.Guest.B1.Bits.QueryWindowsAtAll
import LeanVM.Guest.B1.Eq.FoldFinal
import LeanVM.Guest.B1.Merkle.CapLinksAll
import LeanVM.Guest.B1.Whir.DataAll
import LeanVM.Guest.B1.Whir.IsZero
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Fs.TailRound
import LeanVM.Guest.B1.Fs.MessageComplete

/-!
# `open_stacked`, placed, every arm

`HelperBounds`: each helper of the tables is complete placed within any bound of its valid trees (`TotalLe`),
`level_queries` within any bound of its words `lqNB`, `level_positions` exact and decorated (`LpAtOK`).
`open_stacked_completeAtOT_of`: the arm of `μ`, called on the rate's selector, is complete placed at an optional words bound (`osBosAt`) by its node, from `arm_completeAtO`, the body's honest data `H`,
the named callees (`kindD_holds`, or `kindDB` and `kindDBE` within `OsLeafBounds`), the split tables (`SplitAt`),
and the helpers (`level_positions_completeAtK`, `level_queries_completeAtOP`, `level_residual`'s statement, or `HelperBounds`;
`level_residual_slow`'s statement).
-/

/-!
# `level_queries` with its pops, within a words bound

`lqAtOP_of_EP`: `LqAtEP` gives `LqAtOP` at every bound of its words `lqNB` (`lqN_le`). `level_queries_completeAtBP`:
every entry of `lqTable`; `level_queries_completeAtOP`: at no bound.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- **`LqAtEP` gives `LqAtOP` within every bound of `lqNB`**, its `opening_queries` of its base, a loop's last
call within its frame. -/
theorem lqAtOP_of_EP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {name : FnId}
    {q base folds leaf d cd mu nhs hbits fin : ℕ}
    (hE : LqAtEP fs cert κ name q base folds leaf d cd mu nhs hbits fin)
    (hbase : (lqOqS base folds leaf d cd).base = base) (htl : ∀ f, fs (tailKey f) ≤ fs f) {B : ℕ}
    (hB : lqNB fs name q base folds leaf d cd mu nhs hbits fin ≤ B) :
    LqAtOP fs cert κ name q base folds leaf d cd mu nhs hbits fin (some B) := by
  intro Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW
    r0 r1 z zeros hrl hz hst hcaps hreg hmem
  exact (hE Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW
    flW r0 r1 z zeros hrl hz hst hcaps hreg hmem).toOP fun B' h ↦ by
      cases h
      exact le_trans (lqN_le htl hst.1 hst.2.1 fun hb ↦ (hz (hbase.trans hb)).1) hB

/-- **`level_queries` with its pops within every bound of its words `lqNB`**, a loop's last call within its
frame. -/
theorem level_queries_completeAtBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ)
    (hfit : Lift.RunsFit fs cert) (hinj : RunsInj cert) (htl : ∀ f, fs (tailKey f) ≤ fs f) :
    ∀ e ∈ lqTable, ∀ B,
      lqNB fs e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 ≤ B →
      LqAtOP fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 (some B) :=
  fun e he _ hB ↦ lqAtOP_of_EP (level_queries_completeAtEP fs cert hκ
    (opening_queries_completeAtEP fs cert hfit hinj) e he) (lqTable_facts e he).2.1 htl hB

/-- **`level_queries` with its pops at no words bound.** -/
theorem level_queries_completeAtOP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ)
    (hfit : Lift.RunsFit fs cert) (hinj : RunsInj cert) :
    ∀ e ∈ lqTable,
      LqAtOP fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 none :=
  fun e he Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW
      r0 r1 z zeros hrl hz hst hcaps hreg hmem ↦
    (level_queries_completeAtEP fs cert hκ (opening_queries_completeAtEP fs cert hfit hinj) e he Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D
      slot tie qs rows sibs other opener capW flW r0 r1 z zeros hrl hz hst hcaps hreg hmem).toOP
        fun _ h ↦ by cases h

end
end LeanVM.Guest.B1

/-!
# `level_positions`, placed and exact

`level_positions_completeAtE` (no bound) and
`level_positions_completeAtBE` (every words bound of its trees, frames below `2^32`): every entry of `lpTable` is
`LpAtOE`, by `lp_placedE`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- **`level_positions` is complete placed and exact at every specialization.** -/
theorem level_positions_completeAtE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ)
    (hfit : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (hκ : 8 ≤ κ) :
    ∀ e ∈ lpTable, ∀ S, 1 ≤ S → S ≤ 64 → LpAtOE fs cert κ e.1 e.2.1 S e.2.2.1 e.2.2.2 none := by
  intro e he S hS hSB
  obtain ⟨hlp, hl⟩ := lpTable_ok e he
  obtain ⟨hpw, hmem⟩ := lpTable_facts e he
  have hSo : S < ordG := by rw [show ordG = 2 ^ 64 - 1 from rfl]; omega
  have hdec := qwDecodeAtDE_holds hfit hcons hκ _ hmem
  intro w t0 eq tabs Lin hreg hregt hmemL fp
  obtain ⟨Lown, hW, hD, hR⟩ := lp_placedE fs cert κ hlp hl hS hSo hSB hpw hdec (t0 := t0) fp
    (fun k hk ↦ hreg fp k hk) (hregt fp) (fun rd hlow hm ↦ hmemL fp rd hlow hm)
  exact ⟨lpN fs e.1 e.2.1 S e.2.2.1 e.2.2.2, Lown, hW, hD, fun B hB ↦ absurd hB (by simp), hR⟩

/-- **`level_positions` placed and exact within every words bound of its trees**, frames below `2^32`, its
positions before the queries' windows' pointers. -/
theorem level_positions_completeAtBE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ)
    (hfit : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (hκ : 8 ≤ κ)
    (hfs : ∀ f, fs f < 2 ^ 32) :
    ∀ e ∈ lpTable, ∀ S, 1 ≤ S → S ≤ 64 → S * (128 / e.2.2.1) ≤ qWins → ∀ B,
      TotalLeOn coreProgram fs e.1 (fun a ↦ a.getD 4 0 = ofK (addressOfIndex S)) (fun _ ↦ B) →
      LpAtOE fs cert κ e.1 e.2.1 S e.2.2.1 e.2.2.2 (some B) := by
  intro e he S hS hSB hSQ B hT
  obtain ⟨hlp, hl⟩ := lpTable_ok e he
  obtain ⟨hpw, hmem⟩ := lpTable_facts e he
  have hSo : S < ordG := by rw [show ordG = 2 ^ 64 - 1 from rfl]; omega
  have hdec := qwDecodeAtDE_holds hfit hcons hκ _ hmem
  have hb := lp_bound κ hlp hl hS hSo hSB hSQ hpw hdec hfs hT
  intro w t0 eq tabs Lin hreg hregt hmemL fp
  obtain ⟨Lown, hW, hD, hR⟩ := lp_placedE fs cert κ hlp hl hS hSo hSB hpw hdec (t0 := t0) fp
    (fun k hk ↦ hreg fp k hk) (hregt fp) (fun rd hlow hm ↦ hmemL fp rd hlow hm)
  exact ⟨lpN fs e.1 e.2.1 S e.2.2.1 e.2.2.2, Lown, hW, hD, fun B' hB' ↦ by cases hB'; exact hb, hR⟩

end
end LeanVM.Guest.B1

/-!
# The named callees within their bounds

**`kindDB`**: a named callee whose valid trees total at most `B` words (`TotalLe`) is complete
placed on its meaning and regions within `B`, by `completeRelRegDB_of_iff`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir (AllOk StmtOk)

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
    exact fun args rets Lin hreg hpre ↦ completeRelRegDB_of_iff (leafSpecOk_all merkleCap_leafSpec _ he)
      (verify_merkle_cap_holds _ he) κ hb args rets Lin hreg fun rd hl hL ↦
        (hpre rd hl hL).toR hl.free_eq
  | ffm n =>
    simp only [osKindEntryOk, decide_eq_true_eq] at he
    exact completeRelRegDB_of_iff (leafSpecOk_all foldFinal_leafSpec _ he)
      (fold_final_msg_holds _ he) κ hb
  | iz =>
    simp only [osKindEntryOk, beq_iff_eq] at he
    subst he
    exact completeRelRegDB_of_iff iz_leafSpec (fun rd a r ↦ is_zero_iff rd a r) κ hb

end
end LeanVM.Guest.B1

/-!
# `is_zero`, exact

`is_zero`'s body hints the low limb of its word `w` and checks both it and `(w + lo)·y⁻¹` in `K`
(`split_iff`), so on a valid path the hint is `w`'s low limb: what the executor writes.
`isZero_every_exact`: every valid tree of `is_zero` is exact at every node.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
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
end LeanVM.Guest.B1

/-!
# The named callees, exact

`kindDBE`: `kindDB` by trees satisfying `armXT`: `is_zero`'s (`isZero_every_exact`) exact at every node, the
others' for free (`armExactS_kind`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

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
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **The helpers within the bounds of their trees**: each entry of `lpTable` and `lrTable` is complete
placed within any `B` bounding its valid trees, each of `lqTable` within any `B` bounding its words `lqNB`. -/
def HelperBounds (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) : Prop :=
  (∀ e ∈ lpTable, ∀ S, 1 ≤ S → S ≤ 64 → S * (128 / e.2.2.1) ≤ qWins → ∀ B,
    TotalLeOn coreProgram fs e.1 (fun a ↦ a.getD 4 0 = ofK (addressOfIndex S)) (fun _ ↦ B) →
    LpAtOK fs cert κ e.1 e.2.1 S e.2.2.1 e.2.2.2 (some B)) ∧
  (∀ e ∈ lqTable, ∀ B,
    lqNB fs e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 ≤ B →
    LqAtOP fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 (some B)) ∧
  (∀ e ∈ lrTable, ∀ q, resBatch ≤ q → q ≤ 2 ^ 20 → ∀ B,
    TotalLeOn coreProgram fs e.1 (fun a ↦ a.getD 4 0 = ofK (addressOfIndex (q / resBatch)) ∧
      a.getD 5 0 = ofK (addressOfIndex (q % resBatch))) (fun _ ↦ B) →
    LrAtOq fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 q (some B))

theorem totalLeOn_mono {fs : FnId → ℕ} {f : FnId} {Pre Pre' : List E → Prop} {B : List E → ℕ}
    (h : TotalLeOn coreProgram fs f Pre B) (hp : ∀ a, Pre' a → Pre a) : TotalLeOn coreProgram fs f Pre' B :=
  fun rd t a r hn hp' hv hb ↦ h rd t a r hn (hp a hp') hv hb

/-- **A named callee and `assert_small_g_power` are no `level_queries` specialization**, by the kernel. -/
theorem notLq_kinds : (∀ e ∈ osKindTable, lqTable.any (·.1 == e.1) = false) ∧
    lqTable.any (·.1 == fn_idx% «assert_small_g_power») = false := by decide +kernel

theorem notLq_of_kind {f : FnId} (h : (osKindOf f).isSome = true) : lqTable.any (·.1 == f) = false := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp h
  exact notLq_kinds.1 (f, K) (os_mem_of_lookup _ hK)

/-- A `level_positions`, `level_residual` or `level_residual_slow` specialization of arm `m` is no
`level_queries` one. -/
theorem NamesOk.notLq {m : ℕ} (h : NamesOk m) {f : FnId}
    (hf : f ∈ osPosNames m ++ osResNames m ++ osSlowNames m) : lqTable.any (·.1 == f) = false := by
  rw [List.any_eq_false]
  intro e he heq
  exact (h.2.2 f hf).2 (List.mem_map.mpr ⟨e, he, by simpa using heq⟩)

/-- A callee no specialization of the positions or the residuals: its bound on every argument. -/
theorem totalLe_of_free {fs : FnId → ℕ} {m : ℕ} {f : FnId} {B : List E → ℕ}
    (h : TotalLeOn coreProgram fs f (osArgsOk m f) B) (h1 : f ∉ osPosNames m) (h2 : f ∉ osResNames m)
    (h3 : f ∉ osSlowNames m) : TotalLe coreProgram fs f B := fun rd t a r hn hv hb ↦
  h rd t a r hn (by simp only [osArgsOk, h1, h2, h3, ↓reduceIte]) hv hb

theorem osCalleeNames_rate {m ri : ℕ} :
    osCalleeNames (osCfgR m ri) = osCalleeNames (osCfg m) := by
  unfold osCalleeNames osCallees; rw [← osBody_rate m ri]

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- **`open_stacked` is complete placed at an optional words bound by its node**, from the body's honest data `H`,
within each bound its levels' `level_queries` popping their honest entries, its valuation passing every callee the
arguments `osArgsOk` asks and writing `H`'s permutations' data words (`PermD`), placed from some `fp` (`OsNodeAt`), its
callees placed loading from the words their frames read (`armTsR`). -/
theorem open_stacked_completeAtOT_of (hLR : level_residual_completeAt_Spec)
    (hLS : level_residual_slow_completeAt_Spec)
    {μ r : ℕ} (hμ2 : μ ≤ 30) (hr1 : 1 ≤ r) (hr4 : r ≤ 4)
    (hrf : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (hinj : RunsInj cert) (hκ : 11 ≤ κ)
    {Bd : Option (FnId → ℕ)} (hleaf : ∀ Bk ∈ Bd, OsLeafBounds fs Bk) (hleafQ : ∀ Bk ∈ Bd, OsLqBounds fs Bk)
    (hHB : ∀ Bk ∈ Bd, HelperBounds fs cert κ) (hfs : ∀ Bk ∈ Bd, ∀ f, fs f < 2 ^ 32)
    (htl : ∀ Bk ∈ Bd, ∀ f, fs (tailKey f) ≤ fs f)
    {tok : E} {root : Digest256} {target cur tabs : E} {placed sqE : ℕ} {xs : List E} {w : WhirEnd}
    (H : OsHonestA (osCfgR (μ - minOpenLog) (r - 1))
      ([rateSel r, tok, target, (digestHalves root).1, (digestHalves root).2, gen ^ placed, cur, tabs,
        ofK (addressOfIndex sqE)])
      cur tabs xs w.target w.inner w.residual (w.point ++ List.replicate (pointCap - μ) 0)
      (w.point.map (1 + ·) ++ List.replicate (pointCap - μ) 1))
    {Lin : Layout} (hLin : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd cur xs ∧ WinTabs rd tabs)
    {etabs : ℕ} (hTabs : SplitAt κ Lin tabs etabs)
    (hLsq : ∀ rd, MemL rd Lin → MemL rd (log2Lin sqE))
    (hRsq : ∀ i, RegionL (log2Lin sqE) i → RegionL Lin i) :
    ∃ fn : Fn, coreProgram.find? (openName μ) = some fn ∧ fn.body = osBody (osCfgR (μ - minOpenLog) (r - 1)) ∧
      CompleteAtOT fs cert κ (openName μ) Lin
        ([rateSel r, tok, target, (digestHalves root).1, (digestHalves root).2, gen ^ placed, cur, tabs,
          ofK (addressOfIndex sqE)])
        (OsOut μ w) (Bd.map fun Bk ↦ osBosAt fs Bk μ)
        (fun rd t ↦ ∃ fp, OsNodeAt fs cert (openName μ) fn Lin (OsOut μ w) (osSizesL (osCfgR (μ - minOpenLog) (r - 1)))
            [osIxPtA (osCfgR (μ - minOpenLog) (r - 1)), osIxPt1A (osCfgR (μ - minOpenLog) (r - 1))] fp t ∧
          FlatNodeT (openName μ) fn (osBodyA (osCfgR (μ - minOpenLog) (r - 1)))
            (fun σ ↦ σ (.n osRate) = ofK (addressOfIndex (r - 1)) ∧
              WinEx (osBodyA (osCfgR (μ - minOpenLog) (r - 1))) σ ∧
              (∀ c' ∈ ((osBodyA (osCfgR (μ - minOpenLog) (r - 1))).filterMap (Stmt.callSF σ)).map (Main.mkCall σ),
                osArgsOk (μ - minOpenLog) c'.f (c'.args.map σ)) ∧
              ∀ x ∈ osSites (osCfgR (μ - minOpenLog) (r - 1)) H.A0 H.sp, PermD σ x)
            (armTsR (fs := fs) (cert := cert) (Bd := Bd) Lin (fp + fs (openName μ)) H) rd t) := by
  revert H
  set m := μ - minOpenLog with hmd
  set ri := r - 1 with hrid
  intro H
  have hm : m < 11 := by simp only [hmd, minOpenLog]; omega
  have hri : ri < 4 := by omega
  have hd : FnIs (openStackedName m) (osParams 9) (osBody (osCfgR m ri)) := by
    have := osData_all m hm
    unfold OsData at this
    rwa [osBody_rate m ri] at this
  obtain ⟨fn, hf, hps, hbody⟩ := hd
  have hf' : coreProgram.find? (openName μ) = some fn := by rw [openName_eq hm]; exact hf
  have hTotOn : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames (osCfgR m ri), lqTable.any (·.1 == f) = false →
      TotalLeOn coreProgram fs f (osArgsOk m f) (fun _ ↦ Bk f) :=
    fun Bk hBk f hf hq ↦ hleaf Bk hBk m hm f (by rwa [osCalleeNames_rate] at hf) hq
  have hN := namesOk_all m hm
  have hNres := hN.1
  have hNslow := hN.2.1
  have hTot : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames (osCfgR m ri),
      (osKindOf f).isSome = true → TotalLe coreProgram fs f (fun _ ↦ Bk f) :=
    fun Bk hBk f hf hk ↦ totalLe_of_free (hTotOn Bk hBk f hf (notLq_of_kind hk)) (hN.free (Or.inl hk)).1
      (hN.free (Or.inl hk)).2.1 (hN.free (Or.inl hk)).2.2
  have hLv := armLv_ok hm hri
  have hlen : (osCfgR m ri).levels.length = osNLevels m := osCfgR_levels_length m ri
  have hrow : ∀ l < (osCfgR m ri).levels.length, osLvA (osCfgR m ri) l = osLvR m ri l := fun l hl ↦
    (osLvR_eq_getD (hlen ▸ hl)).symm
  have hnamed : ∀ f ∈ osCalleeNames (osCfgR m ri), ∀ K, osKindOf f = some K →
      ∀ (args rets : List E) (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtO fs cert κ f L' args (Returns rets) (Bd.map (· f)) := by
    intro f hf K hK args rets L' hreg hpre
    cases Bd with
    | none => exact (kindD_holds hK args rets L' hreg hpre).toO
    | some Bk =>
      exact ((kindDB (cert := cert) (hTot Bk rfl f hf (by rw [hK]; rfl)) hK args rets L' hreg
        hpre).toCompleteAtB).toO
  have hnamedT : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames (osCfgR m ri), ∀ K, osKindOf f = some K →
      ∀ (args rets : List E) (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtDTBR fs cert κ f L' args (Returns rets) armXT (Bk f) :=
    fun Bk hBk f hf K hK args rets L' hreg hpre ↦
      kindDBE (hTot Bk hBk f hf (by rw [hK]; rfl)) hK args rets L' hreg hpre
  have hlp : ∀ l < (osCfgR m ri).levels.length, osPositionsName (osLvA (osCfgR m ri) l) ∈ osCalleeNames (osCfgR m ri) →
      LpAtOK fs cert κ (osPositionsName (osLvA (osCfgR m ri) l))
      (lpLoopA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).squeezes (osLvA (osCfgR m ri) l).depth
      (osLvA (osCfgR m ri) l).capDepth (Bd.map (· (osPositionsName (osLvA (osCfgR m ri) l)))) := by
    intro l hl hn
    obtain ⟨he, -, -, -, -, -, hS1, hS64, -⟩ := hLv l hl
    have hmem : osPositionsName (osLvA (osCfgR m ri) l) ∈ osPosNames m := by
      rw [hrow l hl]
      exact List.mem_flatMap.mpr ⟨ri, List.mem_range.mpr (by unfold ligNRates; omega),
        List.mem_map.mpr ⟨l, List.mem_range.mpr (hlen ▸ hl), rfl⟩⟩
    have hSQ : (osLvA (osCfgR m ri) l).squeezes * (128 / (osLvA (osCfgR m ri) l).depth) ≤ qWins :=
      le_trans (le_trans (Nat.le_add_left _ _) (osPos_take_add_le hl)) (armPos_ok m hm ri hri)
    cases Bd with
    | none => exact level_positions_completeAtK fs cert κ hrf hcons (by omega) _ he _ hS1 hS64
    | some Bk =>
      refine (hHB Bk rfl).1 _ he _ hS1 hS64 hSQ _ (totalLeOn_mono (hTotOn Bk rfl _ ?_ ?_) fun a ha ↦ ?_)
      · exact hn
      · exact hN.notLq (List.mem_append_left _ (List.mem_append_left _ hmem))
      · simp only [osArgsOk, hmem, ↓reduceIte]
        exact ⟨ri, by unfold ligNRates; omega, l, hlen ▸ hl, by rw [hrow l hl], by rw [← hrow l hl]; exact ha⟩
  have hlq : ∀ e ∈ lqTable, e.1 ∈ osCalleeNames (osCfgR m ri) →
      LqAtOPE fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2
        (Bd.map (· e.1)) (NodeK coreProgram EndExec.guestTk) := by
    intro e he hn
    cases Bd with
    | none => exact level_queries_completeAtOPK fs cert hκ hrf hinj e he
    | some Bk =>
      refine level_queries_completeAtBPK fs cert hκ hrf hinj (htl Bk rfl) e he _ fun B hB ↦ ?_
      cases hB
      exact hleafQ Bk rfl e he
  have hlr : ∀ j < (osCfgR m ri).yrLevel, osResidualName (osLvA (osCfgR m ri) j) ∈ osCalleeNames (osCfgR m ri) →
      LrAtOq fs cert κ (osResidualName (osLvA (osCfgR m ri) j))
      (osLvA (osCfgR m ri) j).logCols (osLvA (osCfgR m ri) j).folds (osLvA (osCfgR m ri) j).highBits
      (osLvA (osCfgR m ri) j).queries (Bd.map (· (osResidualName (osLvA (osCfgR m ri) j)))) := by
    intro j hj hn
    have hyr := (armBody_ok ri hm).2.2.2.2
    have hjl : j < (osCfgR m ri).levels.length := by omega
    obtain ⟨-, -, hlrE, -⟩ := hLv j hjl
    obtain ⟨he, hq1, hq2⟩ := hlrE hj
    cases Bd with
    | none => exact (lrAtO_of_D (hLR fs cert κ hrf hcons hκ _ he)).q hq1 hq2
    | some Bk =>
      have hyrm : (osCfgR m ri).yrLevel = (osCfg m).yrLevel := rfl
      have hmem : osResidualName (osLvA (osCfgR m ri) j) ∈ osResNames m := by
        rw [hrow j hjl, osResidualName_rate]
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr (hyrm ▸ hj), rfl⟩
      refine (hHB Bk rfl).2.2 _ he _ hq1 hq2 _ (totalLeOn_mono (hTotOn Bk rfl _ ?_ ?_) fun a ha ↦ ?_)
      · exact hn
      · exact hN.notLq (List.mem_append_left _ (List.mem_append_right _ hmem))
      · simp only [osArgsOk, hNres _ hmem, hmem, ↓reduceIte]
        exact ⟨ri, by unfold ligNRates; omega, j, hyrm ▸ hj, by rw [hrow j hjl, osResidualName_rate],
          by rw [← hrow j hjl]; exact ha.1, by rw [← hrow j hjl]; exact ha.2⟩
  have hls : ∀ j < (osCfgR m ri).yrLevel,
      osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j) ∈ osCalleeNames (osCfgR m ri) →
      LsAtO fs cert κ (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)) (osLvA (osCfgR m ri) j).queries
        (osLvA (osCfgR m ri) j).prefixLen (osCfgR m ri).yrLog (osLvA (osCfgR m ri) j).vanish
        (Bd.map (· (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)))) := by
    intro j hj hn
    have hjl : j < (osCfgR m ri).levels.length := by have := (armBody_ok ri hm).2.2.2.2; omega
    obtain ⟨-, -, hlrE, -⟩ := hLv j hjl
    obtain ⟨-, hq1, hq2⟩ := hlrE hj
    obtain ⟨e, he, h1, h2, h3, h4⟩ := lsIn_of (lsIn_all m hm ri hri) hj
    rw [← h1, ← h2, ← h3, ← h4]
    refine hLS fs cert κ hrf hcons hκ e he _ hq1 hq2 _ fun B hB ↦ ?_
    obtain ⟨Bk, hBk, rfl⟩ := Option.mem_map.mp hB
    have hyrm : (osCfgR m ri).yrLevel = (osCfg m).yrLevel := rfl
    have hname : e.1 = osSlowName (osCfg m) (osLvR m 0 j) := by
      rw [h1]
      show osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j) = _
      rw [hrow j hjl]
      rfl
    have hmem : e.1 ∈ osSlowNames m := by
      rw [hname]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr (hyrm ▸ hj), rfl⟩
    refine ⟨hfs Bk hBk, totalLeOn_mono (hTotOn Bk hBk _ (by rw [h1]; exact hn)
      (hN.notLq (List.mem_append_right _ hmem))) fun a ha ↦ ?_⟩
    obtain ⟨hp, hr⟩ := hNslow _ hmem
    simp only [osArgsOk, hp, hr, hmem, ↓reduceIte]
    exact ⟨ri, by unfold ligNRates; omega, j, hyrm ▸ hj, hname, by rw [← hrow j hjl]; exact ha.1,
      by rw [← hrow j hjl]; exact ha.2⟩
  have hasg : ∀ Bk ∈ Bd, fn_idx% «assert_small_g_power» ∈ osCalleeNames (osCfgR m ri) →
      TotalLe coreProgram fs fn_idx% «assert_small_g_power» (fun _ ↦ Bk fn_idx% «assert_small_g_power») :=
    fun Bk hBk hn ↦ totalLe_of_free (hTotOn Bk hBk _ hn notLq_kinds.2) (asg_free m hm).1 (asg_free m hm).2.1
      (asg_free m hm).2.2
  have hargs : ([rateSel r, tok, target, (digestHalves root).1, (digestHalves root).2, gen ^ placed, cur,
      tabs, ofK (addressOfIndex sqE)]).length = 9 := rfl
  have h := arm_completeAtO (Bd := Bd) hm hri hκ htl hf' hps hbody hasg hnamed hnamedT hTot hlp hlq hlr hls hargs rfl
    rfl H hLin hTabs hLsq hRsq
  refine ⟨fn, hf', hbody, fun fp ↦ ?_⟩
  obtain ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  refine ⟨n, Lown, rets, Lout, ho, hw, hd, fun B hB ↦ ?_, hr⟩
  obtain ⟨Bk, hBk, rfl⟩ := Option.mem_map.mp hB
  exact le_trans (hn _ (Option.mem_map.mpr ⟨Bk, hBk, rfl⟩)) (osBos_le_osBosAt fs Bk μ (by unfold ligNRates; omega))

end
end LeanVM.Guest.B1.Arm
