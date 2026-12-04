/-
  Rv64mcFaithful.ProofF.Walk.Obligations.WalkBudget

  **`walk`'s own budget entries** (E's `WalkShapes` and `WalkOwnPLe`, `Walk/Budget.lean`): the shapes of
  `extend_desugared`'s and `verify_stacked_opening`'s arguments, and `walk`'s own buffers within `ownAllow`. With the
  owners' `VsoPLe`, `VkPLe`, `RingPLe`, `VbbPLe` and `TsPLe` they close E's `WalkBudgetObligation`. A `BoolVerdict`
  fact only: nothing imports this module.

  `ownAllow`, `WalkOwnPLe`, `WalkShapes` and `StackFits` are E's (`Walk/Budget.lean`), `walk`'s stages and costs
  E's (`Walk/Stages.lean`), the layout's facts and the `Returns` facts of `walk`'s steps `LayoutColumns.lean`'s.

  **The shapes.** Every column claim's point has its column's size (`column_kappas`), at most `stack_log`
  (`layoutOk`): the bus's four, the tables' (one per column, 153), the public input's two, at most one Keccak output.
  The stack claims add the ring claim and the OOD claim; each `Eq` point is the column's point and its selector,
  `stack_log` long; the ring claim's placement and point are `QKECCAK`'s, its 64 coefficients the ring switch's.

  **The own buffers.** Every allocation is charged its `alignSize`. A vector of `sz`-byte elements that grows by
  `do_reserve` or `grow_one` from a capacity at most `2 len + 4` keeps that bound and allocates at most
  `alignSize (sz * (2 M + 4))` a growth, `M` its final length (`tableClaimsB_le`, `pushesB_le`, `capTo_one_le`).

  ## Main results

  * `walkShapes : WalkShapes`
  * `walkOwnPLe : WalkOwnPLe`
-/

import Rv64mcFaithful.ProofF.Walk.Obligations.LayoutColumns
import Rv64mcFaithful.ProofF.Walk.Budget
import Rv64mcFaithful.ProofF.Bus.Obligations.Built
import Rv64mcFaithful.ProofF.Shared.Contracts.Layout

namespace Rv64mc.ProofF.Walk

open Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (capTo)
open Rv64mc.Heap.Classes (alignSize_mono)
open Rv64mc.Heap.BlockMembers (alignSize_of)
open Rv64mc.ProofF.Bus.Obligations (busAllocP_le)
open Rv64mc.ProofF.Layout (layoutOk returns_bus returns_tablePhase returns_public returns_keccakPhase
  returns_ringSwitch returns_readOod returns_announced selectorPoint_length buildLayoutRust_heights_le)

/-! ## The tables' claims -/

private theorem tableClaims_length_le {evs : List (List E × List E)}
    (h : evs.map (·.2.length) = Model.tableWidthsRust) : (Model.tableClaimsRust evs).length ≤ 153 := by
  have key : ∀ (bs : List Nat) (evs : List (List E × List E)) (f : Nat × (List E × List E) → Nat),
      (∀ b e, f (b, e) = e.2.length) → ((bs.zip evs).map f).sum ≤ (evs.map (·.2.length)).sum := by
    intro bs
    induction bs with
    | nil => intro evs f _; simp
    | cons b bs ih =>
      intro evs f hf
      cases evs with
      | nil => simp
      | cons e evs =>
        have := ih evs f hf
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hf]
        omega
  unfold Model.tableClaimsRust
  rw [List.length_flatMap]
  refine (key _ evs _ fun b e => ?_).trans (by rw [h]; decide +kernel)
  obtain ⟨pt, vs⟩ := e
  simp

/-! ## The stages -/

/-- **What `stE` returns**, step by step. -/
private theorem stE_inv {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {l : Model.LayoutRust}
    {rate : Nat} {claims : List ColumnClaim} {cs : List (Model.StackWeightRust × E)}
    (h : stE bc pi pf = some (l, rate, claims, cs)) :
    ∃ (a : Announced) (t1 t2 t3 t4 t5 t6 t7 t8 : Model.TState) (ood : List E × E) (bus : Model.BusResultRust)
      (evs : List (List E × List E)) (pcs : List ColumnClaim) (ko : Model.KeccakOpenings × Nat × Nat)
      (rs : E × Model.RingWeightRust) (q : Model.PlacementRust),
      (Model.announcedRust bc).run (walkT0 bc pi pf) = some (a, t1) ∧
      (Model.readOodRust a.1.stackLog 15).run t2 = some (ood, t3) ∧
      (Model.verifyBusBalanceRust a.1 bc).run t3 = some (bus, t4) ∧
      (Model.tablePhaseRust a.1 bus).run t4 = some (evs, t5) ∧
      (Model.publicInputRust a.1 pi).run t5 = some (pcs, t6) ∧
      (Model.keccakPhaseRust a.1 evs).run t6 = some (ko, t7) ∧
      (Model.ringSwitchRust ko.1.inputs.1 ko.1.inputs.2).run t7 = some (rs, t8) ∧
      a.1.committed 4 = some q ∧ l = a.1 ∧ rate = a.2.2.toNat ∧ claims = claimsOf bus evs pcs ko.1 ∧
      cs = stackClaimsOf a.1 q rs.2 rs.1 claims ood.1 ood.2 := by
  simp only [stE, stD, stC, stB, stA, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨_, ⟨_, ⟨⟨a, t1⟩, ha, ⟨root, t2⟩, -, ⟨ood, t3⟩, hood, ⟨bus, t4⟩, hbus, rfl⟩, ⟨evs, t5⟩, hevs, rfl⟩,
    ⟨pcs, t6⟩, hpcs, ⟨ko, t7⟩, hko, rfl⟩, ⟨rs, t8⟩, hrs, q, hq, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  exact ⟨a, t1, t2, t3, t4, t5, t6, t7, t8, ood, bus, evs, pcs, ko, rs, q, ha, hood, hbus, hevs, hpcs, hko, hrs, hq,
    rfl, rfl, rfl, rfl⟩

/-! ## The shapes -/

/-- **The shapes at `stE`**: `WalkShapes` without `Bytecode::new`, which it does not read. -/
private theorem stE_shapes {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {l : Model.LayoutRust}
    {rate : Nat} {claims : List ColumnClaim} {cs : List (Model.StackWeightRust × E)}
    (h : stE bc pi pf = some (l, rate, claims, cs)) :
    claims.length ≤ 160 ∧
      (∀ c ∈ claims, ∀ p, l.placements.getD c.column none = some p → c.point.length ≤ l.stackLog) ∧
      16 ≤ l.stackLog ∧ l.stackLog ≤ 30 ∧ 1 ≤ rate ∧ rate ≤ 4 ∧ cs.length ≤ 163 ∧
      StackFits l.stackLog cs := by
  obtain ⟨a, t1, t2, t3, t4, t5, t6, t7, t8, ood, bus, evs, pcs, ko, rs, q, ha, hood, hbus, hevs, hpcs, hko, hrs, hq,
    rfl, rfl, rfl, rfl⟩ := stE_inv h
  obtain ⟨⟨_, hbl⟩, hrows, h16, h30, hr1, hr4⟩ := returns_announced bc _ _ _ ha
  have hl := layoutOk hbl hrows
  generalize Model.columnKappasRust Model.tablesRust a.1.logMemory a.1.logBytecode a.1.tableLogHeights = K at hl
  obtain ⟨-, hbn, hb⟩ := returns_bus hl bc _ _ _ hbus
  obtain ⟨hew, -, he⟩ := returns_tablePhase hl bus _ _ _ hevs
  obtain ⟨hpn, hp⟩ := returns_public hl pi _ _ _ hpcs
  have hk := returns_keccakPhase a.1 evs _ _ _ hko
  obtain ⟨hrsp, hrsc⟩ := returns_ringSwitch _ _ _ _ _ hrs
  have hoodl := returns_readOod _ _ _ _ hood
  have hc : ∀ c ∈ claimsOf bus evs pcs ko.1, c.point.length = K.getD c.column 0 := by
    intro c hc
    simp only [claimsOf, List.mem_append, List.mem_map, Option.mem_toList] at hc
    rcases hc with ((h | h) | h) | ⟨pw, hpw, rfl⟩
    · exact hb c h
    · exact he c h
    · exact hp c h
    · exact (hk.1 pw hpw).trans hl.qk.symm
  have hcl : (claimsOf bus evs pcs ko.1).length ≤ 160 := by
    have ht := tableClaims_length_le hew
    have ho : ko.1.outputs.toList.length ≤ 1 := by cases ko.1.outputs <;> simp
    simp only [claimsOf, List.length_append, List.length_map, hbn, hpn]
    omega
  refine ⟨hcl, fun c hcm _ _ => (hc c hcm).trans_le (hl.le _), h16, h30, hr1, hr4, ?_, ?_⟩
  · have := List.length_filterMap_le (Model.onStackRust a.1) (claimsOf bus evs pcs ko.1)
    simp only [stackClaimsOf, List.length_cons, List.length_append, List.length_nil]
    omega
  · intro c hcm
    simp only [stackClaimsOf, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hcm
    rcases hcm with rfl | hcm | rfl
    · refine ⟨fun pt h => by simp at h, fun w h => by simp at h, fun pl w h => ?_⟩
      dsimp only at h
      simp only [Model.StackWeightRust.placedRing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨(hl.place 4 q hq).trans_le (hl.le 4), ?_, hrsc.le⟩
      rw [hrsp, hk.2, ← hl.qk]
      exact hl.le 4
    · obtain ⟨cc, hcc, hon⟩ := List.mem_filterMap.1 hcm
      unfold Model.onStackRust at hon
      cases hpl : a.1.placements.getD cc.column none with
      | none => rw [hpl] at hon; simp at hon
      | some p =>
        simp only [hpl, Option.map_some, Option.some.injEq] at hon
        subst hon
        refine ⟨fun pt h => ?_, fun w h => by simp at h, fun pl w h => by simp at h⟩
        dsimp only at h
        simp only [Model.StackWeightRust.eq.injEq] at h
        subst h
        have hpv := hl.place cc.column p hpl
        have hle := hl.le cc.column
        simp only [Model.PlacementRust.stackPoint, List.length_append, selectorPoint_length, hc cc hcc]
        omega
    · refine ⟨fun pt h => ?_, fun w h => by simp at h, fun pl w h => by simp at h⟩
      dsimp only at h
      simp only [Model.StackWeightRust.eq.injEq] at h
      subst h
      exact hoodl

/-- **`WalkShapes`**: the shapes of `extend_desugared`'s and `verify_stacked_opening`'s arguments. -/
theorem walkShapes : WalkShapes := fun _ _ _ _ _ _ _ _ _ h => stE_shapes h

/-! ## The own buffers -/

/-- **A reserve's new buffer**, if any, holds at most `2 M + 4` elements while the length stays at most `M`. -/
private theorem reserveB_le {sz cap len add M : Nat} (hM : len + add ≤ M) :
    reserveB sz cap len add ≤ alignSize (sz * (2 * M + 4)) := by
  unfold reserveB
  split
  · exact Nat.zero_le _
  · exact alignSize_mono (Nat.mul_le_mul_left _ (by omega))

/-- **Step 4's loop**: a reserve per table and a cloned point (at most `30` coordinates) per value, the capacity
staying at most twice the length plus `4`. -/
private theorem tableClaimsB_le {M : Nat} : ∀ (evs : List (List E × List E)) (cap len : Nat),
    cap ≤ 2 * len + 4 → len + (evs.map (·.2.length)).sum ≤ M → (∀ e ∈ evs, e.1.length ≤ 30) →
      tableClaimsB evs cap len ≤
          evs.length * alignSize (GenF.Layouts.ColumnClaim.byteSize * (2 * M + 4)) +
            (evs.map (·.2.length)).sum * (GenF.Layouts.E.byteSize * 30 + 24) ∧
        tableClaimsCap evs cap len ≤ 2 * (len + (evs.map (·.2.length)).sum) + 4
  | [], cap, len, hc, _, _ => by simp only [tableClaimsB, tableClaimsCap, List.map_nil, List.sum_nil]; omega
  | (pt, vs) :: rest, cap, len, hc, hM, hpt => by
    simp only [List.map_cons, List.sum_cons] at hM
    have hr := reserveB_le (sz := GenF.Layouts.ColumnClaim.byteSize) (cap := cap) (len := len) (add := vs.length)
      (M := M) (by omega)
    have hcap : (if len + vs.length ≤ cap then cap else max (max (2 * cap) (len + vs.length)) 4) ≤
        2 * (len + vs.length) + 4 := by split <;> omega
    obtain ⟨ih1, ih2⟩ := tableClaimsB_le (M := M) rest _ _ hcap (by omega) fun e he => hpt e (by simp [he])
    have h30 : pt.length ≤ 30 := hpt (pt, vs) (by simp)
    have hal : allocP (GenF.Layouts.E.byteSize * pt.length) ≤ GenF.Layouts.E.byteSize * 30 + 24 :=
      (busAllocP_le _).trans (by simp only [GenF.Layouts.E.byteSize]; omega)
    have hv := Nat.mul_le_mul_left vs.length hal
    simp only [tableClaimsB, tableClaimsCap, List.length_cons, List.map_cons, List.sum_cons]
    generalize alignSize (GenF.Layouts.ColumnClaim.byteSize * (2 * M + 4)) = A at hr ih1 ⊢
    generalize GenF.Layouts.E.byteSize * 30 + 24 = B at hv ih1 ⊢
    rw [Nat.succ_mul rest.length A, Nat.add_mul vs.length _ B]
    constructor <;> omega

/-- **`n` pushes**, the capacity at most twice the length plus `4`, the length at most `M`. -/
private theorem pushesB_le {sz M : Nat} : ∀ (n cap len : Nat), cap ≤ 2 * len + 4 → len + n ≤ M →
    pushesB sz n cap len ≤ n * alignSize (sz * (2 * M + 4))
  | 0, _, _, _, _ => by simp [pushesB]
  | n + 1, cap, len, hc, hM => by
    unfold pushesB
    split
    · have := pushesB_le (sz := sz) (M := M) n cap (len + 1) (by omega) (by omega)
      generalize alignSize (sz * (2 * M + 4)) = A at this ⊢
      rw [Nat.succ_mul n A]; omega
    · have := pushesB_le (sz := sz) (M := M) n (max (2 * cap) 4) (len + 1) (by omega) (by omega)
      have ha := alignSize_mono (Nat.mul_le_mul_left sz (show max (2 * cap) 4 ≤ 2 * M + 4 by omega))
      generalize alignSize (sz * (2 * M + 4)) = A at this ha ⊢
      rw [Nat.succ_mul n A]; omega

/-- **`grow_one`'s chain from capacity `1`** stops at most at twice the length plus `4`. -/
private theorem capTo_one_le (n : Nat) : capTo 1 n ≤ 2 * n + 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Shared.Contracts.capTo_le_eq (by omega)]; omega
  · exact (Shared.Contracts.capTo_le hn).trans (by omega)

/-- **`public_point` and its clones**: `MEMORY_0`'s variables, at most `stack_log ≤ 30`. -/
private theorem ownA_le (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    ((stA bc pi pf).map fun x =>
      3 * allocP (GenF.Layouts.E.byteSize *
        (((x.1.1.committed 0).map Model.PlacementRust.variableCount).getD 0))).getD 0 ≤
      3 * (GenF.Layouts.E.byteSize * 30 + 24) := by
  cases h : stA bc pi pf with
  | none => simp
  | some x =>
    obtain ⟨a, t1⟩ := x
    obtain ⟨⟨_, hbl⟩, hrows, -, h30, -, -⟩ := returns_announced bc _ _ _ h
    have hl := layoutOk hbl hrows
    simp only [Option.map_some, Option.getD_some]
    cases hq : a.1.committed 0 with
    | none => simp [allocP]
    | some p =>
      have hv := (hl.place 0 p hq).trans_le (hl.le 0)
      have := busAllocP_le (GenF.Layouts.E.byteSize * p.variableCount)
      simp only [Option.map_some, Option.getD_some, GenF.Layouts.E.byteSize] at this ⊢
      omega

/-- **The column claims' buffers**: six tables, 153 values after the bus's four claims, then three pushes. -/
private theorem ownC_le (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    ((stC bc pi pf).map fun x => claimsB x.2.2.2.1 x.2.2.2.2.1).getD 0 ≤
      6 * alignSize (GenF.Layouts.ColumnClaim.byteSize * (2 * 157 + 4)) + 153 * (GenF.Layouts.E.byteSize * 30 + 24) +
        3 * alignSize (GenF.Layouts.ColumnClaim.byteSize * (2 * 160 + 4)) := by
  cases h : stC bc pi pf with
  | none => simp
  | some x =>
    simp only [stC, stB, stA, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨⟨a, t1⟩, ha, ⟨root, t2⟩, -, ⟨ood, t3⟩, -, ⟨bus, t4⟩, hbus, rfl⟩, ⟨evs, t5⟩, hevs, rfl⟩ := h
    obtain ⟨⟨_, hbl⟩, hrows, -, -, -, -⟩ := returns_announced bc _ _ _ ha
    have hl := layoutOk hbl hrows
    have hH := buildLayoutRust_heights_le hbl
    obtain ⟨-, hbn, -⟩ := returns_bus hl bc _ _ _ hbus
    obtain ⟨hew, hept, -⟩ := returns_tablePhase hl bus _ _ _ hevs
    have hsum : (evs.map (·.2.length)).sum = 153 := by rw [hew]; decide +kernel
    have hlen : evs.length = 6 := by rw [← List.length_map (f := (·.2.length)), hew]; decide +kernel
    have hpt : ∀ e ∈ evs, e.1.length ≤ 30 := fun e he => by
      obtain ⟨x, hx, hle⟩ := hept e he
      exact hle.trans (hH x hx)
    obtain ⟨h1, h2⟩ := tableClaimsB_le (M := 157) evs 4 bus.claims.length (by omega) (by omega) hpt
    have h3 := pushesB_le (sz := GenF.Layouts.ColumnClaim.byteSize) (M := 160) 3
      (tableClaimsCap evs 4 bus.claims.length) (bus.claims.length + (evs.map fun e => e.2.length).sum)
      (by omega) (by omega)
    simp only [Option.map_some, Option.getD_some, claimsB, hbn, hsum, hlen] at h1 h2 h3 ⊢
    omega

/-- **The OOD claim's push**: at most 162 stack claims before it. -/
private theorem ownE_le (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    ((stE bc pi pf).map fun x =>
      pushesB GenF.Layouts.StackClaim.byteSize 1 (capTo 1 (x.2.2.2.length - 1)) (x.2.2.2.length - 1)).getD 0 ≤
      alignSize (GenF.Layouts.StackClaim.byteSize * (2 * 163 + 4)) := by
  cases h : stE bc pi pf with
  | none => simp
  | some x =>
    obtain ⟨l, rate, claims, cs⟩ := x
    obtain ⟨-, -, -, -, -, -, hcs, -⟩ := stE_shapes h
    have := pushesB_le (sz := GenF.Layouts.StackClaim.byteSize) (M := 163) 1 (capTo 1 (cs.length - 1))
      (cs.length - 1) (capTo_one_le _) (by omega)
    simp only [Option.map_some, Option.getD_some]
    omega

/-- **`WalkOwnPLe`**: `walk`'s own buffers within `ownAllow`. -/
theorem walkOwnPLe : WalkOwnPLe := by
  intro words bc pi pf _ _
  have hA := ownA_le bc pi pf
  have hC := ownC_le bc pi pf
  have hE := ownE_le bc pi pf
  unfold walkOwnP ownAllow
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.ColumnClaim.byteSize, GenF.Layouts.StackClaim.byteSize] at hA hC hE ⊢
  rw [alignSize_of (by omega) (by omega), alignSize_of (by omega) (by omega)]
  rw [alignSize_of (by omega) (by omega), alignSize_of (by omega) (by omega)] at hC
  rw [alignSize_of (by omega) (by omega)] at hE
  omega

/-! ## E's propositions -/

example : Rv64mc.ProofF.Walk.WalkShapes := walkShapes
example : Rv64mc.ProofF.Walk.WalkOwnPLe := walkOwnPLe

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.walkShapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms walkShapes

/-- info: 'Rv64mc.ProofF.Walk.walkOwnPLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms walkOwnPLe

end Rv64mc.ProofF.Walk
