module

public import ProverAsm.Model.Orch.Model
public import ProverAsm.Model.Orch.Phases
public import Common.FieldLaws
import Mathlib.Tactic.Ring
import ProverAsm.Heavy
public meta import Spec.Verifier.Layout

/-!
# The orchestration's own computations are the specification's

What `cpu/mod.rs` computes between the stages, against what the honest script and the verifier's
phases compute:

* `announcePublic_eq`: `announce_public` sends `Witness.announce`;
* `isVirtualColumn_iff`, `keccakColumn_slot_iff`: `keccak_column` is `keccakSlot` and
  `keccakVirtualColumns`;
* `bindPiClaim_eq`: `bind_pi_claim` is `publicInputPhase`'s claims (`publicClaimsAt`);
* `tableColumnClaimsOf_eq`: `finish_claims`' loop over the tables is `tableColumnClaims` less the
  virtual columns;
* `stackRel_slotClaim`: `slot_claims` puts a claim where `ClaimDesc.column` does (`StackRel`);
* `outputClaimOf_eq`: `keccak_output_claim` is `keccakClaims`' claim on the output, and the input
  words' weights.
-/

namespace ProverAsm.Model.Orch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

@[expose] public section

variable {T : Types}

/-! ## Conversions -/

/-- A verifier's column claim as the prover's. -/
def ColumnClaim.ofSpec (c : LeanVM.Protocol.Verifier.ColumnClaim) : ColumnClaim :=
  ⟨c.column, c.point, c.value⟩

/-- The table sumcheck's evaluations as `table_sumcheck::Claims`. -/
def claimsOf (evaluations : List (List E × List E)) : List TableClaims :=
  evaluations.map fun e ↦ ⟨e.1, e.2⟩

/-- The Keccak reduction's point and slices as `keccak_gkr::Opening`. -/
def openingOf (r : List E × List E) : Opening := ⟨r.1, r.2⟩

/-! ## `announce_public` -/

theorem sendList_append (xs ys : List E) :
    Script.sendList (xs ++ ys) = (Script.sendList xs).bind fun _ ↦ Script.sendList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Script.send x) ih

/-- **`announce_public` sends the announced sizes.** -/
theorem announcePublic_eq (logMem : Nat) (rows : List Nat) (logInvRate : Nat) :
    announcePublic logMem rows logInvRate =
      Script.sendList ((logMem :: rows ++ [logInvRate]).map eOfNat) := by
  rw [List.map_append, List.map_cons, List.cons_append, List.map_singleton]
  show Script.send _ ((Script.ret ()).bind fun _ ↦ _) = Script.send _ _
  rw [Script.ret_bind, sendList_append]
  rfl

/-! ## The `KECCAK` columns -/

private theorem qkeccakSpare_le : qkeccakSpare ≤ keccakOut := by decide

private theorem keccakOut_le : keccakOut ≤ keccakCnt := by decide

private theorem keccakSlotOf_none (l : Nat) (h : keccakOut ≤ l) : keccakSlotOf l = none := by
  have := qkeccakSpare_le
  have hout : keccakOut = keccakIn + 25 := rfl
  unfold keccakSlotOf
  simp only [show ¬ l < qkeccakSpare by omega, show ¬ (keccakIn ≤ l ∧ l < keccakIn + 25) by omega,
    ↓reduceIte]

/-- **`keccak_column` is virtual exactly on `keccakVirtualColumns`.** -/
theorem isVirtualColumn_iff (column : Nat) :
    isVirtualColumn column = true ↔ column ∈ keccakVirtualColumns := by
  have hout := keccakOut_le
  generalize hb : globalColumnBases.getD opKeccak 0 = base
  have hslot : keccakSlot column =
      if base ≤ column then keccakSlotOf (column - base) else none := by
    rw [← hb]; rfl
  simp only [isVirtualColumn, keccakColumn, keccakVirtualColumns, hb, List.mem_map,
    List.mem_range, hslot]
  constructor
  · intro h
    split at h
    · simp at h
    · by_cases hc : base ≤ column ∧ keccakOut ≤ column - base ∧ column - base < keccakCnt
      · exact ⟨column - base - keccakOut, by omega, by omega⟩
      · simp [hc] at h
  · rintro ⟨i, hi, rfl⟩
    rw [keccakSlotOf_none _ (by omega)]
    simp only [show base ≤ base + keccakOut + i ∧ keccakOut ≤ base + keccakOut + i - base ∧
      base + keccakOut + i - base < keccakCnt by omega, ↓reduceIte]
    rfl

theorem keccakColumn_slot_iff (column s : Nat) :
    keccakColumn column = some (.slot s) ↔ keccakSlot column = some s := by
  unfold keccakColumn
  split <;> simp_all

theorem keccakSlot_of_lt {column : Nat} (h : column < globalColumnBases.getD opKeccak 0) :
    keccakSlot column = none := by
  unfold keccakSlot; simp only [show ¬ globalColumnBases.getD opKeccak 0 ≤ column by omega,
    ↓reduceIte]

/-! ## `bind_pi_claim` -/

/-- `interp_k` is the multilinear of the two values at the challenge. -/
theorem interpK_eq (x y : K) (r : E) : interpK x y r = multilinearEval [ofK x, ofK y] [r] := by
  have hadd : ofK (x + y) = ofK x + ofK y := map_add ofKHom x y
  simp only [interpK, multilinearEval, List.foldl, foldPairs, List.headD, hadd]
  ring

/-- **The Rust's layout places every column the specification's does, but a `q_keccak` slot's**:
`layout_of` leaves a column on a slot of `q_keccak` unplaced, since its words are `q_keccak`'s;
`slot_claims` and `bind_pi_claim` read the placements of the other columns alone. -/
def PlacementsAgree (l : Layout T) (layout : LeanVM.Protocol.Verifier.Layout) : Prop :=
  ∀ c, keccakSlot c = none → l.placements.getD c none = layout.placements.getD c none

theorem window_eq (l : Layout T) (layout : LeanVM.Protocol.Verifier.Layout)
    (hl : PlacementsAgree l layout) {col : Nat} (hc : keccakSlot col = none) :
    l.window col = ((layout.placement col).index, (layout.placement col).variableCount) := by
  simp only [Layout.window, hl col hc, LeanVM.Protocol.Verifier.Layout.placement]

/-- The framework's columns (the memory, the final counters and `q_keccak`) are on no slot. -/
theorem keccakSlot_framework {column : Nat} (h : column < globalColumnCount) :
    keccakSlot column = none :=
  keccakSlot_of_lt (by
    rw [show globalColumnBases.getD opKeccak 0 = 73 from rfl]
    unfold globalColumnCount at h
    omega)

/-- **`bind_pi_claim` makes `publicInputPhase`'s claims**, on a memory of at least one
variable. -/
theorem bindPiClaim_eq (l : Layout T) (layout : LeanVM.Protocol.Verifier.Layout)
    (hl : PlacementsAgree l layout) (hvar : 1 ≤ (layout.placement memory0).variableCount)
    (publicInput : Digest256) (r : E) :
    bindPiClaim r (digestHalves publicInput) l =
      (publicClaimsAt layout publicInput r).map ColumnClaim.ofSpec := by
  have hw : (l.window memory0).2 = (layout.placement memory0).variableCount := by
    rw [window_eq l layout hl (keccakSlot_framework (by decide))]
  obtain ⟨n, hn⟩ : ∃ n, (layout.placement memory0).variableCount = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hvar).symm⟩
  have hw' : (l.window memory0).2 = n + 1 := by rw [hw, hn]
  simp only [bindPiClaim, publicClaimsAt, hw', hn, List.replicate_succ, List.set_cons_zero,
    Nat.add_sub_cancel, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
    ColumnClaim.ofSpec, interpK_eq]
  rfl

/-! ## `finish_claims`' loop over the tables -/

theorem globalColumnBases_eq : globalColumnBases = [6, 21, 36, 44, 59, 73] := by heavy_decide

theorem tableWidths_eq : tableWidths = [15, 15, 8, 15, 14, 137] := by heavy_decide

theorem tables_length : tables.length = 6 := rfl

private theorem zipIdx_map {α β : Type} [Inhabited α] (vals : List α) (f : α → Nat → β) :
    vals.zipIdx.map (fun p ↦ f p.1 p.2) =
      (List.range vals.length).map fun c ↦ f (vals.getD c default) c := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < vals.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- One table's claims: the Rust's loop over its columns is the verifier's claims less the
virtual columns. -/
private theorem block_eq (base : Nat) (point vals : List E) (w : Nat) (hw : vals.length = w) :
    ((List.range w).filter fun c ↦ !isVirtualColumn (base + c)).map
        (fun c ↦ (⟨base + c, point, vals.getD c 0⟩ : ColumnClaim)) =
      (((vals.zipIdx.map fun (value, column) ↦
          (⟨base + column, point, value⟩ : LeanVM.Protocol.Verifier.ColumnClaim)).filter
        fun c ↦ decide (c.column ∉ keccakVirtualColumns)).map ColumnClaim.ofSpec) := by
  rw [show (vals.zipIdx.map fun (value, column) ↦
      (⟨base + column, point, value⟩ : LeanVM.Protocol.Verifier.ColumnClaim)) =
      vals.zipIdx.map (fun p ↦ (⟨base + p.2, point, p.1⟩ :
        LeanVM.Protocol.Verifier.ColumnClaim)) from rfl,
    zipIdx_map vals (fun v c ↦ (⟨base + c, point, v⟩ : LeanVM.Protocol.Verifier.ColumnClaim)),
    hw, List.filter_map, List.map_map]
  have hf : ((fun c : LeanVM.Protocol.Verifier.ColumnClaim ↦
      decide (c.column ∉ keccakVirtualColumns)) ∘ fun c ↦
        (⟨base + c, point, vals.getD c default⟩ : LeanVM.Protocol.Verifier.ColumnClaim)) =
      fun c ↦ !isVirtualColumn (base + c) := by
    funext c
    simp only [Function.comp, ← isVirtualColumn_iff]
    cases isVirtualColumn (base + c) <;> rfl
  rw [hf]
  rfl

/-- The table sumcheck's evaluations have one entry a table, each at its table's log-height and
with a value a committed column. -/
def TableShape (layout : LeanVM.Protocol.Verifier.Layout) (evaluations : List (List E × List E)) :
    Prop :=
  evaluations.length = 6 ∧ ∀ t < 6,
    (evaluations.getD t ([], [])).1.length = layout.tableLogHeights.getD t 0 ∧
      (evaluations.getD t ([], [])).2.length = tableWidths.getD t 0

/-- **`finish_claims`' loop over the tables is the verifier's table claims less the virtual
columns.** -/
theorem tableColumnClaimsOf_eq (layout : LeanVM.Protocol.Verifier.Layout)
    (evaluations : List (List E × List E)) (h : TableShape layout evaluations) :
    tableColumnClaimsOf (claimsOf evaluations) =
      ((tableColumnClaims evaluations).filter
        fun c ↦ decide (c.column ∉ keccakVirtualColumns)).map ColumnClaim.ofSpec := by
  obtain ⟨hlen, hw⟩ := h
  match evaluations, hlen, hw with
  | [e0, e1, e2, e3, e4, e5], _, hw =>
    have w : ∀ t (ht : t < 6), _ := fun t ht ↦ (hw t ht).2
    simp only [tableColumnClaimsOf, tableColumnClaims, claimsOf, tables_length,
      globalColumnBases_eq, tableWidths_eq, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      List.map_append] at w ⊢
    rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [block_eq 6 e0.1 e0.2 15 (w 0 (by decide)), block_eq 21 e1.1 e1.2 15 (w 1 (by decide)),
      block_eq 36 e2.1 e2.2 8 (w 2 (by decide)), block_eq 44 e3.1 e3.2 15 (w 3 (by decide)),
      block_eq 59 e4.1 e4.2 14 (w 4 (by decide)), block_eq 73 e5.1 e5.2 137 (w 5 (by decide))]

/-! ## `keccak_output_claim` -/

theorem claimsOf_getD (ev : List (List E × List E)) (t : Nat) :
    (claimsOf ev).getD t default = ⟨(ev.getD t ([], [])).1, (ev.getD t ([], [])).2⟩ := by
  simp only [claimsOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ev[t]? <;> rfl

private theorem toList_foldl_eq (point : List E) (out : Array E) :
    (point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) out).toList =
      point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) out.toList := by
  induction point generalizing out with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.foldl_cons]
    rw [ih, Array.toList_append, Array.toList_map, Array.toList_map]

/-- `eq_table` is the verifier's `eqKernel`. -/
theorem toList_eqTable (point : List E) : (eqTable point).toList = eqKernel point :=
  toList_foldl_eq point #[1]

private theorem drop_take_eq (l : List E) (n k : Nat) (h : n + k ≤ l.length) :
    (l.drop n).take k = (List.range k).map fun w ↦ l.getD (n + w) 0 := by
  have hl : ((l.drop n).take k).length = ((List.range k).map fun w ↦ l.getD (n + w) 0).length := by
    simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  apply List.ext_getElem hl
  intro i h1 h2
  have hi : n + i < l.length := by
    simp only [List.length_take, List.length_drop] at h1
    omega
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **`keccak_output_claim` after its challenges `zs`** is the `KECCAK` table's claim on its
output (`keccakClaims`): the table's point, the output's weights and value; and the weights of the
input words, through `input_weights`. -/
theorem outputClaimOf_eq (C : Callees T) (layout : LeanVM.Protocol.Verifier.Layout)
    (ev : List (List E × List E)) (h : TableShape layout ev) (zs : List E) :
    outputClaimOf C zs (claimsOf ev) =
      ⟨(ev.getD opKeccak ([], [])).1, (keccakClaimsAt ev zs).1.1, (keccakClaimsAt ev zs).1.2,
        C.inputWeights (keccakClaimsAt ev zs).2.1⟩ := by
  have hlen : (ev.getD opKeccak ([], [])).2.length = 137 := by
    rw [(h.2 opKeccak (by decide)).2, tableWidths_eq]; rfl
  unfold outputClaimOf keccakClaimsAt
  rw [claimsOf_getD, toList_eqTable]
  dsimp only
  rw [
    drop_take_eq _ _ _ (by rw [hlen]; decide)]
  rfl

/-! ## `slot_claims` -/

/-- **A stack claim of the prover where the opening's claim description puts it**: a column claim
on its column's block, at a point of the block's variables; the out-of-domain claim on the whole
stack of `2^μ` words. -/
inductive StackRel (layout : LeanVM.Protocol.Verifier.Layout) (μ : Nat) :
    StackClaim → ClaimDesc → Prop
  | column (c : LeanVM.Protocol.Verifier.ColumnClaim)
      (h : c.point.length = (layout.placement c.column).variableCount) :
      StackRel layout μ ⟨(layout.placement c.column).index, c.point, c.value⟩ (.column layout c)
  | ood (z : List E) (value : E) (h : z.length = μ) : StackRel layout μ ⟨0, z, value⟩ (.ood z value)

/-- What `slot_claims` needs of a claim on column `col` at `point`: a point of the column's
variables, and a column on a slot of `q_keccak` placed at its slot. -/
def ClaimOk (layout : LeanVM.Protocol.Verifier.Layout) (col : Nat) (point : List E) : Prop :=
  point.length = (layout.placement col).variableCount ∧
    ∀ s, keccakSlot col = some s →
      (layout.placement col).index = (layout.placement qkeccak).index + s * 2 ^ point.length

/-- **`slot_claims` puts a claim where `ClaimDesc.column` does.** -/
theorem stackRel_slotClaim (l : Layout T) (layout : LeanVM.Protocol.Verifier.Layout) (μ : Nat)
    (hl : PlacementsAgree l layout) (c : LeanVM.Protocol.Verifier.ColumnClaim)
    (h : ClaimOk layout c.column c.point) :
    StackRel layout μ (slotClaim l (ColumnClaim.ofSpec c)) (.column layout c) := by
  obtain ⟨hlen, hslot⟩ := h
  unfold slotClaim
  simp only [ColumnClaim.ofSpec]
  cases hs : keccakSlot c.column with
  | some s =>
    rw [(keccakColumn_slot_iff c.column s).2 hs,
      window_eq l layout hl (keccakSlot_framework (by decide) : keccakSlot qkeccak = none)]
    simp only [Nat.shiftLeft_eq]
    rw [← hslot s hs]
    exact .column c hlen
  | none =>
    have : ∀ s, keccakColumn c.column ≠ some (.slot s) := fun s h ↦ by
      rw [keccakColumn_slot_iff, hs] at h; cases h
    split
    · rename_i s h; exact absurd h (this s)
    · rw [window_eq l layout hl hs]
      exact .column c hlen

end

end ProverAsm.Model.Orch
