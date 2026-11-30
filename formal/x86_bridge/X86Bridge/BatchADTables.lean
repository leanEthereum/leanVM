module

public import X86Bridge.BatchADGrind

/-!
# `aggregate_deferred_claims`' tables: the x86 model's are `formal/`'s

The three tables the batching builds, each related (`ARel`) to the model's:

* `lowWeights_rel`: the low weights, claim `i`'s `eq` table on its low `10` coordinates scaled by `λ^i`, block after
  block (`ADModel.lowW`, indexed over the sums);
* `rows_rel`: the populated rows dotted with the low challenges' `eq` table, zero elsewhere (`ADModel.rowsV`);
* `weights_rel`: each claim's `eq` table on its high coordinates scaled by its folded low weight, summed
  (`ADModel.weights`).

`batchedClaims_eq`: the claims in `formal/`'s order are the model's, `claimOf I i` the `i`-th.
-/

@[expose] public section

namespace X86Bridge.BatchAD

open LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.FvEntry.Batch (block blockVars bytecodeRows batchedClaims)
open LeanVM.Node (ChildClaims DeferredBytecodeClaim)
open X86.Model (V mulF128)
open X86.Pilot.ADModel (In lowW rowsV weights eqT dotV blk rowsLo rowsHi)

/-- `G_SPILL`'s value (`ADCallees.gS`). -/
local notation "gS" => X86Bridge.Field.gSpill

/-! ## Lists by index -/

theorem range_mul_map {β : Type} (c : Nat) (H : Nat → β) : ∀ n : Nat,
    (List.range (c * n)).map H = (List.range n).flatMap fun i => (List.range c).map fun k => H (c * i + k)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, List.range_add, List.map_append, range_mul_map c H n, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.map_map]
    rfl

theorem getD_lt {α : Type} (L : List α) (d : α) {k : Nat} (h : k < L.length) : L.getD k d = L[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem map_getD {α β : Type} (L : List α) (d : α) (f : α → β) :
    L.map f = (List.range L.length).map fun k => f (L.getD k d) := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_range, getD_lt L d (by simpa using h1)]

theorem zip_range {α β : Type} (f : Nat → α) (g : Nat → β) (n : Nat) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i => (f i, g i) :=
  List.ext_getElem (by simp) fun k h1 h2 => by simp

theorem pairs_range {α : Type} (f : Nat → α) : ∀ n : Nat,
    (List.range n).flatMap (fun i => [f (2 * i), f (2 * i + 1)]) = (List.range (2 * n)).map f
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, pairs_range f n, List.flatMap_singleton,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.append_assoc]
    rfl

theorem foldl_app {α : Type} (F : α → List E) (g : Array E → α → Array E) (hg : ∀ a p, g a p = a ++ (F p).toArray) :
    ∀ (l : List α) (a : Array E), (l.foldl g a).toList = a.toList ++ l.flatMap F
  | [], a => by simp
  | p :: l, a => by
    rw [List.foldl_cons, foldl_app F g hg l, hg, List.flatMap_cons, Array.toList_append, List.toList_toArray,
      List.append_assoc]

/-! ## The claims -/

/-- Claim `i` of the input. -/
def claimOf (I : In) (i : Nat) : DeferredBytecodeClaim := ⟨(I.pt i).map vE, vE (I.val i)⟩

/-- **The batched claims are the input's**, fresh and carried child by child. -/
theorem batchedClaims_eq {I : In} {children : List ChildClaims} (hc : ChildrenAt I children)
    (h2 : I.nc = 2 * I.npi) : batchedClaims children = (List.range I.nc).map (claimOf I) := by
  unfold batchedClaims
  rw [flatMap_index _ children (fun i => [claimOf I (2 * i), claimOf I (2 * i + 1)]) fun i h => ?_, hc.len, h2,
    pairs_range]
  rw [hc.fresh i h, hc.carried i h]
  rfl

/-! ## The low weights -/

/-- **The low weights**: claim `i`'s low `eq` table scaled by `λ^i`, as `lowW` over `1024 nc` sums. -/
theorem lowWeights_rel {I : In} (lam : V) (hlen : I.sums.length = 1024 * I.nc)
    (hpt : ∀ i < I.nc, 10 ≤ (I.pt i).length) (g : Array E → DeferredBytecodeClaim × E → Array E)
    (hg : ∀ a p, g a p = a ++ ((eqKernel (p.1.bytecodePoint.take blockVars)).map (p.2 * ·)).toArray) :
    ARel ((((List.range I.nc).map (claimOf I)).zip
      (powers (vE lam) ((List.range I.nc).map (claimOf I)).length)).foldl g #[]) (lowW gS I lam) := by
  unfold ARel
  rw [foldl_app _ g hg, List.length_map, List.length_range, powers_eq, zip_range, List.flatMap_map]
  unfold lowW
  have he : (#[] : Array E).toList = [] := rfl
  rw [hlen, List.map_map, range_mul_map, he, List.nil_append]
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < I.nc := List.mem_range.1 hi
  have hT : (eqT gS ((I.pt i).take 10)).length = 1024 := by
    rw [eqT_length, List.length_take, Nat.min_eq_left (hpt i hi')]
    rfl
  show ((eqKernel (((I.pt i).map vE).take 10)).map (vE lam ^ i * ·)) = _
  rw [← List.map_take, ← eqT_map, List.map_map, map_getD _ 0, hT]
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < 1024 := List.mem_range.1 hk
  have hd : (1024 * i + k) / blk = i := by unfold blk; omega
  have hm : (1024 * i + k) % blk = k := by unfold blk; omega
  simp only [Function.comp, hd, hm, hi', ↓reduceIte, vE_xor, vE_zero, vE_mul, powF_vE, zero_add]

/-! ## The rows -/

theorem bytecodeRows_eq (s : Nat) : bytecodeRows s = (3 * (s / 2 ^ 14), 16 * (s / 2 ^ 14)) := by
  have h : s / block / 2 ^ busBits = s / 2 ^ 14 := by
    rw [Nat.div_div_eq_div_mul]
    rfl
  show (3 * (s / block / 2 ^ busBits), 16 * (s / block / 2 ^ busBits)) = _
  rw [h]

/-- `formal/`'s row loop. -/
theorem rowFold_eq (table : Array K) (lowEq : Array E) (r : Nat) :
    (Array.range block).foldl (fun acc low => acc + ofK (table.getD (r * block + low) 0) * lowEq.getD low 0) 0 =
      ((List.range 1024).map fun j => lowEq.getD j 0 * ofK (table.getD (r * 1024 + j) 0)).sum :=
  X86Bridge.Batch.foldl_range_eq (fun j => table.getD (r * block + j) 0) (fun j => lowEq.getD j 0) block

/-- **The rows**: a populated row's dot product with the low challenges' `eq` table, zero elsewhere. -/
theorem rows_rel {I : In} {table : Array K} (hs : table.size = I.nW)
    (htw : ∀ j < I.nW, table.getD j 0 = BF64.ofBitVec (I.tw j)) {lowEq : Array E} {L : List V} (hl : ARel lowEq L)
    (F : Nat → E) (hF : ∀ r, F r = if 3 * (table.size / 2 ^ 14) ≤ r ∧ r < 16 * (table.size / 2 ^ 14) then
      (Array.range block).foldl (fun acc low => acc + ofK (table.getD (r * block + low) 0) * lowEq.getD low 0) 0
      else 0) :
    ARel ((Array.range (table.size / block)).map F) (rowsV I L) := by
  unfold ARel rowsV
  rw [Array.toList_map, Array.toList_range, List.map_map, hs]
  refine List.map_congr_left fun r hr => ?_
  have hr' : r < I.nW / 1024 := List.mem_range.1 hr
  simp only [Function.comp, hF]
  by_cases hc : rowsLo I ≤ r ∧ r < rowsHi I
  · have hc' : 3 * (table.size / 2 ^ 14) ≤ r ∧ r < 16 * (table.size / 2 ^ 14) := by rw [hs]; exact hc
    rw [ite_eq_left hc', ite_eq_left hc, rowFold_eq, dotV_vE]
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have hj' : j < 1024 := List.mem_range.1 hj
    rw [hl.getD, htw _ (by omega), show r * 1024 + j = blk * r + j by unfold blk; ring]
  · have hc' : ¬(3 * (table.size / 2 ^ 14) ≤ r ∧ r < 16 * (table.size / 2 ^ 14)) := by rw [hs]; exact hc
    rw [ite_eq_right hc', ite_eq_right hc, vE_zero]

/-! ## The weights -/

/-- **The weights**: each claim's high `eq` table scaled by its folded low weight, summed. -/
theorem weights_rel {I : In} {vars : Nat} (hpow : I.nW = 2 ^ vars) (hv : 10 ≤ vars)
    (hpt : ∀ i < I.nc, (I.pt i).length = vars) {lw : Array E} {LW : List V} (hl : ARel lw LW)
    (hlen : LW.length = I.nc) (g : Array E → DeferredBytecodeClaim × E → Array E)
    (hg : ∀ a p, g a p = (a.zip (eqKernel (p.1.bytecodePoint.drop blockVars)).toArray).map fun q => q.1 + p.2 * q.2) :
    ARel ((((List.range I.nc).map (claimOf I)).zip lw.toList).foldl g (Array.replicate (I.nW / block) 0))
      (weights gS I LW) := by
  have hN : I.nW / 1024 = 2 ^ (vars - 10) := by
    obtain ⟨d, rfl⟩ : ∃ d, vars = d + 10 := ⟨vars - 10, by omega⟩
    rw [hpow, Nat.add_sub_cancel, pow_add]
    exact Nat.mul_div_cancel _ (by decide)
  have hz : ((List.range I.nc).map (claimOf I)).zip lw.toList =
      (List.range I.nc).map fun i => (claimOf I i, vE (LW.getD i 0)) := by
    rw [hl, map_getD LW 0 vE, hlen, zip_range]
  rw [hz, List.foldl_map]
  unfold weights
  suffices h : ∀ (l : List Nat) (a : Array E) (W : List V), ARel a W → W.length = I.nW / 1024 → (∀ i ∈ l, i < I.nc) →
      ARel (l.foldl (fun x y => g x (claimOf I y, vE (LW.getD y 0))) a)
        (l.foldl (fun w i => (List.range w.length).map fun r =>
          w.getD r 0 ^^^ mulF128 gS (LW.getD i 0) ((eqT gS ((I.pt i).drop 10)).getD r 0)) W) by
    refine h _ _ _ ?_ (by simp [blk]) fun i hi => List.mem_range.1 hi
    unfold ARel
    rw [Array.toList_replicate, List.map_replicate, vE_zero]
    rfl
  intro l
  induction l with
  | nil => exact fun a W ha _ _ => ha
  | cons i l ih =>
    intro a W ha hW hi
    have hi' : i < I.nc := hi i (List.mem_cons_self ..)
    have hT : (eqT gS ((I.pt i).drop 10)).length = I.nW / 1024 := by
      rw [eqT_length, List.length_drop, hpt i hi', hN]
    rw [List.foldl_cons, List.foldl_cons]
    refine ih _ _ ?_ (by rw [List.length_map, List.length_range, hW]) fun j hj => hi j (List.mem_cons_of_mem _ hj)
    unfold ARel
    rw [hg, Array.toList_map, Array.toList_zip, ha]
    simp only [claimOf, show blockVars = 10 from rfl]
    rw [← List.map_drop, ← eqT_map, List.map_map]
    refine List.ext_getElem (by simp [hW, hT]) fun k h1 h2 => ?_
    have hkW : k < W.length := by simp [hW] at h2; omega
    have hkT : k < (eqT gS ((I.pt i).drop 10)).length := by rw [hT, ← hW]; exact hkW
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, Function.comp, vE_xor, vE_mul]
    rw [getD_lt W 0 hkW, getD_lt _ 0 hkT]

end X86Bridge.BatchAD

end
