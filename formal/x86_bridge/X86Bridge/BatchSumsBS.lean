module

public import X86Bridge.BatchSumsLoop
public import X86Bridge.BatchADTables
public import X86.Pilot.BSModel

/-!
# `bytecode_sums`: the x86 contract's Post is `formal/`'s `bytecodeSums`

`BS.Post` leaves a vector of 1024 elements, element `t`'s words `BS.res m t`. Read as `E` (`ARel`), it is
`formal/`'s `bytecodeSums table point` (`bytecodeSums_post`), the table and the point the words at the entry (`InBS`):

* the all-zero point (`allZero_iff`): the first row, each word through `ofK`;
* otherwise: `fold_reduce`'s blocks cover the weights' range in order (`sum_blocks`), each limb's XOR of carry-less
  products reduced is the sum in `K` of its products (`Batch.kOf_xs`, `red64_xor`), so element `t` is
  `Σ_{i < 13 ps} eqKernel(point[10..])[3 ps + i] · ofK(table[1024 (3 ps + i) + t])` (`res_nz`), `formal/`'s sum over
  the rows `[3 ps, 16 ps)` (`bytecodeSums_getD`).
-/

@[expose] public section

namespace X86Bridge.BatchSums

open LeanVM.Parameters LeanVM.Protocol.Verifier X86
open LeanVM.FvEntry.Batch (block blockVars bytecodeRows bytecodeSums)
open X86.Pilot.EqTableSerial (El eqT)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.BS
open X86Bridge.BatchAD (vE ARel)

/-! ## Sums of blocks -/

/-- Blocks `[L b, L (b + 1))` of a monotone `L` from `0` cover `[0, L B)`. -/
theorem sum_blocks (f : Nat → K) (L : Nat → Nat) (hL : ∀ b, L b ≤ L (b + 1)) (h0 : L 0 = 0) : ∀ B : Nat,
    ((List.range B).map fun b => ((List.range (L (b + 1) - L b)).map fun k => f (L b + k)).sum).sum =
      ((List.range (L B)).map f).sum
  | 0 => by rw [h0]; rfl
  | B + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_blocks f L hL h0 B, List.map_singleton,
      List.sum_singleton, Batch.sum_split, Nat.add_sub_cancel' (hL B)]

/-- An XOR of words, reduced limb by limb, is the sum of the reductions. -/
theorem kOf_red_xs (f g : Nat → BitVec 64) : ∀ n : Nat,
    BF64.ofBitVec (red64 (X86.Pilot.NC15Model.xs n f) (X86.Pilot.NC15Model.xs n g)) =
      ((List.range n).map fun b => BF64.ofBitVec (red64 (f b) (g b))).sum
  | 0 => by
    rw [X86.Pilot.NC15Model.xs, X86.Pilot.NC15Model.xs, Batch.red64_zero]
    rfl
  | n + 1 => by
    rw [X86.Pilot.NC15Model.xs, X86.Pilot.NC15Model.xs, Batch.red64_xor, Batch.kOf_xor, kOf_red_xs f g n,
      List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

section
variable {hHost : XHost}

/-- Limb `h` of block `b`'s slot `t`, reduced: the sum in `K` of the block's limb-`h` products. -/
theorem slotB_limb (m : MachineData) (b t h : Nat) :
    BF64.ofBitVec (red64 (slotB m b t (2 * h)) (slotB m b t (2 * h + 1))) =
      ((List.range (loB m (b + 1) - loB m b)).map fun k =>
        BF64.ofBitVec (wt m (loB m b + k) h) * BF64.ofBitVec (row m (loB m b + k) t)).sum := by
  have e0 : (fun k => termB m (loB m b + k) t (2 * h)) = fun k =>
      (BitVec.clmul (wt m (loB m b + k) h) (row m (loB m b + k) t)).extractLsb' 0 64 :=
    funext fun k => by rw [termB, show 2 * h / 2 = h by omega, show 64 * (2 * h % 2) = 0 by omega]
  have e1 : (fun k => termB m (loB m b + k) t (2 * h + 1)) = fun k =>
      (BitVec.clmul (wt m (loB m b + k) h) (row m (loB m b + k) t)).extractLsb' 64 64 :=
    funext fun k => by rw [termB, show (2 * h + 1) / 2 = h by omega, show 64 * ((2 * h + 1) % 2) = 64 by omega]
  rw [slotB, slotB, e0, e1]
  exact Batch.kOf_xs (fun k => wt m (loB m b + k) h) (fun k => row m (loB m b + k) t) _

/-- **Limb `h` of element `t`**, a nonzero point: the sum in `K` over the weights of the limb's products. -/
theorem sumW_limb (m : MachineData) (hnz : NZ m) (t h : Nat) :
    BF64.ofBitVec (sumW m t h) =
      ((List.range (nW m)).map fun i => BF64.ofBitVec (wt m i h) * BF64.ofBitVec (row m i t)).sum := by
  have hB : 0 < nB m := by
    have := hnz.ps0
    unfold nB nW
    omega
  have hmono : ∀ b, loB m b ≤ loB m (b + 1) := fun b =>
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ b))
  have hlast : loB m (nB m) = nW m := Nat.mul_div_cancel _ hB
  rw [sumW, accB, accB, kOf_red_xs]
  simp only [slotB_limb]
  rw [sum_blocks (fun i => BF64.ofBitVec (wt m i h) * BF64.ofBitVec (row m i t)) (loB m) hmono
    (by unfold loB; rw [Nat.mul_zero, Nat.zero_div]) (nB m), hlast]

/-- Weight `i` as `E`: entry `3 ps + i` of `eq_table_serial(point[10..])`. -/
theorem wt_elE (m : MachineData) (i : Nat) :
    Hash.eOf (wt m i 0) (wt m i 1) = elE (eqT (rhi m) (nv m) (3 * ps m + i)) := by
  unfold wt elE
  rw [ite_eq_left rfl, ite_eq_right (by decide)]

/-- **Element `t`**, a nonzero point: `Σ_i w_i · ofK(row_i[t])` in `E`. -/
theorem res_nz (m : MachineData) (hz : ¬AllZero m) (hnz : NZ m) (t : Nat) :
    Hash.eOf (res m t 0) (res m t 1) =
      ((List.range (nW m)).map fun i =>
        elE (eqT (rhi m) (nv m) (3 * ps m + i)) * ofK (BF64.ofBitVec (row m i t))).sum := by
  rw [res, res, ite_eq_right hz, ite_eq_right hz, Hash.eOf, sumW_limb m hnz, sumW_limb m hnz, Batch.ofLimbs_sum]
  exact congrArg List.sum (List.map_congr_left fun i _ => by rw [← wt_elE]; rfl)

/-! ## The inputs -/

/-- What the caller holds: `table` the words at `tP m`, `point` the coordinates at `pP m`. -/
structure InBS (m : MachineData) (table : Array K) (point : List E) : Prop where
  size : table.size = tN m
  tw : ∀ j < tN m, table.getD j 0 = BF64.ofBitVec (tw m j)
  pt : point = (List.range (pN m)).map fun i => Hash.eOf (pw m i 0) (pw m i 1)

theorem eOf_eq_zero {a b : BitVec 64} : Hash.eOf a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := X86Bridge.Field.ofLimbs_eq_zero h
    exact ⟨congrArg (fun k : K => k.toBitVec) h0, congrArg (fun k : K => k.toBitVec) h1⟩
  · rintro ⟨rfl, rfl⟩
    exact X86Bridge.Field.ofLimbs_zero

/-- **The all-zero point** is `formal/`'s. -/
theorem allZero_iff {m : MachineData} {table : Array K} {point : List E} (hin : InBS m table point) :
    point.all (· = 0) = true ↔ AllZero m := by
  rw [hin.pt, List.all_eq_true]
  simp only [List.mem_map, List.mem_range, decide_eq_true_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eOf_eq_zero]
  rfl

/-- `point[10..]`'s coordinates. -/
theorem drop_ten {m : MachineData} {table : Array K} {point : List E} (hin : InBS m table point) :
    point.drop blockVars = (List.range (nv m)).map fun k => elE (rhi m k) := by
  rw [hin.pt]
  refine List.ext_getElem (by simp [nv, blockVars]) fun k h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_map, List.getElem_range, elE, rhi, blockVars]

/-! ## The result -/

theorem rows_eq {m : MachineData} {table : Array K} (hs : table.size = tN m) :
    bytecodeRows table.size = (3 * ps m, 16 * ps m) := by
  rw [bytecodeRows, hs, ps, Nat.div_div_eq_div_mul]
  rfl

/-- **Element `t` of the result** is `formal/`'s entry `t` of `bytecodeSums table point`. -/
theorem res_getD {m : MachineData} {table : Array K} {point : List E} (hin : InBS m table point)
    (hbig : 1024 ≤ tN m) (hnz : ¬AllZero m → NZ m) {t : Nat} (ht : t < 1024) :
    (bytecodeSums table point).getD t 0 = Hash.eOf (res m t 0) (res m t 1) := by
  by_cases hz : AllZero m
  · rw [bytecodeSums_zero table point ((allZero_iff hin).mpr hz), res, res, ite_eq_left hz, ite_eq_left hz,
      ite_eq_left rfl, ite_eq_right (by decide), Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_extract, ite_eq_left (by rw [hin.size, Nat.sub_zero, Nat.lt_min]; exact ⟨ht, by omega⟩)]
    have e := hin.tw t (by omega)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hin.size]; omega)] at e
    rw [Nat.zero_add, Array.getElem?_eq_getElem (by rw [hin.size]; omega), Option.map_some, Option.getD_some]
    rw [Option.getD_some] at e
    rw [e, ofK_eq_ofLimbs]
    rfl
  · have nz := hnz hz
    rw [bytecodeSums_getD table point (fun h => hz ((allZero_iff hin).mp h)) ht, res_nz m hz nz, rows_eq hin.size,
      show 16 * ps m - 3 * ps m = nW m by unfold nW; omega, List.range'_eq_map_range, List.map_map, drop_ten hin]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    have hps : 2 ^ 14 * ps m ≤ tN m := by unfold ps; exact Nat.mul_div_le _ _
    have hcov := nz.cov
    unfold nW at hi'
    simp only [Function.comp]
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
      eqT_getD _ _ (by omega), hin.tw _ (by unfold block blockVars; nlinarith), row]
    unfold block blockVars
    rw [show (3 * ps m + i) * 2 ^ 10 + t = 1024 * (3 * ps m + i) + t by omega]

variable {hA : AllocModel}

/-- **`bytecode_sums(table, point)`'s output block holds `formal/`'s `bytecodeSums table point`**: its 1024 elements,
read as `E`. -/
theorem bytecodeSums_post {D : Nat} {m m' : MachineData} {table : Array K} {point : List E} (hpre : Pre D m)
    (hin : InBS m table point) (h : Post D m m') :
    ARel (bytecodeSums table point) (X86.Pilot.ADCallees.elV m'.dmem (blk m m') 1024) := by
  obtain ⟨-, -, -, -, -, -, hw, -⟩ := h
  unfold ARel X86.Pilot.ADCallees.elV
  rw [toList_getD _ (bytecodeSums_size table point (by rw [hin.size]; exact hpre.big)), List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have w0 := hw t ht' 0 (by decide)
  have w1 := hw t ht' 1 (by decide)
  rw [Nat.mul_zero, Nat.add_zero] at w0
  rw [Nat.mul_one, BitVec.ofNat_add, ← BitVec.add_assoc] at w1
  simp only [Function.comp, BatchSums.vE_word128, w0, w1]
  exact res_getD hin hpre.big hpre.nz ht'

/-- **`bytecode_sums`' output vector** (`out`) holds `bytecodeSums table point`. -/
theorem bytecodeSums_vec {D : Nat} {m m' : MachineData} {table : Array K} {point : List E} (hpre : Pre D m)
    (hin : InBS m table point) (h : Post D m m') :
    ARel (bytecodeSums table point) (X86.Pilot.ADCallees.vecV m'.dmem (outOf m)) := by
  have hl : X86.Pilot.PushKit.lenAt m'.dmem (outOf m) = 1024 := by
    unfold X86.Pilot.PushKit.lenAt
    rw [h.2.1]
    rfl
  unfold X86.Pilot.ADCallees.vecV
  rw [hl]
  exact bytecodeSums_post hpre hin h

end

end X86Bridge.BatchSums

end
