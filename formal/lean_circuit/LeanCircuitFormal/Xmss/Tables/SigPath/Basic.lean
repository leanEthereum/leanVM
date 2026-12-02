module

public import LeanCircuitFormal.Xmss.Tables.Chains.Lemmas

/-!
# Helpers for `xmss sig` and `xmss path`

Rewrite rules for the arrays their builders index, and the values of their structure columns on a
row (on top of `Xmss/Tables/Chains/Lemmas`).
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss.SigPath

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common

/-! ## The builder's loops -/

theorem range'_two : List.range' 0 2 = [0, 1] := rfl

/-! ## Arrays of columns -/

theorem getElem!_map_range {α : Type} [Inhabited α] (f : Nat → α) {i n : Nat} (h : i < n) :
    ((Array.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa using h), Array.getElem_map, Array.getElem_range]

theorem pair_getElem!_zero {α : Type} [Inhabited α] (a b : α) : #[a, b][0]! = a := rfl

theorem pair_getElem!_one {α : Type} [Inhabited α] (a b : α) : #[a, b][1]! = b := rfl

theorem extract_map_range {α : Type} (f : Nat → α) {a b n : Nat} (h : b ≤ n) :
    ((Array.range n).map f).extract a b = (Array.range (b - a)).map fun i ↦ f (a + i) := by
  ext i hi1 hi2
  · simp only [Array.size_extract, Array.size_map, Array.size_range]
    omega
  · simp only [Array.getElem_extract, Array.getElem_map, Array.getElem_range]

/-! ## Structure columns on a row -/

/-- A row holds, in a column of the builder's columns, that column's structure values. -/
theorem rowOk_col {tbl : Table} {z : Nat} {r : Row} (hr : RowOk tbl z r) {cols : Array Column}
    (hp : cols.toList <+: tbl.columns.toList) {i : Nat} {s : Ir.Structure}
    (hi : (cols.toList[i]?).map Column.kind = some (.structure s)) : r i = structureEval s z := by
  obtain ⟨c, hc, hk⟩ := Option.map_eq_some_iff.mp hi
  have hlt : i < tbl.columns.size := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    have := hp.length_le
    simp only [Array.length_toList] at *
    omega
  refine hr.structureCols i hlt s ?_
  obtain ⟨t, ht⟩ := hp
  have h2 : tbl.columns.toList[i]? = some c := by
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at h2
  rw [h2, hk]

/-- `g^(b + s z)` on the rows `z < 2^bits`, when the exponents stay below the group's order. -/
theorem structureEval_rowIds {base stride : UInt64} {b s bits z : Nat} (hb : base.toNat = b)
    (hs : stride.toNat = s) (hlt : b + s * 2 ^ bits < 2 ^ 64 - 1) (hz : z < 2 ^ bits) :
    structureEval (rowIds base stride bits) z = gp (b + s * z) := by
  have hz' : s * z ≤ s * 2 ^ bits := Nat.mul_le_mul_left s hz.le
  rw [rowIds, structureEval_gpowIndex (by rw [hs]; omega) hz, hb, hs, Nat.mod_eq_of_lt (by omega)]

/-- Step `k` of `highSteps 4 stride 9`, read on row `z`, is `stride` times bit `k - 4` of
`z / 16`, scaled by `2^(k - 4)`. -/
theorem highStep_eval {stride : UInt64} {c z k : Nat} (hs : stride.toNat = c) (hc : c ≤ 8)
    (hk : k < 9) :
    (if z.testBit k then ((highSteps 4 stride 9)[k]!).toNat else 0) =
      if k < 4 then 0 else c * if (z / 2 ^ 4).testBit (k - 4) then 2 ^ (k - 4) else 0 := by
  rw [highSteps, getElem!_map_range _ hk]
  by_cases h4 : k < 4
  · simp [h4]
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    simp only [h4, ↓reduceIte]
    split
    · have hpow : c * 2 ^ (k - 4) < 2 ^ 64 := by
        have : 2 ^ (k - 4) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : c * 2 ^ (k - 4) ≤ 8 * 2 ^ 4 := Nat.mul_le_mul hc this
        omega
      have hsh : (k - 4).toUInt64.toNat = k - 4 := by
        simp only [Nat.toUInt64, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_shiftLeft, hsh, hs, Nat.mod_eq_of_lt (by omega : k - 4 < 64),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
    · simp

/-- `g^(b + c (z / 16))` on the rows `z < 512`: the bits above the low four step by `c`. -/
theorem structureEval_highSteps {base stride : UInt64} {b c z : Nat} (hb : base.toNat = b)
    (hs : stride.toNat = c) (hc : c ≤ 8) (hz : z < 512) (hlt : b + c * 32 < 2 ^ 64 - 1) :
    structureEval (Structure.gpowAffine base (highSteps 4 stride 9)) z = gp (b + c * (z / 16)) := by
  have hsize : (highSteps 4 stride 9).size = 9 := by simp [highSteps]
  rw [structureEval_gpowAffine, hsize, List.map_congr_left fun k hk ↦
    highStep_eval hs hc (z := z) (List.mem_range.mp hk), show 9 = 4 + 5 from rfl, List.range_add,
    List.map_append, List.sum_append, List.map_map]
  have h0 : ((List.range 4).map fun k ↦
      if k < 4 then 0 else c * if (z / 2 ^ 4).testBit (k - 4) then 2 ^ (k - 4) else 0).sum = 0 :=
    List.sum_eq_zero fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      simp [List.mem_range.mp hk]
  have h1 : ((List.range 5).map ((fun k ↦
      if k < 4 then 0 else c * if (z / 2 ^ 4).testBit (k - 4) then 2 ^ (k - 4) else 0) ∘
        (4 + ·))).sum = c * ((List.range 5).map fun k ↦
          if (z / 2 ^ 4).testBit k then 2 ^ k else 0).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
    simp
  have hq : z / 2 ^ 4 < 2 ^ 5 := by omega
  have hcq : c * (z / 2 ^ 4) ≤ c * 32 := Nat.mul_le_mul_left c (by omega)
  rw [h0, h1, Chains.sum_testBit', Nat.mod_eq_of_lt hq, hb, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega)]
  rfl

end LeanCircuitFormal.Xmss.SigPath

end
