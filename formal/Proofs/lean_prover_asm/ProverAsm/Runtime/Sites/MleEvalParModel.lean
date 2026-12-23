module

public import ProverAsm.Runtime.Sites.MleEvalParSite
public import ProverAsm.Runtime.Sites.FillEqTableModel
public import ProverAsm.Mle.Eval

/-!
# `mle_eval_par`'s dispatch against its model

The dispatch's postcondition (`MlePost`, `mle_site_empty`) gives the slots' combine as the XOR of
the rows' values `ev d i`. Here `ev` is what the row evaluation (`mle_eval_par::{closure#0}`)
computes from memory (`mleEv`): `high[i]` (an `F192`, three words at `hp + 24·i`) times
`dot_base(low, row i).reduce()`, `low` the `W8` `Weights8` at `wp` (`weightsAt`, three arrays of
eight words each, `192` bytes apart) and row `i` the `2^lv = 8·W8` words of the table from
`tp + 8·(i·2^lv)` in chunks of eight (`rowChunks`), the products the field library's
(`FieldE.mul`, `FieldE.dotBaseYmm`). It reads only `high`, `low` and the table (`mleEv_local`).

With the tables holding the model's `high` (`eqTableM` of the point's last coordinates), `low`
(`packedEq` of its first `lv`) and the table's `F64`s, the XOR of the rows' values stores the
model's `mle_eval_par` (`mle_fold_model`), which is the multilinear extension `mleK` of the table,
padded with zeros, at the point (`mle_fold_mleK`); so does the slots' combine after the dispatch
(`mle_site_model`, `mle_site_mleK`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Mle LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-! ## The row evaluation from memory -/

/-- The 64-bit word in the 8 bytes from `a`. -/
def word64 (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d a 8)

/-- The `W8` `Weights8` from `wp`: weight block `c` at `wp + 192·c`, its arrays `lo`, `hi` and `c2`
of eight words at offsets `0`, `64` and `128`. -/
def weightsAt (d : DataMem) (wp : BitVec 64) (W8 : Nat) : List FieldE.Weights8 :=
  (List.range W8).map fun c ↦
    ⟨fun q ↦ word64 d (wp + BitVec.ofNat 64 (192 * c + 8 * q.val)),
      fun q ↦ word64 d (wp + BitVec.ofNat 64 (192 * c + 64 + 8 * q.val)),
      fun q ↦ word64 d (wp + BitVec.ofNat 64 (192 * c + 128 + 8 * q.val))⟩

/-- Row `i` of the table in chunks of eight words: chunk `c` is words `i·2^lv + 8·c` to
`i·2^lv + 8·c + 7`. -/
def rowChunks (y : MleLayout) (d : DataMem) (i : Nat) : List (Fin 8 → BitVec 64) :=
  (List.range y.W8).map fun c q ↦
    word64 d (y.tp + BitVec.ofNat 64 (8 * (i * 2 ^ y.lv + 8 * c + q.val)))

/-- Row `i`'s value: `high[i] · dot_base(low, row i).reduce()`, as a 192-bit word. -/
def mleEv (y : MleLayout) (d : DataMem) (i : Nat) : BitVec 192 :=
  F192.toBV (FieldE.mul (F192.ofBV (word192 d (y.hp + BitVec.ofNat 64 (24 * i))))
    (FieldE.dotBaseYmm (weightsAt d y.wp y.W8) (rowChunks y d i)).reduce)

/-- A byte `j` past offset `off` of a region that does not wrap around lies in it. -/
theorem inRange_off {a : BitVec 64} {len off j : Nat} (ha : a.toNat + len ≤ 2 ^ 64)
    (h : off + j < len) : InRange a len (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  simp only [InRange]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h

theorem word64_congr {d d' : DataMem} {a : BitVec 64} {len off : Nat}
    (ha : a.toNat + len ≤ 2 ^ 64) (h : off + 8 ≤ len)
    (hd : ∀ q, InRange a len q → d.get? q = d'.get? q) :
    word64 d (a + BitVec.ofNat 64 off) = word64 d' (a + BitVec.ofNat 64 off) := by
  rw [word64, word64, wordOf_congr fun j hj ↦ hd _ (inRange_off ha (by omega))]

/-- Row `i`'s words lie in the table. -/
theorem row_lt {y : MleLayout} (hok : MleOk y) {i c q : Nat} (hi : i < y.rows) (hc : c < y.W8)
    (hq : q < 8) : i * 2 ^ y.lv + 8 * c + q < y.tl := by
  have hP : 0 < 2 ^ y.lv := Nat.two_pow_pos _
  have h1 : (i + 1) * 2 ^ y.lv ≤ y.tl := (Nat.le_div_iff_mul_le hP).mp hi
  rw [Nat.succ_mul] at h1
  have := hok.lv_eq
  omega

/-- **Row `i`'s value reads only `high`, `low` and the table.** -/
theorem mleEv_local {y : MleLayout} (hok : MleOk y) : EvLocal y (mleEv y) := by
  intro d d' hd i hi
  have hiH : i < y.H := lt_of_lt_of_le hi hok.rows_le
  have hw : weightsAt d y.wp y.W8 = weightsAt d' y.wp y.W8 := by
    refine List.map_congr_left fun c hc ↦ ?_
    rw [List.mem_range] at hc
    have hr : ∀ off, off + 8 ≤ 192 * y.W8 →
        word64 d (y.wp + BitVec.ofNat 64 off) = word64 d' (y.wp + BitVec.ofNat 64 off) :=
      fun off h ↦ word64_congr hok.wp_lt h fun q hq ↦ hd q (.inr (.inl hq))
    congr 1 <;> funext q <;> exact hr _ (by have := q.isLt; omega)
  have hk : rowChunks y d i = rowChunks y d' i := by
    refine List.map_congr_left fun c hc ↦ funext fun q ↦ ?_
    rw [List.mem_range] at hc
    have := row_lt hok hi hc q.isLt
    exact word64_congr hok.tp_lt (by omega) fun p hp ↦ hd p (.inr (.inr hp))
  have hh : word192 d (y.hp + BitVec.ofNat 64 (24 * i)) =
      word192 d' (y.hp + BitVec.ofNat 64 (24 * i)) := by
    rw [word192, word192, wordOf_congr fun j hj ↦ hd _ (.inl (inRange_off hok.hp_lt (by omega)))]
  rw [mleEv, mleEv, hw, hk, hh]

/-! ## Stored elements -/

theorem F192.ofBV_xor (a b : BitVec 192) :
    F192.ofBV (a ^^^ b) = (F192.ofBV a).add (F192.ofBV b) := by
  simp only [F192.ofBV, FieldE.F192.add, BitVec.extractLsb'_xor]

theorem decE_xor (a b : BitVec 192) : decE (a ^^^ b) = decE a + decE b := by
  rw [decE, F192.ofBV_xor, FieldE.toE_add]
  rfl

theorem decE_zero : decE 0 = 0 := by
  rw [← encE_zero_eq, decE_encE]
where
  encE_zero_eq : encE 0 = 0 := by
    rw [E.zero_def]
    rfl

/-- The XOR of stored elements stores their sum. -/
theorem decE_foldl_xor (v : Nat → BitVec 192) (l : List Nat) (a : BitVec 192) :
    decE (l.foldl (fun acc i ↦ acc ^^^ v i) a) =
      l.foldl (fun acc i ↦ acc + decE (v i)) (decE a) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, ih, decE_xor]

/-! ## The model -/

/-- **The rows' values fold to the model's value**: with `high` the model's `eq` table of the point's
coordinates past `lv` (as stored elements), `low` its packed `eq` table of the first `lv`, and the
table's words its `F64`s, the XOR of every row's value (`mleEv`, read from `d`) stores
`mle_eval_par`'s model on a table above the serial threshold; so does any value `v` equal to it. -/
theorem mle_fold_model {threads : Nat} {table : Array K} {point : List E} {y : MleLayout}
    {d : DataMem} {v : BitVec 192} (hok : MleOk y)
    (hv : v = fold (fun a b ↦ a ^^^ b) 0 ((List.range y.rows).map (mleEv y d)))
    (hsmall : ¬ (table.size = 2 ^ point.length ∧ table.size < parThreshold))
    (hz : table.size ≠ 0) (hlv : y.lv = min point.length mleLowVars) (htl : y.tl = table.size)
    (hhigh : ∀ k < y.H, word192 d (y.hp + BitVec.ofNat 64 (24 * k)) =
      encE ((eqTableM threads (point.drop y.lv)).getD k 0))
    (hlow : weightsAt d y.wp y.W8 = packedEq threads (point.take y.lv))
    (htable : ∀ k < y.tl, word64 d (y.tp + BitVec.ofNat 64 (8 * k)) =
      (table.getD k 0).lane.toBitVec) :
    decE v = mleEvalPar threads table point := by
  rw [hv, mleEvalPar, ite_eq_right hsmall, ite_eq_right hz]
  simp only [mapReduce, forRange, ← hlv, ← htl]
  rw [fold, List.foldl_map, decE_foldl_xor _ _ 0, decE_zero]
  refine List.foldl_ext _ _ _ fun acc i hi ↦ ?_
  rw [List.mem_range] at hi
  congr 1
  have hlen : (packedEq threads (point.take y.lv)).length = y.W8 := by
    rw [← hlow, weightsAt, List.length_map, List.length_range]
  have hrow : rowChunks y d i = (List.range y.W8).map fun c q ↦
      (table.getD (i * 2 ^ y.lv + (8 * c + q.val)) 0).lane.toBitVec := by
    refine List.map_congr_left fun c hc ↦ funext fun q ↦ ?_
    rw [List.mem_range] at hc
    rw [htable _ (row_lt hok hi hc q.isLt), Nat.add_assoc]
  rw [mleEv, decE, F192.ofBV_toBV, FieldE.toE_mul, hhigh _ (lt_of_lt_of_le hi hok.rows_le),
    toE_ofBV_encE, mulE_eq, dotBase, hlow, hlen, hrow]

/-- **The rows' values fold to the multilinear extension** of the table, padded with zeros to
`2^|point|` entries, at the point, when the table's rows are whole (`mleEvalPar_eq`). -/
theorem mle_fold_mleK {threads : Nat} {table : Array K} {point : List E} {y : MleLayout}
    {d : DataMem} {v : BitVec 192} (hok : MleOk y)
    (hv : v = fold (fun a b ↦ a ^^^ b) 0 ((List.range y.rows).map (mleEv y d)))
    (hsmall : ¬ (table.size = 2 ^ point.length ∧ table.size < parThreshold))
    (hz : table.size ≠ 0) (hlv : y.lv = min point.length mleLowVars) (htl : y.tl = table.size)
    (hle : table.size ≤ 2 ^ point.length) (hdiv : 2 ^ y.lv ∣ table.size)
    (hhigh : ∀ k < y.H, word192 d (y.hp + BitVec.ofNat 64 (24 * k)) =
      encE ((eqTableM threads (point.drop y.lv)).getD k 0))
    (hlow : weightsAt d y.wp y.W8 = packedEq threads (point.take y.lv))
    (htable : ∀ k < y.tl, word64 d (y.tp + BitVec.ofNat 64 (8 * k)) =
      (table.getD k 0).lane.toBitVec) :
    decE v = mleK (padTable table point.length) point := by
  rw [mle_fold_model hok hv hsmall hz hlv htl hhigh hlow htable,
    mleEvalPar_eq _ _ _ hle (.inr (.inr (hlv ▸ hdiv)))]

/-- **The slots combine to the model's value** after the dispatch, from empty slots
(`mle_fold_model`). -/
theorem mle_site_model {threads : Nat} {table : Array K} {point : List E} {y : MleLayout}
    {S : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hok : MleOk y) (h : MlePost (mleEv y) y S σ lines m m')
    (hf : ∀ p, y.Slots p → ¬ DrainFrame S σ y.T lines m p)
    (hempty : ∀ w < y.T, wordOf m.dmem (y.slot w) 8 % 2 = 0)
    (hsmall : ¬ (table.size = 2 ^ point.length ∧ table.size < parThreshold))
    (hz : table.size ≠ 0) (hlv : y.lv = min point.length mleLowVars) (htl : y.tl = table.size)
    (hhigh : ∀ k < y.H, word192 m.dmem (y.hp + BitVec.ofNat 64 (24 * k)) =
      encE ((eqTableM threads (point.drop y.lv)).getD k 0))
    (hlow : weightsAt m.dmem y.wp y.W8 = packedEq threads (point.take y.lv))
    (htable : ∀ k < y.tl, word64 m.dmem (y.tp + BitVec.ofNat 64 (8 * k)) =
      (table.getD k 0).lane.toBitVec) :
    decE (combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y m'.dmem)) =
      mleEvalPar threads table point :=
  mle_fold_model hok (mle_site_empty h hf hempty) hsmall hz hlv htl hhigh hlow htable

/-- **The slots combine to the multilinear extension** of the table, padded with zeros to
`2^|point|` entries, at the point, when the table's rows are whole (`mle_fold_mleK`). -/
theorem mle_site_mleK {threads : Nat} {table : Array K} {point : List E} {y : MleLayout}
    {S : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hok : MleOk y) (h : MlePost (mleEv y) y S σ lines m m')
    (hf : ∀ p, y.Slots p → ¬ DrainFrame S σ y.T lines m p)
    (hempty : ∀ w < y.T, wordOf m.dmem (y.slot w) 8 % 2 = 0)
    (hsmall : ¬ (table.size = 2 ^ point.length ∧ table.size < parThreshold))
    (hz : table.size ≠ 0) (hlv : y.lv = min point.length mleLowVars) (htl : y.tl = table.size)
    (hle : table.size ≤ 2 ^ point.length) (hdiv : 2 ^ y.lv ∣ table.size)
    (hhigh : ∀ k < y.H, word192 m.dmem (y.hp + BitVec.ofNat 64 (24 * k)) =
      encE ((eqTableM threads (point.drop y.lv)).getD k 0))
    (hlow : weightsAt m.dmem y.wp y.W8 = packedEq threads (point.take y.lv))
    (htable : ∀ k < y.tl, word64 m.dmem (y.tp + BitVec.ofNat 64 (8 * k)) =
      (table.getD k 0).lane.toBitVec) :
    decE (combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y m'.dmem)) =
      mleK (padTable table point.length) point :=
  mle_fold_mleK hok (mle_site_empty h hf hempty) hsmall hz hlv htl hle hdiv hhigh hlow htable

end

end ProverAsm.Runtime
