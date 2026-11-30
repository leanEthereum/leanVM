module

public import X86Bridge.BatchADField
public import X86Bridge.BatchDot
public import X86.Pilot.EqTableSerialTS
public import X86.Pilot.FromSumsDefs
public import X86.Pilot.ImageFacts

/-!
# `eq_table_serial` and `from_sums`: the x86 contracts' Posts are `formal/`'s

* `eqT_eqKernel`: `eq_table_serial`'s model `eqT r n`, its entries read as `E` (`elE`), is `eqKernel` of `r`'s
  (`EqTableSerial.eqT_list` to `ADModel.eqT`, then `BatchAD.eqT_map`);
* `eqTableSerial_post`: the vector `EqTableSerial.Post` leaves holds `eqKernel r` (`ARel`, over `ADCallees.elV`);
* `fromSums_post`: `FromSums.Post` holds the point's `Vec` and the value `bytecodeValue sums point`, that is
  `dot (eqKernel (point.take 10)) sums` (`Batch.rv_eq`), so the output is `claimFromSums point sums`.
-/

@[expose] public section

namespace X86Bridge.BatchSums

open LeanVM.Parameters LeanVM.Protocol.Verifier X86
open X86.Pilot.EqTableSerial (El eqT toV)
open X86Bridge.BatchAD (vE ARel)

/-- An element's two words (`c0`, `c1`) as `E`. -/
def elE (p : El) : E := Hash.eOf p.1 p.2

theorem vE_toV (p : El) : vE (toV p) = elE p := BatchAD.vE_pair p.1 p.2

theorem vE_word128 (d : DataMem) (p : BitVec 64) :
    vE (word128 d p) = Hash.eOf (word d p) (word d (p + BitVec.ofNat 64 8)) :=
  BatchAD.vE_pair _ _

/-! ## `eq_table_serial` -/

/-- **`eq_table_serial`'s model is `eqKernel`**: entry `j` of `eqT r n`, read as `E`, is `eqKernel`'s. -/
theorem eqT_eqKernel (rv : Nat → El) (n : Nat) :
    (List.range (2 ^ n)).map (fun j => elE (eqT rv n j)) = eqKernel ((List.range n).map fun k => elE (rv k)) := by
  have h := congrArg (List.map vE)
    (X86.Pilot.EqTableSerial.eqT_list X86.Pilot.EqTableSerial.gSpill X86.Pilot.EqTableSerial.gSpill_ok rv n)
  rw [show X86.Pilot.EqTableSerial.gSpill = X86Bridge.Field.gSpill from rfl, BatchAD.eqT_map, List.map_map,
    List.map_map] at h
  simpa only [Function.comp_def, vE_toV] using h

theorem eqT_getD (rv : Nat → El) (n : Nat) {j : Nat} (hj : j < 2 ^ n) :
    (eqKernel ((List.range n).map fun k => elE (rv k))).getD j 0 = elE (eqT rv n j) := by
  rw [← eqT_eqKernel, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- `r`'s coordinates as `E`. -/
def rE (m : MachineData) : List E := (List.range (X86.Pilot.EqTableSerial.nOf m)).map fun k =>
  elE (X86.Pilot.EqTableSerial.rV m k)

section
variable {hHost : XHost} {hA : AllocModel}

/-- **`eq_table_serial(r)`'s output holds `eqKernel r`**: the `2^|r|` elements of the fresh block, read as `E`. -/
theorem eqTableSerial_post {m m' : MachineData} (h : X86.Pilot.EqTableSerial.Post m m') :
    ARel (eqKernel (rE m)).toArray
      (X86.Pilot.ADCallees.elV m'.dmem (X86.Pilot.EqTableSerial.blk m m') (X86.Pilot.EqTableSerial.lenOf m)) := by
  obtain ⟨-, -, -, -, -, -, htbl, -⟩ := h
  unfold ARel X86.Pilot.ADCallees.elV
  rw [List.toList_toArray, rE, ← eqT_eqKernel, List.map_map, X86.Pilot.EqTableSerial.lenOf]
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨w0, w8⟩ := htbl j (List.mem_range.mp hj)
  simp only [Function.comp, vE_word128, w0, w8]
  rfl

end

/-! ## `from_sums` -/

/-- The first ten coordinates of a point of at least ten. -/
theorem take_ten {point : List E} (hl : 10 ≤ point.length) :
    point.take 10 = (List.range 10).map fun k => point.getD k 0 := by
  refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
  rw [List.getElem_take, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp at h1; omega)]
  rfl

section
variable {hHost : XHost} {hA : AllocModel}
open X86.Pilot.FromSums

/-- `from_sums`' point, its coordinates as `E`, and `sums` as the `1024` elements at `sP m`: what the caller holds. -/
structure InFS (m : MachineData) (point : List E) (sums : Array E) : Prop where
  len : 10 ≤ point.length
  pt : ∀ k < 10, point.getD k 0 = elE (ptV m k)
  sums : sums.toList = Batch.elems m.dmem (sP m) 1024

/-- **`from_sums`' value**: the words the output holds after the point's `Vec` are `bytecodeValue sums point`, given
`field::mul`'s table `G_SPILL`. -/
theorem fromSums_value {m m' : MachineData} {point : List E} {sums : Array E} (hin : InFS m point sums)
    (hg : word128 m.dmem X86.Pilot.FieldMul.tableAddr = X86Bridge.Field.gSpill) (h : Post m m') :
    Hash.eOf (word m'.dmem (outOf m + BitVec.ofNat 64 24)) (word m'.dmem (outOf m + BitVec.ofNat 64 32)) =
      LeanVM.FvEntry.Batch.bytecodeValue sums point := by
  obtain ⟨-, -, -, ⟨md, hok, hv0, hv1⟩, -⟩ := h
  have hA : Batch.elems md.dmem (X86.Pilot.FieldDot.aP md) (X86.Pilot.FieldDot.nOf md) =
      eqKernel (point.take LeanVM.FvEntry.Batch.blockVars) := by
    have e1 : point.take LeanVM.FvEntry.Batch.blockVars = (List.range 10).map fun k => elE (ptV m k) :=
      (take_ten hin.len).trans (List.map_congr_left fun k hk => hin.pt k (List.mem_range.mp hk))
    refine Eq.trans ?_ (congrArg eqKernel e1.symm)
    refine Eq.trans ?_ (eqT_eqKernel (ptV m) 10)
    unfold Batch.elems
    rw [hok.n]
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨e0, e1⟩ := hok.eq j (List.mem_range.mp hj)
    unfold elE
    rw [e0, e1]
  have hB : Batch.elems md.dmem (X86.Pilot.FieldDot.bP md) (X86.Pilot.FieldDot.mOf md) = sums.toList := by
    refine Eq.trans ?_ hin.sums.symm
    unfold Batch.elems
    rw [hok.mn, hok.b]
    refine List.map_congr_left fun i hi => ?_
    rw [hok.s i (List.mem_range.mp hi) 0 (by decide), hok.s i (List.mem_range.mp hi) 1 (by decide)]
  have hgs : X86Bridge.Field.GSpill (X86.Pilot.FieldDot.gOf md) := by
    rw [hok.g, hg]
    exact X86Bridge.Field.gSpill_ok
  rw [hv0, hv1, Batch.rv_eq hgs (fun _ _ => by rw [hok.n, hok.mn]), hA, hB]
  rfl

/-- **`from_sums(point, sums)` is `claimFromSums point sums`**: the output holds the point's `Vec` header (moved) and
the value's words; the claim they decode to is `formal/`'s, given the loaded image. -/
theorem fromSums_post {m m' : MachineData} {point : List E} {sums : Array E} (hin : InFS m point sums)
    (himg : X86.Code.ImageLoaded m) (h : Post m m') :
    word m'.dmem (outOf m) = word m.dmem (pvOf m) ∧
      word m'.dmem (outOf m + BitVec.ofNat 64 8) = word m.dmem (pvOf m + BitVec.ofNat 64 8) ∧
      word m'.dmem (outOf m + BitVec.ofNat 64 16) = word m.dmem (pvOf m + BitVec.ofNat 64 16) ∧
      LeanVM.FvEntry.Batch.claimFromSums point sums =
        ⟨point, Hash.eOf (word m'.dmem (outOf m + BitVec.ofNat 64 24)) (word m'.dmem (outOf m + BitVec.ofNat 64 32))⟩ :=
  ⟨h.1, h.2.1, h.2.2.1, by rw [fromSums_value hin (X86.Pilot.ImageFacts.fieldMul_table himg).2 h]; rfl⟩

end

end X86Bridge.BatchSums

end
