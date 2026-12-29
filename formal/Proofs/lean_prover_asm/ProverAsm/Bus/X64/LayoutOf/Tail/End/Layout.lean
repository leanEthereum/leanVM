module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Borders
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegD6
public import ProverAsm.Bus.X64.LayoutOf.Bounds
import ProverAsm.Heavy

/-!
# `layout_of`, its return: the layout in memory

`LayV rows lb lm hP hQ hC g d`: the values of the layout, by ghosts: the three lists of blocks, the placements, the
heights, the stack's sizes and the row counts. `layV_at`: with the result's 26 words, it is the model's `layoutOf`, and
its heap blocks are those of the three lists and the placements' (`LayoutAt`, `layoutBlocks`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.End

open NativeRustcX64
open ProverAsm.Model.Layout ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Protocol.Verifier
open ProverAsm.Bus.X64.LayoutOf.Body (Blk BlkAt Al8 heightsOf)
open ProverAsm.Bus.X64.LayoutOf.Fn

@[expose] public section

/-- The columns' log-sizes. -/
abbrev kapL (rows : Vector Nat 6) (lb lm : Nat) : List Nat := columnKappasRs lm lb (heightsOf rows)

/-- The heap blocks of the result, in the order of its drop. -/
abbrev layB (hP hQ hC : List Blk) (p : BitVec 64) : List Blk := hP ++ hQ ++ hC ++ [(p, 5040)]

/-- **The layout's values.** -/
structure LayV (rows : Vector Nat 6) (lb lm : Nat) (hP hQ hC : List Blk) (g : Nat → BitVec 64) (d : DataMem) :
    Prop where
  push : VgB 43 (accD rows lb lm 6).1 hP g d
  pull : VgB 46 (accD rows lb lm 6).2.1 hQ g d
  count : VgB 49 (accD rows lb lm 6).2.2 hC g d
  pl : PlP (kapL rows lb lm) g d
  taus : ∀ j < 6, (g (70 + j)).toNat = kaT rows j
  mu : (g 110).toNat = max 16 (stackOffsetsRs (szOf (kapL rows lb lm))).2
  lanes : (g 111).toNat = divCeil ((szOf (kapL rows lb lm)).map (2 ^ ·)).sum
    (2 ^ (max 16 (stackOffsetsRs (szOf (kapL rows lb lm))).2 - 6))
  rows : ∀ i < 6, (g (112 + i)).toNat = roT rows i

/-- The result's words, by the ghosts. -/
def wdV (g : Nat → BitVec 64) : List Nat :=
  [(g 43).toNat, (g 44).toNat, (g 45).toNat, (g 46).toNat, (g 47).toNat, (g 48).toNat, (g 49).toNat, (g 50).toNat,
    (g 51).toNat, 210, (g 97).toNat, 210, (g 110).toNat, (g 111).toNat, (g 70).toNat, (g 71).toNat, (g 72).toNat,
    (g 73).toNat, (g 74).toNat, (g 75).toNat, (g 112).toNat, (g 113).toNat, (g 114).toNat, (g 115).toNat,
    (g 116).toNat, (g 117).toNat]

end

public section

variable {rows : Vector Nat 6} {lb lm : Nat} {hP hQ hC hb : List Blk} {g : Nat → BitVec 64} {d : DataMem}
  {a p : BitVec 64}

/-- The blocks of an array of `Block`s in the forms of the contract. -/
theorem arr_blocks : ∀ {bs : List Block} {p : BitVec 64} {hb : List Blk}, ArrAt BlkAt 40 d p bs hb →
    (∀ i (h : i < bs.length), (∃ q, VecAt d (off p (40 * i)) q bs[i].coords.length ∧ LCoordsAt d q bs[i].coords) ∧
      UsizeAt d (off p (40 * i + 24)) bs[i].kappa ∧ UsizeAt d (off p (40 * i + 32)) bs[i].rows) ∧
      blocksBlocks d p bs = hb
  | [], _, _, h => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), h.symm⟩
  | b :: bs, p, _, ⟨h1, h2, rfl, ⟨q, e1, e2, e3, e4, e5⟩, h4⟩ => by
    obtain ⟨i1, i2⟩ := arr_blocks h4
    refine ⟨fun i hi ↦ ?_, by unfold blocksBlocks; rw [e5, i2]⟩
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, show off p 0 = p from BitVec.add_zero p]
      exact ⟨⟨q, e1, e2⟩, e3, e4⟩
    | succ i =>
      have := i1 i (Nat.lt_of_succ_lt_succ hi)
      rw [ProverAsm.Bus.X64.LayoutOf.Body.off_off, ProverAsm.Bus.X64.LayoutOf.Body.off_off,
        ProverAsm.Bus.X64.LayoutOf.Body.off_off, show 40 + 40 * i = 40 * (i + 1) by omega,
        show 40 + (40 * i + 24) = 40 * (i + 1) + 24 by omega,
        show 40 + (40 * i + 32) = 40 * (i + 1) + 32 by omega] at this
      exact this

/-- **A `Vec<Block>`** from its values and its three words. -/
theorem vgB_vec {j : Nat} {bs : List Block} (h : VgB j bs hb g d) (h0 : UsizeAt d a (g j).toNat)
    (h1 : UsizeAt d (off a 8) (g (j + 1)).toNat) (h2 : UsizeAt d (off a 16) (g (j + 2)).toNat) :
    LBlocksVecAt d a bs ∧ blocksVecBlocks d a bs = hb := by
  obtain ⟨-, ⟨ho, h', rfl, ha⟩, hl⟩ := h
  rw [hl] at h2
  obtain ⟨v1, v2, v3⟩ := HdrAt.buf ⟨h0, h1, h2⟩ ho
  obtain ⟨b1, b2⟩ := arr_blocks ha
  exact ⟨⟨_, v1, b1⟩, by unfold blocksVecBlocks; rw [v2, v3, b2]⟩

theorem heights_len : (heightsOf rows).length = 6 := by
  have h : tableLogFloors.length = 6 := rfl
  simp [heightsOf, tableLogHeightsRs, h]

theorem taus_list : (Vector.ofFn fun t : Fin 6 ↦ (heightsOf rows).getD t 0).toList = heightsOf rows := by
  apply List.ext_getElem (by simp [heights_len])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The model's stack part. -/
theorem layoutOf_stack (hk : (kapL rows lb lm).length = 210) :
    (layoutOf lb lm rows).placements = (List.range 210).map (plOf (kapL rows lb lm)) ∧
    (layoutOf lb lm rows).shape.mu = max 16 (stackOffsetsRs (szOf (kapL rows lb lm))).2 ∧
    (layoutOf lb lm rows).shape.nLanes = divCeil ((szOf (kapL rows lb lm)).map (2 ^ ·)).sum
      (2 ^ (max 16 (stackOffsetsRs (szOf (kapL rows lb lm))).2 - 6)) ∧
    (layoutOf lb lm rows).taus = Vector.ofFn (fun t : Fin 6 ↦ (heightsOf rows).getD t 0) ∧
    (layoutOf lb lm rows).rows = rows := by
  have key : stackedPlacementsRs lm lb (Vector.ofFn fun t : Fin 6 ↦ (heightsOf rows).getD t 0).toList =
      ((List.range 210).map (plOf (kapL rows lb lm)), max 16 (stackOffsetsRs (szOf (kapL rows lb lm))).2,
        divCeil ((szOf (kapL rows lb lm)).map (2 ^ ·)).sum
          (2 ^ (max 16 (stackOffsetsRs (szOf (kapL rows lb lm))).2 - 6))) := by
    rw [taus_list]
    unfold stackedPlacementsRs stackRs
    simp only [hk]
    refine Prod.ext ?_ rfl
    refine List.ext_getElem (by simp [hk]) fun i h1 h2 ↦ ?_
    have hi : i < (kapL rows lb lm).length := by simpa using h1
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add, plOf, szOf]
    rw [List.getD_eq_getElem?_getD (l := kapL rows lb lm) (i := i), List.getElem?_eq_getElem hi]
    rfl
  unfold heightsOf at key ⊢
  dsimp only [layoutOf]
  rw [key]
  simp

/-- **The layout in memory.** -/
theorem layV_at (h : LayV rows lb lm hP hQ hC g d) (hk : (kapL rows lb lm).length = 210) (h97 : g 97 ≠ 0)
    (hw : ∀ i (hi : i < 26), UsizeAt d (off a (8 * i)) ((wdV g)[i]'hi)) :
    LayoutAt d a (layoutOf lb lm rows) ∧ layoutBlocks (layoutOf lb lm rows) d a = layB hP hQ hC (g 97) := by
  obtain ⟨a1, a2, a3⟩ := accD_layout (lb := lb) (lm := lm) (rows := rows) heights_len
  obtain ⟨s1, s2, s3, s4, s5⟩ := layoutOf_stack hk
  have w0 := hw 0 (by decide)
  rw [show off a (8 * 0) = a from BitVec.add_zero a] at w0
  have hoo : ∀ x y, off (off a x) y = off a (x + y) := fun x y ↦ ProverAsm.Bus.X64.LayoutOf.Body.off_off ..
  obtain ⟨p1, p2⟩ := vgB_vec h.push w0 (hw 1 (by decide)) (hw 2 (by decide))
  obtain ⟨q1, q2⟩ := vgB_vec (a := off a 24) h.pull (hw 3 (by decide)) (by rw [hoo]; exact hw 4 (by decide))
    (by rw [hoo]; exact hw 5 (by decide))
  obtain ⟨c1, c2⟩ := vgB_vec (a := off a 48) h.count (hw 6 (by decide)) (by rw [hoo]; exact hw 7 (by decide))
    (by rw [hoo]; exact hw 8 (by decide))
  have hd : HdrAt d (off a 72) 210 (g 97) 210 :=
    ⟨hw 9 (by decide), by rw [hoo]; exact hw 10 (by decide), by rw [hoo]; exact hw 11 (by decide)⟩
  obtain ⟨v1, v2, v3⟩ := hd.buf ⟨Nat.le_refl _, by decide, h97, h.pl.1⟩
  refine ⟨⟨by rw [a1]; exact p1, by rw [a2]; exact q1, by rw [a3]; exact c1, ⟨g 97, ?_, fun i hi ↦ ?_⟩, ?_, ?_,
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · rw [s1]
    simpa using v1
  · have hi' : i < 210 := by rw [s1] at hi; simpa using hi
    have := h.pl.2 i hi'
    simp only [s1, List.getElem_map, List.getElem_range]
    exact this
  · rw [s2, ← h.mu]
    exact hw 12 (by decide)
  · rw [s3, ← h.lanes]
    exact hw 13 (by decide)
  · have ht := h.taus i hi
    have hwi := hw (14 + i) (by omega)
    rw [hoo, show 112 + 8 * i = 8 * (14 + i) by omega]
    have e : (layoutOf lb lm rows).taus[i] = kaT rows i := by
      simp only [s4, Vector.getElem_ofFn]
      rfl
    rw [e, ← ht]
    convert hwi using 1
    interval_cases i <;> rfl
  · have ht := h.rows i hi
    have hwi := hw (20 + i) (by omega)
    rw [hoo, show 160 + 8 * i = 8 * (20 + i) by omega]
    have e : (layoutOf lb lm rows).rows[i] = roT rows i := by
      simp only [s5]
      unfold roT
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
      simp
    rw [e, ← ht]
    convert hwi using 1
    interval_cases i <;> rfl
  · unfold layoutBlocks
    rw [a1, a2, a3, p2, q2, c2, v3]
    rfl

end

#guard_axioms layV_at

end ProverAsm.Bus.X64.LayoutOf.Tail.End
