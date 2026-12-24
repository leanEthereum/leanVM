module

public import ProverX64V3Clmul.Pool.Leaves.Stages

/-!
# `build_leaves`' trampoline: a block's chunk, in the model and in memory

Block `j` of chunk `ci` of task `t` (`blkOf`) runs `chunkBlock` on the state `stB t ci j`: its
leaves (`lvsB`, `fill` of the stage's first `len` slots), its `live` rows (`liveB`), the products
of four and sixteen (`p4B`, `p16B`, `productsInto`), the paddings (`f4B`, `f16B`, `fillOnes`), then
the three copies into the side's levels (`lv1B`, `lv2B`, then `(stB t ci (j + 1)).1`).

In memory:

- `slotsAt_products`: `products_into`'s bytes (`mulPairsA` twice of the level's values) make the
  output's slots `productsInto`'s;
- `slotsAt_ones`: a padding's bytes (`F192::ONE`'s) make the slots `fillOnes`';
- `LvCopy`, `lvAt_of_copy`: the output's bytes the levels' but a copied range, which holds the
  source's bytes; a whole part copied moves `LvAt` to the levels with the part written.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Bus.Leaves
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Commit
open ProverAsm.Statement.Bus (EsAt)
open LeanVM.Prover (mulPairsA)

@[expose] public section

section
variable (y : LeavesJob) (t ci j : Nat)

/-- Task `t`'s block `j`. -/
def blkOf : LeafBlock := (grpOf y t).getD j default

/-- Its chunk's first row as the model's `z0`, its live rows. -/
def liveB : Nat := min (roundUp16 ((blkOf y t j).rows - z0Of y t ci)) (lenOf y t)

/-- The block's leaves. -/
def lvsB : Array (Option E) :=
  (blkOf y t j).fill (z0Of y t ci) ((stB y t ci j).2.1.extract 0 (lenOf y t)) (colsA y)

/-- The products of four and of sixteen of the live tuples. -/
def p4B : Array (Option E) :=
  productsInto ((lvsB y t ci j).extract 0 (liveB y t ci j)) ((stB y t ci j).2.2.1.extract 0 (lenOf y t / 4))
def p16B : Array (Option E) :=
  productsInto ((p4B y t ci j).extract 0 (liveB y t ci j / 4)) ((stB y t ci j).2.2.2.extract 0 (lenOf y t / 16))

/-- The products with the padding's ones. -/
def f4B : Array (Option E) := fillOnes (p4B y t ci j) (liveB y t ci j / 4) (lenOf y t / 4)
def f16B : Array (Option E) := fillOnes (p16B y t ci j) (liveB y t ci j / 16) (lenOf y t / 16)

/-- The slot the block's chunk starts at in its side's leaves. -/
def posB : Nat := (blkOf y t j).offset + z0Of y t ci

/-- The levels after the leaves' copy, then after the fours'. -/
def lv1B : Levels :=
  { (stB y t ci j).1 with
    values := fun s ↦ if s = (blkOf y t j).side then
      writeAt ((stB y t ci j).1.values (blkOf y t j).side) (posB y t ci j) (lvsB y t ci j)
      else (stB y t ci j).1.values s }
def lv2B : Levels :=
  { lv1B y t ci j with
    fours := fun s ↦ if s = (blkOf y t j).side then
      writeAt ((stB y t ci j).1.fours (blkOf y t j).side) (posB y t ci j / 4) (f4B y t ci j)
      else (stB y t ci j).1.fours s }

/-- **The output's bytes during a copy**: those of the levels `lv` over `d0`, but the `n` bytes
at `dst`, which hold the `n` bytes at `src`. -/
def LvCopy (y : LeavesJob) (d0 : DataMem) (lv : Levels) (dst src : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  (∀ p, y.Out p → ¬ InRange dst n p → d.get? p = (lvWrite y.bases lv d0).get? p) ∧
    ∀ i < n, d.get? (dst + BitVec.ofNat 64 i) = d.get? (src + BitVec.ofNat 64 i)

end

variable {y : LeavesJob} {t ci j : Nat}

theorem blkOf_eq (hj : j < (grpOf y t).length) : blkOf y t j = (grpOf y t)[j] := by
  simp [blkOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem chunkParts_eq :
    chunkParts (colsA y) (z0Of y t ci) (lenOf y t) (stB y t ci j) (blkOf y t j) =
      (lvsB y t ci j, f4B y t ci j, f16B y t ci j) := rfl

/-- **Block `j`'s chunk**: the levels with the three parts written, the stages holding them. -/
theorem stB_succ' (hj : j < (grpOf y t).length) :
    stB y t ci (j + 1) =
      ({ lv2B y t ci j with
          sixteens := fun s ↦ if s = (blkOf y t j).side then
            writeAt ((stB y t ci j).1.sixteens (blkOf y t j).side) (posB y t ci j / 16) (f16B y t ci j)
            else (stB y t ci j).1.sixteens s },
        writeAt (stB y t ci j).2.1 0 (lvsB y t ci j), writeAt (stB y t ci j).2.2.1 0 (f4B y t ci j),
        writeAt (stB y t ci j).2.2.2 0 (f16B y t ci j)) := by
  rw [stB_succ hj, ← blkOf_eq hj, chunkBlock_eq_parts, chunkParts_eq]
  rfl

theorem liveB_le : liveB y t ci j ≤ lenOf y t := Nat.min_le_right _ _

theorem size_lvsB : (lvsB y t ci j).size = lenOf y t := by
  have := (stageOk_stB (y := y) t ci j).1
  rw [lvsB, LeafBlock.size_fill, Array.size_extract]; omega

theorem size_p4B : (p4B y t ci j).size = lenOf y t / 4 := by
  have := (stageOk_stB (y := y) t ci j).2.1
  rw [p4B, size_productsInto, Array.size_extract]; omega

theorem size_p16B : (p16B y t ci j).size = lenOf y t / 16 := by
  have := (stageOk_stB (y := y) t ci j).2.2
  rw [p16B, size_productsInto, Array.size_extract]; omega

theorem size_f4B : (f4B y t ci j).size = lenOf y t / 4 := by
  rw [f4B, size_fillOnes, size_p4B]

theorem size_f16B : (f16B y t ci j).size = lenOf y t / 16 := by
  rw [f16B, size_fillOnes, size_p16B]

/-- **The block's parts are written**, the group's first block not `onto`. -/
theorem written_B (hf : LeavesFilled y) (hj : j < (grpOf y t).length) :
    Written (lvsB y t ci j) (lenOf y t) ∧ Written (f4B y t ci j) (lenOf y t / 4) ∧
      Written (f16B y t ci j) (lenOf y t / 16) := by
  have := parts_stB hf (ci := ci) hj
  rw [← blkOf_eq hj, chunkParts_eq] at this
  exact this

/-- The live leaves are written. -/
theorem written_live (hf : LeavesFilled y) (hj : j < (grpOf y t).length) :
    Written ((lvsB y t ci j).extract 0 (liveB y t ci j)) (liveB y t ci j) :=
  (written_B hf hj).1.extract liveB_le

/-- The live products of four are written. -/
theorem written_p4 (hf : LeavesFilled y) (hj : j < (grpOf y t).length) :
    Written (p4B y t ci j) (liveB y t ci j / 4) := by
  have hl := liveB_le (y := y) (t := t) (ci := ci) (j := j)
  have := (stageOk_stB (y := y) t ci j).2.1
  exact written_productsInto ((written_live hf hj).mono (by omega))
    (by rw [Array.size_extract, size_lvsB]; omega) (by rw [Array.size_extract]; omega)

/-- The stage's slots after the block: its part. -/
theorem extract_writeAt0 {s src : Array (Option E)} (h : src.size ≤ s.size) :
    (writeAt s 0 src).extract 0 src.size = src := by
  apply Array.ext
  · rw [Array.size_extract, size_writeAt]; omega
  · intro i h1 h2
    have e := getElem?_writeAt s 0 src i
    rw [Array.getElem?_eq_getElem (by rw [size_writeAt]; omega), Array.getElem?_eq_getElem (by omega),
      Option.map_some, ite_t ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero, getElem!_pos src i h2] at e
    simp only [Array.getElem_extract, Nat.zero_add]
    exact Option.some.inj e

theorem stage_succ (hj : j < (grpOf y t).length) :
    (stB y t ci (j + 1)).2.1.extract 0 (lenOf y t) = lvsB y t ci j ∧
      (stB y t ci (j + 1)).2.2.1.extract 0 (lenOf y t / 4) = f4B y t ci j ∧
      (stB y t ci (j + 1)).2.2.2.extract 0 (lenOf y t / 16) = f16B y t ci j := by
  have hst := stageOk_stB (y := y) t ci j
  rw [stB_succ' hj]
  refine ⟨?_, ?_, ?_⟩
  · have := extract_writeAt0 (s := (stB y t ci j).2.1) (src := lvsB y t ci j) (by rw [size_lvsB]; exact hst.1)
    rwa [size_lvsB] at this
  · have := extract_writeAt0 (s := (stB y t ci j).2.2.1) (src := f4B y t ci j) (by rw [size_f4B]; exact hst.2.1)
    rwa [size_f4B] at this
  · have := extract_writeAt0 (s := (stB y t ci j).2.2.2) (src := f16B y t ci j) (by rw [size_f16B]; exact hst.2.2)
    rwa [size_f16B] at this

end

/-! ## Bytes of slots -/

public section

theorem offA (a : BitVec 64) (i r : Nat) :
    ProverAsm.Statement.Commit.off a i + BitVec.ofNat 64 r = a + BitVec.ofNat 64 (i + r) := by
  simp only [ProverAsm.Statement.Commit.off, BitVec.add_assoc, BitVec.ofNat_add]

theorem length_flatMap_toBytes (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons z zs ih => simp only [List.flatMap_cons, List.length_append, eLen, ih, List.length_cons]; omega

theorem flatMap_toBytes_getElem (xs : List E) {i r : Nat} (hi : i < xs.length) (hr : r < 24) :
    ∃ h : 24 * i + r < (xs.flatMap E.toBytes).length,
      (xs.flatMap E.toBytes)[24 * i + r] = eByte xs[i] r := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    have hl : (x.toBytes).length = 24 := eLen x
    rcases i with _ | i
    · refine ⟨by simp only [List.flatMap_cons, List.length_append, hl]; omega, ?_⟩
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, eByte]
      rw [List.getElem_append_left (by rw [hl]; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hl]; omega), Option.getD_some]
    · obtain ⟨h1, h2⟩ := ih (i := i) (by simp at hi; omega)
      refine ⟨by simp only [List.flatMap_cons, List.length_append, hl]; omega, ?_⟩
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hl]; omega)]
      simp only [hl, show 24 * (i + 1) + r - 24 = 24 * i + r by omega]
      exact h2

/-- **Slot `i` of scalars `xs` from `a`**: its 24 bytes. -/
theorem esAt_slot {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) {i : Nat}
    (hi : i < xs.length) : BytesAt d (off a (24 * i)) xs[i].toBytes := by
  intro r hr
  have hl : xs[i].toBytes.length = 24 := eLen _
  obtain ⟨h1, h2⟩ := flatMap_toBytes_getElem xs hi (r := r) (by omega)
  have := h.2 (24 * i + r) h1
  rw [h2] at this
  rw [offA, this, eByte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

/-- The values of written slots. -/
theorem vals_getElem {a : Array (Option E)} {n : Nat} (h : Written a n) (hn : n ≤ a.size) {i : Nat}
    (hi : i < n) : ∃ v, a[i]? = some (some v) ∧ ∃ h' : i < (vals a).length, (vals a)[i] = v := by
  obtain ⟨v, hv⟩ := h i hi
  refine ⟨v, hv, by simp [vals]; omega, ?_⟩
  simp only [vals, List.getElem_map, Array.getElem_toList]
  rw [Array.getElem?_eq_getElem (by omega)] at hv
  rw [Option.some.inj hv]; rfl

/-- **The values of written slots in memory**: `EsAt` of their values. -/
theorem esAt_vals {d : DataMem} {a : BitVec 64} {xs : Array (Option E)} (h : SlotsAt d a xs)
    (hw : Written xs xs.size) : EsAt d a (vals xs) := by
  have hl : (vals xs).length = xs.size := by simp [vals]
  refine ⟨by rw [hl]; exact h.1, fun k hk ↦ ?_⟩
  have hk' : k < 24 * xs.size := by
    rw [length_flatMap_toBytes, hl] at hk; exact hk
  obtain ⟨v, hv, hi, hvi⟩ := vals_getElem hw le_rfl (i := k / 24) (by omega)
  obtain ⟨h1, h2⟩ := flatMap_toBytes_getElem (vals xs) hi (r := k % 24) (Nat.mod_lt _ (by decide))
  have e : 24 * (k / 24) + k % 24 = k := Nat.div_add_mod k 24
  have hb := h.2.2 (k / 24) (by omega) v (by rw [Array.getElem?_eq_getElem (by omega)] at hv; exact Option.some.inj hv)
    (k % 24) (by rw [eLen]; exact Nat.mod_lt _ (by decide))
  rw [offA, e] at hb
  have hk2 : ∀ m (hm : m < ((vals xs).flatMap E.toBytes).length), m = k →
      ((vals xs).flatMap E.toBytes)[m] = ((vals xs).flatMap E.toBytes)[k] := by rintro m hm rfl; rfl
  rw [hb, ← hk2 _ h1 e, h2, hvi, eByte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [eLen]; exact Nat.mod_lt _ (by decide)),
    Option.getD_some]

theorem inRange_addr {a : BitVec 64} {k n : Nat} (hk : k < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 k) ↔ k < n := by
  unfold InRange
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem inRange_shift {a : BitVec 64} {b c n : Nat} (hc : a.toNat + c < 2 ^ 64)
    (hb : a.toNat + b + n ≤ 2 ^ 64) (hb' : a.toNat + b < 2 ^ 64) :
    InRange (a + BitVec.ofNat 64 b) n (a + BitVec.ofNat 64 c) ↔ b ≤ c ∧ c - b < n := by
  have h1 : (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (a + BitVec.ofNat 64 b).toNat = a.toNat + b := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [NativeRustcX64.Sym.inRange_iff (by rw [h2]; exact hb), h1, h2]
  omega

theorem mulPairsA_getElem {t : Array E} {i : Nat} (hi : i < (mulPairsA t).size) :
    (mulPairsA t)[i] = t[2 * i]'(by simp [LeanVM.Prover.mulPairsA] at hi; omega) *
      t[2 * i + 1]'(by simp [LeanVM.Prover.mulPairsA] at hi; omega) := by
  simp [LeanVM.Prover.mulPairsA]

/-- **`products_into`'s output in memory**: its bytes, the products of the level's four-tuples
(`mulPairsA` twice of the written slots' values), over slots of `out`, memory changed only in its
first `|cur| / 4` slots: the slots of `productsInto cur out`. -/
theorem slotsAt_products {d d' : DataMem} {a : BitVec 64} {cur out : Array (Option E)}
    (hw : Written cur cur.size) (hout : SlotsAt d a out)
    (hk : Kept d d') (hes : EsAt d' a (mulPairsA (mulPairsA (vals cur).toArray)).toList)
    {W : BitVec 64 → Prop} (hso : SameOutside d d' (fun p ↦ InRange a (24 * (cur.size / 4)) p ∨ W p))
    (hW : ∀ i < 24 * out.size, ¬ W (a + BitVec.ofNat 64 i)) :
    SlotsAt d' a (productsInto cur out) := by
  obtain ⟨hnw, hm, hb⟩ := hout
  have hsz := size_productsInto cur out
  refine ⟨by rw [hsz]; exact hnw, by rw [hsz]; exact hm.of_kept hk, fun i hi v hv ↦ ?_⟩
  rw [hsz] at hi
  unfold NoWrap at hnw
  have hg := getElem?_productsInto cur out i
  rw [Array.getElem?_eq_getElem (by rw [hsz]; exact hi), hv, Array.getElem?_eq_getElem hi,
    Option.map_some] at hg
  by_cases hr : i < cur.size / 4
  · rw [ite_t hr] at hg
    have hcl : (vals cur).length = cur.size := by simp [vals]
    obtain ⟨a0, h0, _, e0⟩ := vals_getElem hw le_rfl (i := 4 * i) (by omega)
    obtain ⟨a1, h1, _, e1⟩ := vals_getElem hw le_rfl (i := 4 * i + 1) (by omega)
    obtain ⟨a2, h2, _, e2⟩ := vals_getElem hw le_rfl (i := 4 * i + 2) (by omega)
    obtain ⟨a3, h3, _, e3⟩ := vals_getElem hw le_rfl (i := 4 * i + 3) (by omega)
    rw [getElem!_of_getElem? h0, getElem!_of_getElem? h1, getElem!_of_getElem? h2,
      getElem!_of_getElem? h3, prod4_some] at hg
    have hL : i < (mulPairsA (mulPairsA (vals cur).toArray)).toList.length := by
      simp [LeanVM.Prover.mulPairsA, hcl]; omega
    have hv' : (mulPairsA (mulPairsA (vals cur).toArray)).toList[i] = v := by
      rw [Array.getElem_toList, mulPairsA_getElem, mulPairsA_getElem, mulPairsA_getElem]
      simp only [List.getElem_toArray]
      simp only [show 2 * (2 * i) = 4 * i by omega, show 2 * (2 * i + 1) = 4 * i + 2 by omega, e0, e1, e2, e3]
      exact (Option.some.inj (Option.some.inj hg)).symm
    have := esAt_slot hes hL
    rwa [hv'] at this
  · rw [ite_f hr] at hg
    intro r hr'
    rw [eLen] at hr'
    have h24 : 24 * i + r < 24 * out.size := by
      have : 24 * (i + 1) ≤ 24 * out.size := Nat.mul_le_mul_left _ hi
      omega
    rw [offA, hso _ fun hin ↦ hin.elim (fun hin ↦ ?_) (hW _ h24), ← offA]
    · exact hb i hi v (Option.some.inj hg).symm r (by rw [eLen]; exact hr')
    · rw [inRange_addr (by omega)] at hin
      have : 24 * (cur.size / 4) ≤ 24 * i := Nat.mul_le_mul_left _ (by omega)
      omega

theorem fillOnes_nil {xs : Array (Option E)} {fr stop : Nat} (h : stop ≤ fr) : fillOnes xs fr stop = xs := by
  apply Array.ext
  · rw [size_fillOnes]
  · intro i h1 h2
    have e := getElem?_fillOnes xs fr stop i
    rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.map_some, ite_f (by omega)] at e
    exact Option.some.inj e

/-- **A padding's bytes in memory**: `F192::ONE`'s bytes in slots `fr .. stop` of `xs`, memory
changed only there: the slots of `fillOnes xs fr stop`. -/
theorem slotsAt_ones {d d' : DataMem} {a : BitVec 64} {xs : Array (Option E)} {fr stop : Nat}
    (hxs : SlotsAt d a xs) (hs : stop ≤ xs.size) (hfs : fr ≤ stop) (hk : Kept d d')
    (hone : ∀ i < 24 * (stop - fr),
      d'.get? (off a (24 * fr) + BitVec.ofNat 64 i) = some (oneByte (i % 24)))
    (hso : SameOutside d d' (InRange (off a (24 * fr)) (24 * (stop - fr)))) :
    SlotsAt d' a (fillOnes xs fr stop) := by
  obtain ⟨hnw, hm, hb⟩ := hxs
  have hsz := size_fillOnes xs fr stop
  refine ⟨by rw [hsz]; exact hnw, by rw [hsz]; exact hm.of_kept hk, fun i hi v hv ↦ ?_⟩
  rw [hsz] at hi
  unfold NoWrap at hnw
  have hg := getElem?_fillOnes xs fr stop i
  rw [Array.getElem?_eq_getElem (by rw [hsz]; exact hi), hv, Array.getElem?_eq_getElem hi,
    Option.map_some] at hg
  intro r hr
  rw [eLen] at hr
  by_cases hin : fr ≤ i ∧ i < stop
  · have hv1 : v = 1 := by rw [ite_t hin] at hg; exact Option.some.inj (Option.some.inj hg)
    subst hv1
    have := hone (24 * (i - fr) + r) (by
      have : 24 * (i - fr) + 24 ≤ 24 * (stop - fr) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega)
    rw [offA, show 24 * fr + (24 * (i - fr) + r) = 24 * i + r by
      rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hin.1], ← offA,
      show (24 * (i - fr) + r) % 24 = r by omega] at this
    rw [this]
    simp [one_toBytes]
  · rw [ite_f hin] at hg
    rw [offA, hso _ fun h ↦ ?_, ← offA]
    · exact hb i hi v (Option.some.inj hg).symm r (by rw [eLen]; exact hr)
    · change InRange (a + BitVec.ofNat 64 (24 * fr)) _ (a + BitVec.ofNat 64 (24 * i + r)) at h
      have : 24 * stop ≤ 24 * xs.size := Nat.mul_le_mul_left _ hs
      have : 24 * fr ≤ 24 * stop := Nat.mul_le_mul_left _ hfs
      have : 24 * (i + 1) ≤ 24 * xs.size := Nat.mul_le_mul_left _ hi
      have : 24 * (stop - fr) = 24 * stop - 24 * fr := Nat.mul_sub _ _ _
      by_cases hfe : fr = stop
      · unfold InRange at h; subst hfe; simp at h
      have : 24 * fr < 24 * stop := Nat.mul_lt_mul_left (by decide) |>.mpr (by omega)
      have h' := (inRange_shift (by omega) (by omega) (by omega)).mp h
      by_cases hf : fr ≤ i
      · have : 24 * stop ≤ 24 * i := Nat.mul_le_mul_left _ (by omega)
        omega
      · have : 24 * (i + 1) ≤ 24 * fr := Nat.mul_le_mul_left _ (by omega)
        omega

/-- **A part copied whole into one buffer of the levels**: `LvAt` of the levels with it written. -/
theorem lvAt_of_copy {y : LeavesJob} (hf : ∀ l < 3, ∀ s < 3, NoWrap (y.bases l s) (24 * y.levelLen l s))
    (hap : ∀ l < 3, ∀ s < 3, ∀ l' < 3, ∀ s' < 3, (l, s) ≠ (l', s') →
      Apart (y.bases l s) (24 * y.levelLen l s) (y.bases l' s') (24 * y.levelLen l' s'))
    {lv lv' : Levels} {l s pos : Nat} {src : Array (Option E)} (hl : l < 3) (hs : s < 3)
    (hsz : ∀ l < 3, ∀ s < 3, (lv.get l s).size = y.levelLen l s)
    (hother : ∀ l' < 3, ∀ s' < 3, (l', s') ≠ (l, s) → lv'.get l' s' = lv.get l' s')
    (hset : lv'.get l s = writeAt (lv.get l s) pos src) (hpos : pos + src.size ≤ y.levelLen l s)
    (hw : Written src src.size) {d0 d : DataMem} {a : BitVec 64}
    (hc : LvCopy y d0 lv (y.bases l s + BitVec.ofNat 64 (24 * pos)) a (24 * src.size) d)
    (hsl : SlotsAt d a src) : LvAt y d0 lv' d :=
  lvAt_copy hf hap hl hs hsz hother hset hpos hw hc.1 fun q hq v hv r hr ↦ by
    have hnw := hsl.1
    unfold NoWrap at hnw
    rw [hc.2 _ (by omega), ← offA]
    have := hsl.2.2 q hq v (by rw [Array.getElem?_eq_getElem hq] at hv; exact Option.some.inj hv) r
      (by rw [eLen]; exact hr)
    rw [this, eByte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [eLen]; exact hr),
      Option.getD_some]

end

end ProverX64V3Clmul.Pool.Leaves
