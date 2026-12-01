module

public import X86.Pilot.DRdCuts
public import X86.Pilot.SOCImg

/-!
# `round`'s folds: the elements and the layout's ranges

`fold_el`: `multilinear::fold`'s output words (`MlFold.interp` at the challenge's limbs) are `foldT gS` of the table
(`mulF128_toV` with `G_SPILL`). `lay_fx_sep`, `lay_blk_sep`: a block of the layout apart from a fixed range or the
registry. `img_dty`: the image through writes in `Dty` (`image_find`, `imgAll`: `PSumImg`'s, not imported).
-/

namespace X86.Pilot.DRd.F2

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.LayerMulAdd (mulP pxor)
open X86.Pilot.EqTableSerial (toV toV_xor mulF128_toV gSpill_ok)

@[expose] public section

/-- A search tree: keys strictly between the bounds, each node's key its label's. -/
def bst : DataTree → Option Nat → Option Nat → Bool
  | .leaf, _, _ => true
  | .node l k lab _ _ _ r, lo, hi =>
    lo.all (· < k) && hi.all (k < ·) && (k == labelKey lab) && bst l lo (some k) && bst r (some k) hi

/-- **In a search tree, `findKey` finds every item.** -/
theorem bst_find : ∀ {t : DataTree} {lo hi : Option Nat}, bst t lo hi = true →
    t.All fun l ds a => lo.all (· < labelKey l) ∧ hi.all (labelKey l < ·) ∧ t.findKey (labelKey l) l = some (ds, a)
  | .leaf, _, _, _ => trivial
  | .node L k lab ds a al R, lo, hi, h => by
    simp only [bst, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    subst h3
    have iL := bst_find h4
    have iR := bst_find h5
    have lt : ∀ {o : Option Nat} {x y : Nat}, o.all (· < x) = true → x < y → o.all (· < y) = true := by
      intro o x y h hxy
      cases o with
      | none => rfl
      | some z => simp only [Option.all_some, decide_eq_true_eq] at h ⊢; omega
    have gt : ∀ {o : Option Nat} {x y : Nat}, o.all (x < ·) = true → y < x → o.all (y < ·) = true := by
      intro o x y h hxy
      cases o with
      | none => rfl
      | some z => simp only [Option.all_some, decide_eq_true_eq] at h ⊢; omega
    refine ⟨iL.imp fun l ds' a' hb => ?_, ⟨h1, h2, by unfold DataTree.findKey; simp⟩,
      iR.imp fun l ds' a' hb => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := hb
      simp only [Option.all_some, decide_eq_true_eq] at b2
      refine ⟨b1, gt h2 b2, ?_⟩
      unfold DataTree.findKey
      simp only [show ¬labelKey l = labelKey lab from by omega, b2, ↓reduceIte]
      exact b3
    · obtain ⟨b1, b2, b3⟩ := hb
      simp only [Option.all_some, decide_eq_true_eq] at b1
      refine ⟨lt h1 b1, b2, ?_⟩
      unfold DataTree.findKey
      simp only [show ¬labelKey l = labelKey lab from by omega, show ¬labelKey l < labelKey lab from by omega,
        ↓reduceIte]
      exact b3

theorem image_bst : bst X86.Code.image none none = true := by decide +kernel

theorem image_find : X86.Code.image.All fun l ds a => X86.Code.image.find l = some (ds, a) :=
  (bst_find image_bst).imp fun _ _ _ h => h.2.2

theorem inRange_off (a : BitVec 64) {i n : Nat} (h : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

section
variable [XHostV]

/-- **`ImgApart` item by item.** -/
theorem imgAll {R : List (BitVec 64 × Nat)} (h : ImgApart R) :
    X86.Code.image.All fun l ds _ => ∀ i < usizes ds, ¬InAny R ((Labels.label l).toBitVec + BitVec.ofNat 64 i) :=
  image_find.imp fun l ds a hf _ hi hin => h _ ⟨l, ds, a, hf, inRange_off _ hi⟩ hin

end


theorem lo_pair (a b : BitVec 64) : ADModel.lo (pair a b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ADModel.lo, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem hi_pair (a b : BitVec 64) : ADModel.hi (pair a b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ADModel.hi, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem pair_hl (c : V) : pair (ADModel.hi c) (ADModel.lo c) = c :=
  BitVec.eq_of_lanes128 (lo_pair _ _) (hi_pair _ _)

theorem word128_pair (d : DataMem) (a : BitVec 64) :
    word128 d a = pair (word d (a + BitVec.ofNat 64 8)) (word d a) := rfl

theorem w8 (d : DataMem) (a : BitVec 64) (o : Nat) :
    word d (a + BitVec.ofNat 64 o + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 (o + 8)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `interp` at the challenge's limbs is `lo + c (lo + hi)`. -/
theorem interp_toV (c : V) (l0 l1 h0 h1 : BitVec 64) :
    toV (MlFold.interp (ADModel.lo c) (ADModel.hi c) l0 l1 h0 h1) =
      pair l1 l0 ^^^ mulF128 gS c (pair l1 l0 ^^^ pair h1 h0) := by
  have hg : EqTableSerial.GSpill gS := gSpill_ok
  show toV (pxor (l0, l1) (mulP (ADModel.lo c) (ADModel.hi c) (l0 ^^^ h0) (l1 ^^^ h1))) = _
  rw [toV_xor]
  have e2 : toV (mulP (ADModel.lo c) (ADModel.hi c) (l0 ^^^ h0) (l1 ^^^ h1)) =
      mulF128 gS (toV (ADModel.lo c, ADModel.hi c)) (toV (pxor (l0, l1) (h0, h1))) :=
    (mulF128_toV gS hg (ADModel.lo c, ADModel.hi c) (pxor (l0, l1) (h0, h1))).symm
  rw [e2, toV_xor]
  show pair l1 l0 ^^^ mulF128 gS (pair (ADModel.hi c) (ADModel.lo c)) (pair l1 l0 ^^^ pair h1 h0) = _
  rw [pair_hl]

/-- **The folded elements**: output words `interp` of the table's pairs are `foldT gS`. -/
theorem fold_el {d0 d : DataMem} {v blk : BitVec 64} {c : V}
    (hd : ∀ q < lenAt d0 v / 2,
      word d (blk + BitVec.ofNat 64 (16 * q)) = (MlFold.interp (ADModel.lo c) (ADModel.hi c)
        (word d0 (ptrAt d0 v + BitVec.ofNat 64 (16 * (2 * q))))
        (word d0 (ptrAt d0 v + BitVec.ofNat 64 (16 * (2 * q) + 8)))
        (word d0 (ptrAt d0 v + BitVec.ofNat 64 (16 * (2 * q + 1))))
        (word d0 (ptrAt d0 v + BitVec.ofNat 64 (16 * (2 * q + 1) + 8)))).1 ∧
      word d (blk + BitVec.ofNat 64 (16 * q + 8)) = (MlFold.interp (ADModel.lo c) (ADModel.hi c)
        (word d0 (ptrAt d0 v + BitVec.ofNat 64 (16 * (2 * q))))
        (word d0 (ptrAt d0 v + BitVec.ofNat 64 (16 * (2 * q) + 8)))
        (word d0 (ptrAt d0 v + BitVec.ofNat 64 (16 * (2 * q + 1))))
        (word d0 (ptrAt d0 v + BitVec.ofNat 64 (16 * (2 * q + 1) + 8)))).2) :
    elV d blk (lenAt d0 v / 2) = foldT gS (vecV d0 v) c := by
  unfold foldT elV
  rw [vecV_length]
  refine List.map_congr_left fun q hq => ?_
  have hq' := List.mem_range.mp hq
  obtain ⟨h1, h2⟩ := hd q hq'
  dsimp only
  rw [vecV_getD _ _ (by omega), vecV_getD _ _ (by omega), word128_pair, word128_pair, word128_pair, w8, w8, w8,
    h1, h2]
  exact interp_toV c _ _ _ _

section
variable [AllocModel] {K : Nat} {m : MachineData}

/-- A fixed range of the layout and a later range. -/
theorem lay_fx_sep {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) {a b : BitVec 64 × Nat}
    (ha : a ∈ Fx K m) (hb : b ∈ (base, size) :: ps) : SepR a b := by
  have hs := h.sep
  rw [ADCallees.Sep, List.pairwise_append] at hs
  exact hs.2.2 a ha b hb

/-- A block of the layout and a fixed range. -/
theorem lay_blk_sep {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) {a r : BitVec 64 × Nat}
    (ha : a ∈ Fx K m) (hr : r ∈ ps) : SepR a r :=
  lay_fx_sep h ha (List.mem_cons_of_mem _ hr)

end

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- **The image through writes in `Dty`.** -/
theorem img_dty (hpre : Pre K m) {d : DataMem} (hf : SameOutside m.dmem d (Dty K m)) : Loaded X86.Code.image d := by
  refine Loaded.of_sameOutside hpre.rd.img hf
    ((DataTree.All.and hpre.rd.img (imgAll hpre.rd.imgSep)).imp fun l ds a ⟨hd, hs⟩ i hi hw => ?_)
  have hin : ∀ r, r ∈ ((selfOf m, 232) :: (hdrs m).map (fun v => (v, 24)) ++ blks m ++
      [(W K m, stack + K + 8), (base, size)]) → InRange r.1 r.2 ((Labels.label l).toBitVec + BitVec.ofNat 64 i) →
      False := fun r hr hq => hs i hi ⟨r, hr, hq⟩
  have hw' : Dty K m ((Labels.label l).toBitVec + BitVec.ofNat 64 i) := hw
  rcases hw' with h | h | h | h | h | h
  · exact hin (selfOf m, 232) (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))) h
  · obtain ⟨r, hr, hq⟩ := h
    exact hin r (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hr))) hq
  · obtain ⟨r, hr, hq⟩ := h
    exact hin r (List.mem_append_left _ (List.mem_append_right _ hr)) hq
  · exact hin (base, size) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h
  · have hwn := hpre.rd.stk.wNw
    unfold NoWrap at hwn
    refine hin (W K m, stack + K + 8) (List.mem_append_right _ (List.mem_cons_self ..)) ?_
    unfold InRange at h ⊢
    dsimp only
    omega
  · have := SOCImg.DirsAt.mapped hd i hi
    rw [h] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.DRd.F2
