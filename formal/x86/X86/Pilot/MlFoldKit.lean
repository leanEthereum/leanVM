module

public import X86.Pilot.MlFoldDefs

/-!
# `multilinear::fold`: lemmas on the cuts' facts

`Body.step` carries the block's facts through writes in the frame and the block; `Done.keep` the written elements
through writes elsewhere; `tab_keep` reads the table's words as at the entry; `tbl` is `G_SPILL` from the image.
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

omit [AllocModel] in
theorem B_add (m : MachineData) : B m + BitVec.ofNat 64 144 = rspOf m := r_add 144 m

omit [AllocModel] in
theorem inR_empty {a q : BitVec 64} : ¬InRange a 0 q := fun h => by unfold InRange at h; omega

/-- **The block's facts through a walk** writing the frame and the block. -/
theorem Body.step {m d d' : MachineData} {blk : BitVec 64} (hs : Stk 144 m) (h : Body m blk d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → InRange (B m) 144 q ∨ InRange blk (16 * capOf m) q) (hk : Kept d.dmem d'.dmem) :
    Body m blk d' := by
  have hfn := hs.frame.2
  have hfg := hs.frameG
  have bnw := base_nw (self := ‹AllocModel›)
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun i hi hx => by
    rcases hX _ hx with hx | hx
    · exact not_inRange_of_apart (hfg.symm.mono (Nat.le_refl _) (by omega)) bnw (hfn.mono (by omega)) hi hx
    · by_cases hc : capOf m = 0
      · rw [hc] at hx; exact inR_empty hx
      · obtain ⟨-, -, hF, -⟩ := h.heap.h1 hc
        exact not_inRange_of_apart hF.2.2.2.symm bnw hF.1 hi hx
  refine ⟨⟨fun hc => ?_, fun hc => ?_⟩, (h.frame.trans hf).mono fun q hq => hq.elim id fun hx => ?_⟩
  · obtain ⟨h8, hS⟩ := h.heap.h0 hc
    exact ⟨h8, fun q => (hl q).trans (hS q)⟩
  · obtain ⟨h0, h16, hF, hA⟩ := h.heap.h1 hc
    exact ⟨h0, h16, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, ⟨by rw [hl]; exact hA.1,
      fun q hq => (hl q).trans (hA.2 q hq), hA.3⟩⟩
  · rcases hX q hx with h' | h'
    · exact .inr (.inr (hs.inW h'))
    · exact .inl h'

theorem Heap.congr {m d d' : MachineData} {blk : BitVec 64} (h : Heap m blk d) (hd : d'.dmem = d.dmem) :
    Heap m blk d' :=
  ⟨fun hc => by rw [hd]; exact h.h0 hc, fun hc => by rw [hd]; exact h.h1 hc⟩

theorem Body.congr {m d d' : MachineData} {blk : BitVec 64} (h : Body m blk d) (hd : d'.dmem = d.dmem) :
    Body m blk d' :=
  ⟨h.heap.congr hd, by rw [hd]; exact h.frame⟩

omit [AllocModel] in
theorem VecAt.congr {m d d' : MachineData} {blk : BitVec 64} {n : Nat} (h : VecAt m blk n d)
    (hd : d'.dmem = d.dmem) : VecAt m blk n d' := by
  unfold VecAt at *
  rw [hd]
  exact h

omit [AllocModel] in
/-- **Written elements kept** by writes outside them. -/
theorem Done.keep {m : MachineData} {blk : BitVec 64} {d d' : DataMem} {c : Nat} (h : Done m blk d c)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ i < 16 * c, ¬X (blk + BitVec.ofNat 64 i)) :
    Done m blk d' c := by
  intro q hq
  obtain ⟨h0, h1⟩ := h q hq
  refine ⟨(hf.word fun i hi => ?_).trans h0, (hf.word fun i hi => ?_).trans h1⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hX _ (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hX _ (by omega)

variable [XHostV]

/-- **The table's words** as at the entry. -/
theorem tab_keep {m d : MachineData} {blk : BitVec 64} (hpre : Pre m) (hb : Body m blk d) {i h : Nat}
    (hi : i < nOf m) (hh : h < 2) :
    word d.dmem (tabOf m + BitVec.ofNat 64 (16 * i + 8 * h)) = tabW m i h := by
  have hwn := hpre.stk.wNw
  have bnw := base_nw (self := ‹AllocModel›)
  refine hb.frame.word fun j hj hx => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  rcases hx with hx | hx | hx
  · by_cases hc : capOf m = 0
    · rw [hc] at hx; exact inR_empty hx
    · obtain ⟨-, -, hF, -⟩ := hb.heap.h1 hc
      exact RustAlloc.not_fresh hF (hpre.tMap _ (by omega)) hx
  · exact not_inRange_of_apart hpre.tG hpre.tNw bnw (by omega) hx
  · exact not_inRange_of_apart (hpre.tW.mono (Nat.le_refl _) (by omega)) hpre.tNw (hwn.mono (by omega)) (by omega)
      hx

/-- **`G_SPILL`** at `T`, from the image. -/
theorem tbl {m : MachineData} (hpre : Pre m) : BytesAt m.dmem T ImageFacts.gSpill :=
  Loaded.bytesAt hpre.img (by decide +kernel)

theorem tbl_map {m : MachineData} (hpre : Pre m) : Mapped m.dmem T 16 := Mapped.of_bytesAt (tbl hpre)

theorem tbl_words {m : MachineData} (hpre : Pre m) :
    word m.dmem T = BitVec.ofNat 64 VecLanes.G0 ∧ word m.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 :=
  ImageFacts.gSpill_words (tbl hpre)

end

end

end X86.Pilot.MlFold
