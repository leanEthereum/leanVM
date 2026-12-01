module

public import X86.Pilot.GrpOrdEntry

/-!
# `child::group_order`: what a step of the sort keeps

`SW`: the bytes a step of the sort may write (scratch and `len` in the frame, `order`'s block). `MemS.keep`: `MemS`
and the frame's other words through such writes. `fr_in`, `ob_fr`: frame bytes as offsets, and apart from `order`.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- A frame byte in a frame range, by offsets. -/
theorem fr_in {m : MachineData} (h : Pre m) {a n o : Nat} (ha : a + n ≤ 160) (ha' : a < 160) (ho : o < 160) :
    InRange (B m + BitVec.ofNat 64 a) n (B m + BitVec.ofNat 64 o) ↔ a ≤ o ∧ o < a + n := by
  have fn := h.frame.2.1
  unfold NoWrap at fn
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [fn, ha'])]; omega_only [fn, ha]),
    toNat_add_ofNat _ _ (by omega_only [fn, ha']), toNat_add_ofNat _ _ (by omega_only [fn, ho])]
  omega_only []

/-- `order`'s block is apart from the frame. -/
theorem ob_apart {m : MachineData} (h : Pre m) {ob : BitVec 64} {d : DataMem} (hF : Fresh m.dmem d ob (24 * nOf m))
    (hn : nOf m ≠ 0) : Apart ob (24 * nOf m) (B m) 160 :=
  AllocZeroed.fresh_apart hF (by omega) h.frame.1 (by decide) h.frame.2.1

theorem ob_fr {m : MachineData} (h : Pre m) {ob : BitVec 64} {d : DataMem} (hF : Fresh m.dmem d ob (24 * nOf m))
    (hn : nOf m ≠ 0) {o : Nat} (ho : o < 160) : ¬InRange ob (24 * nOf m) (B m + BitVec.ofNat 64 o) :=
  not_inRange_of_apart (ob_apart h hF hn).symm h.frame.2.1 hF.1 ho

/-- The bytes a step of the sort may write: the scratch and `starts` at 16 to 56 and `len` at 72 in the frame,
`order`'s block. -/
def SW (m : MachineData) (ob q : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 16) 40 q ∨ InRange (B m + BitVec.ofNat 64 72) 8 q ∨ InRange ob (24 * nOf m) q

/-- A frame word outside the scratch and `len`, kept. -/
theorem sw_word {m : MachineData} (h : Pre m) {ob : BitVec 64} {d : DataMem} (hF : Fresh m.dmem d ob (24 * nOf m))
    (hn : nOf m ≠ 0) {o : Nat} (ho : o + 8 ≤ 160) (ho' : o + 8 ≤ 16 ∨ (56 ≤ o ∧ o + 8 ≤ 72) ∨ 80 ≤ o) :
    ∀ j < 8, ¬SW m ob (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  intro j hj hx
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  rcases hx with hx | hx | hx
  · rw [fr_in h (by decide) (by decide) (by omega)] at hx; omega
  · rw [fr_in h (by decide) (by decide) (by omega)] at hx; omega
  · exact ob_fr h hF hn (by omega) hx

/-- **`MemS` through a step of the sort**, with the frame's words outside the scratch and `len`. -/
theorem MemS.keep {m : MachineData} (h : Pre m) (hn : nOf m ≠ 0) {ob : BitVec 64} {d d' : MachineData}
    (hM : MemS m ob d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → SW m ob q)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) :
    MemS m ob d' ∧ ∀ o, o + 8 ≤ 160 → (o + 8 ≤ 16 ∨ (56 ≤ o ∧ o + 8 ≤ 72) ∨ 80 ≤ o) →
      word d'.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) := by
  obtain ⟨ob0, hF, hlv, hlo⟩ := hM.blk.nz hn
  have bnw := base_nw (self := ‹AllocModel›)
  have hw : ∀ o, o + 8 ≤ 160 → (o + 8 ≤ 16 ∨ (56 ≤ o ∧ o + 8 ≤ 72) ∨ 80 ≤ o) →
      word d'.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho ho' => hf.word fun j hj hx => sw_word h hF hn ho ho' j hj (hX _ hx)
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun i hi hx => by
    rcases hX _ hx with hx | hx | hx
    · exact not_inRange_of_apart (h.wG.symm.mono (Nat.le_refl _) (by omega)) bnw (h.wNw.mono (by omega)) hi
        (inW h (lo := 16) (hi := 56) (by decide) (by decide) hx)
    · exact not_inRange_of_apart (h.wG.symm.mono (Nat.le_refl _) (by omega)) bnw (h.wNw.mono (by omega)) hi
        (inW h (lo := 72) (hi := 80) (by decide) (by decide) hx)
    · exact not_inRange_of_apart hF.2.2.2.symm bnw hF.1 hi hx
  refine ⟨⟨⟨fun h0 => absurd h0 hn, fun _ => ⟨ob0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩,
    by rw [hl]; exact hlv, fun q hq => (hl q).trans (hlo q hq)⟩⟩, (hM.f.trans hf).mono fun q hq => ?_,
    hM.cf.keep hf (fun p hp j hj hx => ?_) hdf hk, fun p hp => ?_⟩, hw⟩
  · rcases hq with hq | hq
    · exact hq
    · rcases hX q hq with hx | hx | hx
      · exact .inr (.inl (inW h (lo := 16) (hi := 56) (by decide) (by decide) hx))
      · exact .inr (.inl (inW h (lo := 72) (hi := 80) (by decide) (by decide) hx))
      · exact .inr (.inr (fresh_none hF hx))
  · have ho := ws_off hp
    exact sw_word h hF hn (by omega) (by omega) j hj (hX _ hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (hw 56 (by decide) (by decide)).trans (hM.vec (56, _) (by simp))
    · exact (hw 64 (by decide) (by decide)).trans (hM.vec (64, _) (by simp))

end

end

end X86.Pilot.GrpOrd
