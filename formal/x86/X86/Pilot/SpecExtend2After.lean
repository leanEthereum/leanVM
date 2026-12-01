module

public import X86.Pilot.SpecExtend2Res
public meta import X86.Sym

/-!
# `Vec<F128>::spec_extend` from a slice: after `reserve`

`afterR`: `reserve`'s `Post` over the entry's names (`AfterR`): the room (`room_of_reserve`, carried to the entry by
`Room.pre`), one frame for both of its cases, the callee-saved registers, the data memory kept outside the old
buffer. Also where the new buffer lies.
-/

namespace X86.Pilot.SpecExtend2

open X86.Sym X86.Code.F.Spec_extend_a429291e X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit
open X86.Pilot.SpecExtend (apart_left apart_in nw_in)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- What `reserve` leaves, over the entry's names. -/
structure AfterR (m : MachineData) (st1 st2 : MachineState) : Prop where
  room : Room 16 (nOf m) m.dmem st2.data.dmem (selfOf m)
  f : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (selfOf m) 16 q ∨ Old m q ∨
    InRange (ptrW st2.data.dmem (selfOf m)) (capW st2.data.dmem (selfOf m) * 16) q ∨ InRange base size q ∨
    InRange (WS m) (stack + 216) q)
  regs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r
  data : ∀ q, ¬Old m q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome
  df : st2.data.df = st1.data.df

theorem afterR {k : Nat} {m : MachineData} (h : Pre m) {st1 st2 : MachineState} (hA : AtR k m st1)
    (hq : Reserve.Post 8 16 st1.data st2.data) : AfterR m st1 st2 := by
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have N := rNames h hA
  have hpre := resPre h hA
  have hc0 := atR_hdr h hA (o := 0) (by decide)
  rw [BitVec.add_zero] at hc0
  have hle : lenW st1.data.dmem (Reserve.selfOf st1.data) ≤ capW st1.data.dmem (Reserve.selfOf st1.data) := by
    unfold lenW capW; rw [N.self, atR_hdr h hA (by decide), hc0]; exact h.hdr.lenle
  have hR := room_of_reserve hpre (by decide) (by decide) hle hq
  rw [N.add, N.self] at hR
  obtain ⟨hno, hyes, hsv⟩ := hq
  rw [N.ptr, N.osz] at hsv
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have wG := h.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW wG
  have hf : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (selfOf m) 16 q ∨ Old m q ∨
      InRange (ptrW st2.data.dmem (selfOf m)) (capW st2.data.dmem (selfOf m) * 16) q ∨ InRange base size q ∨
      InRange (WS m) (stack + 216) q) := by
    by_cases hg : Reserve.grows st1.data
    · obtain ⟨hcw, -, hf⟩ := hyes hg
      rw [N.self, N.ptr, N.osz, N.win] at hf
      rw [N.self] at hcw
      have hfit := (hpre.fit hg).2
      have hcap : capW st2.data.dmem (selfOf m) = Reserve.newCap 16 st1.data := by
        unfold capW
        rw [hcw, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      rw [← hcap] at hf
      exact hf
    · obtain ⟨-, hf⟩ := hno hg
      rw [N.win] at hf
      exact hf.mono fun q hq => .inr (.inr (.inr (.inr hq)))
  refine ⟨hR.pre hA.f hA.k1 (fun i hi hx => ?_) (fun i hi hx => ?_) (fun i hi hx => ?_), hf, hsv.1, hsv.2.1,
    hsv.2.2⟩
  · rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  · have hl := h.hdr.lenle
    have hc : capOf m ≠ 0 := by
      intro h0
      unfold capOf at h0
      rw [h0] at hl
      have : lenW m.dmem (selfOf m) = 0 := by omega
      rw [this] at hi
      omega
    obtain ⟨-, -, -, hnw, -, hw, -⟩ := h.hdr.own hc
    unfold NoWrap at hnw
    unfold Apart at hw
    unfold capOf at hc
    rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega

omit [XHostV] in
/-- The new buffer misses data of the entry outside the old buffer. -/
theorem newNot {m : MachineData} {d : DataMem} (hr : Room 16 (nOf m) m.dmem d (selfOf m)) {a : BitVec 64} {k : Nat}
    (hm : Mapped m.dmem a k) (ha : NoWrap a k) (hO : ∀ i < k, ¬Old m (a + BitVec.ofNat 64 i)) :
    ∀ i < k, ¬InRange (ptrW d (selfOf m)) (capW d (selfOf m) * 16) (a + BitVec.ofNat 64 i) := by
  intro i hi hx
  by_cases hc : capW d (selfOf m) * 16 = 0
  · rw [hc] at hx
    exact absurd hx (Nat.not_lt_zero _)
  · obtain ⟨-, hnw, -, -, -⟩ := hr.buf (by omega)
    exact not_inRange_of_apart (hr.apart hm ha (by omega) (by omega) hO).symm ha hnw hi hx

end

end

end X86.Pilot.SpecExtend2
