module

public import X86.Pilot.SpecExtendGrow
public meta import X86.Sym

/-!
# `Vec<u8>::spec_extend` from a slice: back from `grow_amortized`

`fromG`: `grow_amortized`'s contract from allocators that succeed, its room (`room_of_grow`, carried to the entry by
`Room.pre`), the walk back (`wG`), then `fromAt17`.
-/

namespace X86.Pilot.SpecExtend

open X86.Sym X86.Code.F.Spec_extend_0f894c1a X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- What `grow_amortized` leaves, over the entry's names. -/
structure AfterG (m : MachineData) (st1 st2 : MachineState) : Prop where
  room : Room 1 (nOf m) m.dmem st2.data.dmem (selfOf m)
  f : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (selfOf m) 16 q ∨ Old m q ∨
    InRange (ptrW st2.data.dmem (selfOf m)) (capW st2.data.dmem (selfOf m) * 1) q ∨ InRange base size q ∨
    InRange (WS m) (stack + 200) q)
  regs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r
  data : ∀ q, ¬Old m q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome
  df : st2.data.df = st1.data.df
  rax : reg st2.data .rax = BitVec.allOnes 64

theorem afterG {k : Nat} {m : MachineData} (h : Pre m) {st1 st2 : MachineState} (hA : AtG k m st1)
    (hq : GrowAmortized.PostNN st1.data st2.data) : AfterG m st1 st2 := by
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hpre := growPre h hA
  have hs1 : GrowAmortized.selfOf st1.data = selfOf m := hA.rdi
  have hc0 := atG_hdr h hA (o := 0) (by decide)
  rw [BitVec.add_zero] at hc0
  have hcap1 : GrowAmortized.capOf st1.data = capOf m := by unfold GrowAmortized.capOf; rw [hs1, hc0]; rfl
  have hptr1 : GrowAmortized.ptrOf st1.data = ptrOf m := by
    unfold GrowAmortized.ptrOf; rw [hs1, atG_hdr h hA (by decide)]; rfl
  have hW1 : GrowAmortized.W st1.data = WS m := by
    unfold GrowAmortized.W
    rw [hA.rsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hF, hW]
    omega
  have he1 : GrowAmortized.elemOf st1.data = 1 := by unfold GrowAmortized.elemOf; rw [hA.r8]; rfl
  have hd1 : GrowAmortized.addOf st1.data = nOf m := by unfold GrowAmortized.addOf; rw [hA.rdx]; rfl
  have hl16 := atG_hdr h hA (o := 16) (by decide)
  have hlen : GrowAmortized.lenOf st1.data = lenW st1.data.dmem (GrowAmortized.selfOf st1.data) := by
    unfold GrowAmortized.lenOf lenW; rw [hs1, hl16, hA.rsi]
  have hle : lenW st1.data.dmem (GrowAmortized.selfOf st1.data) ≤
      capW st1.data.dmem (GrowAmortized.selfOf st1.data) := by
    unfold lenW capW; rw [hs1, hl16, hc0]; exact h.hdr.lenle
  have hosz : GrowAmortized.osz st1.data = oszW 1 m.dmem (selfOf m) := by
    unfold GrowAmortized.osz oszW; rw [hcap1, he1]; rfl
  have hR := room_of_grow hpre.pre hlen hle hpre.fit hq
  rw [he1, hd1, hs1] at hR
  obtain ⟨⟨hok, -, hsv⟩, hrax⟩ := hq
  obtain ⟨-, hcw, -, hf⟩ := hok hrax
  rw [hs1, hptr1, hosz, hW1] at hf
  rw [hptr1, hosz] at hsv
  have hcap2 : capW st2.data.dmem (selfOf m) * 1 = GrowAmortized.newCap st1.data * GrowAmortized.elemOf st1.data := by
    have := hR.capOk
    rw [he1]
    unfold capW
    rw [← hs1, hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h2 := hpre.fit
    rw [he1] at h2
    have ha : 1 ≤ GrowAmortized.alignOf st1.data := by rw [hpre.pre.al2]; exact Nat.one_le_two_pow
    omega
  rw [← hcap2] at hf
  -- carried to the entry
  have sN := h.hdr.sNw
  have sW := h.hdr.sW
  have wG := h.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW wG
  refine ⟨hR.pre hA.f hA.k1 (fun i hi hx => ?_) (fun i hi hx => ?_) (fun i hi hx => ?_), hf, hsv.1, hsv.2.1,
    hsv.2.2, hrax⟩
  · rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega
  · have hc : capOf m ≠ 0 := by
      have := h.hdr.lenle
      intro h0
      unfold capOf at h0
      rw [h0] at this
      have : lenW m.dmem (selfOf m) = 0 := by omega
      rw [this] at hi
      omega
    obtain ⟨-, -, -, hnw, -, hw, -⟩ := h.hdr.own hc
    have hl := h.hdr.lenle
    unfold NoWrap at hnw
    unfold Apart at hw
    unfold capOf at hc
    rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)] at hx; omega

end

end

end X86.Pilot.SpecExtend
