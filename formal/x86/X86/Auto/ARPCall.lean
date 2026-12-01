module

public import X86.Auto.ARPJ

/-!
# `add_round_poly`: `add_scalar`'s effect as the call rule takes it

`callEff`: `add_scalar`'s postcondition (`AddScalar.Post`, its frame `Fr`) as writes inside the window, the registry,
bytes that were not data memory at the call, and the outer ranges `J` (the erased bytes: `self`'s last 232 and the
entry's block, then the blocks the earlier calls allocated), and the data memory outside `J` kept.
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf lenM capM ptrM blkM eqOf t0 Tr doneL fixOf geo)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- The current block's cell: apart from the window, the coefficients and the registry. -/
theorem curBlk (hcl : RoundPoly.Pre m) {d : DataMem} {ds : List (List (BitVec 64))} (htr : Tr m d ds)
    (hc : capAt d (vOf m) ≠ 0) :
    Apart (ptrAt d (vOf m)) (capAt d (vOf m) * 16) (W 648 m) (stack + 656) ∧
      Apart (ptrAt d (vOf m)) (capAt d (vOf m) * 16) (xsP m) (16 * nOf m) ∧
      Apart (ptrAt d (vOf m)) (capAt d (vOf m) * 16) base size := by
  obtain ⟨-, -, -, o4, o5, -⟩ := htr.vec.own hc
  have hxB : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (xsP m) (16 * nOf m) := fun hc => (hcl.xB hc).symm
  refine ⟨RoundPoly.curApart htr.old htr.vec hc hcl.stk.wNw (by omega) fun q h1 h2 => RoundPoly.inW hcl h1 h2,
    RoundPoly.curApart htr.old htr.vec hc hcl.xN (by have := hcl.n1; omega) fun q h1 h2 =>
      RoundPoly.inMapped hcl hcl.xM hcl.xN hxB h1 h2, o5⟩

/-- **`add_scalar`'s effect**: see the file header. -/
theorem callEff (hcl : RoundPoly.Pre m) {J : List (BitVec 64 × Nat)} {d1 d2 : MachineData}
    {ds : List (List (BitVec 64))} (htr : Tr m d1.dmem ds) (hs : reg d1 .rdi = selfOf m) (hq : AddScalar.Post d1 d2)
    (hj : ∀ a, (XB m a ∨ m.dmem.get? a = none) → ¬InRange (W 648 m) (stack + 656) a → ¬InRange base size a →
      ¬InRange (xsP m) (16 * nOf m) a → d1.dmem.get? a = none ∨ InOuter J a) :
    (SameOutside d1.dmem d2.dmem fun a => InRange (W 384 d1) (stack + 384) a ∨ InRange base size a ∨
        d1.dmem.get? a = none ∨ InOuter J a) ∧
      ∀ q, ¬InOuter J q → (d1.dmem.get? q).isSome → (d2.dmem.get? q).isSome := by
  have hsv : AddScalar.selfOf d1 = selfOf m := hs
  have hvv : AddScalar.vOf d1 = vOf m := by unfold AddScalar.vOf RoundPoly.vOf; rw [hsv]
  obtain ⟨-, -, hV2, hel2, hR, hF, hS⟩ := hq
  unfold AddScalar.ptrM AddScalar.blkM at hR hS
  unfold AddScalar.Fr AddScalar.ptrM AddScalar.blkM at hF
  rw [hvv] at hV2 hel2 hR hS hF
  rw [hsv] at hF
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, -⟩ := geo hcl
  have hn := hcl.n1
  -- self's last 232 bytes
  have hself : ∀ a, InRange (selfOf m + 24#64) 232 a → d1.dmem.get? a = none ∨ InOuter J a := fun a h => by
    have hsn := hcl.sN
    unfold NoWrap at hsn
    have e : (selfOf m + BitVec.ofNat 64 24).toNat = (selfOf m).toNat + 24 := RoundPoly.add_nat (by omega_only [hsn])
    have h' := h
    rw [inRange_iff (by rw [e]; omega_only [hsn]), e] at h'
    refine hj a (.inl (.inl h)) ?_ ?_ ?_
    · rw [inRange_iff (by omega_only [w0])]
      omega_only [h', sW]
    · rw [inRange_iff b0]
      omega_only [h', sG]
    · rw [inRange_iff x0]
      omega_only [h', xS]
  -- the block at `d1`
  have hblk : ∀ a, InRange (ptrAt d1.dmem (vOf m)) (blkAt d1.dmem (vOf m) 16) a →
      d1.dmem.get? a = none ∨ InOuter J a := fun a h => by
    by_cases hc : capAt d1.dmem (vOf m) = 0
    · unfold blkAt at h
      simp only [hc, ↓reduceIte] at h
      unfold InRange at h
      omega
    · unfold blkAt at h
      simp only [hc, ↓reduceIte] at h
      obtain ⟨cW, cX, cG⟩ := curBlk hcl htr hc
      obtain ⟨-, -, -, o4, -, -⟩ := htr.vec.own hc
      have h' := (inRange_iff o4).mp h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
      refine hj _ (htr.old i (by omega_only [hi]) |>.imp (fun h => .inr h) id) ?_ ?_ ?_
      · unfold Apart at cW
        rw [inRange_iff (by omega_only [w0])]
        rw [toNat_add_ofNat _ _ (by unfold NoWrap at o4; omega_only [o4, hi])]
        omega_only [cW, hi]
      · unfold Apart at cG
        rw [inRange_iff b0]
        rw [toNat_add_ofNat _ _ (by unfold NoWrap at o4; omega_only [o4, hi])]
        omega_only [cG, hi]
      · unfold Apart at cX
        rw [inRange_iff x0]
        rw [toNat_add_ofNat _ _ (by unfold NoWrap at o4; omega_only [o4, hi])]
        omega_only [cX, hi]
  have hnone : ∀ {a : BitVec 64}, d1.dmem.get? a = none ∨ InOuter J a →
      Std.ExtHashMap.get? d1.dmem a = none ∨ InOuter J a := id
  refine ⟨hF.mono fun a h => ?_, fun q hq h => ?_⟩
  · rcases h with h | h | h | h | h
    · rcases hself a h with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · rcases hblk a h with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · by_cases hc2 : capAt d2.dmem (vOf m) = 0
      · rw [hc2] at h
        unfold InRange at h
        omega
      · obtain ⟨-, -, -, o4, -, -⟩ := hV2.own hc2
        have h' := (inRange_iff o4).mp h
        obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
        by_cases ho : InRange (ptrAt d1.dmem (vOf m)) (blkAt d1.dmem (vOf m) 16)
            (ptrAt d2.dmem (vOf m) + BitVec.ofNat 64 i)
        · rcases hblk _ ho with h | h
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl (hR.1 i hi ho)))
    · exact .inr (.inl h)
    · exact .inl h
  · refine hS.2.1 q (fun ho => ?_) h
    rcases hblk q ho with h' | h'
    · rw [h'] at h
      cases h
    · exact hq h'

end

end

end X86.Auto.ARP
