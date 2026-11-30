module

public import X86.Pilot.WitPHFree2

/-!
# `Witness::prove`'s head: an owned vector by its header's words

`ownMove`: an owned vector's header copied elsewhere, its block apart from the copy. `ownOf`: an owned vector from
its header's words (capacity and length `n`, pointer `p`) and its block's facts.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)

@[expose] public section

section
variable [AllocModel]

/-- **An owned vector's header copied** to `v'`, its block apart from the copy. -/
theorem ownMove {m : MachineData} {d : DataMem} {v v' : BitVec 64} {xs : List V} (h : OwnV m d v xs)
    (h0 : word d v' = word d v) (h8 : word d (v' + BitVec.ofNat 64 8) = word d (v + BitVec.ofNat 64 8))
    (h16 : word d (v' + BitVec.ofNat 64 16) = word d (v + BitVec.ofNat 64 16))
    (hA : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * 16) v' 24) : OwnV m d v' xs := by
  obtain ⟨hV, hE, hF⟩ := h
  have hc : capAt d v' = capAt d v := by unfold capAt; rw [h0]
  have hp : ptrAt d v' = ptrAt d v := h8
  have hl : lenAt d v' = lenAt d v := by unfold lenAt; rw [h16]
  refine ⟨⟨by rw [hl, hc]; exact hV.le, by rw [hc]; exact hV.capOk, fun hc0 => ?_⟩, ?_, fun hc0 => ?_⟩
  · rw [hc] at hc0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := hV.own hc0
    exact ⟨o1, o2, o3, o4, o5, hA hc0⟩
  · rw [← hE]; unfold vecE; rw [hp, hl]
  · rw [hc] at hc0 ⊢; rw [hp]; exact hF hc0

/-- **An owned vector from its header's words.** -/
theorem ownOf {m : MachineData} {d : DataMem} {v p : BitVec 64} {n : Nat} {xs : List V}
    (h0 : word d v = BitVec.ofNat 64 n) (h8 : word d (v + BitVec.ofNat 64 8) = p)
    (h16 : word d (v + BitVec.ofNat 64 16) = BitVec.ofNat 64 n) (hn : n * 16 < 2 ^ 63) (hp0 : p ≠ 0)
    (hlv : live d p = some (n * 16)) (hM : Mapped d p (n * 16)) (hN : NoWrap p (n * 16))
    (hG : Apart p (n * 16) base size) (hA : Apart p (n * 16) v 24) (hF : FreshB m p (n * 16))
    (hE : esAt d p n = xs) : OwnV m d v xs := by
  have hc : capAt d v = n := by unfold capAt; rw [h0, BitVec.toNat_ofNat]; omega
  have hp : ptrAt d v = p := h8
  have hl : lenAt d v = n := by unfold lenAt; rw [h16, BitVec.toNat_ofNat]; omega
  refine ⟨⟨by rw [hl, hc]; exact Nat.le_refl _, by rw [hc]; exact hn, fun _ => ?_⟩, ?_, fun _ => ?_⟩
  · rw [hc, hp]; exact ⟨hp0, hlv, hM, hN, hG, hA⟩
  · unfold vecE; rw [hp, hl]; exact hE
  · rw [hc, hp]; exact hF

end

end

end X86.Pilot.WitPHead
