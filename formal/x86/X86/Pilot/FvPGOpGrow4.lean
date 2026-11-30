module

public import X86.Pilot.FvPGOpGrow3

/-!
# `leanvm_fv_prove`'s guest: after `grow_one`

`gx`: `grow_one`'s frame on the instructions' vector (`growPost`). `gx_frame`: it misses every frame byte but the
header's; `gx_wr`: its bytes are writable or not data memory at the entry, off the caller's words; `gx_new`: the
new block is not data memory at the entry.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Pilot.GrowKit
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **`grow_one`'s frame** on the vector at 480, from `d1` to `d2`. -/
def gx (m d1 d2 : MachineData) (q : BitVec 64) : Prop :=
  InRange (fa m 480) 16 q ∨ InRange (ptrAt d1.dmem (fa m 480)) (blkAt d1.dmem (fa m 480) 40) q ∨
    InRange (ptrAt d2.dmem (fa m 480)) (ncap 40 (capAt d1.dmem (fa m 480)) * 40) q ∨ InRange base size q ∨
    InRange (GrowOne.W d1) (stack + 216) q

omit [XHost] in
/-- The old block's bytes are not data memory at the entry. -/
theorem old_none {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8} {d1 : MachineData}
    (hls : LS m i hd ops rest d1) {q : BitVec 64} (hq : (m.dmem.get? q).isSome) :
    ¬InRange (ptrAt d1.dmem (fa m 480)) (blkAt d1.dmem (fa m 480) 40) q := by
  unfold blkAt
  split
  · intro h; unfold InRange at h; omega
  · next hc => exact ByteVecKit.fresh_not (hls.fr hc) hq

omit [XHost] in
/-- The new block's bytes are not data memory at the entry. -/
theorem new_none {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8} {d1 d2 : MachineData}
    (hls : LS m i hd ops rest d1) (hk1 : Kept m.dmem d1.dmem) {n : Nat}
    (hMv : Moved d1.dmem d2.dmem (ptrAt d1.dmem (fa m 480)) (blkAt d1.dmem (fa m 480) 40) (ptrAt d2.dmem (fa m 480))
      n 8) {q : BitVec 64} (hq : (m.dmem.get? q).isSome) : ¬InRange (ptrAt d2.dmem (fa m 480)) n q :=
  hMv.not_new (hk1 _ hq) (old_none hls hq)

/-- A byte not data memory at the entry: writable or not, off the caller's words. -/
theorem none_wr (hpre : Pre K Kn M m) {q : BitVec 64} (hq : m.dmem.get? q = none) :
    (InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ ∀ j < 56, q ≠ SA m + BitVec.ofNat 64 j := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  refine ⟨.inr hq, fun j hj e => ?_⟩
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (c := 48) (by omega)
  have : (SA m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 48 + j :=
    (toNat_add_ofNat _ _ (by rw [hsa]; omega)).trans (by rw [hsa])
  have hd := win_data hpre (q := SA m + BitVec.ofNat 64 j) (by rw [this, n4]; omega)
  rw [← e, hq] at hd
  cases hd

/-- **`grow_one`'s frame misses the frame** but the vector's header. -/
theorem gx_frame (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {d1 d2 : MachineData} (hls : LS m i hd ops rest d1) (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    (hMv : Moved d1.dmem d2.dmem (ptrAt d1.dmem (fa m 480)) (blkAt d1.dmem (fa m 480) 40) (ptrAt d2.dmem (fa m 480))
      (ncap 40 (capAt d1.dmem (fa m 480)) * 40) 8)
    {o : Nat} (ho : o < 19608) (ho' : o < 480 ∨ 496 ≤ o) : ¬gx m d1 d2 (fa m o) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have fo := FvPNode.fa_nat hpre (o := o) (by omega)
  have f480 := FvPNode.fa_nat hpre (o := 480) (by omega)
  have hw1 := w1_nat hpre hsp1
  have hd0 : (m.dmem.get? (fa m o)).isSome := win_data hpre (by rw [fo, n4]; omega)
  have hb := base_nw (self := ‹AllocModel›)
  rw [NoWrap] at hb
  rintro (h | h | h | h | h)
  · rw [inRange_iff (by rw [f480]; omega), f480, fo] at h; omega
  · exact old_none hls hd0 h
  · exact new_none hls hk1 hMv hd0 h
  · rw [inRange_iff hb, fo] at h; rw [n4] at n9; omega
  · rw [inRange_iff (by rw [hw1]; omega), hw1, fo] at h; omega

/-- **`grow_one`'s bytes**: writable or not data memory at the entry, off the caller's words. -/
theorem gx_wr (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {d1 d2 : MachineData} (hls : LS m i hd ops rest d1) (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    (hMv : Moved d1.dmem d2.dmem (ptrAt d1.dmem (fa m 480)) (blkAt d1.dmem (fa m 480) 40) (ptrAt d2.dmem (fa m 480))
      (ncap 40 (capAt d1.dmem (fa m 480)) * 40) 8) {q : BitVec 64} (h : gx m d1 d2 q) :
    (InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ ∀ j < 56, q ≠ SA m + BitVec.ofNat 64 j := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have f480 := FvPNode.fa_nat hpre (o := 480) (by omega)
  have hw1 := w1_nat hpre hsp1
  have hb := base_nw (self := ‹AllocModel›)
  rw [NoWrap] at hb
  rcases h with h | h | h | h | h
  · rw [inRange_iff (by rw [f480]; omega), f480] at h
    exact win_q2 hpre (by rw [n4]; omega) (by omega)
  · refine none_wr hpre ?_
    cases e : m.dmem.get? q with
    | none => rfl
    | some y => exact absurd h (old_none hls (by rw [e]; rfl))
  · refine none_wr hpre ?_
    cases e : m.dmem.get? q with
    | none => rfl
    | some y => exact absurd h (new_none hls hk1 hMv (by rw [e]; rfl))
  · refine ⟨.inl ⟨(base, size), by simp [wrL], h⟩, fun j hj e => ?_⟩
    have hsa : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (c := 48) (by omega)
    have : (SA m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 48 + j :=
      (toNat_add_ofNat _ _ (by rw [hsa]; omega)).trans (by rw [hsa])
    rw [e, inRange_iff hb, this] at h
    rw [n4] at n9
    omega
  · rw [inRange_iff (by rw [hw1]; omega), hw1] at h
    exact win_q2 hpre (by rw [n4]; omega) (by omega)

end

end

end X86.Pilot.FvPG
