module

public import X86.Pilot.RdStrFree

/-!
# `bytes::Reader::string`: `grow_amortized` at the push

At the call (RSP the frame's base, the header in RDI, `len = cap` in RSI, one byte at alignment one): `growPreG`, its
precondition from allocators that succeed; `growMem`, back from it: the loop memory `SM` again, the frame's words
kept, room for the byte.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

variable [AllocModel]

theorem hv_nat {m : MachineData} (hpre : Pre m) : (hv m).toNat = (rspOf m).toNat - 72 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold hv
  rw [toNat_add_ofNat _ _ (by omega), hB]
  omega

/-- `grow_amortized`'s window is the stack below the frame. -/
theorem gW {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) : GrowAmortized.W d1 = W m := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold GrowAmortized.W
  rw [hsp, toNat_below (by omega), hB, hW]
  omega

/-- The header's words through the call's writes (the return address). -/
theorem hdr_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (B m) 8)) {o : Nat}
    (ho : o + 8 ≤ 24) : word d' (hv m + BitVec.ofNat 64 o) = word d (hv m + BitVec.ofNat 64 o) :=
  hf.word fun j hj hq => by
    obtain ⟨hB, hW, h0, w0⟩ := geo hpre
    have hvn := hv_nat hpre
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hB, h0, w0, hW]),
      toNat_add_ofNat _ _ (by omega_only [hvn, h0, w0, hW, ho, hj])] at hq
    omega_only [hq, hvn, hB, h0, hW, w0]

/-- The registry through the call's writes. -/
theorem live_B {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (B m) 8)) :
    ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun j hj hq => by
    obtain ⟨hB, hW, h0, w0⟩ := geo hpre
    have g := wG hpre
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at g
    unfold NoWrap at b0
    rw [inRange_iff (by omega_only [hB, h0, w0, hW]), toNat_add_ofNat _ _ (by omega_only [b0, hj])] at hq
    omega_only [hq, hB, hW, h0, w0, g, hj]

/-- **`grow_amortized`'s precondition** at the push, from allocators that succeed. -/
theorem growPreG {m d1 : MachineData} (hpre : Pre m) {i : Nat} {d : DataMem} (hM : SM m i d) (hlt : i < nOf m)
    (hfull : i = capAt d (hv m)) (hrsp : rspOf d1 = B m) (hdi : reg d1 .rdi = hv m)
    (hsi : reg d1 .rsi = BitVec.ofNat 64 i) (hdx : reg d1 .rdx = BitVec.ofNat 64 1)
    (hcx : reg d1 .rcx = BitVec.ofNat 64 1) (hr8 : reg d1 .r8 = BitVec.ofNat 64 1)
    (hf : SameOutside d d1.dmem (InRange (B m) 8)) (hk : Kept d d1.dmem) (hdf : d1.df = false) :
    GrowAmortized.PreNN d1 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hGW := gW hpre hrsp
  have hvn := hv_nat hpre
  have hal := hpre.al
  have hk0 : Kept m.dmem d1.dmem := hM.kept.trans hk
  have hs1 : GrowAmortized.selfOf d1 = hv m := hdi
  have hc0 := hdr_keep hpre hf (o := 0) (by decide)
  rw [add_ofNat_zero] at hc0
  have hcap1 : GrowAmortized.capOf d1 = capAt d (hv m) := by
    unfold GrowAmortized.capOf capAt; rw [hs1, hc0]
  have hptr1 : GrowAmortized.ptrOf d1 = ptrAt d (hv m) := by
    unfold GrowAmortized.ptrOf ptrAt; rw [hs1, hdr_keep hpre hf (by decide)]
  have he1 : GrowAmortized.elemOf d1 = 1 := by unfold GrowAmortized.elemOf; rw [hr8]; rfl
  have ha1 : GrowAmortized.alignOf d1 = 1 := by unfold GrowAmortized.alignOf; rw [hcx]; rfl
  have hn32 := nOf_lt m
  have hl1 : GrowAmortized.lenOf d1 = i := by
    unfold GrowAmortized.lenOf; rw [hsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hd1 : GrowAmortized.addOf d1 = 1 := by unfold GrowAmortized.addOf; rw [hdx]; rfl
  have g := wG hpre
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at b0
  have hsM := part_ok (wMap hpre) (wNw hpre) hk0 (b := hv m) (n := 16) (by omega_only [hvn, hW, h0])
    (by omega_only [hvn, hW, h0, w0])
  have hWM := part_ok (wMap hpre) (wNw hpre) hk0 (b := W m) (n := stack + 208) (by omega_only [])
    (by omega_only [])
  have hcapOk := hM.vr.vec.capOk
  have hmn := GrowAmortized.minNZ_le 1
  refine ⟨⟨by rw [ha1]; decide, by rw [he1]; decide, by rw [hcap1, he1]; exact hcapOk,
    by rw [hrsp, hB]; omega_only [h0], by rw [hrsp, hB]; omega_only [hal, h0], by rw [hGW]; exact hWM.1,
    by rw [hGW]; exact hWM.2, by rw [hGW]; unfold Apart; omega_only [g], by rw [hs1]; exact hsM.1,
    by rw [hs1]; exact hsM.2, by rw [hs1]; unfold Apart; omega_only [g, hvn, hW, h0, w0],
    by rw [hs1, hGW]; unfold Apart; omega_only [hvn, hW, h0], fun hc => ?_, hdf⟩,
    by rw [hl1, hd1]; omega_only [hlt, hn32], ?_⟩
  · rw [hcap1] at hc
    rw [hcap1, hptr1, he1, hGW, hs1]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hM.vr.vec.own hc
    have hpos : 0 < capAt d (hv m) * 1 := by omega
    refine ⟨o1, by rw [live_B hpre hf]; exact o2, o3.of_kept hk, o4, o5, ?_, o6.mono (Nat.le_refl _) (by decide)⟩
    exact apart_of_out o4 hpos (by omega_only []) fun j hj hin => blk_not hM (wMap hpre j (by omega_only [hj])) hin
  · unfold GrowAmortized.newCap
    rw [he1, ha1, hcap1, hl1, hd1, Nat.mul_one, ← hfull]
    omega_only [hmn, hlt, hn32]

end

end X86.Pilot.RdStr
