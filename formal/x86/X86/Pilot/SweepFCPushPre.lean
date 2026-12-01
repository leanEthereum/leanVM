module

public import X86.Pilot.SweepFCDefs

/-!
# `cpu::finish_claims`: `push_claim`'s precondition at a call

At a call of `push_claim` from the frame's base (RSP `B m0`, RDI the header `hv m0`, RSI and RDX the placements), the
callee's precondition from `Mem` and the point's facts (`pushPre`); small lemmas on bytes that were not data memory
(`apart_none`, `notIn_none`) and on the stack's parts (`apart_sub2`, `win_part`).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

/-- Bytes that are not data memory are apart from data memory. -/
theorem apart_none {d : DataMem} {p a : BitVec 64} {n k : Nat}
    (hp : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hpN : NoWrap p n) (ha : Mapped d a k) (hn : 0 < n)
    (hk : 0 < k) : Apart p n a k :=
  apart_of_out hpN hn hk fun i hi hin => by
    obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
    have := ha i hi
    rw [e, hp j hj] at this
    exact absurd this (by decide)

/-- A byte of data memory is not in a range that is not. -/
theorem notIn_none {d : DataMem} {p a : BitVec 64} {n : Nat}
    (hp : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (ha : (d.get? a).isSome) : ¬InRange p n a := fun hin => by
  obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
  rw [e, hp j hj] at ha
  exact absurd ha (by decide)

/-- Apart from a range, apart from a part of it. -/
theorem apart_sub2 {a W b : BitVec 64} {n N k : Nat} (h : Apart a n W N) (h1 : W.toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ W.toNat + N) : Apart a n b k := by
  unfold Apart at *
  omega

/-- A range data memory at the entry stays data memory. -/
theorem mapped_keep {d0 d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d0 a n) (hk : Kept d0 d) : Mapped d a n :=
  h.of_kept hk

variable [AllocModel]

/-- A part of the stack: data memory, not wrapping, apart from the registry. -/
theorem win_part [XHostV] {m0 : MachineData} (hpre : Pre m0) {d : DataMem} (hk : Kept m0.dmem d) {b : BitVec 64}
    {n : Nat} (h1 : (W0 m0).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (W0 m0).toNat + (stack + 488)) :
    Mapped d b n ∧ NoWrap b n ∧ Apart b n base size := by
  obtain ⟨a, c⟩ := part_ok hpre.wM hpre.wN hk h1 h2
  exact ⟨a, c, apart_in' hpre.wG h1 h2⟩
where
  apart_in' {W b : BitVec 64} {N n : Nat} (h : Apart W N base size) (h1 : W.toNat ≤ b.toNat)
      (h2 : b.toNat + n ≤ W.toNat + N) : Apart b n base size := by
    unfold Apart at *
    omega

/-- The vector's block is apart from data memory at the entry. -/
theorem blk_apart {m0 : MachineData} {ps : List (CE × BitVec 64)} {d : DataMem} {v : BitVec 64}
    (h : VecOk m0 ps d v) (hc : capAt d v ≠ 0) {a : BitVec 64} {k : Nat} (ha : Mapped m0.dmem a k) (hk : 0 < k) :
    Apart (ptrAt d v) (capAt d v * 32) a k :=
  apart_none (h.blk hc) (h.vec.own hc).2.2.2.1 ha (by omega) hk

/-- **`push_claim`'s precondition** at a call from the frame's base: the header `hv m0`, the placements, the point's
facts at the call. -/
theorem pushPre [XHostV] {m0 d1 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)}
    (hcf : CallFrame m0 (B m0) (wsC m0) d1) (hM : Mem m0 ps d1.dmem) (hsp : rspOf d1 = B m0)
    (hdi : reg d1 .rdi = hv m0) (hsi : reg d1 .rsi = plOf m0) (hdx : reg d1 .rdx = plW m0) (hlen : ps.length ≤ 2 ^ 41)
    (hinb : PushClaim.slotOf (reg d1 .rcx) = none → (reg d1 .rcx).toNat < plenOf m0)
    (hptM : Mapped d1.dmem (reg d1 .r8) (16 * (reg d1 .r9).toNat))
    (hptN : NoWrap (reg d1 .r8) (16 * (reg d1 .r9).toNat))
    (hptW : Apart (reg d1 .r8) (16 * (reg d1 .r9).toNat) (W0 m0) (stack + 488))
    (hptG : Apart (reg d1 .r8) (16 * (reg d1 .r9).toNat) base size) (hn16 : 16 * (reg d1 .r9).toNat < 2 ^ 63) :
    PushClaim.Pre d1 := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  have hk := hcf.kept
  have hal := hpre.al
  have hs1 : (rspOf d1).toNat = (rspOf m0).toNat - 176 := by rw [hsp, hB]
  have hW1 : (MallocKit.W 280 d1).toNat = (rspOf m0).toNat - 176 - (stack + 280) := by
    unfold MallocKit.W
    rw [toNat_below (by omega_only [hs1, h0]), hs1]
  have hv1 : (hv m0).toNat = (rspOf m0).toNat - 152 := by
    unfold hv
    rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0]), hB]
    omega_only [h0]
  have hW2 : (PushClaim.W d1).toNat = (rspOf m0).toNat - 176 - (stack + 280) := hW1
  have hvO : PushClaim.vOf d1 = hv m0 := hdi
  have hplO : PushClaim.plOf d1 = plOf m0 := hsi
  have hplen : PushClaim.plenOf d1 = plenOf m0 := by unfold PushClaim.plenOf plenOf; rw [hdx]
  have hwin := win_part hpre hk (b := MallocKit.W 280 d1) (n := stack + 288) (by omega_only [hW1, hW, h0])
    (by omega_only [hW1, hW, h0])
  have hvw := win_part hpre hk (b := hv m0) (n := 24) (by omega_only [hv1, hW, h0]) (by omega_only [hv1, hW, h0])
  have plen := hpre.plen
  refine { stk := ⟨by omega_only [hs1, h0], hwin.1, hwin.2.1, hwin.2.2, hcf.df.trans hpre.df⟩
           al := by rw [hs1]; omega_only [hal, h0]
           vM := by rw [hvO]; exact hvw.1
           vN := by rw [hvO]; exact hvw.2.1
           vG := by rw [hvO]; exact hvw.2.2
           vW := by
             rw [hvO]
             unfold Apart
             show _ ∨ (MallocKit.W 280 d1).toNat + _ ≤ _
             omega_only [hv1, hW1, h0]
           vec := by rw [hvO]; exact hM.ok.vec
           bW := fun hc => by
             have hc' : capAt d1.dmem (hv m0) ≠ 0 := by rw [← hvO]; exact hc
             have := blk_apart hM.ok hc' (mapped_sub hpre.wM hpre.wN (b := MallocKit.W 280 d1) (n' := stack + 288)
               (by omega_only [hW1, hW, h0]) (by omega_only [hW1, hW, h0])) (by omega)
             unfold PushClaim.ptrM PushClaim.capM
             rw [hvO]
             exact this
           fit := fun he => by
             have hl : PushClaim.lenM d1 = ps.length := by unfold PushClaim.lenM; rw [hvO]; exact hM.ok.len
             rw [hl] at he
             rw [← he]
             unfold ncap GrowAmortized.minNZ
             simp only [show ¬(32 = 1) from by decide, show 32 < 1025 from by decide, ↓reduceIte]
             omega_only [hlen]
           plM := by rw [hplO, hplen]; exact hpre.qM.of_kept hk
           plN := by rw [hplO, hplen]; exact hpre.qN
           plW := by
             rw [hplO, hplen]
             exact apart_sub2 hpre.qW (by omega_only [hW2, hW, h0]) (by omega_only [hW2, hW, h0])
           inb := fun h => by rw [hplen]; exact hinb h
           inq := fun _ => by rw [hplen]; omega
           n16 := hn16
           ptM := hptM
           ptN := hptN
           ptW := apart_sub2 hptW (by omega_only [hW2, hW, h0]) (by omega_only [hW2, hW, h0])
           ptG := hptG }

end

end X86.Pilot.SweepFC
