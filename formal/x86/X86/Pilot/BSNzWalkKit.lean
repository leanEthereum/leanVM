module

public import X86.Pilot.BSNzAllocKit

/-!
# `deferred::bytecode_sums`: cuts through steps writing only the stack

`live_W`, `NFix.walk`, `NBlk.walkW` (a block's words), `RFix.walk`, `RBlk.walk`: what the cuts keep through steps
(walks, callees) whose writes stay in the stack below the return address.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [XHostV] [AllocModel]

/-- The registry through steps writing only the stack below the return address. -/
theorem live_W {D : Nat} {m : MachineData} (hpre : Pre D m) {d d' : DataMem}
    (hf : SameOutside d d' (InRange (W D m) (Kw D + 224))) : ∀ q, live d' q = live d q :=
  live_eq hf fun i hi h => by
    have b0 := base_nw (self := ‹AllocModel›)
    have g := hpre.wG
    have wn := hpre.wNw
    unfold NoWrap at b0 wn
    unfold Apart at g
    rw [inRange_iff (by omega_only [wn]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    omega_only [h, g, hi]

/-- `NFix` through steps writing only the stack below the return address. -/
theorem NFix.walk {D : Nat} {m : MachineData} (hpre : Pre D m) {d d1 : MachineData} (h : NFix D m d)
    (hf : SameOutside d.dmem d1.dmem (InRange (W D m) (Kw D + 224))) (hsp : rspOf d1 = B m + BitVec.ofNat 64 16)
    (hcf : CallFrame m (B m) (ws m) d1) (hout : word d1.dmem (B m + BitVec.ofNat 64 80) = outOf m) : NFix D m d1 :=
  ⟨hsp, hcf, (h.fr.trans hf).mono fun _ hq => hq.elim id .inl,
    fun q hq => (live_W hpre hf q).trans (h.lv q hq), hout⟩

/-- A block's words through steps writing only the stack below the return address. -/
theorem NBlk.walkW {D : Nat} {m : MachineData} (hpre : Pre D m) {q : BitVec 64} {n : Nat} {d d1 : DataMem}
    (h : NBlk m q n d) (hn : 0 < n) (hf : SameOutside d d1 (InRange (W D m) (Kw D + 224))) {i : Nat}
    (hi : i + 8 ≤ n) : word d1 (q + BitVec.ofNat 64 i) = word d (q + BitVec.ofNat 64 i) := by
  have hqn := h.fresh.1
  have hqw := h.apW hpre hn
  have wn := hpre.wNw
  unfold NoWrap at hqn wn
  unfold Apart at hqw
  have ea : (q + BitVec.ofNat 64 i).toNat = q.toNat + i := toNat_add_ofNat _ _ (by omega_only [hqn, hi])
  refine keepW hf (by omega_only [ea, hqn, hi]) fun x hx => ?_
  rw [inRange_iff (by omega_only [wn])] at hx
  rw [ea]
  omega_only [hx, hqw, hi]

/-- `RFix` through steps writing only the stack below the return address and keeping the frame's words at 72, 80
and 152 to 168. -/
theorem RFix.walk {D : Nat} {m : MachineData} (hpre : Pre D m) {w a : BitVec 64} {d d1 : MachineData}
    (h : RFix D m w a d) (hf : SameOutside d.dmem d1.dmem (InRange (W D m) (Kw D + 224))) (hk : Kept d.dmem d1.dmem)
    (hsp : rspOf d1 = B m + BitVec.ofNat 64 16) (hcf : CallFrame m (B m) (ws m) d1)
    (hfw : ∀ o, (o = 72 ∨ o = 80 ∨ o = 152 ∨ o = 160 ∨ o = 168) →
      word d1.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o)) :
    RFix D m w a d1 := by
  have hz := hpre.nz h.nz
  have hnw : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega_only [this]
  have hl := live_W hpre hf
  exact ⟨h.nf.walk hpre hf hsp hcf ((hfw 80 (by decide)).trans h.nf.out), h.nz,
    ⟨⟨(hfw 152 (by decide)).trans h.wts.hd.1, (hfw 160 (by decide)).trans h.wts.hd.2.1,
      (hfw 168 (by decide)).trans h.wts.hd.2.2⟩,
      h.wts.bk.keep hk (hl _), fun i hi j hj => (h.wts.bk.walkW hpre hnw hf (by omega_only [hi, hj])).trans
        (h.wts.val i hi j hj)⟩,
    h.bk.keep hk (hl _), h.apW, fun t ht j hj => (h.bk.walkW hpre (by decide) hf (by omega_only [ht, hj])).trans
      (h.av t ht j hj), (hfw 72 (by decide)).trans h.w72⟩

/-- `RBlk` through steps writing only the stack below the return address. -/
theorem RBlk.walk {D : Nat} {m : MachineData} (hpre : Pre D m) {w a r : BitVec 64} {d d1 : DataMem}
    (h : RBlk m w a r d) (hf : SameOutside d d1 (InRange (W D m) (Kw D + 224))) (hk : Kept d d1) : RBlk m w a r d1 :=
  ⟨h.bk.keep hk (live_W hpre hf _), h.apW, h.apA⟩

end

end X86.Pilot.BS
