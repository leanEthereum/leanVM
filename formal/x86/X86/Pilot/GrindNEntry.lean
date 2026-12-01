module

public import X86.Code.F.Grind_from_2ec41040
public import X86.Pilot.GrindNDefs
public import X86.Pilot.GrindNWalks
public import X86.Pilot.AddScalarAbs
public import X86.Cfg.Tac2
public meta import X86.Code.F.Grind_ce796b59
public meta import X86.Sym

/-!
# `ProverState::grind`: the entry and `grind_from`

The pushes and the call `grind_from(self, bits, 0)` (`wA`, `gfPre` its precondition), and the state back from it
(`Hd`: the nonce, the state the grind leaves).
-/

namespace X86.Pilot.GrindN

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrindNWalks
  X86.Code.F.Grind_ce796b59 X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.AddScalar (selfOf vOf keep_of inRange_le)

@[expose] public section

/-- `grind_from`'s label. -/
def gfL : Label := X86.Code.F.Grind_from_2ec41040.sym

variable [AllocModel] [XHostV]

/-- The frame's bytes lie in the stack window. -/
theorem B_in {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64} (h : InRange (B m) 32 q) :
    InRange (W (K + 32) m) (stack + K + 32) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -⟩ := geo hpre
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hB, hW, h0, w0, h, this]

/-- `self`'s first 256 bytes miss the frame. -/
theorem self_outB {K : Nat} {m : MachineData} (hpre : Pre K m) :
    ∀ i < 256, ¬InRange (B m) 40 (selfOf m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, -, -, -, -, -⟩ := geo hpre
  intro i hi
  rw [inRange_iff (by omega_only [hB, hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [s0, hi])]
  omega_only [hB, hW, h0, w0, s0, sW, hi]

/-- `grind_from`'s window is the stack window. -/
theorem wK {K : Nat} {m d : MachineData} (hpre : Pre K m) (hsp : rspOf d = B m) : W K d = W (K + 32) m := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold W
  rw [hsp, toNat_below (by omega_only [hB, h0]), hB, toNat_below (by omega_only [h0])]
  omega_only [h0]

/-- `self`'s words through writes to the frame. -/
theorem selfW {K : Nat} {m : MachineData} (hpre : Pre K m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (B m) 32)) {o : Nat} (ho : o + 8 ≤ 256) :
    word d (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => self_outB hpre (o + i) (by omega) (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact inRange_le h (by decide))

/-- **`grind_from`'s precondition** at the call, after writes to the frame only. -/
theorem gfPre {K : Nat} {m d : MachineData} (hpre : Pre K m) (hrdi : reg d .rdi = selfOf m)
    (hrsi : reg d .rsi = reg m .rsi) (hsp : rspOf d = B m) (hf : SameOutside m.dmem d.dmem (InRange (B m) 32))
    (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df) : GFPre K d := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, -, -, -, kG⟩ := geo hpre
  have hs : selfOf d = selfOf m := hrdi
  have hw := wK hpre hsp
  have hb : bitsOf d = bitsOf m := by unfold bitsOf; rw [hrsi]
  have ht : tIn d = tIn m := by
    unfold tIn
    rw [hs]
    exact tCut_congr fun o ho => selfW hpre hf (by omega)
  have rcW := hpre.rcW
  have rcN := hpre.rcNw
  have rcS := hpre.rcS
  unfold Apart at rcW rcS
  unfold NoWrap at rcN
  have al := hpre.al
  refine ⟨by rw [hb]; exact hpre.bits0, by rw [hb]; exact hpre.bits, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    by rw [ht]; exact hpre.n4, ?_, ?_, ?_, ?_, ?_, rcN, ?_, ?_⟩
  · rw [hsp, hB]; omega_only [h0]
  · rw [hw]; exact (hpre.stk.wMap.mono (by omega_only [])).of_kept hk
  · rw [hw]; exact hpre.stk.wNw.mono (by omega_only [])
  · rw [hw]; unfold Apart; omega_only [wG]
  · exact hdf.trans hpre.stk.df
  · rw [hsp, hB]; omega_only [h0, al]
  · rw [hs, ← BitVec.add_zero (selfOf m), selfW hpre hf (by decide), BitVec.add_zero]; exact hpre.ground
  · rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hk
  · rw [hs]; exact hpre.sN.mono (by decide)
  · rw [hs]; exact hpre.sG.mono (by decide) (Nat.le_refl _)
  · rw [hs, hw]; unfold Apart; omega_only [sW]
  · refine hpre.rcAt.of_sameOutside hf fun i hi h => ?_
    rw [rcBytes_length] at hi
    have h' := B_in hpre h
    rw [inRange_iff (by omega_only [hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [rcN, hi])] at h'
    omega_only [h', rcW, hi, hW, h0]
  · rw [hs]; unfold Apart; omega_only [rcS]
  · rw [hw]; unfold Apart; omega_only [rcW]

/-- The registry misses the frame. -/
theorem base_outB {K : Nat} {m : MachineData} (hpre : Pre K m) :
    ∀ i < size, ¬InRange (B m) 32 (base + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, -, -, wG, -, b0, -, -⟩ := geo hpre
  intro i hi h
  rw [inRange_iff (by omega_only [hB, hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
  omega_only [h, hB, hW, h0, wG, hi]

end

end X86.Pilot.GrindN
