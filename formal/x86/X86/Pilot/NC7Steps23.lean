module

public import X86.Pilot.NC7Steps22

/-!
# `New_call_7`: what the round loop keeps

The round loop and its callees write the frame and windows, the state, `u` and the output (`WR`); `RF` through such
a change (`RF.step`).
-/

namespace X86.Pilot.NC7Steps23

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2
  X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps17

@[expose] public section

variable [XHostV] [AllocModel]

/-- Where the round loop writes: the frame and windows, the state, `u`, the output. -/
def WR (m : MachineData) (sP uP oP : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (WB m) (WIN + 41712) q ∨ InRange sP 102400 q ∨ InRange uP 102400 q ∨ InRange oP (8 * lenOf m) q

/-- **The round loop's facts through a change at `WR` bytes** but `keep`'s byte, the frame's words kept. -/
theorem RF.step {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP oP : BitVec 64} {d d' : MachineData}
    (h : RF m g sP uP oP d) (hcf : CallFrame m (G m) (wsR m g sP uP oP) d')
    (hsp : rspOf d' = G m + BitVec.ofNat 64 8) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → WR m sP uP oP q) (hk : Kept d.dmem d'.dmem) (h23 : ¬X (G m + BitVec.ofNat 64 23)) :
    RF m g sP uP oP d' := by
  have htf := h.tf
  have hkm := htf.cf.kept
  have hgi := htf.hi
  have hB : ∀ q, X q → Out m d.dmem q ∨
      (InRange sP 102400 q ∨ InRange uP 102400 q ∨ InRange oP (8 * lenOf m) q) := fun q hq =>
    (hX q hq).elim (fun h' => .inl (.inl h')) .inr
  have hBm : ∀ q, (InRange sP 102400 q ∨ InRange uP 102400 q ∨ InRange oP (8 * lenOf m) q) →
      m.dmem.get? q = none := fun q hq => by
    rcases hm : m.dmem.get? q with _ | x
    · rfl
    · have hs : (m.dmem.get? q).isSome := by rw [hm]; rfl
      rcases hq with hq | hq | hq
      · exact absurd hq (notIn_none htf.sB.nw htf.sB.fresh hs)
      · exact absurd hq (notIn_none htf.uB.nw htf.uB.fresh hs)
      · exact absurd hq (notIn_none h.oB.nw h.oB.fresh hs)
  have hreg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hq => by
    rcases hX _ hq with h' | h' | h' | h'
    · exact not_inRange_of_apart hpre.fR.symm base_nw hpre.fNw hi (h'.mono (by omega))
    · exact not_inRange_of_apart htf.sB.rg.symm base_nw htf.sB.nw hi h'
    · exact not_inRange_of_apart htf.uB.rg.symm base_nw htf.uB.nw hi h'
    · exact not_inRange_of_apart h.oB.rg.symm base_nw h.oB.nw hi h'
  have hl := MallocKit.live_eq hf hreg
  have hBd : ∀ g', sOf m ≤ g' → g' < g → ∀ i < 8 * lenOf m,
      ¬(InRange sP 102400 (word d.dmem (slot m g' + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) ∨
        InRange uP 102400 (word d.dmem (slot m g' + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) ∨
        InRange oP (8 * lenOf m) (word d.dmem (slot m g' + BitVec.ofNat 64 8) + BitVec.ofNat 64 i)) :=
    fun g' h1 h2 i hi hq => by
      have hb := (htf.done g' h1 h2).blk
      rcases hq with hq | hq | hq
      · exact not_inRange_of_apart (htf.sD g' h1 h2).symm hb.nw htf.sB.nw hi hq
      · exact not_inRange_of_apart (htf.uD g' h1 h2).symm hb.nw htf.uB.nw hi hq
      · exact not_inRange_of_apart (h.oD g' h1 h2).symm hb.nw h.oB.nw hi hq
  refine ⟨TF.stepB hpre htf hcf hsp hf hB hk h23 hBm hBd (hl sP) (hl uP) fun g' _ _ => hl _,
    ⟨h.oB.ne, h.oB.nw, h.oB.map.of_kept hk, h.oB.rg, h.oB.fresh, (hl oP).trans h.oB.lv⟩, h.os, h.ou,
    fun g' h1 h2 => ?_⟩
  rw [slot_wordB hpre hkm h1 (by omega) hf hB hBm (by decide)]
  exact h.oD g' h1 h2

end

end X86.Pilot.NC7Steps23
