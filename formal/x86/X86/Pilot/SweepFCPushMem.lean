module

public import X86.Pilot.SweepFCPushPre

/-!
# `cpu::finish_claims`: the memory after a push

From `push_claim`'s `PostQ` at a call from the frame's base, the vector after the push (`pushMem`): the claim
`[cap, q, n, offset]` appended, `q` the point's fresh copy, every earlier copy kept and apart from the (possibly moved)
block; what the caller sees of the callee's writes (`Zp`: the header, the stack below the frame, the registry, bytes
that were not data memory, the old block).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

variable [AllocModel]

/-- What a push writes, as its caller sees it: the header, the stack below the frame, the registry, bytes that were
not data memory, the old block. -/
def Zp (m0 : MachineData) (d : DataMem) (a : BitVec 64) : Prop :=
  InRange (hv m0) 24 a ∨ InRange (W0 m0) (stack + 296) a ∨ InRange base size a ∨ d.get? a = none ∨
    InRange (ptrAt d (hv m0)) (blkAt d (hv m0) 32) a

/-- The pushed claim for the arguments at the call. -/
def ceOf (m0 d1 : MachineData) : CE :=
  ⟨offC m0.dmem (plOf m0) (reg d1 .rcx) (reg d1 .r9), (reg d1 .r9).toNat,
    bytesOf d1.dmem (reg d1 .r8) (16 * (reg d1 .r9).toNat)⟩

variable [XHostV]

/-- A range of the entry's data memory apart from the stack and the registry misses `Y`. -/
theorem notY {m0 : MachineData} (hpre : Pre m0) {a : BitVec 64} {n : Nat} (hM : Mapped m0.dmem a n)
    (hN : NoWrap a n) (hW : Apart a n (W0 m0) (stack + 488)) (hG : Apart a n base size) :
    ∀ i < n, ¬Y m0 (a + BitVec.ofNat 64 i) := by
  obtain ⟨hW0, hB, h0, w0, wG, b0⟩ := geo hpre
  intro i hi hy
  unfold NoWrap at hN
  unfold Apart at hW hG
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  rcases hy with h | h | h
  · rw [inRange_iff (by omega_only [w0]), e] at h
    omega_only [h, hW, hi]
  · rw [inRange_iff b0, e] at h
    omega_only [h, hG, hi]
  · have := hM i hi
    rw [h] at this
    exact absurd this (by decide)

/-- `push_claim`'s offset over the placements as at the entry. -/
theorem offC_keep {m0 : MachineData} (hpre : Pre m0) {d : DataMem} (hf : SameOutside m0.dmem d (Y m0))
    {c nn : BitVec 64} (hc : PushClaim.slotOf c = none → c.toNat < plenOf m0) :
    offC d (plOf m0) c nn = offC m0.dmem (plOf m0) c nn := by
  have hY := notY hpre hpre.qM hpre.qN hpre.qW hpre.qG
  have plen := hpre.plen
  have qN := hpre.qN
  unfold NoWrap at qN
  unfold offC
  split
  · rw [hf.word fun i hi => by
      have := hY (72 + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this]
  · rename_i hs
    have hcl := hc hs
    rw [hf.word fun i hi => by
      have := hY (16 * c.toNat + 8 + i) (by omega)
      rwa [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this]

omit [XHostV] in
/-- The old block is not the entry's data memory. -/
theorem old_none {m0 : MachineData} {ps : List (CE × BitVec 64)} {d : DataMem} {v : BitVec 64}
    (h : VecOk m0 ps d v) {a : BitVec 64} (ha : InRange (ptrAt d v) (blkAt d v 32) a) : m0.dmem.get? a = none := by
  unfold blkAt at ha
  split at ha
  · unfold InRange at ha; omega
  · rename_i hc
    obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange ha
    rw [e]
    exact h.blk hc j hj

/-- `Zp` lies in `Y`. -/
theorem zp_y {m0 d1 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)} (hM : Mem m0 ps d1.dmem)
    (hk : Kept m0.dmem d1.dmem) {a : BitVec 64} (h : Zp m0 d1.dmem a) : Y m0 a := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  have hv1 : (hv m0).toNat = (rspOf m0).toNat - 152 := by
    unfold hv
    rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0]), hB]
    omega_only [h0]
  rcases h with h | h | h | h | h
  · refine .inl ?_
    rw [inRange_iff (by omega_only [hv1, h0, w0])] at h
    rw [inRange_iff (by omega_only [w0])]
    omega_only [h, hv1, hW, h0]
  · refine .inl ?_
    rw [inRange_iff (by omega_only [w0])] at h
    rw [inRange_iff (by omega_only [w0])]
    omega_only [h]
  · exact .inr (.inl h)
  · refine .inr (.inr ?_)
    cases hx : m0.dmem.get? a with
    | none => rfl
    | some x =>
      have := hk a (by rw [hx]; rfl)
      rw [h] at this
      exact absurd this (by decide)
  · exact .inr (.inr (old_none hM.ok h))

/-- A byte of the header or of the stack below the frame is the entry's data memory. -/
theorem zp_m0 {m0 : MachineData} (hpre : Pre m0) {a : BitVec 64}
    (h : InRange (hv m0) 24 a ∨ InRange (W0 m0) (stack + 296) a) : (m0.dmem.get? a).isSome := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  have hv1 : (hv m0).toNat = (rspOf m0).toNat - 152 := by
    unfold hv
    rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0]), hB]
    omega_only [h0]
  have hw := hpre.wN
  unfold NoWrap at hw
  have hin : InRange (W0 m0) (stack + 488) a := by
    rw [inRange_iff hw]
    rcases h with h | h
    · rw [inRange_iff (by omega_only [hv1, h0, w0])] at h
      omega_only [h, hv1, hW, h0]
    · rw [inRange_iff (by omega_only [w0])] at h
      omega_only [h]
  obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
  rw [e]
  exact hpre.wM j hj

/-- A byte not data memory at the entry, data memory at the call, outside the registry and the old block, is not in
`Zp`. -/
theorem notZp {m0 d1 : MachineData} (hpre : Pre m0) {a : BitVec 64} (h0 : m0.dmem.get? a = none)
    (h1 : (d1.dmem.get? a).isSome) (hg : ¬InRange base size a)
    (ho : ¬InRange (ptrAt d1.dmem (hv m0)) (blkAt d1.dmem (hv m0) 32) a) : ¬Zp m0 d1.dmem a := by
  intro h
  rcases h with h | h | h | h | h
  · have := zp_m0 hpre (.inl h); rw [h0] at this; exact absurd this (by decide)
  · have := zp_m0 hpre (.inr h); rw [h0] at this; exact absurd this (by decide)
  · exact hg h
  · rw [h] at h1; exact absurd h1 (by decide)
  · exact ho h

end

end X86.Pilot.SweepFC
