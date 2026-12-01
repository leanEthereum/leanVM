module

public import X86.Pilot.WitPGrNPre

/-!
# `Witness::prove`'s grind at nonzero bits: the callee's frame

`grind`'s frame without its new block (`XN`, from `GrindN.Post` by `grFr`); a stack byte in it lies in the window
below the call (`xn_stk`); its bytes classified against the entry (`xcls`); a byte of the new block lay in the
prover state's blocks at the entry or was not data memory at the call (`newB`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' PsBytes psOf PSOk)

@[expose] public section

theorem add_subQ (p q : BitVec 64) : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- A header byte from `o` on is not among the state's first `lo`. -/
theorem hdr_lo {p q : BitVec 64} {o lo : Nat} (hn : NoWrap p 280) (ho : lo ≤ o) (ho2 : o + 24 ≤ 280)
    (h : InRange (at' p o) 24 q) : ¬InRange p lo q := by
  intro h2
  unfold at' at h
  unfold NoWrap at hn
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff (by omega)] at h2
  omega

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A vector whose header is kept, its block data memory and its entry kept. -/
theorem vec_keepR {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q)
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hm : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e)) : VecAt d' v e := by
  obtain ⟨hp, hl⟩ := StackOpenPs.hdr_in (a := v) (o := 0) (by decide) h24
  have hw := StackOpenPs.word_in (a := v) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at hp hl hw
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hw]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hlive h0]; exact o2, hm h0, o4, o5, o6⟩

/-- `grind`'s frame without its new block, whose bytes outside the old one were not data memory. -/
def XN (KG : Nat) (d : MachineData) (q : BitVec 64) : Prop :=
  InRange (AddScalar.selfOf d) 256 q ∨ InRange (AddScalar.ptrM d) (AddScalar.blkM d) q ∨ InRange base size q ∨
    InRange (W (KG + 32) d) (stack + KG + 32) q ∨ d.dmem.get? q = none

omit [XHostV] in
theorem grFr {KG : Nat} {d d' : MachineData} (hq : GrindN.Post KG d d') : SameOutside d.dmem d'.dmem (XN KG d) := by
  obtain ⟨n, -, -, -, -, hre, hfr, -⟩ := hq
  refine hfr.mono fun q h => ?_
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · by_cases ho : InRange (AddScalar.ptrM d) (AddScalar.blkM d) q
    · exact .inr (.inl ho)
    · refine .inr (.inr (.inr (.inr ?_)))
      have e := add_subQ (ptrAt d'.dmem (AddScalar.vOf d)) q
      have := hre.1 _ h (by rw [e]; exact ho)
      rwa [e] at this
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

/-- A byte of the old block at the grind's call lies in the stream's block at the entry. -/
theorem blkS {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (a : At73 k m st) {q : BitVec 64}
    (h : InRange (AddScalar.ptrM st.data) (AddScalar.blkM st.data) q) :
    InRange (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) q := by
  obtain ⟨hp, hc, -⟩ := hdr73 hpre hK a
  have h' : InRange (AddScalar.ptrM st.data) (AddScalar.capM st.data * 16) q :=
    Nat.lt_of_lt_of_le h (by unfold AddScalar.blkM AddScalar.capM blkAt; split <;> omega)
  unfold AddScalar.ptrM AddScalar.capM at h'
  rwa [v73 a, hp, hc] at h'

omit [XHostV] [AllocModel] in
/-- The stream's block at the entry lies in the prover state's blocks. -/
theorem sbPs {m : MachineData} {q : BitVec 64}
    (h : InRange (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) q) : PsBlocks m q :=
  .inl (by rwa [Nat.mul_comm] at h)

/-- A byte of the old block at the grind's call lies in the prover state's blocks at the entry. -/
theorem blkPs {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (a : At73 k m st) {q : BitVec 64}
    (h : InRange (AddScalar.ptrM st.data) (AddScalar.blkM st.data) q) : PsBlocks m q :=
  sbPs (blkS hpre hK a h)

/-- The window below the grind's call lies in the stack. -/
theorem winS {C : Callees} {R : Rep C} {K k KG : Nat} {m : MachineData} (hpre : Pre C R K m) (hKG : KG + 64 ≤ K)
    {st : MachineState} (a : At73 k m st) {q : BitVec 64} (h : InRange (W (KG + 32) st.data) (stack + KG + 32) q) :
    InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨-, hW, w1, w2, w3⟩ := stk73 hpre hKG a
  exact stack_in hpre (by omega) (by rw [hW]; omega) (by rw [hW]; omega) h

/-- **A stack byte in `grind`'s frame** lies in the window below the call. -/
theorem xn_stk {C : Callees} {R : Rep C} {K k KG : Nat} {m : MachineData} (hpre : Pre C R K m) (hKG : KG + 64 ≤ K)
    {st : MachineState} (a : At73 k m st) {q : BitVec 64} (hs : InRange (Stack K m).1 (Stack K m).2 q)
    (hx : XN KG st.data q) : InRange (W (KG + 32) st.data) (stack + KG + 32) q := by
  have hK : 32 ≤ K := by omega
  obtain ⟨sM, sN, sG⟩ := stkR hpre hK
  rcases hx with h | h | h | h | h
  · rw [show AddScalar.selfOf st.data = psP m from a.rdi] at h
    exact absurd hs (nb2 hpre.psS hpre.psN sN (Nat.lt_of_lt_of_le h (by decide)))
  · exact absurd (blkPs hpre hK a h) (hpre.stkB q hs)
  · exact absurd h (nb2 sG sN base_nw hs)
  · exact h
  · have := mapped_get (sM.of_kept a.cf.kept) hs
    rw [h] at this
    exact absurd this (by decide)

/-- **`grind`'s frame against the entry.** -/
theorem xcls {C : Callees} {R : Rep C} {K k KG : Nat} {m : MachineData} (hpre : Pre C R K m) (hKG : KG + 64 ≤ K)
    {st : MachineState} (a : At73 k m st) {q : BitVec 64} (hx : XN KG st.data q) :
    InRange (psP m) 256 q ∨ PsBlocks m q ∨ InRange base size q ∨ InRange (Stack K m).1 (Stack K m).2 q ∨
      m.dmem.get? q = none := by
  have hK : 32 ≤ K := by omega
  rcases hx with h | h | h | h | h
  · rw [show AddScalar.selfOf st.data = psP m from a.rdi] at h; exact .inl h
  · exact .inr (.inl (blkPs hpre hK a h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl (winS hpre hKG a h))))
  · exact .inr (.inr (.inr (.inr (none_of_kept a.cf.kept h))))

/-- **A byte of the new block** lay in the stream's block at the entry or was not data memory at the call. -/
theorem newB {C : Callees} {R : Rep C} {K k KG : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (a : At73 k m st) {d' : MachineData} (hq : GrindN.Post KG st.data d') {q : BitVec 64}
    (h : InRange (ptrAt d'.dmem (AddScalar.vOf st.data)) (capAt d'.dmem (AddScalar.vOf st.data) * 16) q) :
    InRange (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) q ∨
      st.data.dmem.get? q = none := by
  obtain ⟨n, -, -, -, -, hre, -, -⟩ := hq
  by_cases ho : InRange (AddScalar.ptrM st.data) (AddScalar.blkM st.data) q
  · exact .inl (blkS hpre hK a ho)
  · refine .inr ?_
    have e := add_subQ (ptrAt d'.dmem (AddScalar.vOf st.data)) q
    have := hre.1 _ h (by rw [e]; exact ho)
    rwa [e] at this

end

end

end X86.Pilot.WitPChal
