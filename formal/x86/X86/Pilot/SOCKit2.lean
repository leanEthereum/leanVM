module

public import X86.Pilot.SOCImg
public import X86.Pilot.StackOpenHeadKit

/-!
# `stack_open::commit`: the prover state's vectors through a step

A step that keeps `ps`'s 280 bytes, data memory and the registry's entries at data bytes keeps the vectors
(`psOk_at`); the hints' bytes are prover-state bytes (`mk_sub`); a stream header kept keeps its block (`sOld_of`).
-/

namespace X86.Pilot.SOCKit

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.StackOpenPs
open X86.Pilot.StackOpenDefs (at' PsBytes PSOk)
open X86.Pilot.StackOpenHead (MkBytes vecAt_keep)

@[expose] public section

section
variable [AllocModel]

/-- **The prover state's vectors kept.** -/
theorem psOk_at {p : BitVec 64} {d0 d : DataMem} (h : PSOk d0 p)
    (h280 : ∀ q, InRange p 280 q → d.get? q = d0.get? q) (hk : Kept d0 d)
    (hl : ∀ q, (d0.get? q).isSome → live d q = live d0 q) : PSOk d p := by
  have k1 := hdr_in (a := p) (o := 232) (by decide) h280
  have k2 := hdr_in (a := p) (o := 256) (by decide) h280
  have w1 := word_in (a := p) (o := 232) (by decide) h280
  have w2 := word_in (a := p) (o := 256) (by decide) h280
  have own : ∀ {v : BitVec 64} {e : Nat}, 0 < e → VecAt d0 v e → capAt d0 v ≠ 0 →
      live d (ptrAt d0 v) = live d0 (ptrAt d0 v) := fun he hv h0 => by
    obtain ⟨-, -, o3, -, -, -⟩ := hv.own h0
    have := o3 0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) he)
    rw [BitVec.add_zero] at this
    exact hl _ this
  exact ⟨vecAt_keep h.stream w1 k1.1 k1.2 (own (by decide) h.stream) hk,
    vecAt_keep h.merkle w2 k2.1 k2.2 (own (by decide) h.merkle) hk⟩

omit [AllocModel] in
/-- The hints' bytes are the prover state's. -/
theorem mk_sub {d : DataMem} {p q : BitVec 64} (h : MkBytes d p q) : PsBytes d p q := by
  rcases h with h | h | h
  · exact .inl (inR_shift h (by decide))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

omit [AllocModel] in
/-- A stream whose header is the entry's has the entry's block. -/
theorem sOld_of {m : MachineData} {d : DataMem}
    (h : ∀ q, InRange (strV m) 24 q → d.get? q = m.dmem.get? q) :
    ∀ q, InRange (ptrAt d (strV m)) (blkAt d (strV m) 16) q → PsBlk m q ∨ m.dmem.get? q = none := by
  intro q hq
  obtain ⟨hp, -⟩ := hdr_in (a := strV m) (o := 0) (by decide) h
  have hc := word_in (a := strV m) (o := 0) (by decide) h
  simp only [at', BitVec.add_zero] at hp hc
  have hc' : capAt d (strV m) = capAt m.dmem (strV m) := by unfold capAt; rw [hc]
  refine .inl ?_
  unfold blkAt at hq
  rw [hc', hp] at hq
  unfold PsBlk
  split at hq
  · unfold InRange at hq; omega
  · rwa [Nat.mul_comm] at hq

omit [AllocModel] in
/-- The stream's header lies in `ps`'s 280 bytes. -/
theorem strV_in {m : MachineData} {q : BitVec 64} (h : InRange (strV m) 24 q) : InRange (psA m) 280 q :=
  inR_shift h (by decide)

end

end

end X86.Pilot.SOCKit
