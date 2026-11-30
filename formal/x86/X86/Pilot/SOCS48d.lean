module

public import X86.Pilot.SOCS48c

/-!
# `stack_open::commit`: `A52` and the step `S48`
-/

namespace X86.Pilot.SOCS48

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.ProverTr X86.Pilot.StackOpenModel X86.Cfg
  X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The old block at the call is the cut's stream block. -/
theorem blk48 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a48 : A48 K k m st)
    {d : MachineData} (c : C48 m st d) :
    InRange (AddScalars.ptrM d) (AddScalars.blkM d) = SB m st.data.dmem := by
  obtain ⟨hpt, hcap, -, -⟩ := hdr48 hpre a48 c
  funext q
  unfold AddScalars.ptrM AddScalars.blkM AddScalars.vOf SB blkAt
  rw [show AddScalars.selfOf d + BitVec.ofNat 64 232 = strV m by rw [show AddScalars.selfOf d = psA m from c.rdi]; rfl,
    hpt, hcap]

/-- `add_scalars` misses the frame from 24 on and `ps`'s first 24 bytes. -/
theorem miss48 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 400 ≤ K) {st : MachineState}
    (a48 : A48 K k m st) {d : MachineData} (c : C48 m st d) {q : BitVec 64}
    (hq : (InRange (Stack K m).1 (Stack K m).2 q ∧ (rspOf m).toNat - 200 ≤ q.toNat) ∨ InRange (psA m) 24 q) :
    ¬AddScalars.Fr d q := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have bd := a48.bd
  have hsel : AddScalars.selfOf d = psA m := c.rdi
  have psN := hpre.psN
  unfold NoWrap at psN
  have hW : (W 416 d).toNat = (rspOf m).toNat - 224 + 16 - (stack + 416) := by
    unfold W; rw [c.rsp, toNat_below (by rw [eB 16 (by decide)]; omega), eB 16 (by decide)]
  obtain ⟨-, wN, -⟩ := stackPart hpre (b := W 416 d) (n := stack + 416) (by rw [hW]; omega_only [h0, hK])
    (by rw [hW]; omega_only [h0, hK])
  -- the data facts at the call
  have hd : (st.data.dmem.get? q).isSome ∧ ¬SB m st.data.dmem q := by
    rcases hq with ⟨hq, -⟩ | hq
    · exact kO bd (stk_m hpre hq) (stk_notB hpre hq)
    · have h280 := hq.mono (show 24 ≤ 280 by decide)
      exact kO bd (hpre.psR q (.inl h280)).1 (ps_notB hpre h280)
  intro h
  rcases h with h | h | h | h | h
  · rw [hsel, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)] at h
    rcases hq with ⟨hq, hq2⟩ | hq
    · exact not_both hpre.psS hpre.psN (stk_ok hpre).2.1 ((inRange_iff hpre.psN).mpr ⟨by omega, by omega⟩) hq
    · rw [inRange_iff (hpre.psN.mono (by decide))] at hq; omega
  · rw [blk48 hpre a48 c] at h; exact hd.2 h
  · rcases hq with ⟨hq, -⟩ | hq
    · exact stk_notG hpre hq h
    · exact not_both hpre.psG hpre.psN base_nw (hq.mono (by decide)) h
  · rw [inRange_iff wN, hW] at h
    rcases hq with ⟨hq, hq2⟩ | hq
    · omega
    · exact not_both hpre.psS hpre.psN (stk_ok hpre).2.1 (hq.mono (by decide))
        (stack_in hpre (b := W 416 d) (n := stack + 416) (by rw [hW]; omega_only [h0, hK])
          (by rw [hW]; omega_only [h0, hK]) ((inRange_iff wN).mpr (by rw [hW]; omega)))
  · have := c.cf.kept q hd.1; rw [h] at this; exact absurd this (by decide)

end

end

end X86.Pilot.SOCS48
