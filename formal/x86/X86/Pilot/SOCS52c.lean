module

public import X86.Pilot.SOCS52b

/-!
# `stack_open::commit`: back from `grind(15)`, `A55`, and the step `S52`
-/

namespace X86.Pilot.SOCS52

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.StackOpenModel X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The old block at the call is the cut's stream block. -/
theorem blk52 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d : MachineData}
    (c : C52 m st d) : InRange (AddScalar.ptrM d) (AddScalar.blkM d) = SB m st.data.dmem := by
  obtain ⟨hpt, hcap, -, -⟩ := hdr52 hpre c
  funext q
  unfold AddScalar.ptrM AddScalar.blkM AddScalar.vOf SB blkAt
  rw [show AddScalar.selfOf d + BitVec.ofNat 64 232 = strV m by rw [show AddScalar.selfOf d = psA m from c.rdi]; rfl,
    hpt, hcap]

/-- A byte of the new block: the old block's or not data memory at the cut. -/
theorem new52 {K KG : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d d' : MachineData}
    (c : C52 m st d) (hq : GrindN.Post KG d d') {q : BitVec 64}
    (h : InRange (ptrAt d'.dmem (strV m)) (capAt d'.dmem (strV m) * 16) q) :
    SB m st.data.dmem q ∨ st.data.dmem.get? q = none := by
  obtain ⟨n, -, -, -, -, hre, -, -⟩ := hq
  have hv : AddScalar.vOf d = strV m := by unfold AddScalar.vOf; rw [show AddScalar.selfOf d = psA m from c.rdi]; rfl
  rw [hv] at hre
  by_cases ho : InRange (AddScalar.ptrM d) (AddScalar.blkM d) q
  · rw [blk52 hpre c] at ho; exact .inl ho
  · refine .inr ?_
    have e := add_sub_q (ptrAt d'.dmem (strV m)) q
    have := hre.1 _ h (by rw [e]; exact ho)
    rw [e] at this
    cases e2 : st.data.dmem.get? q with
    | none => rfl
    | some v =>
      have hk := c.cf.kept q (by rw [e2]; rfl)
      rw [this] at hk
      exact absurd hk (by decide)

end

end

end X86.Pilot.SOCS52
