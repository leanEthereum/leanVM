module

public import X86.Pilot.StackOpenBasis309Walk

/-!
# `stack_open::open`'s basis: what `open` knows at the claim blocks' `dispatch`

`dat309`: `DAt` at the call (`C309`) from cut 309 and its previous state `s0` (`Prev309`): every input piece data memory
at `s0`, where the block is not (`rop`); the point claims, their points and the table as at the entry (`roK_get`), the
OOD point by `Body.ood`, the OOD claim's copy by the frame's values. `ptO`: claim `i`'s point as an entry object.
-/

namespace X86.Pilot.StackOpenBasis309

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis X86.Pilot.DispatchKit

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- Claim `i`'s point at the entry: a point claim's or the OOD point. -/
def ptO (m : MachineData) (i : Nat) : BitVec 64 × Nat := if i < clN m then oAt m (.claimPt i) else oodB m

/-- Claim `i`'s `StackClaim` at the entry. -/
def clE (m : MachineData) (i : Nat) : BitVec 64 := if i < clN m then at' (clP m) (32 * i) else at' (comP m) 64

theorem frame_nat' {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o : Nat} (h : o < 5424) :
    (at' (B m) o).toNat = (rspOf m).toNat - 5416 + o := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre
  simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB]

/-- A frame range is stack. -/
theorem stkR {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o n : Nat} (h : o + n ≤ 5424) {q : BitVec 64}
    (hq : InRange (at' (B m) o) n q) : InStk K m q := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre
  have hn : 0 < n := by unfold InRange at hq; omega
  have e := frame_nat' hpre (o := o) (by omega)
  rw [inRange_iff (by rw [e]; omega), e] at hq
  exact ⟨by omega, by omega⟩

/-- A frame range: data memory in the erased entry, not wrapping, apart from the registry. -/
theorem frameP {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o n : Nat} (h : o + n ≤ 5424)
    (hn : 0 < n) :
    Mapped (mE m).dmem (at' (B m) o) n ∧ NoWrap (at' (B m) o) n ∧ Apart (at' (B m) o) n base size := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre
  have e := frame_nat' hpre (o := o) (by omega)
  exact stackPartE hpre (by rw [e]; omega) (by rw [e]; omega)

/-- **A read-only range in no freed or reallocated block** is as at the entry. -/
theorem roK_get {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState} (h : Body K m st)
    {a : BitVec 64} {n : Nat} (hro : RO K m a n) (hx : ∀ q, InRange a n q → ¬Freed m q ∧ ¬PsBlocks m q) {q : BitVec 64}
    (hq : InRange a n q) : st.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨hM, hN, hS, hG, hP⟩ := hro
  refine h.fr q fun hw => ?_
  rcases hw with hw | hw | hw | hw | hw | hw
  · exact notIn_of_apart hP hN hpre.psN hq hw
  · exact notIn_of_apart hS hN (stack_nw' hpre) hq hw
  · exact notIn_of_apart hG hN base_nw hq hw
  · have := hM _ hq
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, hw] at this
    exact absurd this (by decide)
  · exact (hx q hq).1 hw
  · exact (hx q hq).2 hw

/-- Claim `i`'s point: read-only, and as at the entry. -/
theorem ptO_ro {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) (i : Nat) :
    RO K m (ptO m i).1 (ptO m i).2 := by
  unfold ptO
  by_cases h : i < clN m
  · simp only [h, ite_true]; exact hpre.ro (.claimPt i) h
  · simp only [h, ite_false]; exact hpre.ro .oodPt trivial

theorem ptO_get {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState} (h : Body K m st)
    {i : Nat} {q : BitVec 64} (hq : InRange (ptO m i).1 (ptO m i).2 q) :
    st.data.dmem.get? q = m.dmem.get? q := by
  unfold ptO at hq
  by_cases hc : i < clN m
  · simp only [hc, ite_true] at hq
    exact roK_get hpre h (hpre.ro (.claimPt i) hc) (fun q hq => (hpre.roX (.claimPt i) hc trivial q hq)) hq
  · simp only [hc, ite_false] at hq
    exact h.ood q hq

/-- The claims' `StackClaim`s at the entry (the point claims' object, the committed's OOD claim). -/
theorem clE_get {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState} (h : Body K m st)
    {i : Nat} (hi : i < clN m) {o : Nat} (ho : o + 8 ≤ 32) :
    word st.data.dmem (clE m i + BitVec.ofNat 64 o) = word m.dmem (clE m i + BitVec.ofNat 64 o) := by
  unfold clE
  simp only [hi, ite_true, at']
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ro_word hpre h (o := .claims) trivial trivial (off := 32 * i + o) (by simp only [oAt]; omega)

/-- **A piece the task reads**, from its bytes' being data memory at `s0`, where the block is not. -/
theorem rop {m : MachineData} {cv blk : BitVec 64} {d s0 : MachineData} {a : BitVec 64} {n : Nat}
    (hM : Mapped d.dmem a n) (hN : NoWrap a n) (hG : Apart a n base size)
    (hs : ∀ q, InRange a n q → (s0.dmem.get? q).isSome)
    (hb : ∀ q, InRange blk (40 * (clN m + 1)) q → s0.dmem.get? q = none)
    (hr : ∀ q, InRange a n q → roB m cv d q) : RoP m cv blk d a n :=
  ⟨hM, hN, hG, fun q h1 h2 => by have := hs q h1; rw [hb q h2] at this; exact absurd this (by decide), hr⟩

end

end

end X86.Pilot.StackOpenBasis309
