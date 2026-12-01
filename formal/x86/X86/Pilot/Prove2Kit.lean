module

public import X86.Pilot.Prove2Spec

/-!
# `StableProver::prove`: the stack's geometry

The walks' region 0 is `G m`, 16 bytes below the body's RSP `B m`, 2464 bytes up to the return address's end; it lies
in the precondition's stack (`Stack K m`), so it is data memory, does not wrap and misses the registry (`stackPart`).
-/

namespace X86.Pilot.Prove2Kit

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.Prove2Model
  X86.Pilot.Prove2Defs X86.Pilot.Prove2Cuts
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The walks' region 0: 16 bytes below the body's RSP. -/
def G (m : MachineData) : BitVec 64 := R 2456 m

omit [XHostV] in
theorem stack_eq (K : Nat) (m : MachineData) : Stack K m = (W (2440 + K) m, stack + 2448 + K) := by
  unfold Stack FR
  rw [show stack + 2440 + K + 8 = stack + 2448 + K by omega]

/-- **The stack as numbers.** -/
theorem geo {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K) :
    (B m).toNat = (rspOf m).toNat - 2440 ∧ (G m).toNat = (rspOf m).toNat - 2456 ∧
      (Stack K m).1.toNat = (rspOf m).toNat - (stack + 2440 + K) ∧ (Stack K m).2 = stack + 2448 + K ∧
      stack + 2440 + K ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hs := hpre.stk
  simp only [FR] at hs
  obtain ⟨hW, -⟩ := hs.nat
  have h0 := hs.sp
  have hn := hs.wNw
  unfold NoWrap at hn
  rw [stack_eq]
  refine ⟨toNat_below (by unfold FR; omega), toNat_below (by omega), ?_, rfl, by omega, by omega⟩
  show (W (2440 + K) m).toNat = _
  rw [hW]
  omega

/-- **A part of the stack**: data memory at the entry, not wrapping, apart from the registry. -/
theorem stackPart {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) {b : BitVec 64}
    {n : Nat} (h1 : (rspOf m).toNat - (stack + 2440 + K) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size := by
  have hs := hpre.stk
  simp only [FR] at hs
  obtain ⟨hW, -⟩ := hs.nat
  have g := hs.wG
  have w0 := hs.wNw
  have h0 := hs.sp
  unfold NoWrap at w0
  unfold Apart at g
  obtain ⟨hm, hn⟩ := part_ok hs.wMap hs.wNw (Kept.refl _) (b := b) (n := n) (by omega) (by omega)
  exact ⟨hm, hn, by unfold Apart; omega⟩

/-- A byte of a part of the stack is in `Stack`. -/
theorem stack_in {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    {b q : BitVec 64} {n : Nat} (h1 : (rspOf m).toNat - (stack + 2440 + K) ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m).toNat + 8)
    (h : InRange b n q) : InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre hK
  obtain ⟨-, hn, -⟩ := stackPart hpre h1 h2
  rw [inRange_iff hn] at h
  rw [inRange_iff (by rw [hS1, hS2]; omega), hS1, hS2]
  omega

/-- A frame address from region 0. -/
theorem aG {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K) (o : Nat) :
    at' (B m) o = G m + BitVec.ofNat 64 (16 + o) := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre hK
  have e : B m = G m + BitVec.ofNat 64 16 :=
    BitVec.eq_of_toNat_eq (by rw [hB, toNat_add_ofNat _ _ (by omega), hG]; omega)
  rw [e]
  show G m + BitVec.ofNat 64 16 + BitVec.ofNat 64 o = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [XHostV] [AllocModel] in
/-- Region 0's end is the entry's RSP plus 8. -/
theorem G_end (m : MachineData) : G m + BitVec.ofNat 64 2464 = rspOf m + 8#64 := by
  unfold G
  rw [show (2464 : Nat) = 2456 + 8 by rfl, BitVec.ofNat_add, ← BitVec.add_assoc, r_add]

omit [XHostV] [AllocModel] in
/-- The return address's word, at region offset 2456. -/
theorem G_ret (m : MachineData) : G m + BitVec.ofNat 64 2456 = rspOf m := r_add 2456 m

end

end

end X86.Pilot.Prove2Kit
