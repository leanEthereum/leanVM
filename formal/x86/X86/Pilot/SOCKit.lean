module

public import X86.Pilot.SOCCuts
public import X86.Cfg.Tac2

/-!
# `stack_open::commit`: the stack's geometry

The frame's base `B m` is `R 224 m`, the walks' region 0 (232 bytes up to the return address's end); it lies in the
precondition's stack (`Stack K m`), so it is data memory, does not wrap and misses the registry (`stackPart`).
-/

namespace X86.Pilot.SOCKit

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Cfg
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The stack as numbers.** -/
theorem geo {K : Nat} {m : MachineData} (hpre : Pre K m) :
    (B m).toNat = (rspOf m).toNat - 224 ∧ (Stack K m).1.toNat = (rspOf m).toNat - (stack + 224 + K) ∧
      (Stack K m).2 = stack + 232 + K ∧ stack + 224 + K ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hs := hpre.stk
  obtain ⟨hW, -⟩ := hs.nat
  have h0 := hs.sp
  have hn := hs.wNw
  unfold NoWrap at hn
  refine ⟨toNat_below (by omega), ?_, rfl, by omega, by omega⟩
  show (W (224 + K) m).toNat = _
  rw [hW]
  omega

/-- **A part of the stack**: data memory at the entry, not wrapping, apart from the registry. -/
theorem stackPart {K : Nat} {m : MachineData} (hpre : Pre K m) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size := by
  have hs := hpre.stk
  obtain ⟨hW, -⟩ := hs.nat
  have g := hs.wG
  have w0 := hs.wNw
  have h0 := hs.sp
  unfold NoWrap at w0
  unfold Apart at g
  obtain ⟨hm, hn⟩ := part_ok hs.wMap hs.wNw (Kept.refl _) (b := b) (n := n) (by omega) (by omega)
  exact ⟨hm, hn, by unfold Apart; omega⟩

/-- A byte of a part of the stack is in `Stack`. -/
theorem stack_in {K : Nat} {m : MachineData} (hpre : Pre K m) {b q : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8)
    (h : InRange b n q) : InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨-, hn, -⟩ := stackPart hpre h1 h2
  rw [inRange_iff hn] at h
  rw [inRange_iff (by rw [hS1, hS2]; omega), hS1, hS2]
  omega

/-- A part of the stack below the return address is in `Wr`'s stack. -/
theorem stack_wr {K : Nat} {m : MachineData} (hpre : Pre K m) {b q : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat)
    (h : InRange b n q) : InRange (Stack K m).1 (stack + 224 + K) q := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨-, hn, -⟩ := stackPart hpre h1 (by omega : b.toNat + n ≤ (rspOf m).toNat + 8)
  rw [inRange_iff hn] at h
  rw [inRange_iff (by rw [hS1]; omega), hS1]
  omega

/-- A range apart from the stack is apart from each part of it. -/
theorem apart_part {K : Nat} {m : MachineData} (hpre : Pre K m) {a b : BitVec 64} {n k : Nat}
    (ha : Apart a n (Stack K m).1 (Stack K m).2) (h1 : (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat)
    (h2 : b.toNat + k ≤ (rspOf m).toNat + 8) : Apart a n b k := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  unfold Apart at ha ⊢
  rw [hS1, hS2] at ha
  omega

/-- The frame's address `B + o` as a number. -/
theorem bN {K : Nat} {m : MachineData} (hpre : Pre K m) {o : Nat} (ho : o ≤ 224) :
    (at' (B m) o).toNat = (rspOf m).toNat - 224 + o := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  show (B m + BitVec.ofNat 64 o).toNat = _
  rw [toNat_add_ofNat _ _ (by omega), hB]

omit [XHostV] [AllocModel] in
/-- `B + 224` is the entry's RSP. -/
theorem b224 (m : MachineData) : at' (B m) 224 = rspOf m := r_add 224 m

end

end

end X86.Pilot.SOCKit
