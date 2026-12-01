module

public import X86.Pilot.WitPH177K
public import X86.Pilot.OSWModel

/-!
# `Witness::prove`'s head: facts for `slot_weights`' call (cut 209)

`shArith`: the shape's sizes `slot_weights` asks for (per segment count). `pbMap`: the saved RBP, the return
address and the stack argument mapped at a cut; `ilenAt`: the stack argument as at the entry.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at')
open X86.Pilot.WitPChal (G geo stackPart stack_in bd_stk seg8)

@[expose] public section

theorem log2CeilN_eq (n : Nat) : LayoutOf.log2CeilN n = clog2 n := by
  unfold LayoutOf.log2CeilN clog2
  by_cases h : n < 2
  · simp [h, show n ≤ 1 by omega]
  · simp [h, show ¬n ≤ 1 by omega]

/-- **The shape's sizes** for `slot_weights(shape, claim, 1, segments - 1)`. -/
theorem shArith {s : Shape} (h : s.Ok) : 1 ≤ s.segments ∧ 25 * s.segments ≤ 2 ^ 40 ∧
    s.segments - 1 ≤ 2 ^ s.segLog ∧ 1600 * (1 + (s.segments - 1)) ≤ 64 * 2 ^ s.slotLog ∧ s.slotLog ≤ 10 ∧
    s.segments ≤ 24 := by
  unfold Shape.segLog Shape.slotLog
  rcases seg8 h with e | e | e | e | e | e | e | e <;> rw [e] <;> decide

section
variable [XHostV] [AllocModel]

/-- **The saved RBP, the return address and the stack argument** mapped at a cut. -/
theorem pbMap {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 400 ≤ K)
    (hargB : ∀ q, InRange (at' (rspOf m) 8) 8 q → ¬PsBlocks m q) {st : MachineState} (bd : Body K m st) :
    Mapped st.data.dmem (PB m + BitVec.ofNat 64 40) 24 ∧ NoWrap (PB m + BitVec.ofNat 64 40) 24 := by
  have gm := geo hpre (by omega)
  have h0 := gm.h0
  have h8 := gm.h8
  have pb := gm.pb
  have e40 : (PB m + BitVec.ofNat 64 40).toNat = (PB m).toNat + 40 := toNat_add_ofNat _ _ (by omega)
  have hpa := hpre.argN
  have ea : (at' (rspOf m) 8).toNat = (rspOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨qM, -, -⟩ := bd_stk hpre (by omega) bd (b := PB m + BitVec.ofNat 64 40) (n := 16) (by omega) (by omega)
  have aM := hpre.arg.1
  refine ⟨fun i hi => ?_, by unfold NoWrap; rw [e40]; omega⟩
  rcases Nat.lt_or_ge i 16 with h | h
  · exact qM i h
  · have e : PB m + BitVec.ofNat 64 40 + BitVec.ofNat 64 i = at' (rspOf m) 8 + BitVec.ofNat 64 (i - 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (PB m + BitVec.ofNat 64 40) i (by rw [e40]; omega), e40,
        toNat_add_ofNat (at' (rspOf m) 8) (i - 16) (by rw [ea]; omega), ea]
      omega
    rw [e]
    have hN := hpre.arg.2.1
    exact bd.cf.kept _ (hargB _ (inRange_add hN (by omega))) (aM (i - 16) (by omega))

/-- **The stack argument** at a cut, as at the entry. -/
theorem ilenAt {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 400 ≤ K)
    (hargB : ∀ q, InRange (at' (rspOf m) 8) 8 q → ¬PsBlocks m q) {st : MachineState} (bd : Body K m st) :
    word st.data.dmem (PB m + BitVec.ofNat 64 40 + BitVec.ofNat 64 16) = ilen m := by
  have gm := geo hpre (by omega)
  have h0 := gm.h0
  have h8 := gm.h8
  have pb := gm.pb
  have hpa := hpre.argN
  have e : PB m + BitVec.ofNat 64 40 + BitVec.ofNat 64 16 = at' (rspOf m) 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact word_congr fun j hj => roSame (by omega) hpre bd hpre.arg hargB _ (inRange_add hpre.arg.2.1 hj)

end

end

end X86.Pilot.WitPHead
