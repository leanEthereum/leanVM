module

public import X86.Auto.GrZWalks
public import X86.Auto.CarveOff
public meta import X86.Auto.GrZWalks
public meta import X86.Sym

/-!
# `grind_from` at `bits = 0` (`Grind_from_9406dc17`) by autoproof

`FiatShamirState::grind_from(self, bits, from)` (`crates/fiat_shamir_prover/src/lib.rs:160`) with `bits = 0` is no
grind: it returns `None` and leaves the state as it is. `round` grinds for `grinding_bits(2) = 0` bits, so this is the
contract its call needs (`GFr`'s covers `0 < bits`). The function writes only its frame, 560 bytes below the return
address.
-/

namespace X86.Auto.GrZ

open X86 X86.Sym X86.Cfg X86.Code.F.Grind_from_9406dc17

@[expose] public section

section
variable [XHost]

/-- The frame's base. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 560

/-- **The precondition**: `bits` (ESI) zero; the frame and the return address data memory, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  bits : (reg m .rsi).toNat % 2 ^ 32 = 0
  wMap : Mapped m.dmem (W m) 568
  wNw : NoWrap (W m) 568

/-- **The postcondition**: `None` (RAX's tag zero), every byte outside the frame as it was, `Saved`. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = 0 ∧ SameOutside m.dmem m'.dmem (InRange (W m) 560) ∧ Saved m m'

variable {k : Nat}

omit [XHost] in
theorem ult32 (x : BitVec 64) (h : x.toNat % 2 ^ 32 = 0) : CmpOp.apply .ult .W32 x 64#64 = true := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, decide_eq_true_eq]
  simp only [BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem eq32 (x : BitVec 64) (h : x.toNat % 2 ^ 32 = 0) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0#64 = true := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The contract**: `grind_from(self, 0, _)` is `None`. -/
theorem spec (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := fun m hpre => by
  have hE : At2H k m 560 [] cE _ _ _ := entryO (Env.wf_of ⟨⟨hpre.wMap, hpre.wNw⟩, trivial⟩
    (List.pairwise_singleton _ _)) (fun _ _ _ _ _ ho => absurd ho List.not_mem_nil)
    (fun _ ho => absurd ho List.not_mem_nil)
  have hb := hpre.bits
  unfold reg at hb
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves
    (auto_ret hE
     refine ⟨h1, h2, ?_, h4.mono fun _ h => foot_nil h, h3⟩
     rw [reg, hm.regs .rax (.lit 0) (by decide +kernel)]
     rfl)
    (fail "no cut")
    (auto_no []
     rw [eq32 _ hb] at hc
     cases hc.1)
    (auto_no []
     rw [ult32 _ hb] at hc
     cases hc)

end

end

end X86.Auto.GrZ
