module

public import X86.Pilot.LeafBalancePassDefs
public import X86.Pilot.LeafBalancePW
public import X86.Pilot.LeavesVec
public import X86.Pilot.LeafBalanceRootPushKit
public import X86.Sym.Gf2

/-!
# `prove_balance`: the chunk and `r`'s splat (952 to 979)

Walk `wV`: the chunk (`chS`, `crate::chunk` of R12) at frame 648, and on `r`'s flag (frame 8's low bit) its tag byte
at 1408 and with `r` its splat (`spV`, the halves at 104 and 64 alternating) at 1440. `step952`: `P952` to `P979`;
`r952`: `R952` from the setup's rest (`S979`) and the round's rest after the pass's `dispatch` (`R1095`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance_bdf7219a
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-! ## The walk's values -/

theorem chS_eval [Labels] {E : Env} {n : Nat} (hr : E.regs .r12 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    chS.eval E = BitVec.ofNat 64 (chunkN n) := by
  simp only [chS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hr, BitVec.ult,
    BitVec.toNat_ofNat]
  unfold chunkN
  apply BitVec.eq_of_toNat_eq
  by_cases h1 : n < 1024
  · by_cases h0 : n = 0
    · subst h0; decide
    · simp [h1, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), show ¬ n < 1 by omega]
      omega
  · simp [h1, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem chunkN_le (n : Nat) : 1 ≤ chunkN n ∧ chunkN n ≤ 1023 := by
  unfold chunkN; split <;> omega

theorem bz_eval {x : BitVec 64} (hx : x.toNat < 2 ^ 58) : BinOp.apply .bzhi .W64 x (BitVec.ofNat 64 58) = x := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show (low Width.W8 (BitVec.ofNat 64 58)).toNat = 58 from rfl]
  simp only [show (58 < Width.W64.bits) = True from by decide, ite_true]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 58 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem tag_eval [Labels] (E : Env) : byteOf (tagS.eval E) 0 = 1 := by
  simp only [tagS, Sym.eval, UnOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  rfl

theorem spl_eval [Labels] (E : Env) {k : Nat} (hk : k < 4) :
    (Sym.vlane spV k).eval E = if k % 2 = 0 then E.load 0 136 8 else E.load 0 96 8 :=
  LeavesVec.spW_eval E (.load 0 136 8) (.load 0 96 8) hk

/-- The walks' test of a frame byte's low bit. -/
theorem byteBit [Labels] (E : Env) {o mu : Nat} (hmu : E.load 0 o 1 = BitVec.ofNat 64 (mu % 256)) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 o 1) (.lit 1)) (.lit 0)).eval E = decide (mu % 2 = 0) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hmu]
  simp only [low, ext, Width.bits]
  have : ((BitVec.ofNat 64 (mu % 256)).setWidth 8 &&& (BitVec.ofNat 64 1).setWidth 8).toNat = mu % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.and_one_is_mod]
    omega
  generalize (BitVec.setWidth 8 (BitVec.ofNat 64 (mu % 256)) &&& BitVec.setWidth 8 1#64) = X at this ⊢
  have e : BitVec.setWidth 8 (BitVec.setWidth 64 X) = X := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have := X.isLt
    omega
  rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    rw [h] at this
    simp at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [this, h]
    rfl

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceRound
