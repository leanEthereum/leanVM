module

public import X86.Pilot.WhirCommitPCC
public import X86.Pilot.WhirCommitWalks
public import X86.Spec.Kit
public import X86.Pilot.WhirCommitPCWalks
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Sym
public import X86.Pilot.FromElemF64Lv
public import X86.Pilot.DispatchKit

/-!
# `stable_pcs::whir::commit_words`: the cuts before `standard`

`PBOk` (`H50` to `T120 0` or `D206`) through three cuts, each back from a call: `P70` (`__rust_alloc(32 << ld, 1)`,
the leaves' block in RAX), `P81` (`dispatch` of `filled`'s task, the leaves zero, their count at `G + 184`), `P96`
(`from_elem(nRows)`, the rows' `Vec` at `G + 16`: `NFix` holds). The binary's arithmetic on `log_domain` as
numbers (`and63_eval`, `shl_eval`, `nrows_eval`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- The callees' labels. -/
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def feL : Label := X86.Code.F.From_elem_3d89b9f5.sym

section
variable [AllocModel]

/-- `from_elem::<f64>`'s contract with the registry kept and `RegInv` kept. -/
def FE64Rg (m m' : MachineData) : Prop := FromElemF64.PostLv m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

end

/-- `log_domain & 63` as the binary computes it (a 32-bit `and`). -/
theorem and63_eval (x : BitVec 64) (h : x.toNat < 64) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 63) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Width.bits]
  rw [show (63 : Nat) % 2 ^ 32 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A shift by `log_domain` as a number. -/
theorem shl_eval (a : Nat) (x : BitVec 64) (h : x.toNat < 64) (ha : a * 2 ^ x.toNat < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a * 2 ^ x.toNat) := by
  have hs : shiftCount .W64 x = x.toNat := by
    unfold shiftCount shiftMask
    simp only [low, BitVec.toNat_setWidth, Width.bits]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, hs, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : a * 2 ^ x.toNat < 2 ^ 64 := ha
  have h1 : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) this
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt this]

/-- `rows`' length as the binary computes it: `(ld - 1).saturating * ld >> 1`. -/
theorem nrows_eval (x : BitVec 64) (h : x.toNat < 64) :
    BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (if CmpOp.apply .ult .W64 x (BitVec.ofNat 64 1) = true then
      BitVec.ofNat 64 0 else BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) x) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (nRows x.toNat) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := rfl
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : x.toNat = 0
  · have hx : x = 0#64 := BitVec.eq_of_toNat_eq h0
    subst hx
    rfl
  · have hc : CmpOp.apply .ult .W64 x (BitVec.ofNat 64 1) = false := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Width.bits]
      omega
    rw [hc]
    simp only [Bool.false_eq_true, ite_false, BinOp.apply, low_W64, ext_W64, hs]
    have hb : x.toNat * (x.toNat - 1) ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
    have h1 : (x - 1#64).toNat = x.toNat - 1 := by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    rw [show ((x - 1#64) * x).ushiftRight 1 = ((x - 1#64) * x) >>> 1 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, h1, Nat.mul_comm (x.toNat - 1), Nat.mod_eq_of_lt (by omega)]
    unfold nRows
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

section
variable [XHostV] [AllocModel]

/-- **Back from `__rust_alloc`**: the hasher's sizes stored, `filled`'s zero value at `G + 336`, the leaves' block
(`32 << ld` bytes) at RAX. -/
structure P70 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 70)
  fx : Fx SX m st.data
  rsp : rspOf st.data = G m
  hs : StAt m st.data.dmem 864 (argsOf m).hst
  rb : fw m st.data.dmem 1064 = BitVec.ofNat 64 (8 * (argsOf m).rw)
  im : fw m st.data.dmem 1072 = BitVec.ofNat 64 (argsOf m).img
  z : ∀ j < 4, fw m st.data.dmem (336 + 8 * j) = 0
  lb : Blk m.dmem st.data.dmem (st.data.regs.get64 .rax) (32 * 2 ^ (argsOf m).ld)
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 864
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 336
  rbp : st.data.regs.get64 .rbp = reg m .r8
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (argsOf m).ld

/-- **Back from `dispatch`**: the leaves' block at R14, every digest zero, their count at `G + 184`. -/
structure P81 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 81)
  fx : Fx SX m st.data
  rsp : rspOf st.data = G m
  hs : StAt m st.data.dmem 864 (argsOf m).hst
  rb : fw m st.data.dmem 1064 = BitVec.ofNat 64 (8 * (argsOf m).rw)
  im : fw m st.data.dmem 1072 = BitVec.ofNat 64 (argsOf m).img
  lb : Blk m.dmem st.data.dmem (st.data.regs.get64 .r14) (32 * 2 ^ (argsOf m).ld)
  lz : ∀ t < 2 ^ (argsOf m).ld, ∀ j < 4,
    word st.data.dmem (st.data.regs.get64 .r14 + BitVec.ofNat 64 (32 * t + 8 * j)) = 0
  ln : fw m st.data.dmem 184 = BitVec.ofNat 64 (2 ^ (argsOf m).ld)
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 864
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 336
  rbp : st.data.regs.get64 .rbp = reg m .r8
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (argsOf m).ld

/-- **Back from `from_elem`**: everything past the hasher in place (`NFix`), RBX zero. -/
structure P96 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 96)
  fx : Fx SX m st.data
  nf : NFix m st.data.dmem
  rsp : rspOf st.data = G m
  rbx : st.data.regs.get64 .rbx = 0
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 336

end

end

end X86.Pilot.WhirCommit
