module

public import ProverAsm.Keccak.X64.FirstNonce.WalksB
public import ProverAsm.Keccak.X64.FirstNonce.Checks
public import ProverAsm.Model.Keccak.Sponge.Nonce

/-!
# The values of `first_nonce`'s test

The count `min(stop - first, 4)` times 8 (`eval_rdiP`), the count less 8 (`eval_rdiN`), the
lane's test (`eval_cT`), more lanes to test (`eval_cZ`), the next batch's first nonce
`first.saturating_add(4)` (`eval_nxtS`) and its test (`eval_cB`), the found nonce (`eval_foundS`).
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak.Sponge

public section

variable [Kraken.Labels] (E : Env)

theorem eval_rdiP :
    Sym.eval E (.bin .shl .W32
      (.ite (SBool.cmp .ult .W64 (.bin .sub .W64 (.var 2) (.var firstG)) (.lit 4)).not (.lit 4)
        (.bin .sub .W64 (.var 2) (.var firstG))) (.lit 3)) =
      BitVec.ofNat 64 (8 * min (E.vars 2 - E.vars firstG).toNat 4) := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  generalize E.vars 2 - E.vars firstG = x
  have h3 : shiftCount .W32 (BitVec.ofNat 64 3) = 3 := by decide
  rw [h3]
  by_cases hx : x.toNat < 4
  · have : x.ult (BitVec.ofNat 64 4) = true := by simp [BitVec.ult]; omega
    simp only [this, Bool.not_true, Bool.false_eq_true, ↓reduceIte, low, ext]
    rw [Nat.min_eq_left (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp [Width.bits, BitVec.toNat_shiftLeft]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.shiftLeft_eq]
    omega
  · have : x.ult (BitVec.ofNat 64 4) = false := by simp [BitVec.ult]; omega
    simp only [this, Bool.not_false, ↓reduceIte, Nat.min_eq_right (by omega : 4 ≤ x.toNat)]
    decide

theorem eval_rdiN :
    Sym.eval E (.bin .add .W64 (.lit 18446744073709551608) (.var rdiG)) =
      E.vars rdiG - BitVec.ofNat 64 8 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.sub_eq_add_neg]
  rfl

theorem eval_cT (j : Nat) :
    (cT j).eval E = (E.vars (testG j) &&& E.vars 8 == 0#64) := by
  simp only [cT, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]

theorem eval_cZ :
    cZ.eval E = !(E.vars rdiG - BitVec.ofNat 64 8 == 0#64) := by
  simp only [cZ, SBool.eval, CmpOp.apply, low_W64]
  rw [eval_rdiN]
  rfl

theorem eval_nxtS :
    nxtS.eval E = (saturatingAdd (UInt64.ofBitVec (E.vars firstG)) 4).toBitVec := by
  simp only [nxtS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, saturatingAdd]
  generalize E.vars firstG = f
  by_cases h : f.toNat + 4 < 2 ^ 64
  · have : ((BitVec.ofNat 64 4 + f).unsigned != (BitVec.ofNat 64 4).unsigned + f.unsigned) = false := by
      simp [BitVec.unsigned]; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_ofBitVec, h]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · have : ((BitVec.ofNat 64 4 + f).unsigned != (BitVec.ofNat 64 4).unsigned + f.unsigned) = true := by
      simp [BitVec.unsigned]; omega
    simp only [this, ↓reduceIte, UInt64.toNat_ofBitVec, h]
    rfl

theorem eval_cB :
    cB.eval E = decide (saturatingAdd (UInt64.ofBitVec (E.vars firstG)) 4 < UInt64.ofBitVec (E.vars 2)) := by
  simp only [cB, SBool.eval, CmpOp.apply, low_W64]
  rw [eval_nxtS]
  simp [BitVec.ult, UInt64.lt_iff_toNat_lt, Sym.eval]

theorem eval_foundS (j : Nat) :
    (foundS j).eval E = E.vars firstG + BitVec.ofNat 64 j := by
  unfold foundS
  split
  · subst_vars; simp [Sym.eval]
  · simp [Sym.eval, BinOp.apply]

end

end ProverAsm.Keccak.X64.FirstNonce
