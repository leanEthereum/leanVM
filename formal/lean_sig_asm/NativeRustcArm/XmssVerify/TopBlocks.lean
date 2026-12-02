module

public import NativeRustcArm.Code.Common.Memset.Names
public import NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify.Node
public import NativeRustcArm.XmssVerify.Turn
public import NativeRustcArm.XmssVerify.Fold
meta import NativeRustcArm.Code.Xmss.XmssVerify
public meta import NativeRustcArm.XmssVerify.Turn

/-!
# `xmss_verify`: the top path loop's blocks

Block 15, a turn's head (`x26` the level `z + 1`, `x22` the path node `z` at `1244 + 16 z`, the
index `var 0 = 16 z`, the current node in `x9`, `x8`): the current node and the sibling stored as
the children at `2568` in the order bit `z` of the key index `x19` says (`c15`), the address at
`2944` (`hi` the level with the top flag), `memset` of the hasher at `2960`. Block 21, a turn's
tail: the hash's first 16 bytes to `x9`, `x8`, `x22` to the next path node, back to block 15 until
`z + 1 = 16`. Block 22: the root compared with the key's (`x0`).
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm.Sym NativeRustcArm LeanVM.Protocol.KeccakHash NativeRustc

set_option Elab.async false

@[expose] public section

/-- The registers block 15 knows. -/
def knownT : List (XReg × Sym) :=
  [(.X24, .ptr 0 2528), (.X20, .ptr 0 2568),
    (.X22, .bin .add .W64 (.ptr 0 1244) (.var 0)), (.X23, .lit 1), (.X25, .lit 3)]

sym_block b15_exec := exec b15 (initL knownT)

/-- The symbolic state after block 15. -/
def st15 : SState := ((exec b15 (initL knownT)).getD (initL knownT, .fall)).1

theorem b15_exec' : exec b15 (initL knownT) = some (st15, .call NativeRustcArm.Common.Memset.entryLabel) := by
  rw [b15_exec]
  rfl

/-- Bit `z` of the key index is zero: `tst x10, x19` with `x10 = 1 << (x26 - 1)`. -/
def c15 : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .lslv .W64 (.lit 1) (.bin .sub .W64 (.reg .X26) (.lit 1)))
    (.reg .X19)) (.lit 0)

theorem st15_facts : st15.reg .X0 = some (.ptr 0 2960) ∧ st15.reg .X1 = some (.lit 0) ∧
    st15.reg .X2 = some (.lit 344) ∧ st15.sp = .ptr 0 0 ∧
    (initL knownT).reg .X29 = some (.reg .X29) ∧ st15.reg .X29 = some (.reg .X29) ∧
    writesIn st15 [0] = true ∧ (∀ x, 3328 ≤ x → x < 3424 → findWrite 0 x st15.mem = none) ∧
    (∀ p ∈ knownT, st15.reg p.1 = some p.2) ∧
    (∀ r ∈ [XReg.X19, .X21, .X26], st15.reg r = some (.reg r)) ∧
    firstOverlap 0 0 32 st15.mem = none ∧ firstOverlap 0 1244 1200 st15.mem = none := by
  decide +kernel

theorem st15_children :
    (∀ t < 8, findWrite 0 (2568 + t) st15.mem =
      some (.ite c15 (.reg .X9) (.loadx 0 1244 (.var 0) 8), t)) ∧
    (∀ t < 8, findWrite 0 (2576 + t) st15.mem =
      some (.ite c15 (.reg .X8) (.loadx 0 1252 (.var 0) 8), t)) ∧
    (∀ t < 8, findWrite 0 (2584 + t) st15.mem =
      some (.ite c15 (.loadx 0 1244 (.var 0) 8) (.reg .X9), t)) ∧
    (∀ t < 8, findWrite 0 (2592 + t) st15.mem =
      some (.ite c15 (.loadx 0 1252 (.var 0) 8) (.reg .X8), t)) := by
  decide +kernel

theorem st15_addr :
    (∀ t < 4, findWrite 0 (2944 + t) st15.mem =
      some (.bin .lsrv .W64 (.reg .X19) (.reg .X26), t)) ∧
    (∀ t < 2, findWrite 0 (2948 + t) st15.mem = some (.reg .X26, t)) ∧
    (∀ t < 1, findWrite 0 (2950 + t) st15.mem =
      some (.un (.ubfm 16 31) .W32 (.bin .orr .W32 (.reg .X26) (.lit 8388608)), t)) ∧
    (∀ t < 1, findWrite 0 (2951 + t) st15.mem = some (.lit 3, t)) ∧
    (∀ t < 8, findWrite 0 (2952 + t) st15.mem = some (.lit 0, t)) := by
  decide +kernel

sym_block b21_exec := exec b21 (stF0 [])

/-- The symbolic state after block 21. -/
def st21 : SState := ((exec b21 (stF0 [])).getD (stF0 [], .fall)).1

/-- Another turn: `x26 + 1 ≠ 17`. -/
def c21 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 1)) (.lit 17))

theorem b21_exec' : exec b21 (stF0 []) = some (st21, .cond c21 NativeRustcArm.Xmss.XmssVerify.label_5) := by
  rw [b21_exec]
  rfl

theorem st21_facts : st21.sp = .ptr 0 0 ∧ st21.reg .X29 = some (.reg .X29) ∧ st21.mem = [] ∧
    (∀ r ∈ [XReg.X19, .X20, .X21, .X23, .X24, .X25], st21.reg r = some (.reg r)) ∧
    st21.reg .X26 = some (.bin .add .W64 (.reg .X26) (.lit 1)) ∧
    st21.reg .X22 = some (.bin .add .W64 (.reg .X22) (.lit 16)) ∧
    st21.reg .X9 = some (.load 0 2960 8) ∧ st21.reg .X8 = some (.load 0 2968 8) := by
  decide +kernel

sym_block b22_exec := exec b22 (stF0 [])

/-- The symbolic state after block 22. -/
def st22 : SState := ((exec b22 (stF0 [])).getD (stF0 [], .fall)).1

theorem b22_exec' : exec b22 (stF0 []) = some (st22, .jump NativeRustcArm.Xmss.XmssVerify.label_8) := by
  rw [b22_exec]
  rfl

theorem st22_facts : st22.sp = .ptr 0 0 ∧ st22.reg .X29 = some (.reg .X29) ∧ st22.mem = [] ∧
    keeps (stF0 []) st22 = true ∧
    st22.reg .X0 = some (.ite (.not (.ite (.cmp .eq .W64 (.reg .X9) (.load 0 0 8))
      (.cmp .eq .W64 (.reg .X8) (.load 0 8 8)) (.lit false))) (.lit 0) (.lit 1)) := by
  decide +kernel

end

/-! ## Values -/

public section

variable [Labels] {env : Env}

theorem c15_eval {z e : Nat} (hz : z < 16) (he : e < 2 ^ 64)
    (h26 : env.regs .X26 = BitVec.ofNat 64 (z + 1)) (h19 : env.regs .X19 = BitVec.ofNat 64 e) :
    c15.eval env = decide (e >>> z &&& 1 = 0) := by
  have := bit_eq (BitVec.ofNat 64 e) z (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he] at this
  rw [← this]
  have hs : (BitVec.ofNat 64 (z + 1) - BitVec.ofNat 64 1).toNat = z := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [c15, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h26, h19,
    RegWidth.bits, hs, Nat.mod_eq_of_lt (show z < 64 by omega)]

theorem lo15_toNat {z e : Nat} (hz : z < 16) (he : e < 2 ^ 64)
    (h26 : env.regs .X26 = BitVec.ofNat 64 (z + 1)) (h19 : env.regs .X19 = BitVec.ofNat 64 e) :
    ((Sym.bin .lsrv .W64 (.reg .X19) (.reg .X26)).eval env).toNat = e >>> (z + 1) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h19, h26, RegWidth.bits]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show z + 1 < 64 by omega)]
  exact (BitVec.toNat_ushiftRight (x := BitVec.ofNat 64 e) (i := z + 1)).trans
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he])

omit [Labels] in
/-- The address's `hi` bytes of a top node at level `z + 1`, as block 15 stores them. -/
theorem hiTop : ∀ z < 16, [UInt8.ofNat (BitVec.ofNat 64 (z + 1)).toNat,
    UInt8.ofNat ((BitVec.ofNat 64 (z + 1)).toNat / 256),
    UInt8.ofNat (UnOp.apply (.ubfm 16 31) .W32
      (BinOp.apply .orr .W32 (BitVec.ofNat 64 (z + 1)) (BitVec.ofNat 64 8388608))).toNat] =
    (u32Bytes (Xmss.layerHi 1 (z + 1).toUInt32)).take 3 := by
  decide +kernel

omit [Labels] in
/-- A 64-bit sum. -/
theorem binAdd64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp [BinOp.apply]

end

end NativeRustcArm.Xmss.XmssVerify
