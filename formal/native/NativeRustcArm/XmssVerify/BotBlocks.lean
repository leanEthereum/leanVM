module

public import NativeRustcArm.Code.Common.Memset.Names
public import NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify.Node
public import NativeRustcArm.XmssVerify.Turn
public import NativeRustcArm.XmssVerify.Fold
meta import NativeRustcArm.Code.Xmss.XmssVerify
public meta import NativeRustcArm.XmssVerify.Turn

/-!
# `xmss_verify`: the bottom path loop's blocks

Block 5, a turn's head (`x23` the level `z`, `x26` the path node `z` at `44 + 16 z`, the
index `var 0 = 16 z`): the current node at `2506` and the sibling stored as the children at
`2568` in the order bit `z` of the key index `x19` says (`c5`), the address at `2944` (`lo` the
key index shifted by `z + 1`, the level `z + 1`, the type `3`), `memset` of the hasher at `2960`.
Block 11, a turn's tail: the hash's first 16 bytes to the current node, `x26` to the next path
node, back to block 5 until `z + 1 = 16`. Their values (`c5_eval`, `lvl5_toNat`,
`lo5_toNat`).
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm.Sym NativeRustcArm LeanVM.Protocol.KeccakHash NativeRustc

set_option Elab.async false

@[expose] public section

/-- The registers block 5 knows. -/
def knownB : List (XReg × Sym) :=
  [(.X24, .ptr 0 2448), (.X25, .ptr 0 2568), (.X28, .ptr 0 2528),
    (.X26, .bin .add .W64 (.ptr 0 44) (.var 0)), (.X27, .lit 1), (.X20, .lit 3)]

sym_block b5_exec := exec b5 (initL knownB)

/-- The symbolic state after block 5. -/
def st5 : SState := ((exec b5 (initL knownB)).getD (initL knownB, .fall)).1

theorem b5_exec' : exec b5 (initL knownB) = some (st5, .call NativeRustcArm.Common.Memset.entryLabel) := by
  rw [b5_exec]
  rfl

/-- Bit `z` of the key index is zero: `tst x9, x19` with `x9 = 1 << x23`. -/
def c5 : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .lslv .W64 (.lit 1) (.reg .X23)) (.reg .X19)) (.lit 0)

/-- The level `x23 + 1`. -/
def lvl5 : Sym := .bin .add .W64 (.reg .X23) (.lit 1)

theorem st5_facts : st5.reg .X0 = some (.ptr 0 2960) ∧ st5.reg .X1 = some (.lit 0) ∧
    st5.reg .X2 = some (.lit 344) ∧ st5.sp = .ptr 0 0 ∧ (initL knownB).reg .X29 = some (.reg .X29) ∧
    st5.reg .X29 = some (.reg .X29) ∧ writesIn st5 [0] = true ∧
    (∀ x, 3328 ≤ x → x < 3424 → findWrite 0 x st5.mem = none) ∧ st5.reg .X23 = some lvl5 ∧
    (∀ p ∈ knownB, st5.reg p.1 = some p.2) ∧
    (∀ r ∈ [XReg.X19, .X21, .X22], st5.reg r = some (.reg r)) ∧
    firstOverlap 0 0 32 st5.mem = none ∧
    firstOverlap 0 44 2400 st5.mem = none := by
  decide +kernel

theorem st5_children :
    (∀ t < 8, findWrite 0 (2568 + t) st5.mem =
      some (.ite c5 (.load 0 2506 8) (.loadx 0 44 (.var 0) 8), t)) ∧
    (∀ t < 8, findWrite 0 (2576 + t) st5.mem =
      some (.ite c5 (.load 0 2514 8) (.loadx 0 52 (.var 0) 8), t)) ∧
    (∀ t < 8, findWrite 0 (2584 + t) st5.mem =
      some (.ite c5 (.loadx 0 44 (.var 0) 8) (.load 0 2506 8), t)) ∧
    (∀ t < 8, findWrite 0 (2592 + t) st5.mem =
      some (.ite c5 (.loadx 0 52 (.var 0) 8) (.load 0 2514 8), t)) := by
  decide +kernel

theorem st5_addr :
    (∀ t < 4, findWrite 0 (2944 + t) st5.mem = some (.bin .lsrv .W64 (.reg .X19) lvl5, t)) ∧
    (∀ t < 2, findWrite 0 (2948 + t) st5.mem = some (lvl5, t)) ∧
    (∀ t < 1, findWrite 0 (2950 + t) st5.mem = some (.un (.ubfm 16 31) .W32 lvl5, t)) ∧
    (∀ t < 1, findWrite 0 (2951 + t) st5.mem = some (.lit 3, t)) ∧
    (∀ t < 8, findWrite 0 (2952 + t) st5.mem = some (.lit 0, t)) := by
  decide +kernel

sym_block b11_exec := exec b11 (stF0 [(.X24, .ptr 0 2448)])

/-- The symbolic state after block 11. -/
def st11 : SState := ((exec b11 (stF0 [(.X24, .ptr 0 2448)])).getD (stF0 [], .fall)).1

/-- Another turn: `x23 ≠ 16`. -/
def c11 : SBool := .not (.cmp .eq .W64 (.reg .X23) (.lit 16))

theorem b11_exec' :
    exec b11 (stF0 [(.X24, .ptr 0 2448)]) = some (st11, .cond c11 NativeRustcArm.Xmss.XmssVerify.label_2) := by
  rw [b11_exec]
  rfl

theorem st11_facts : st11.sp = .ptr 0 0 ∧ st11.reg .X29 = some (.reg .X29) ∧
    writesIn st11 [0] = true ∧ (∀ x, 3328 ≤ x → x < 3424 → findWrite 0 x st11.mem = none) ∧
    (∀ r ∈ [XReg.X28, .X20, .X21, .X22, .X19, .X23, .X25, .X27],
      st11.reg r = some (.reg r)) ∧
    st11.reg .X24 = some (.ptr 0 2448) ∧
    st11.reg .X26 = some (.bin .add .W64 (.reg .X26) (.lit 16)) ∧
    (∀ t < 8, findWrite 0 (2506 + t) st11.mem = some (.load 0 2960 8, t)) ∧
    (∀ t < 8, findWrite 0 (2514 + t) st11.mem = some (.load 0 2968 8, t)) ∧
    firstOverlap 0 0 32 st11.mem = none ∧
    firstOverlap 0 44 2400 st11.mem = none := by
  decide +kernel

end

/-! ## Values -/

public section

variable [Labels] {env : Env}

theorem c5_eval {z e : Nat} (hz : z < 16) (he : e < 2 ^ 64)
    (h23 : env.regs .X23 = BitVec.ofNat 64 z) (h19 : env.regs .X19 = BitVec.ofNat 64 e) :
    c5.eval env = decide (e >>> z &&& 1 = 0) := by
  have := bit_eq (BitVec.ofNat 64 e) z (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he] at this
  rw [← this]
  simp only [c5, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h23, h19,
    RegWidth.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show z < 64 by omega)]

theorem lvl5_toNat {z : Nat} (hz : z < 16) (h23 : env.regs .X23 = BitVec.ofNat 64 z) :
    (lvl5.eval env).toNat = z + 1 := by
  simp only [lvl5, Sym.eval, BinOp.apply, low_W64, ext_W64, h23, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem lo5_toNat {z e : Nat} (hz : z < 16) (he : e < 2 ^ 64)
    (h23 : env.regs .X23 = BitVec.ofNat 64 z) (h19 : env.regs .X19 = BitVec.ofNat 64 e) :
    ((Sym.bin .lsrv .W64 (.reg .X19) lvl5).eval env).toNat = e >>> (z + 1) := by
  have h1 := lvl5_toNat hz h23
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h19, RegWidth.bits]
  rw [h1, Nat.mod_eq_of_lt (show z + 1 < 64 by omega)]
  exact (BitVec.toNat_ushiftRight (x := BitVec.ofNat 64 e) (i := z + 1)).trans
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he])

end

end NativeRustcArm.Xmss.XmssVerify
