module

public import NativeRustcArm.XmssVerify.Head
public import NativeRustcArm.XmssVerify.Model
meta import NativeRustcArm.Code.Xmss.XmssVerify

/-!
# `xmss_verify`: the prologue and the parsing of the signature

Block 0, from the entry to the first call of `LayerSignature::read`, reads the key through X0 and
the signature's leaf index through X2; it is run in three pieces, each with one caller's buffer as
region 1 (the three buffers may overlap one another):

* `b0a` (the key at X0): the callee-saved registers to the save area, the frame allocated, the
  key's first two words into X8 and X9, the message's address into X20, the frame's base into X21;
* `b0b` (the signature at X2): the leaf index, a `u32`, into X19 (`ldr w19, [x2], #4`), the
  slice descriptor's pointer `sig + 4` to `2960`;
* `b0c` (the key at X0): the key to the frame at `0`, the descriptor's length `2400` to `2968`,
  the bottom layer's address `44` into X0 and X23.

Block 1 reads the top layer into `1244` using the advanced descriptor. `Parsed` records the key
and both decoded layers in the frame, the leaf index in X19 and the message's address in X20: the
message and the signature are read where the caller put them, they are not copied.
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm.Sym NativeRustcArm LeanVM.Protocol.KeccakHash

set_option Elab.async false

@[expose] public section

/-- At block 2: the key and the layers in the frame, the leaf index in X19, the caller's message
in X20. -/
structure Parsed (w : XmssInput) (m₀ m : MachineData) : Prop where
  common : Common m₀ m
  x19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 (li w).toNat
  x20 : (m.regs.getXReg .X20).toBitVec = msgA m₀
  x21 : (m.regs.getXReg .X21).toBitVec = ad m₀ (fb + 0)
  x22 : (m.regs.getXReg .X22).toBitVec = ad m₀ (fb + 1244)
  x23 : (m.regs.getXReg .X23).toBitVec = ad m₀ (fb + 44)
  pk : BytesAt m.dmem (ad m₀ (fb + 0)) (pkB w)
  bottom : BytesAt m.dmem (ad m₀ (fb + 44)) (bottomL w).memBytes
  top : BytesAt m.dmem (ad m₀ (fb + 1244)) (topL w).memBytes

/-- The frame as region 0, SP its base. -/
def stF0 (known : List (XReg × Sym)) : SState := init [(3424, true)] (.ptr 0 0) known

/-- Block 0's first 14 directives: the prologue and the key's first two words. -/
def b0a : List Directive := b0.take 14

/-- Block 0's next 2 directives: the leaf index and the slice descriptor's pointer. -/
def b0b : List Directive := (b0.drop 14).take 2

/-- Block 0's last 8 directives: the key to the frame, the call of `LayerSignature::read`. -/
def b0c : List Directive := b0.drop 16

/-- The symbolic state at the entry: region 0 the frame (SP its top), 1 the key. -/
def stA : SState := init [(3424, true), (32, false)] (.ptr 0 3424) [(.X0, .ptr 1 0)]

sym_block b0a_exec := exec b0a stA

/-- The symbolic state after `b0a`. -/
def stA' : SState := ((exec b0a stA).getD (stA, .fall)).1

theorem stA'_facts : stA'.reg .X0 = some (.ptr 1 0) ∧ stA'.reg .X1 = some (.ptr 0 2960) ∧
    stA'.reg .X2 = some (.reg .X2) ∧ stA'.reg .X8 = some (.load 1 0 8) ∧
    stA'.reg .X9 = some (.load 1 8 8) ∧ stA'.reg .X20 = some (.reg .X1) ∧
    stA'.reg .X21 = some (.ptr 0 0) ∧ stA'.reg .X29 = some (.ptr 0 3328) ∧
    stA'.sp = .ptr 0 0 ∧ writesIn stA' [0] = true := by decide +kernel

theorem stA'_save : ∀ j < 12, ∀ t < 8,
    findWrite 0 (3328 + 8 * j + t) stA'.mem = some (.reg (saveRegs.getD j .X0), t) := by
  decide +kernel

/-- The symbolic state at `b0b`: region 0 the frame (SP its base), 1 the signature's first four
bytes. -/
def stB : SState := init [(3424, true), (4, false)] (.ptr 0 0) [(.X2, .ptr 1 0)]

sym_block b0b_exec := exec b0b stB

/-- The symbolic state after `b0b`. -/
def stB' : SState := ((exec b0b stB).getD (stB, .fall)).1

theorem stB'_facts : stB'.sp = .ptr 0 0 ∧ stB'.reg .X29 = some (.reg .X29) ∧
    writesIn stB' [0] = true ∧ (∀ x, 3328 ≤ x → x < 3424 → findWrite 0 x stB'.mem = none) ∧
    (∀ r ∈ [XReg.X0, .X1, .X8, .X9, .X20, .X21], stB'.reg r = some (.reg r)) ∧
    stB'.reg .X19 = some (.load 1 0 4) ∧
    (∀ t < 8, findWrite 0 (2960 + t) stB'.mem = some (.ptr 1 4, t)) := by decide +kernel

/-- The symbolic state at `b0c`: region 0 the frame (SP its base), 1 the key. -/
def stC : SState := init [(3424, true), (32, false)] (.ptr 0 0) [(.X0, .ptr 1 0)]

sym_block b0c_exec := exec b0c stC

/-- The symbolic state after `b0c`. -/
def stC' : SState := ((exec b0c stC).getD (stC, .fall)).1

theorem stC'_facts : stC'.sp = .ptr 0 0 ∧ stC'.reg .X29 = some (.reg .X29) ∧
    writesIn stC' [0] = true ∧ (∀ x, 3328 ≤ x → x < 3424 → findWrite 0 x stC'.mem = none) ∧
    stC'.reg .X0 = some (.ptr 0 44) ∧ stC'.reg .X23 = some (.ptr 0 44) ∧
    (∀ r ∈ [XReg.X1, .X19, .X20, .X21], stC'.reg r = some (.reg r)) ∧
    firstOverlap 0 2960 8 stC'.mem = none ∧
    (∀ t < 8, findWrite 0 (2968 + t) stC'.mem = some (.lit 2400, t)) := by decide +kernel

theorem stC'_pk : (∀ t < 8, findWrite 0 (0 + t) stC'.mem = some (.reg .X8, t)) ∧
    (∀ t < 8, findWrite 0 (8 + t) stC'.mem = some (.reg .X9, t)) ∧
    (∀ t < 8, findWrite 0 (16 + t) stC'.mem = some (.load 1 16 8, t)) ∧
    (∀ t < 8, findWrite 0 (24 + t) stC'.mem = some (.load 1 24 8, t)) := by decide +kernel

sym_block b1_exec := exec b1 (stF0 [(.X23, .ptr 0 44)])

/-- The symbolic state after block 1. -/
def st1 : SState := ((exec b1 (stF0 [(.X23, .ptr 0 44)])).getD (stF0 [], .fall)).1

theorem st1_facts : st1.reg .X0 = some (.ptr 0 1244) ∧ st1.reg .X1 = some (.ptr 0 2960) ∧
    st1.mem = [] ∧ st1.sp = .ptr 0 0 ∧ st1.reg .X22 = some (.ptr 0 1244) ∧
    st1.reg .X23 = some (.ptr 0 44) ∧
    (∀ r ∈ [XReg.X19, .X20, .X21, .X29], st1.reg r = some (.reg r)) ∧
    writesIn st1 [0] = true ∧
    (∀ x, 3328 ≤ x → x < 3424 → findWrite 0 x st1.mem = none) := by decide +kernel

end

end NativeRustcArm.Xmss.XmssVerify
