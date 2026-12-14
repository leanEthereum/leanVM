module

public import Elf.Arm.Sym
public import NativeRustcArm.Code.Sphincs.SphincsVerify
public import NativeRustcArm.SphincsVerify.Step
public import NativeRustcArm.SphincsVerify.Digest.Copy
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify
public meta import NativeRustcArm.SphincsVerify.Step

/-!
# The digest's blocks, run by the symbolic executor

The blocks `b28` to `b32` (`b28` in two parts: `b28A` reads `FRAME` and `b28B` the message) run in
the frame (region 0, SP its base, X29 the saved registers) from the registers each reads
(`run_b<k>`). The bit loop `b30` runs in its own regions (`s30`): region 0 the 32 digest bytes it
reads at X23, region 1 the leaf's 8 bytes it stores at X9.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- The first part of `b28`: the digest input's `R`, `PK.seed`, `PK.root` and `FRAME`'s first 16
bytes. -/
def b28A : List Directive := b28.take 31

/-- The second part of `b28`: `FRAME`'s last 4 bytes, the message, the input's copy, then the call
to `keccak256::hash`. -/
def b28B : List Directive := b28.drop 31

/-- At `b28A`: the frame and `FRAME`'s 20 bytes (region 1, at its label). -/
def sA : SState :=
  init [(17344, true), (20, false)] (.ptr 0 0)
    [(.X29, .ptr 0 17248), (.X22, .ptr 0 7520)]
    [(NativeRustcArm.frameLabel, 1)]

/-- `FRAME`'s last 4 bytes, little-endian, the literal `b28A` builds. -/
def frameTail : Nat := 829828400

/-- At `b28B`: the frame and the message (region 1, X12); X8 holds `FRAME`'s last 4 bytes. -/
def sB : SState :=
  init [(17344, true), (40, false)] (.ptr 0 0)
    [(.X29, .ptr 0 17248), (.X22, .ptr 0 7520), (.X12, .ptr 1 0), (.X8, .lit frameTail),
      (.X0, .ptr 0 14464), (.X1, .ptr 0 16064), (.X2, .lit 120)]

/-- The byte index of bit `X8 + j` of the digest, as the loop computes it (`lsr`). -/
def bix (j : Nat) : Sym :=
  .un (.ubfm 3 63) .W64 (if j = 0 then .reg .X8 else .bin .add .W64 (.reg .X8) (.lit j))

/-- At `b30`: the digest (region 0, X23), the leaf's word (region 1, X9), X10 `6`; the byte
indices below `22`. -/
def s30 : SState :=
  init [(32, false), (8, false)] .sp [(.X23, .ptr 0 0), (.X9, .ptr 1 0), (.X10, .lit 6)] []
    ([0, 2, 3, 4, 5, 6, 7, 8, 9].map fun j ↦ (bix j, 22))

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b28A := exec b28A sA
sym_block run_b28B := exec b28B sB
sym_block run_b29 := exec b29 (frameS [])
sym_block run_b30 := exec b30 s30
sym_block run_b31 := exec b31 (frameS [])
sym_block run_b32 := exec b32 (frameS [])

public section

theorem length_b28A : b28A.length = 31 := by decide
theorem length_b28B : b28B.length = 35 := by decide

theorem b28A_in_code : b28A.IsInfixAt Sphincs.SphincsVerify.code b28Offset :=
  isInfixAt_take b28_in_code 31

theorem b28B_in_code : b28B.IsInfixAt Sphincs.SphincsVerify.code (b28Offset + 31) := by
  have h := isInfixAt_drop b28_in_code 31
  rwa [show min 31 b28.length = 31 by decide] at h

end

end NativeRustcArm.SphincsVerifyProof.Digest
