module

public import Elf.Arm.Sym
public import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify
public import NativeRustcArm.SphincsVerify.Step
public import NativeRustcArm.SphincsVerify.Digest.Copy
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify
public meta import NativeRustcArm.SphincsVerify.Step

/-!
# The digest's blocks, run by the symbolic executor

The blocks `b27` to `b31` (`b27` in two parts: `b27A` reads `FRAME` and `b27B` the message) run in
the frame (region 0, SP its base, X29 the saved registers) from the registers each reads
(`run_b<k>`). The bit loop `b30` runs in its own regions (`s30`): region 0 the 32 digest bytes it
reads at X21, region 1 the leaf's 8 bytes it stores at X9.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- The first part of `b27`: the digest input's `R`, `PK.seed`, `PK.root` and `FRAME`. -/
def b27A : List Directive := b27.take 34

/-- The second part of `b27`: the message, then the call to `memcpy`. -/
def b27B : List Directive := b27.drop 34

/-- At `b27A`: the frame and `FRAME`'s 42 bytes (region 1, at its label). -/
def sA : SState :=
  init [(14592, true), (42, false)] (.ptr 0 0)
    [(.X29, .ptr 0 14496), (.X22, .ptr 0 5916), (.X25, .ptr 0 6464)]
    [(NativeRustcArm.frameLabel, 1)]

/-- At `b27B`: the frame and the message (region 1, X11); X9 holds `FRAME`'s bytes `24 .. 32`. -/
def sB : SState :=
  init [(14592, true), (36, false)] (.ptr 0 0)
    [(.X29, .ptr 0 14496), (.X0, .ptr 0 13520), (.X1, .ptr 0 6464), (.X2, .lit 132),
      (.X9, .var 0), (.X11, .ptr 1 0), (.X25, .ptr 0 6464)]

/-- The byte index of bit `X8 + j` of the digest, as the loop computes it (`lsr`). -/
def bix (j : Nat) : Sym :=
  .un (.ubfm 3 63) .W64 (if j = 0 then .reg .X8 else .bin .add .W64 (.reg .X8) (.lit j))

/-- At `b30`: the digest (region 0, X21), the leaf's word (region 1, X9), X10 `6`; the byte
indices below `20`. -/
def s30 : SState :=
  init [(32, false), (8, false)] .sp [(.X21, .ptr 0 0), (.X9, .ptr 1 0), (.X10, .lit 6)] []
    ([0, 2, 3, 4, 5, 6, 7, 8, 9].map fun j ↦ (bix j, 20))

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b27A := exec b27A sA
sym_block run_b27B := exec b27B sB
sym_block run_b28 := exec b28 (frameS [])
sym_block run_b29 := exec b29 (frameS [])
sym_block run_b30 := exec b30 s30
sym_block run_b31 := exec b31 (frameS [])

public section

theorem length_b27A : b27A.length = 34 := by decide
theorem length_b27B : b27B.length = 10 := by decide

theorem b27A_in_code : b27A.IsInfixAt Sphincs.SphincsVerify.code b27Offset :=
  isInfixAt_take b27_in_code 34

theorem b27B_in_code : b27B.IsInfixAt Sphincs.SphincsVerify.code (b27Offset + 34) := by
  have h := isInfixAt_drop b27_in_code 34
  rwa [show min 34 b27.length = 34 by decide] at h

end

end NativeRustcArm.SphincsVerifyProof.Digest
