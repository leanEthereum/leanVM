module

public import Elf.Arm.Sym
public import NativeRustcArm.Code.Sphincs.SphincsVerify
public import NativeRustcArm.SphincsVerify.Step
public import NativeRustcArm.SphincsVerify.Digest.Copy
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify
public meta import NativeRustcArm.SphincsVerify.Step

/-!
# The digest's blocks, run by the symbolic executor

The blocks `b36` to `b45` (`b36` in two parts: `b36A` reads `FRAME` and `b36B` the message) run in
the frame (region 0, SP its base, X29 the saved registers) from the registers each reads
(`run_b<k>`). The bit loop `b43` runs in its own regions (`s43`): region 0 the 39 digest bytes it
reads at X20, region 1 the leaf's 8 bytes it stores at X9.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- The first part of `b36`: the digest input's `R`, `PK.seed`, `PK.root` and `FRAME`. -/
def b36A : List Directive := b36.take 37

/-- The second part of `b36`: the message, then the call to `memcpy`. -/
def b36B : List Directive := b36.drop 37

/-- At `b36A`: the frame and `FRAME`'s 42 bytes (region 1, at its label). -/
def sA : SState :=
  init [(25776, true), (42, false)] (.ptr 0 0)
    [(.X29, .ptr 0 25680), (.X23, .ptr 0 92), (.X21, .ptr 0 10004), (.X27, .ptr 0 10048)]
    [(NativeRustcArm.SphincsVerifyProof.frameLabel, 1)]

/-- At `b36B`: the frame and the message (region 1, X27); X9 holds `FRAME`'s bytes `24 .. 32`. -/
def sB : SState :=
  init [(25776, true), (36, false)] (.ptr 0 0)
    [(.X29, .ptr 0 25680), (.X0, .ptr 0 23840), (.X1, .ptr 0 10520), (.X2, .lit 132),
      (.X9, .var 0), (.X11, .ptr 0 10520), (.X27, .ptr 1 0)]

/-- The byte index of bit `X8 + j` of the digest, as the loop computes it (`lsr`). -/
def bix (j : Nat) : Sym :=
  .un (.ubfm 3 63) .W64 (if j = 0 then .reg .X8 else .bin .add .W64 (.reg .X8) (.lit j))

/-- At `b43`: the digest (region 0, X20), the leaf's word (region 1, X9), X10 `6`; the byte
indices below `35`. -/
def s43 : SState :=
  init [(39, false), (8, false)] .sp [(.X20, .ptr 0 0), (.X9, .ptr 1 0), (.X10, .lit 6)] []
    ([0, 2, 3, 4, 5, 6, 7, 8, 9].map fun j ↦ (bix j, 35))

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b36A := exec b36A sA
sym_block run_b36B := exec b36B sB
sym_block run_b37 := exec b37 (frameS [])
sym_block run_b38 := exec b38 (frameS [])
sym_block run_b39 := exec b39 (frameS [])
sym_block run_b40 := exec b40 (frameS [])
sym_block run_b41 := exec b41 (frameS [])
sym_block run_b42 := exec b42 (frameS [])
sym_block run_b43 := exec b43 s43
sym_block run_b44 := exec b44 (frameS [(.X21, .ptr 0 22544)])
sym_block run_b45 := exec b45 (frameS [])

public section

theorem length_b36A : b36A.length = 37 := by decide
theorem length_b36B : b36B.length = 10 := by decide

theorem b36A_in_code : b36A.IsInfixAt Sphincs.SphincsVerify.code b36Offset :=
  isInfixAt_take b36_in_code 37

theorem b36B_in_code : b36B.IsInfixAt Sphincs.SphincsVerify.code (b36Offset + 37) := by
  have h := isInfixAt_drop b36_in_code 37
  rwa [show min 37 b36.length = 37 by decide] at h

end

end NativeRustcArm.SphincsVerifyProof.Digest
