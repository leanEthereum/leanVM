module

public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Code.Vm.FieldEqKernelScaled
public meta import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Code.Vm.FieldEqKernelScaled

/-!
# `eq_kernel_scaled`'s blocks, run by the symbolic executor (AArch64)

Region 0 is the 112-byte frame below the entry's SP: `[sp]`, `[sp, 8]` two byte counts, the twelve
saved registers at 16-111. The entry (`b0`, up to `bl eq_kernel`) from `entS`; the register blocks
from `midS` (SP the frame's base); `Scaled::fill`'s call of level `0` (`b7`) from `f0S` (region 1
coordinate `8`, X24 `point` and X25 `8`), of level `ℓ` from `fS ℓ` (X25 `point + 128`); a pair's
head (`ldp x1, x2, [P, #-8]`, `bl Scaled::mul`) from `hdS P` (region 1 the low entry), its tail
from `tlS P Q` (region 2 the high entry). `hdOk`, `tlOk`: what the pair loop needs of them.
-/

namespace NativeRustcVmArm.Field.EqKernelScaled

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FieldEqKernelScaled NativeRustcVmArm.Arrays

@[expose] public section

/-- The saved registers' slots. -/
def slots : List (Nat × XReg) :=
  [(16, .X29), (24, .X30), (32, .X28), (40, .X27), (48, .X26), (56, .X25), (64, .X24),
    (72, .X23), (80, .X22), (88, .X21), (96, .X20), (104, .X19)]

def entS : SState := init [(112, true)] (.ptr 0 112)
def midS : SState := init [(112, true)] (.ptr 0 0)
def f0S : SState := init [(112, true), (16, false)] (.ptr 0 0) [(.X24, .ptr 1 (-128)), (.X25, .lit 8)]
def fS (l : Nat) : SState := init [(112, true), (16, false)] (.ptr 0 0) [(.X25, .ptr 1 (-(16 * l : Int)))]
def hdS (P : XReg) : SState := init [(112, true), (16, false)] (.ptr 0 0) [(P, .ptr 1 8)]
def tlS (P Q : XReg) : SState :=
  init [(112, true), (16, false), (16, false)] (.ptr 0 0) [(P, .ptr 1 8), (Q, .ptr 2 8)]

/-- A pair's head: X0 the `Scaled`, X1, X2 the low entry, `P` kept, the other callee-saved
registers kept, no write. -/
def hdOk (P : XReg) (S : SState) : Bool :=
  S.reg .X0 == some (.reg .X20) && S.reg .X1 == some (.load 1 0 8) &&
    S.reg .X2 == some (.load 1 8 8) && S.mem.isEmpty && S.sp == .ptr 0 0 &&
    calleeRegs.all fun r ↦ if r == P then S.reg r == some (.ptr 1 8) else S.reg r == some (.reg r)

/-- A pair's tail: the high entry X0, X1, the low entry `xor`ed with them, `P`, `Q` the next pair,
`C` one less, the other callee-saved registers kept. -/
def tlOk (P Q C : XReg) (S : SState) : Bool :=
  S.sp == .ptr 0 0 && S.reg P == some (.ptr 1 24) && S.reg Q == some (.ptr 2 24) &&
    S.reg C == some (.bin .sub .W64 (.reg C) (.lit 1)) &&
    (calleeRegs.all fun r ↦ r == P || r == Q || r == C || S.reg r == some (.reg r)) &&
    S.mem.all (fun w ↦ (w.r == 1 || w.r == 2) && w.off + w.n ≤ 16) &&
    (List.range 8).all fun i ↦ findWrite 2 i S.mem == some (.reg .X0, i) &&
      findWrite 2 (8 + i) S.mem == some (.reg .X1, i) &&
      findWrite 1 i S.mem == some (.bin .eor .W64 (.load 1 0 8) (.reg .X0), i) &&
      findWrite 1 (8 + i) S.mem == some (.bin .eor .W64 (.load 1 8 8) (.reg .X1), i)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entS
sym_block run_b1 := exec b1 midS
sym_block run_b2 := exec b2 midS
sym_block run_b3 := exec b3 midS
sym_block run_b4 := exec b4 midS
sym_block run_b5 := exec b5 midS
sym_block run_b6 := exec b6 midS
sym_block run_b7 := exec b7 f0S
sym_block run_b8 := exec b8 midS
sym_block run_b9 := exec b9 midS
sym_block run_b10 := exec b10 midS
sym_block run_b11 := exec b11 midS
sym_block run_b12 := exec b12 (hdS .X29)
sym_block run_b13 := exec b13 (tlS .X29 .X27)
sym_block run_b14 := exec b14 midS
sym_block run_b15 := exec b15 (fS 1)
sym_block run_b16 := exec b16 midS
sym_block run_b17 := exec b17 midS
sym_block run_b18 := exec b18 midS
sym_block run_b19 := exec b19 (hdS .X28)
sym_block run_b20 := exec b20 (tlS .X28 .X27)
sym_block run_b21 := exec b21 midS
sym_block run_b22 := exec b22 (fS 2)
sym_block run_b23 := exec b23 midS
sym_block run_b24 := exec b24 midS
sym_block run_b25 := exec b25 midS
sym_block run_b26 := exec b26 (hdS .X28)
sym_block run_b27 := exec b27 (tlS .X28 .X27)
sym_block run_b28 := exec b28 midS
sym_block run_b29 := exec b29 (fS 3)
sym_block run_b30 := exec b30 midS
sym_block run_b31 := exec b31 midS
sym_block run_b32 := exec b32 midS
sym_block run_b33 := exec b33 (hdS .X28)
sym_block run_b34 := exec b34 (tlS .X28 .X27)
sym_block run_b35 := exec b35 midS
sym_block run_b36 := exec b36 (fS 4)
sym_block run_b37 := exec b37 midS
sym_block run_b38 := exec b38 midS
sym_block run_b39 := exec b39 midS
sym_block run_b40 := exec b40 (hdS .X28)
sym_block run_b41 := exec b41 (tlS .X28 .X29)
sym_block run_b42 := exec b42 midS
sym_block run_b43 := exec b43 (fS 5)
sym_block run_b44 := exec b44 midS
sym_block run_b45 := exec b45 midS
sym_block run_b46 := exec b46 midS
sym_block run_b47 := exec b47 (hdS .X21)
sym_block run_b48 := exec b48 (tlS .X21 .X23)
sym_block run_b49 := exec b49 midS

public theorem loops_ok :
    hdOk .X29 (after b12 (hdS .X29)) ∧ tlOk .X29 .X27 .X28 (after b13 (tlS .X29 .X27)) ∧
    hdOk .X28 (after b19 (hdS .X28)) ∧ tlOk .X28 .X27 .X29 (after b20 (tlS .X28 .X27)) ∧
    hdOk .X28 (after b26 (hdS .X28)) ∧ tlOk .X28 .X27 .X29 (after b27 (tlS .X28 .X27)) ∧
    hdOk .X28 (after b33 (hdS .X28)) ∧ tlOk .X28 .X27 .X29 (after b34 (tlS .X28 .X27)) ∧
    hdOk .X28 (after b40 (hdS .X28)) ∧ tlOk .X28 .X29 .X27 (after b41 (tlS .X28 .X29)) ∧
    hdOk .X21 (after b47 (hdS .X21)) ∧ tlOk .X21 .X23 .X22 (after b48 (tlS .X21 .X23)) := by
  decide +kernel

end NativeRustcVmArm.Field.EqKernelScaled
