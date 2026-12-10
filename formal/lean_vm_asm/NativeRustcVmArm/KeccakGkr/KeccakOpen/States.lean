module

public import Elf.Arm.Sym

/-!
# `keccak_open`'s symbolic states

The states its blocks run from. The prologue's stores (`frS`) with the 2208-byte frame below SP
as region 0; the blocks reading the stack arguments (`argS`) with the frame and the 40 bytes of
arguments from SP. The blocks around the fold (`pS known`): region 0 the frame, region 1 the slot
point (96 bytes), region 2 the rows, region 3 the `Scaled`, the frame's word `32` (the slot
point's address) an alias of region 1, the registers `known` (`P` the rows, `SC` the `Scaled`,
`A0`/`B0` the frame's two row buffers, `V0` the value's low limb, variable `0`; a looped round's
row `i` and `1024 i`, variables `2`, `3`). An inner loop's loads (`loS`) with the two buffer
elements as regions 0 and 1; its stores (`dstS`, `lstS`) with the row's element as region 0; the
last round's (`lo5S`, `st5S`). The result's stores (`outS`, `resS`) and the epilogue (`epiS`).
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym

@[expose] public section

/-- The rows. -/
def P : Sym := .ptr 2 0
/-- The first row buffer. -/
def A0 : Sym := .ptr 0 64
/-- The second row buffer. -/
def B0 : Sym := .ptr 0 1088
/-- The value's low limb. -/
def V0 : Sym := .var 0
/-- The slot point. -/
def SL : Sym := .ptr 1 0
/-- The `Scaled`. -/
def SC : Sym := .ptr 3 0

/-- The prologue's stores: region 0 the frame below SP. -/
def frS : SState := init [(2208, true)] (.ptr 0 2208)
/-- The stack arguments: region 0 the frame from SP and the 40 bytes above it. -/
def argS : SState := init [(2248, true)] (.ptr 0 0)
/-- No regions. -/
def regsS : SState := init [] .sp
/-- Around the fold: the frame, the slot point, the rows, the `Scaled`, `known` registers. -/
def pS (known : List (XReg × Sym)) : SState :=
  init [(2208, true), (96, false), (65536, false), (22528, false)] (.ptr 0 0) known [] []
    [(.load 0 32 8, 1, 0)]
/-- The loads of an inner loop: the elements at `A + CT` and `B + CT`. -/
def loS (A B CT : XReg) : SState :=
  init [(16, false), (16, false)] .sp [] [] []
    [(.bin .add .W64 (.reg A) (.reg CT), 0, 0), (.bin .add .W64 (.reg B) (.reg CT), 1, 0)]
/-- The stores of an unrolled round's inner loop: from `R`, `C + 16` bytes. -/
def dstS (R : XReg) (C : Nat) : SState := init [(C + 16, false)] .sp [] [] [] [(.reg R, 0, 0)]
/-- The stores of a looped round's inner loop: the element at `D + OC`. -/
def lstS (D OC : XReg) : SState :=
  init [(16, false)] .sp [] [] []
    [(.bin .add .W64 (.reg D) (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg OC)), 0, 0),
      (.bin .add .W64 (.reg D) (.reg OC), 0, 0)]
/-- The last round's loads: the elements at X24 - 8 and X23 - 8. -/
def lo5S : SState :=
  init [(16, false), (16, false)] .sp [] [] [] [(.reg .X24, 0, 8), (.reg .X23, 1, 8)]
/-- The last round's stores: the element at X21 - 8. -/
def st5S : SState := init [(16, false)] .sp [] [] [] [(.reg .X21, 0, 8)]
/-- The result's value: the frame, the result (24 bytes) at the frame's word `24`. -/
def outS : SState := init [(2208, true), (24, false)] (.ptr 0 0) [] [] [] [(.load 0 24 8, 1, 0)]
/-- The result's tag: the result at X19. -/
def resS : SState := init [(24, false)] .sp [(.X19, .ptr 0 0)]
/-- The epilogue: the frame. -/
def epiS : SState := init [(2208, true)] (.ptr 0 0)

/-! ## Known registers, by the block they start -/

/-- The `Scaled` and the rows alone: a round's `Scaled::fill`. -/
def kF : List (XReg × Sym) := [(.X20, SC), (.X21, P)]
/-- A looped round's row `i` (variable `2`), `1024 i` (variable `3`). -/
def kO : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X24, .var 3), (.X25, .var 2), (.X26, A0), (.X27, B0)]
/-- A looped round's source rows. -/
def src0 : Sym := .bin .add .W64 P (.un (.shift .LSL 11) .W64 (.var 2))
/-- A looped round's row head, the source rows' address in X23. -/
def kM : List (XReg × Sym) := (.X23, src0) :: kO
/-- A looped round's inner loop: the destination row in X23. -/
def kLp : List (XReg × Sym) := (.X23, .bin .add .W64 P (.var 3)) :: kO
/-- Round 0's inner loop's start: the counter X28 zeroed. -/
def kZ0 : List (XReg × Sym) := (.X28, .lit 0) :: kLp
/-- Round 1's inner loop's start: the counter X29 zeroed. -/
def kZ1 : List (XReg × Sym) := (.X29, .lit 0) :: kLp
/-- After a looped round's row: the row and its offset advanced. -/
def kN : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X24, .bin .add .W64 (.var 3) (.lit 1024)),
    (.X25, .bin .add .W64 (.var 2) (.lit 1)), (.X26, A0), (.X27, B0)]
/-- A looped round's start. -/
def kS1 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X24, .lit 0), (.X25, .lit 0), (.X26, A0), (.X27, B0)]
/-- The unrolled rounds' registers after `b21`. -/
def k21 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, A0)]
/-- The unrolled rounds' registers after `b22`. -/
def k22 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, A0), (.X24, B0)]
/-- The unrolled rounds' registers after `b23`. -/
def k23 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, A0), (.X24, B0), (.X25, (.lit 0))]
/-- The unrolled rounds' registers after `b31`. -/
def k31 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, A0), (.X24, A0)]
/-- The unrolled rounds' registers after `b32`. -/
def k32 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, (.lit 5120)), (.X24, A0), (.X25, B0)]
/-- The unrolled rounds' registers after `b33`. -/
def k33 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, (.lit 5120)), (.X24, A0), (.X25, B0), (.X26, (.lit 0))]
/-- The unrolled rounds' registers after `b36`. -/
def k36 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, (.lit 5120)), (.X24, (.lit 6144)), (.X25, B0), (.X26, A0)]
/-- The unrolled rounds' registers after `b37`. -/
def k37 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, (.lit 5120)), (.X24, (.lit 6144)), (.X25, (.lit 7168)), (.X26, A0), (.X27, B0)]
/-- The unrolled rounds' registers after `b38`. -/
def k38 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, (.lit 5120)), (.X24, (.lit 6144)), (.X25, (.lit 7168)), (.X26, A0), (.X27, B0), (.X28, (.lit 0))]
/-- The unrolled rounds' registers after `b73`. -/
def k73 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, B0), (.X24, (.lit 6144)), (.X25, (.lit 7168)), (.X26, A0), (.X27, B0)]
/-- The unrolled rounds' registers after `b74`. -/
def k74 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, B0), (.X24, (.lit 6144)), (.X25, (.lit 7168)), (.X26, A0), (.X27, (.lit 0))]
/-- The unrolled rounds' registers after `b76`. -/
def k76 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, B0), (.X24, (.lit 6144)), (.X25, (.lit 7168)), (.X26, A0)]
/-- The unrolled rounds' registers after `b77`. -/
def k77 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, A0), (.X24, (.lit 6144)), (.X25, (.lit 7168)), (.X26, A0)]
/-- The unrolled rounds' registers after `b78`. -/
def k78 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, A0), (.X24, B0), (.X25, (.lit 7168)), (.X26, A0)]
/-- The unrolled rounds' registers after `b79`. -/
def k79 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, A0), (.X24, B0), (.X25, (.lit 0)), (.X26, A0), (.X27, V0)]
/-- The unrolled rounds' registers after `b81`. -/
def k81 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, A0), (.X24, B0), (.X27, V0)]
/-- The unrolled rounds' registers after `b85`. -/
def k85 : List (XReg × Sym) :=
  [(.X20, SC), (.X21, P), (.X23, A0), (.X24, B0), (.X25, (.lit 0)), (.X27, V0)]
/-- The unrolled rounds' registers after `b94`. -/
def k94 : List (XReg × Sym) :=
  [(.X19, A0), (.X20, SC), (.X21, P), (.X22, (.lit 1024)), (.X23, A0), (.X24, B0), (.X27, V0)]
/-- The unrolled rounds' registers after `b95`. -/
def k95 : List (XReg × Sym) :=
  [(.X19, A0), (.X20, SC), (.X21, P), (.X22, (.lit 1024)), (.X23, B0), (.X24, B0), (.X27, V0)]
/-- The unrolled rounds' registers after `b96`. -/
def k96 : List (XReg × Sym) :=
  [(.X19, A0), (.X20, SC), (.X21, (.ptr 2 8)), (.X22, (.lit 1024)), (.X23, (.ptr 0 1096)), (.X24, (.ptr 0 72)), (.X27, V0)]

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
