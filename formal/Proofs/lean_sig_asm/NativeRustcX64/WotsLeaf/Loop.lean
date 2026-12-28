module

public import NativeRustcX64.WotsLeaf.Start
public meta import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Frame

/-!
# The digits' loop of `wots_leaf` (x86-64)

`b2` (`.LWotsLeaf_1`) runs 20 turns, turn `j` (RAX `2 j + 1`, R15 the address of byte `j` of the
encoding's first 20 bytes `E`, at `528`) writing the digits `2 j` and `2 j + 1` to `1560 + 2 j`:
byte `j` of `E` shifted right by 4 (`digHi`) and masked by 15 (`digLo`). The executor's result
for each turn is checked by the kernel once (`loopOk_all`); `loop_step` reads one turn off it,
`loop_run` runs the turns: the 40 digits of `digits E` at `1560`, the frame's other bytes kept.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

@[expose] public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- Byte `b` of `E` (at `528 + b`), zero-extended. -/
def encByte (b : Nat) : Sym := .un (.zext .W8) .W32 (.load 0 (528 + b) 1)

/-- The high digit of byte `b` of `E`, as the loop stores it. -/
def digHi (b : Nat) : Sym := .un .trunc .W8 (.bin .merge .W8 (encByte b) (.bin .shr .W8 (encByte b) (.lit 4)))

/-- The low digit of byte `b` of `E`, as the loop stores it. -/
def digLo (b : Nat) : Sym := .un .trunc .W8 (.bin .merge .W8 (encByte b) (.bin .and .W8 (encByte b) (.lit 15)))

/-- Turn `j`'s writes: the digits `2 j + 1`, `2 j`. -/
def loopWrites (j : Nat) : List Write :=
  [⟨0, 1560 + 2 * j + 1, 1, digLo j⟩, ⟨0, 1560 + 2 * j, 1, digHi j⟩]

/-- Turn `j`'s symbolic state. -/
def loopInit (j : Nat) : SState :=
  Run.frameState [(.rax, .lit (2 * j + 1)), (.r15, .ptr 0 ((528 + j : Nat) : Int))]

/-- Turn `j` as the executor runs it: back to the loop's head unless last, RAX and R15 on, RSP
kept, the two digits written. -/
def loopOk (j : Nat) : Bool :=
  match exec b2 (loopInit j) with
  | some (S, x) => x == .cond (.lit (j + 1 != 20)) label_1 &&
      S.reg .rax == some (.lit (2 * j + 3)) && S.reg .r15 == some (.ptr 0 ((528 + (j + 1) : Nat) : Int)) &&
      S.reg .rsp == some (.ptr 0 0) && S.mem == loopWrites j && Run.frameWrites S
  | none => false

theorem loopOk_all : ∀ j < 20, loopOk j = true := by decide +kernel

end

end NativeRustcX64.WotsLeafProof
