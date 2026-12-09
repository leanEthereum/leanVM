module

public import NativeRustcX64.WotsLeaf.Start
public meta import NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Frame

/-!
# The digits' loop of `wots_leaf` (x86-64)

`b2` (`.LWotsLeaf_1`) runs 36 turns, turn `j` (RSI `2 j`, RDX `4 j`) writing the digits `2 j` and
`2 j + 1` of the encoding's first 18 bytes `E` to `2344 + 2 j`, byte `j / 2` of `E` (at `1048`)
shifted right by `6 - 4 (j % 2)` and `4 - 4 (j % 2)` and masked by 3 (`digW`). The executor's
result for each turn is checked by the kernel once (`loopOk_all`); `loop_step` reads one turn off
it, `loop_run` runs the turns: the 72 digits of `digits E` at `2344`, the frame's other bytes kept.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

@[expose] public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- The digit of byte `b` of `E` (at `1048 + b`) shifted right by `s`, as the loop stores it. -/
def digW (b s : Nat) : Sym :=
  .un .trunc .W8 (.bin .merge .W8
    (.bin .merge .W8 (.un (.zext .W8) .W32 (.load 0 (1048 + b) 1))
      (.bin .shr .W8 (.un (.zext .W8) .W32 (.load 0 (1048 + b) 1)) (.lit s)))
    (.bin .and .W8 (.bin .merge .W8 (.un (.zext .W8) .W32 (.load 0 (1048 + b) 1))
      (.bin .shr .W8 (.un (.zext .W8) .W32 (.load 0 (1048 + b) 1)) (.lit s))) (.lit 3)))

/-- Turn `j`'s writes: the digits `2 j + 1`, `2 j`. -/
def loopWrites (j : Nat) : List Write :=
  [⟨0, 2344 + 2 * j + 1, 1, digW (j / 2) (4 - 4 * (j % 2))⟩,
    ⟨0, 2344 + 2 * j, 1, digW (j / 2) (6 - 4 * (j % 2))⟩]

/-- Turn `j`'s symbolic state. -/
def loopInit (j : Nat) : SState :=
  Run.frameState [(.rsi, .lit (2 * j)), (.rdx, .lit (4 * j))]

/-- Turn `j` as the executor runs it: back to the loop's head unless last, RSI and RDX on, RSP
kept, the two digits written. -/
def loopOk (j : Nat) : Bool :=
  match exec b2 (loopInit j) with
  | some (S, x) => x == .cond (.lit (j + 1 != 36)) label_1 &&
      S.reg .rsi == some (.lit (2 * j + 2)) && S.reg .rdx == some (.lit (4 * j + 4)) &&
      S.reg .rsp == some (.ptr 0 0) && S.mem == loopWrites j && Run.frameWrites S
  | none => false

theorem loopOk_all : ∀ j < 36, loopOk j = true := by decide +kernel

end

end NativeRustcX64.WotsLeafProof
