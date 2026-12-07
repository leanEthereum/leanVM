module

public import NativeRustcArm.XmssVerify.Blocks
public import Elf.Arm.Sym

/-!
# The codeword's blocks, run by the symbolic executor

`b11` loads the digest's words `lo` (`2704`) and `hi` (`2712`), counts their even and odd bits by
SWAR popcounts (`countSym`) and branches to `b44` unless the even counts plus twice the odd ones
are 133 (`testSym`); `b12` stores the path's address and `e` at `0` and `8` and sets up the
digits' loop; the loop `b13` (`.LXmssVerify_4`) runs 16 turns, turn `j` (X10 `8 j`, X12 the
frame's `2641 + 4 j`) writing the digits `4 j .. 4 j + 3` of `2⁶⁴ hi + lo` (X8, X9; X11 `hi << 1`)
at `2640 + 4 j ..` (`loopWrites`, the digit at bit `s` as `digitSym s`); `b14` sets the chains'
registers and jumps to `b16`. What each block does is checked by the kernel on the executor's
literal result (`ok11_true`, `ok12_true`, `loopOk_all`, `ok14_true`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-! ## `b11`: the bit counts and the test -/

/-- The end of a popcount from per-byte nibble counts `s`: `((s + (s >> 4)) & 0x0f0f…) · 0x0101…`,
the sum in the top byte. -/
def sumSym (s : Sym) : Sym :=
  .bin .mul .W64 (.bin .and .W64 (.bin .add .W64 s (.un (.shift .LSR 4) .W64 s))
    (.lit 0x0f0f0f0f0f0f0f0f)) (.lit 0x0101010101010101)

/-- The per-nibble counts of `x`'s even bits: `(x & 0x1111…) + ((x >> 2) & 0x1111…)`. -/
def lowSym (x : Sym) : Sym :=
  .bin .add .W64 (.bin .and .W64 x (.lit 0x1111111111111111))
    (.bin .and .W64 (.un (.ubfm 2 63) .W64 x) (.lit 0x1111111111111111))

/-- The per-nibble counts of `x`'s odd bits: `a = (x & 0xaaaa…) - ((x & 0xaaaa…) >> 1)`, then
`(a & 0x3333…) + ((a >> 2) & 0x3333…)`. -/
def highSym (x : Sym) : Sym :=
  let a := Sym.bin .sub .W64 (.bin .and .W64 x (.lit 0xaaaaaaaaaaaaaaaa))
    (.un (.shift .LSR 1) .W64 (.bin .and .W64 x (.lit 0xaaaaaaaaaaaaaaaa)))
  .bin .add .W64 (.bin .and .W64 a (.lit 0x3333333333333333))
    (.bin .and .W64 (.un (.ubfm 2 63) .W64 a) (.lit 0x3333333333333333))

/-- The count `f` of the digest's two words, `lo` at `2704` and `hi` at `2712`. -/
def countSym (f : Sym → Sym) : Sym :=
  .bin .add .W64 (.un (.ubfm 56 63) .W64 (sumSym (f (.load 0 2704 8))))
    (.un (.shift .LSR 56) .W64 (sumSym (f (.load 0 2712 8))))

/-- `b11`'s branch to `b44`: the even bits' count plus twice the odd bits' is not 133. -/
def testSym : SBool :=
  .not (.cmp .eq .W32 (.bin .add .W32 (countSym lowSym) (.un (.shift .LSL 1) .W32 (countSym highSym)))
    (.lit 133))

/-- The frame's state, X29 its saved registers' address. -/
def frameS : SState := init [(4784, true)] (.ptr 0 0) [(.X29, .ptr 0 4688)]

/-- `b11`: the test, no write, the digest's words in X8 and X9, X21, X22, X25, X26 kept. -/
def ok11 : Bool :=
  match exec b11 frameS with
  | some (S, x) => x == .cond testSym label_24 && S.mem.isEmpty && S.sp == .ptr 0 0 &&
      S.reg .X29 == some (.ptr 0 4688) && S.reg .X8 == some (.load 0 2712 8) &&
      S.reg .X9 == some (.load 0 2704 8) &&
      [XReg.X21, .X22, .X25, .X26].all (fun y ↦ S.reg y == some (.reg y))
  | none => false

theorem ok11_true : ok11 = true := by decide +kernel

/-! ## `b12`: the path's address and `e`, the loop's registers -/

/-- `b12`: X22 and X21 stored at `0` and `8`, X10 `0`, X11 `X8 << 1`, X12 `(base + 2640) | 1`,
X8, X9, X25, X26 kept. -/
def ok12 : Bool :=
  match exec b12 frameS with
  | some (S, x) => x == .fall && S.sp == .ptr 0 0 && S.reg .X29 == some (.ptr 0 4688) &&
      covers S.mem 0 0 8 (.reg .X22) && covers S.mem 0 8 8 (.reg .X21) &&
      Run.noWriteIn S 16 4768 && Run.frameWrites S &&
      S.reg .X10 == some (.lit 0) && S.reg .X11 == some (.un (.ubfm 63 62) .W64 (.reg .X8)) &&
      S.reg .X12 == some (.bin .orr .W64 (.ptr 0 2640) (.lit 1)) &&
      [XReg.X8, .X9, .X25, .X26].all (fun y ↦ S.reg y == some (.reg y))
  | none => false

theorem ok12_true : ok12 = true := by decide +kernel

/-! ## `b13`: the digits' loop -/

/-- The digit at bit `s` of `2⁶⁴ X8 + X9` as the loop computes it (X11 `X8 << 1`). -/
def digitSym (s : Nat) : Sym :=
  if 64 ≤ s then .bin .and .W32 (.bin .lsrv .W64 (.reg .X8) (.lit s)) (.lit 3)
  else .bin .and .W32 (.bin .orr .W64 (.bin .lslv .W64 (.reg .X11) (.lit (4294967295 - s)))
    (.bin .lsrv .W64 (.reg .X9) (.lit s))) (.lit 3)

/-- Turn `j`'s writes: the digits `4 j + 3`, `4 j + 2`, `4 j + 1`, `4 j`. -/
def loopWrites (j : Nat) : List Write :=
  [⟨0, 2640 + 4 * j + 3, 1, digitSym (8 * j + 6)⟩, ⟨0, 2640 + 4 * j + 2, 1, digitSym (8 * j + 4)⟩,
    ⟨0, 2640 + 4 * j + 1, 1, digitSym (8 * j + 2)⟩, ⟨0, 2640 + 4 * j, 1, digitSym (8 * j)⟩]

/-- Turn `j`'s symbolic state. -/
def loopInit (j : Nat) : SState :=
  init [(4784, true)] (.ptr 0 0)
    [(.X10, .lit (8 * j)), (.X12, .ptr 0 ((2641 + 4 * j : Nat) : Int)), (.X29, .ptr 0 4688)]

/-- Turn `j` as the executor runs it: back to the loop's head unless last, X10 and X12 on, X8,
X9, X11, X25, X26, X29 and SP kept, the four digits written. -/
def loopOk (j : Nat) : Bool :=
  match exec b13 (loopInit j) with
  | some (S, x) => x == .cond (.lit (j + 1 != 16)) label_4 &&
      S.reg .X10 == some (.lit (8 * j + 8)) &&
      S.reg .X12 == some (.ptr 0 ((2645 + 4 * j : Nat) : Int)) &&
      [XReg.X8, .X9, .X11, .X25, .X26].all (fun y ↦ S.reg y == some (.reg y)) &&
      S.reg .X29 == some (.ptr 0 4688) && S.sp == .ptr 0 0 && S.mem == loopWrites j &&
      Run.noWriteIn S 0 (2640 + 4 * j) && Run.frameWrites S
  | none => false

theorem loopOk_all : ∀ j < 16, loopOk j = true := by decide +kernel

/-! ## `b14`: the chains' registers -/

/-- `b14`: no write, X10 the digits, X19 and X28 the hashers' buffers, X23 `136`, X27 `0`, X25,
X26 kept, the jump to `b16`. -/
def ok14 : Bool :=
  match exec b14 frameS with
  | some (S, x) => x == .jump label_7 && S.mem.isEmpty && S.sp == .ptr 0 0 &&
      S.reg .X29 == some (.ptr 0 4688) && S.reg .X10 == some (.ptr 0 2640) &&
      S.reg .X19 == some (.ptr 0 4000) && S.reg .X28 == some (.ptr 0 1816) &&
      S.reg .X23 == some (.lit 136) && S.reg .X27 == some (.lit 0) &&
      [XReg.X25, .X26].all (fun y ↦ S.reg y == some (.reg y))
  | none => false

theorem ok14_true : ok14 = true := by decide +kernel

end

end NativeRustcArm.XmssVerifyProof.Codeword
