module

public import NativeRustcArm.XmssVerify.Blocks
public import Elf.Arm.Sym

/-!
# The codeword's blocks, run by the symbolic executor

`b5` loads the digest's three lanes, `A` (`5080`), `B` (`5088`) and the 16 bits at `5096` shifted
left by 48 (`laneC`), counts their even and odd bits by SWAR popcounts (`countSym`) and branches to
`b74` unless the even counts plus twice the odd ones are 147 (`testSym`); `b6` stores `e` at `0`
and sets up the digits' loop; the loop `b7` (`.LXmssVerify_4`) runs 18 turns, turn `j` (X8 the
frame's `3259 + 4 j`, X9 the digest's byte `5080 + j`, X10 `72 - 4 j`) writing the four digits of
the digest's byte `j`, its most significant first, at `3256 + 4 j ..` (`loopWrites`, `digitSym`);
`b8` sets the chains' registers and jumps to `b10`. What each block does is checked by the kernel
on the executor's literal result (`ok5_true`, `ok6_true`, `loopOk_all`, `ok8_true`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-! ## `b5`: the bit counts and the test -/

/-- The end of a popcount from per-byte nibble counts `s`: `((s + (s >> 4)) & 0x0f0f…) · 0x0101…`,
the sum in the top byte. -/
def sumSym (s : Sym) : Sym :=
  .bin .mul .W64 (.bin .and .W64 (.bin .add .W64 s (.un (.shift .LSR 4) .W64 s))
    (.lit 0x0f0f0f0f0f0f0f0f)) (.lit 0x0101010101010101)

/-- The per-nibble counts of `x`'s even bits: `(x & 0x1111…) + ((x >> 2) & 0x1111…)`. -/
def lowSym (x : Sym) : Sym :=
  .bin .add .W64 (.bin .and .W64 x (.lit 0x1111111111111111))
    (.bin .and .W64 (.un (.ubfm 2 63) .W64 x) (.lit 0x1111111111111111))

/-- The per-nibble counts of the per-pair counts `a`: `(a & 0x3333…) + ((a >> 2) & 0x3333…)`. -/
def pairsSym (a : Sym) : Sym :=
  .bin .add .W64 (.bin .and .W64 a (.lit 0x3333333333333333))
    (.bin .and .W64 (.un (.ubfm 2 63) .W64 a) (.lit 0x3333333333333333))

/-- The per-nibble counts of `x`'s odd bits: `a = (x & 0xaaaa…) - ((x & 0xaaaa…) >> 1)`, then
`pairsSym a`. -/
def highSym (x : Sym) : Sym :=
  pairsSym (.bin .sub .W64 (.bin .and .W64 x (.lit 0xaaaaaaaaaaaaaaaa))
    (.un (.shift .LSR 1) .W64 (.bin .and .W64 x (.lit 0xaaaaaaaaaaaaaaaa))))

/-- The per-nibble counts of `x`'s bits under the mask `c`: `y = x & c`,
`a = y - ((y >> 1) & 0x5555…)`, then `pairsSym a`. -/
def maskedSym (c : Nat) (x : Sym) : Sym :=
  pairsSym (.bin .sub .W64 (.bin .and .W64 x (.lit c))
    (.bin .and .W64 (.un (.ubfm 1 63) .W64 (.bin .and .W64 x (.lit c))) (.lit 0x5555555555555555)))

/-- The third lane: the digest's 16 bits at `5096` shifted left by 48. -/
def laneC : Sym := .un (.ubfm 16 15) .W64 (.load 0 5096 2)

/-- A count of the three lanes: `f` of `A` (`5080`) and `B` (`5088`), `g` of `laneC`. -/
def countSym (f g : Sym → Sym) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.un (.ubfm 56 63) .W64 (sumSym (f (.load 0 5088 8))))
      (.un (.shift .LSR 56) .W64 (sumSym (f (.load 0 5080 8)))))
    (.un (.shift .LSR 56) .W64 (sumSym (g laneC)))

/-- `b5`'s branch to `b74`: the even bits' count plus twice the odd bits' is not 147. -/
def testSym : SBool :=
  .not (.cmp .eq .W32 (.bin .add .W32 (countSym lowSym (maskedSym 0x5555555555555555))
    (.un (.shift .LSL 1) .W32 (countSym highSym (maskedSym 0xaaaaaaaaaaaaaaaa)))) (.lit 147))

/-- The frame's state, X29 its saved registers' address. -/
def frameS : SState := init [(5664, true)] (.ptr 0 0) [(.X29, .ptr 0 5568)]

/-- `b5`: the test, no write, X23, X25, X28 kept. -/
def ok5 : Bool :=
  match exec b5 frameS with
  | some (S, x) => x == .cond testSym label_48 && S.mem.isEmpty && S.sp == .ptr 0 0 &&
      S.reg .X29 == some (.ptr 0 5568) &&
      [XReg.X23, .X25, .X28].all (fun y ↦ S.reg y == some (.reg y))
  | none => false

theorem ok5_true : ok5 = true := by decide +kernel

/-! ## `b6`: `e`, the loop's registers -/

/-- `b6`: X25 stored at `0`, X8 `(base + 3256) | 3`, X9 `base + 5080`, X10 `72`, X23, X28 kept. -/
def ok6 : Bool :=
  match exec b6 frameS with
  | some (S, x) => x == .fall && S.sp == .ptr 0 0 && S.reg .X29 == some (.ptr 0 5568) &&
      covers S.mem 0 0 8 (.reg .X25) && Run.noWriteIn S 8 5656 && Run.frameWrites S &&
      S.reg .X8 == some (.bin .orr .W64 (.ptr 0 3256) (.lit 3)) &&
      S.reg .X9 == some (.ptr 0 5080) && S.reg .X10 == some (.lit 72) &&
      [XReg.X23, .X28].all (fun y ↦ S.reg y == some (.reg y))
  | none => false

theorem ok6_true : ok6 = true := by decide +kernel

/-! ## `b7`: the digits' loop -/

/-- Digit `t` of the byte `b`, its most significant first, as the loop computes it. -/
def digitSym (t : Nat) (b : Sym) : Sym :=
  match t with
  | 0 => .un (.ubfm 6 31) .W32 b
  | 1 => .un (.ubfm 4 5) .W32 b
  | 2 => .un (.ubfm 2 3) .W32 b
  | _ => .bin .and .W32 b (.lit 3)

/-- Turn `j`'s writes: the digits `4 j + 3`, `4 j + 2`, `4 j + 1`, `4 j` of the digest's byte `j`. -/
def loopWrites (j : Nat) : List Write :=
  (List.range 4).reverse.map fun t ↦ ⟨0, 3256 + 4 * j + t, 1, digitSym t (.load 0 (5080 + j) 1)⟩

/-- Turn `j`'s symbolic state. -/
def loopInit (j : Nat) : SState :=
  init [(5664, true)] (.ptr 0 0)
    [(.X8, .ptr 0 ((3259 + 4 * j : Nat) : Int)), (.X9, .ptr 0 ((5080 + j : Nat) : Int)),
      (.X10, .lit (72 - 4 * j)), (.X29, .ptr 0 5568)]

/-- Turn `j` as the executor runs it: back to the loop's head unless last, X8, X9, X10 on, X23,
X28, X29 and SP kept, the four digits written. -/
def loopOk (j : Nat) : Bool :=
  match exec b7 (loopInit j) with
  | some (S, x) => x == .cond (.lit (j + 1 != 18)) label_4 &&
      S.reg .X8 == some (.ptr 0 ((3263 + 4 * j : Nat) : Int)) &&
      S.reg .X9 == some (.ptr 0 ((5081 + j : Nat) : Int)) &&
      S.reg .X10 == some (.lit (68 - 4 * j)) &&
      [XReg.X23, .X28].all (fun y ↦ S.reg y == some (.reg y)) &&
      S.reg .X29 == some (.ptr 0 5568) && S.sp == .ptr 0 0 && S.mem == loopWrites j &&
      Run.noWriteIn S 0 (3256 + 4 * j) && Run.noWriteIn S (3260 + 4 * j) (2404 - 4 * j) &&
      Run.frameWrites S
  | none => false

theorem loopOk_all : ∀ j < 18, loopOk j = true := by decide +kernel

/-! ## `b8`: the chains' registers -/

/-- `b8`: no write, X10 the digits, X26 and X19 the hashers' buffers, X12 `18`, X24 `136`, X27
`0`, X23, X28 kept, the jump to `b10`. -/
def ok8 : Bool :=
  match exec b8 frameS with
  | some (S, x) => x == .jump label_7 && S.mem.isEmpty && S.sp == .ptr 0 0 &&
      S.reg .X29 == some (.ptr 0 5568) && S.reg .X10 == some (.ptr 0 3256) &&
      S.reg .X26 == some (.ptr 0 2160) && S.reg .X19 == some (.ptr 0 5280) &&
      S.reg .X12 == some (.lit 18) && S.reg .X24 == some (.lit 136) &&
      S.reg .X27 == some (.lit 0) &&
      [XReg.X23, .X28].all (fun y ↦ S.reg y == some (.reg y))
  | none => false

theorem ok8_true : ok8 = true := by decide +kernel

end

end NativeRustcArm.XmssVerifyProof.Codeword
