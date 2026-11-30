module

public import X86.Pilot.NC3Walks
public import X86.Pilot.NC3BodyS218NF

/-!
# `New_call_3`'s pack turn (218 to 298): the walks' start states and the terms they check

The turn runs as two walks cut at 241. `pA` (218 to 241) reads pack `q` of `e[x]`, `e[x + 1]`, `e[x + 2]` (regions
0 to 2, at `RSI`, `RDI`, `RDX` plus `R8 << 6`) and leaves `chi`'s lanes in YMM0 and YMM1 (`chiT`). `pB` (241 on) is
`transpose_bits` with its constants as literals (YMM9 to YMM12, `vkS`), the 48 bytes stored to the bits at `RCX + R9`
(region 2), then the exits: the next pack (218), run (186), step (152), row (145) or the `map_sums` (298). Each output
bit is one bit of YMM0 or YMM1 at 241 (`okB`).
-/

namespace X86.Pilot.NC3BodyS218Defs

open X86.Sym X86.Pilot.NC3Walks X86.Pilot.Gf2Affine X86.Pilot.NC3BodyS218NF

@[expose] public section

/-! ## `pA` -/

/-- Pack `q`'s address in an `e` slot at `r`. -/
def pkS (r : Reg64) : Sym := .bin .add .W64 (.reg r) (.bin .shl .W64 (.reg .r8) (.lit 6))

def SA0 : SState := (((init [64, 64, 64]).withAlias (pkS .rsi) 0 0).withAlias (pkS .rdi) 1 0).withAlias (pkS .rdx) 2 0

/-- Word `o` of region `r`. -/
def ldE (r o : Nat) : Sym := .load r o 8
/-- Half `h` of a slot's pack. -/
def lv (r h : Nat) : VSym := .lanes4 (ldE r (32 * h)) (ldE r (32 * h + 8)) (ldE r (32 * h + 16)) (ldE r (32 * h + 24))
def acS (h e : Nat) : Sym := .bin .xor .W64 (ldE 2 (32 * h + 8 * e)) (ldE 0 (32 * h + 8 * e))
def acV (h : Nat) : VSym := .lanes4 (acS h 0) (acS h 1) (acS h 2) (acS h 3)

/-- `chi`'s lanes `4 h ..`: `b * c + ones * (c + a)`, low halves. -/
def chiT (h : Nat) : VSym :=
  .bin .xor .W256
    (.bin (.unpack 64 false) .W256 (.bin (.clmul 0) .W256 (lv 1 h) (lv 2 h)) (.bin (.clmul 17) .W256 (lv 1 h) (lv 2 h)))
    (.bin (.unpack 64 false) .W256 (.bin (.clmul 0) .W256 (.reg .mm8) (acV h))
      (.bin (.clmul 17) .W256 (.reg .mm8) (acV h)))

/-- The registers but R10. -/
def keptA : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .rsp, .r8, .r9, .r11, .r12, .r13, .r14, .r15]

def vkept (S : SState) (rs : List RegMm) : Bool := rs.all fun r => S.vreg r == some (.reg r)

/-! ## `pB` -/

def lit4 (a b c d : Nat) : VSym := .lanes4 (.lit a) (.lit b) (.lit c) (.lit d)
/-- `transpose_bits`' constants (`.LCPI.Product_block_sums_9273493d.5`, `_6`, `_3`, `_7`). -/
def c9S : VSym := lit4 0x0109010900080008 0x030B030B020A020A 0x0109010900080008 0x030B030B020A020A
def c10S : VSym := lit4 0x050D050D040C040C 0x070F070F060E060E 0x050D050D040C040C 0x070F070F060E060E
def c11S : VSym := lit4 0x0000000400000000 0x0000000500000001 0x0000000600000002 0x0000000700000003
def c12S : VSym := lit4 0x8040201008040201 0x8040201008040201 0x8040201008040201 0x8040201008040201

def vkS (S : SState) : SState :=
  (((S.setVReg .mm9 (some c9S)).setVReg .mm10 (some c10S)).setVReg .mm11 (some c11S)).setVReg .mm12 (some c12S)

def vkOk (S : SState) : Bool :=
  S.vreg .mm8 == some (.reg .mm8) && S.vreg .mm9 == some c9S && S.vreg .mm10 == some c10S &&
    S.vreg .mm11 == some c11S && S.vreg .mm12 == some c12S

/-- The store's address. -/
def stS : Sym := .bin .add .W64 (.reg .rcx) (.reg .r9)

def SBb : SState := (fr [48] [(.rbx, .ptr 0 480), (.r13, .ptr 0 544), (.r14, .ptr 0 512)]).withAlias stS 2 0
def SB0 : SState := vkS SBb

def cutsB : List Nat := [218, 186, 152, 145, 298]

/-- The frame words and the store the turn writes. -/
def limB : List (Nat × Nat × Nat) := [(0, 320, 384), (0, 480, 608), (0, 672, 736), (2, 0, 48)]

/-- What every leaf of `pB` keeps. -/
def comB (S : SState) : Bool :=
  frOk S && S.reg .rbx == some (.ptr 0 480) && S.reg .r13 == some (.ptr 0 544) &&
    S.reg .r14 == some (.ptr 0 512) && kp S [.rsi, .rdi] && vkOk S && writesWithin S limB &&
    S.regions == [35584, 56, 48]

/-- Bit `k` of the store's byte `o`: bit `64 (k % 4) + o` of YMM0 (`k < 4`) or YMM1. -/
def expB (o k : Nat) : Option GNF := some ⟨false, [.vreg (if k < 4 then .mm0 else .mm1) (64 * (k % 4) + o)]⟩

/-- The store's bytes `o` in `[a, b)`. -/
def okB (S : SState) (a b : Nat) : Bool :=
  (List.range (b - a)).all fun i => (List.range 8).all fun k =>
    symBitR 30 (loadSym S.mem 2 (a + i) 1) k == expB (a + i) k

/-- The inner loop's flag: `movb $1, %r11b` then `testb $1`. -/
def flagC : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .r11) (.lit 1))) (.lit 1)) (.lit 0))

end

end X86.Pilot.NC3BodyS218Defs
