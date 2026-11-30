module

public import X86.Spec.Kit
public import X86.Pilot.LayerMulAdd
public import X86.Code.F.Deferred_round_58de4d22
public meta import X86.Code.F.Deferred_round_58de4d22
public meta import X86.Sym
public meta import X86.Pilot.LayerMulAdd

/-!
# `Deferred_round`'s walks

Walk `wI` starts at directive `I` (drafted by `scripts/walkgen.py Deferred_round`). Region 0 is the stack: 160 bytes up
to the return address's end. The entry walk reads `G_SPILL` at `.LCPI.Leaves_4f5325c5.5` (region 1, aligned, its words known); the
loop (`w31`, head 31) keeps it in XMM0 and reads `u`'s pair (region 1) and `m`'s (region 2) at `32 i`; each turn adds
the two products `mulR` (Karatsuba over `VPCLMULQDQ`, `gf2_64::reduce` through the `VPSHUFB` table) to the words.
-/

namespace X86.Pilot.DRdWalks

open X86 X86.Sym X86.Code.F.Deferred_round_58de4d22
open X86.Pilot.LayerMulAdd (tV)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The inline product of `a = (a0, a1)` (low word in a lane, high word broadcast) by `b` (`bhi` its high word). -/
def mulR (a0 a1 bhi : Sym) (b : VSym) : VSym :=
  let A : VSym := .lanes4 a0 (.lit 0) (.lit 0) (.lit 0)
  let Bc : VSym := .un (.broadcast 64) .W128 (.lanes4 a1 (.lit 0) (.lit 0) (.lit 0))
  let p1 : VSym := .bin (.clmul 17) .W128 Bc b
  let p0 : VSym := .bin (.clmul 0) .W128 A b
  let d0 : VSym := .bin .xor .W128 p1 p0
  let p01 : VSym :=
    .bin (.clmul 0) .W128 (.bin .xor .W128 A Bc) (.bin .xor .W128 b (.lanes4 bhi (.lit 0) (.lit 0) (.lit 0)))
  let xp1 : VSym := .bin .or .W128 (.bin .addq .W128 p1 p1) (.un (.shlBytes 8) .W128 (.un (.shrq 63) .W128 p1))
  let d1 : VSym := .bin .xor .W128 (.bin .xor .W128 p01 d0) xp1
  let lo : VSym := .bin (.unpack 64 false) .W128 d0 d1
  let hi : VSym := .bin (.unpack 64 true) .W128 d0 d1
  let z : VSym := .bin .xor .W128 (.bin .addq .W128 hi hi) hi
  .bin .xor .W128 (.bin .xor .W128 (.bin .xor .W128 lo (.bin .shuffleBytes .W128 tV (.un (.shrq 60) .W128 hi)))
    (.un (.shlq 3) .W128 z)) z

/-- `u1 m1`: `u`'s second element (region 1 at 16) by `m`'s (region 2 at 16). -/
def R1 : VSym :=
  mulR (.load 1 16 8) (.load 1 24 8) (.load 2 24 8) (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0))
/-- `(u0 + u1)(m0 + m1)`. -/
def R2 : VSym := mulR (.bin .xor .W64 (.load 1 16 8) (.load 1 0 8)) (.bin .xor .W64 (.load 1 24 8) (.load 1 8 8))
  (.bin .xor .W64 (.load 2 24 8) (.load 2 8 8))
  (.bin .xor .W128 (.lanes4 (.load 2 16 8) (.load 2 24 8) (.lit 0) (.lit 0))
    (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0)))

/-- The four words after a turn. -/
def r15T : Sym := .bin .xor .W64 (.reg .r15) (.vlane R1 0)
def rbxT : Sym := .bin .xor .W64 (.reg .rbx) (.vlane R1 1)
def r14T : Sym := .bin .xor .W64 (.reg .r14) (.vlane R2 0)
def r12T : Sym := .bin .xor .W64 (.reg .r12) (.vlane R2 1)

/-- Walk `w0` from the entry; region 1 at `.LCPI.Leaves_4f5325c5.5` (aligned, `G_SPILL`'s words), 2 at `u`, 3 at `m`. -/
def S0 : SState := (((((init [160, 16, 24, 24] [(.rsp, .ptr 0 152)] [(".LCPI.Leaves_4f5325c5.5", 1)]).withAlign 0 4).withAlign 1
  4).withKnownList [⟨1, 0, 8, .lit G0⟩, ⟨1, 8, 8, .lit G1⟩]).withAlias (.reg .rcx) 2 0).withAlias (.reg .r8) 3 0
/-- Walk `w31` from the loop's head; regions 1 at `u`'s pair, 2 at `m`'s; `G_SPILL` in XMM0. -/
def S31 : SState := ((((init [160, 32, 32] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rcx)
    (.bin .mul .W64 (.reg .r9) (.lit 2))) 1 24).withAlias (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .r9) (.lit
    2))) 2 24).setVReg .mm0 (some tV)
/-- Walk `w124` from directive 124, `movl $1, %ecx`. -/
def S124 : SState := (init [160] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w129` from directive 129, `movq %r13, %rax`; regions 1 at `.reg .r13`. -/
def S129 : SState := ((init [160, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r13) 1 0
/-- Walk `w139` from directive 139, `movq 32(%rbp), %rax`; regions 1 at `.reg .rbp`. -/
def S139 : SState := ((init [160, 232] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp) 1 0
/-- Walk `w154` from directive 154, `movq 8(%rbp), %rax`; regions 1 at `.reg .rbp`, 2 at `.bin .add .W64 (.load 1
8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))`. -/
def S154 : SState := (((init [160, 24, 32] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp) 1 0).withAlias
    (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))) 2 0
/-- Walk `w167` from directive 167, `movq 32(%rsp), %r14`; regions 1 at `.load 0 48 8`, 2 at `.bin .add .W64
(.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))`, 3 at `.load 0 64 8`. -/
def S167 : SState := ((((init [160, 24, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 48 8) 1
    0).withAlias (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))) 2 0).withAlias (.load 0 64 8)
    3 0
/-- Walk `w173` from directive 173, `.LDeferred_round_58de4d22_11:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.load
1 8 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))`, 3 at `.load 0 64 8`. -/
def S173 : SState := ((((init [160, 24, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1
    0).withAlias (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))) 2 0).withAlias (.load 0 64 8) 3
    0
/-- Walk `w191` from directive 191, `cmpq $0, (%r15)`; regions 1 at `.reg .r15`, 2 at `.load 0 72 8`. -/
def S191 : SState := (((init [160, 24, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 0).withAlias
    (.load 0 72 8) 2 0
/-- Walk `w196` from directive 196, `.LDeferred_round_58de4d22_13:`; regions 1 at `.reg .r15`, 2 at `.reg .r14`. -/
def S196 : SState := (((init [160, 24, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 0).withAlias
    (.reg .r14) 2 0
/-- Walk `w209` from directive 209, `cmpq $0, (%r14)`; regions 1 at `.reg .r14`. -/
def S209 : SState := ((init [160, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w213` from directive 213, `.LDeferred_round_58de4d22_15:`; regions 1 at `.reg .r14`. -/
def S213 : SState := ((init [160, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0


sym_walk w0 := run code jumps [31] 0 S0
sym_walk w31 := run code jumps [31] 31 S31
sym_walk w124 := run code jumps [31] 124 S124
sym_walk w129 := run code jumps [31, 148] 129 S129
sym_walk w139 := run code jumps [31] 139 S139
sym_walk w154 := run code jumps [31] 154 S154
sym_walk w167 := run code jumps [31] 167 S167
sym_walk w173 := run code jumps [31] 173 S173
sym_walk w191 := run code jumps [31] 191 S191
sym_walk w196 := run code jumps [31] 196 S196
sym_walk w209 := run code jumps [31] 209 S209
sym_walk w213 := run code jumps [31] 213 S213

/-- The frame's writes at the entry. -/
def frameOk (S : SState) : Bool :=
  loadSym S.mem 0 56 8 == .load 2 16 8 && loadSym S.mem 0 64 8 == .reg .rcx &&
    loadSym S.mem 0 72 8 == .reg .r8 && loadSym S.mem 0 32 8 == .reg .rdi &&
    loadSym S.mem 0 40 8 == .reg .rsi && loadSym S.mem 0 48 8 == .reg .rdx &&
    loadSym S.mem 0 104 8 == .reg .rbx && loadSym S.mem 0 112 8 == .reg .r12 &&
    loadSym S.mem 0 120 8 == .reg .r13 && loadSym S.mem 0 128 8 == .reg .r14 &&
    loadSym S.mem 0 136 8 == .reg .r15 && loadSym S.mem 0 144 8 == .reg .rbp

/-- What every leaf of a turn keeps. -/
def turnKeeps (S : SState) : Bool :=
  keeps S [.rax, .rcx, .rdx, .rsi, .rdi] && S.reg .r8 == some (.bin .add .W64 (.lit 2) (.reg .r8)) &&
    S.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) && S.reg .r15 == some r15T && S.reg .rbx == some rbxT &&
    S.reg .r14 == some r14T && S.reg .r12 == some r12T && S.vreg .mm0 == some tV

end

end X86.Pilot.DRdWalks
