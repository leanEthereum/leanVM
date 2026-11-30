module

public import X86.Spec.Kit
public import X86.Pilot.LayerMulAdd
public import X86.Code.F.Deferred_round
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym
public meta import X86.Pilot.LayerMulAdd

/-!
# `Deferred_round`'s walks

Walk `wI` starts at directive `I` (drafted by `scripts/walkgen.py Deferred_round`). Region 0 is the stack: 160 bytes up
to the return address's end. The entry walk reads `G_SPILL` at `.LCPI26_0` (region 1, aligned, its words known); the
loop (`w31`, head 31) keeps it in XMM0 and reads `u`'s pair (region 1) and `m`'s (region 2) at `32 i`; each turn adds
the two products `mulR` (Karatsuba over `VPCLMULQDQ`, `gf2_64::reduce` through the `VPSHUFB` table) to the words.
-/

namespace X86.Pilot.DRdWalks

open X86 X86.Sym X86.Code.F.Deferred_round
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

/-- Walk `w0` from the entry; region 1 at `.LCPI26_0` (aligned, `G_SPILL`'s words), 2 at `u`, 3 at `m`. -/
def S0 : SState := (((((init [160, 16, 24, 24] [(.rsp, .ptr 0 152)] [(".LCPI26_0", 1)]).withAlign 0 4).withAlign 1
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
/-- Walk `w173` from directive 173, `.LDeferred_round_11:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.load
1 8 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))`, 3 at `.load 0 64 8`. -/
def S173 : SState := ((((init [160, 24, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1
    0).withAlias (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))) 2 0).withAlias (.load 0 64 8) 3
    0
/-- Walk `w191` from directive 191, `cmpq $0, (%r15)`; regions 1 at `.reg .r15`, 2 at `.load 0 72 8`. -/
def S191 : SState := (((init [160, 24, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 0).withAlias
    (.load 0 72 8) 2 0
/-- Walk `w196` from directive 196, `.LDeferred_round_13:`; regions 1 at `.reg .r15`, 2 at `.reg .r14`. -/
def S196 : SState := (((init [160, 24, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r15) 1 0).withAlias
    (.reg .r14) 2 0
/-- Walk `w209` from directive 209, `cmpq $0, (%r14)`; regions 1 at `.reg .r14`. -/
def S209 : SState := ((init [160, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w213` from directive 213, `.LDeferred_round_15:`; regions 1 at `.reg .r14`. -/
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

theorem w0_ok : (w0.S0.reg .rax == some (.bin .shr .W64 (.load 2 16 8) (.lit 1)) && w0.S0.reg .rsp == some (.ptr 0 8) &&
    keeps w0.S1 [.rbp, .r10, .r11, .r13] &&
    w0.S1.reg .rax == some (.bin .add .W64 (.bin .shr .W64 (.load 2 16 8) (.lit 1)) (.bin .shr .W64 (.load 2 16 8) (.lit
      1))) && w0.S1.reg .rcx == some (.load 2 8 8) && w0.S1.reg .rdx == some (.load 3 8 8) &&
    w0.S1.reg .rsi == some (.load 3 16 8) &&
    w0.S1.reg .rdi == some (.bin .and .W64 (.bin .add .W64 (.load 2 16 8) (.lit 1)) (.lit 18446744073709551614)) &&
    w0.S1.reg .rsp == some (.ptr 0 16) && w0.S1.reg .r8 == some (.lit 0) && w0.S1.reg .r9 == some (.lit 12) &&
    w0.S1.reg .rbx == some (.lit 0) && w0.S1.reg .r12 == some (.lit 0) && w0.S1.reg .r14 == some (.lit 0) &&
    w0.S1.reg .r15 == some (.lit 0) && w0.S1.vreg .mm0 == some tV && frameOk w0.S1 &&
    writesWithin w0.S1 [(0, 32, 80), (0, 104, 152)] && w0.S1.regions == [160, 16, 24, 24]) = true := by
  decide +kernel

/-- What every leaf of a turn keeps. -/
def turnKeeps (S : SState) : Bool :=
  keeps S [.rax, .rcx, .rdx, .rsi, .rdi] && S.reg .r8 == some (.bin .add .W64 (.lit 2) (.reg .r8)) &&
    S.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) && S.reg .r15 == some r15T && S.reg .rbx == some rbxT &&
    S.reg .r14 == some r14T && S.reg .r12 == some r12T && S.vreg .mm0 == some tV

theorem w31_ok : (turnKeeps w31.S3 &&
    w31.S3.reg .rsp == some (.ptr 0 16) && w31.S3.mem == [] && w31.S3.regions == [160, 32, 32] &&
    w31.S4.reg .r15 == some r15T && w31.S4.reg .rbx == some rbxT && w31.S4.reg .r14 == some r14T &&
    w31.S4.reg .r12 == some r12T && w31.S4.reg .rsi == some r15T && w31.S4.reg .rdx == some rbxT &&
    w31.S4.reg .rax == some (.reg .rax) && w31.S4.reg .r8 == some (.bin .add .W64 (.lit 2) (.reg .r8)) &&
    w31.S4.reg .rcx == some (.lit 1) &&
    w31.S4.reg .rdi == some (.load 0 32 8) &&
    w31.S4.reg .rsp == some (.ptr 0 8) && w31.S4.reg .r13 == some (.load 0 32 8) &&
    loadSym w31.S4.mem 0 8 8 == .retAddr && writesWithin w31.S4 [(0, 8, 16)] &&
    w31.S4.regions == [160, 32, 32]) = true := by
  decide +kernel

theorem w124_ok : (csOk w124.S0 && keeps w124.S0 [.rax, .r8, .r9, .r10, .r11] && w124.S0.reg .rcx == some (.lit 1) &&
    w124.S0.reg .rdx == some (.reg .r12) && w124.S0.reg .rsi == some (.reg .r14) &&
    w124.S0.reg .rdi == some (.reg .r13) && w124.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w124.S0.mem 0 8 8 == .retAddr && writesWithin w124.S0 [(0, 8, 16)] &&
    w124.S0.regions == [160]) = true := by
  decide +kernel

theorem w129_ok : (
    keeps w129.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w129.S1.reg .rax == some (.reg .r13) && w129.S1.reg .rcx == some (.load 1 16 8) &&
    w129.S1.reg .rdi == some (.bin .add .W64 (.reg .r13) (.lit 24)) && w129.S1.reg .rbp == some (.reg .r13) &&
    w129.S1.reg .rsp == some (.ptr 0 8) && w129.S1.reg .r13 == some (.load 1 8 8) &&
    loadSym w129.S1.mem 0 8 8 == .retAddr && loadSym w129.S1.mem 1 0 8 == .lit 0 &&
    loadSym w129.S1.mem 0 24 8 == .load 1 16 8 && writesWithin w129.S1 [(0, 8, 16), (0, 24, 32), (1, 0, 8)] &&
    w129.S1.regions == [160, 24]) = true := by
  decide +kernel

theorem w139_ok : (keeps w139.S0 [.rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w139.S0.reg .rax == some (.load 1 32 8) && w139.S0.reg .rsi == some (.lit 2) &&
    w139.S0.reg .rdi == some (.load 0 40 8) && w139.S0.reg .rbp == some (.load 0 40 8) &&
    w139.S0.reg .rsp == some (.ptr 0 8) && w139.S0.reg .r13 == some (.load 1 24 8) &&
    loadSym w139.S0.mem 0 8 8 == .retAddr && loadSym w139.S0.mem 1 224 8 == .lit 0 &&
    loadSym w139.S0.mem 1 48 8 == .lit 0 && loadSym w139.S0.mem 1 40 8 == .lit 0 &&
    loadSym w139.S0.mem 1 32 8 == .lit 0 && loadSym w139.S0.mem 1 24 8 == .lit 0 &&
    loadSym w139.S0.mem 1 144 8 == .lit 0 && loadSym w139.S0.mem 1 136 8 == .lit 0 &&
    loadSym w139.S0.mem 1 128 8 == .lit 0 && loadSym w139.S0.mem 1 120 8 == .lit 0 &&
    loadSym w139.S0.mem 1 112 8 == .lit 0 && loadSym w139.S0.mem 1 104 8 == .lit 0 &&
    loadSym w139.S0.mem 1 96 8 == .lit 0 && loadSym w139.S0.mem 1 88 8 == .lit 0 &&
    loadSym w139.S0.mem 1 80 8 == .lit 0 && loadSym w139.S0.mem 1 72 8 == .lit 0 &&
    loadSym w139.S0.mem 1 64 8 == .lit 0 && loadSym w139.S0.mem 1 56 8 == .lit 0 &&
    loadSym w139.S0.mem 0 24 8 == .load 1 32 8 &&
    writesWithin w139.S0 [(0, 8, 16), (0, 24, 32), (1, 24, 152), (1, 224, 232)] &&
    w139.S0.regions == [160, 232]) = true := by
  decide +kernel

theorem w154_ok : (csOk w154.S0 && keeps w154.S0 [.r8, .r9, .r10, .r11] && w154.S0.reg .rax == some (.load 1 8 8) &&
    w154.S0.reg .rcx == some (.bin .add .W64 (.lit 2) (.load 1 16 8)) &&
    w154.S0.reg .rdx == some (.bin .shl .W64 (.load 1 16 8) (.lit 4)) && w154.S0.reg .rsi == some (.lit 0) &&
    w154.S0.reg .rdi == some (.reg .rbp) && w154.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w154.S0.mem 0 8 8 == .retAddr && loadSym w154.S0.mem 1 16 8 == .bin .add .W64 (.lit 2) (.load 1 16 8) &&
    loadSym w154.S0.mem 2 24 8 == .reg .r12 && loadSym w154.S0.mem 2 16 8 == .reg .r14 &&
    loadSym w154.S0.mem 2 8 8 == .reg .rbx && loadSym w154.S0.mem 2 0 8 == .reg .r15 &&
    writesWithin w154.S0 [(0, 8, 16), (1, 16, 24), (2, 0, 32)] && w154.S0.regions == [160, 24, 32]) = true := by
  decide +kernel

theorem w167_ok : (keeps w167.S0 [.rbp, .r10, .r11, .r13] && w167.S0.reg .rax == some (.load 1 8 8) &&
    w167.S0.reg .rbx == some (.load 3 8 8) && w167.S0.reg .rcx == some (.lit 1) &&
    w167.S0.reg .rdx == some (.load 0 56 8) && w167.S0.reg .rsi == some (.load 3 8 8) &&
    w167.S0.reg .rdi == some (.ptr 0 80) && w167.S0.reg .rsp == some (.ptr 0 8) &&
    w167.S0.reg .r8 == some (.reg .r13) && w167.S0.reg .r9 == some (.load 0 24 8) &&
    w167.S0.reg .r12 == some (.load 0 24 8) && w167.S0.reg .r14 == some (.load 0 48 8) &&
    w167.S0.reg .r15 == some (.load 0 64 8) && loadSym w167.S0.mem 0 8 8 == .retAddr &&
    loadSym w167.S0.mem 1 16 8 == .bin .add .W64 (.load 1 16 8) (.lit 1) &&
    loadSym w167.S0.mem 2 8 8 == .load 0 24 8 && loadSym w167.S0.mem 2 0 8 == .reg .r13 &&
    writesWithin w167.S0 [(0, 8, 16), (1, 16, 24), (2, 0, 16)] && w167.S0.regions == [160, 24, 16, 16] &&
    keeps w167.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w167.S1.reg .rbx == some (.load 1 16 8) && w167.S1.reg .rdi == some (.load 0 48 8) &&
    w167.S1.reg .rsp == some (.ptr 0 8) && w167.S1.reg .r14 == some (.load 0 48 8) &&
    loadSym w167.S1.mem 0 8 8 == .retAddr && writesWithin w167.S1 [(0, 8, 16)] &&
    w167.S1.regions == [160, 24, 16, 16]) = true := by
  decide +kernel

theorem w173_ok : (keeps w173.S0 [.rbp, .r10, .r11, .r13, .r14] && w173.S0.reg .rax == some (.load 1 8 8) &&
    w173.S0.reg .rbx == some (.load 3 8 8) && w173.S0.reg .rcx == some (.lit 1) &&
    w173.S0.reg .rdx == some (.load 0 56 8) && w173.S0.reg .rsi == some (.load 3 8 8) &&
    w173.S0.reg .rdi == some (.ptr 0 80) && w173.S0.reg .rsp == some (.ptr 0 8) &&
    w173.S0.reg .r8 == some (.reg .r13) && w173.S0.reg .r9 == some (.load 0 24 8) &&
    w173.S0.reg .r12 == some (.load 0 24 8) && w173.S0.reg .r15 == some (.load 0 64 8) &&
    loadSym w173.S0.mem 0 8 8 == .retAddr && loadSym w173.S0.mem 1 16 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w173.S0.mem 2 8 8 == .load 0 24 8 && loadSym w173.S0.mem 2 0 8 == .reg .r13 &&
    writesWithin w173.S0 [(0, 8, 16), (1, 16, 24), (2, 0, 16)] && w173.S0.regions == [160, 24, 16, 16]) = true := by
  decide +kernel

theorem w191_ok : (keeps w191.S0 [.rbp, .r10, .r11, .r12, .r13, .r15] && w191.S0.reg .rax == some (.load 0 96 8) &&
    w191.S0.reg .rbx == some (.load 2 8 8) && w191.S0.reg .rcx == some (.lit 1) &&
    w191.S0.reg .rdx == some (.load 2 16 8) && w191.S0.reg .rsi == some (.load 2 8 8) &&
    w191.S0.reg .rdi == some (.ptr 0 80) && w191.S0.reg .rsp == some (.ptr 0 8) &&
    w191.S0.reg .r8 == some (.reg .r13) && w191.S0.reg .r9 == some (.reg .r12) &&
    w191.S0.reg .r14 == some (.load 0 72 8) && loadSym w191.S0.mem 0 8 8 == .retAddr &&
    loadSym w191.S0.mem 1 8 8 == .load 0 88 8 && loadSym w191.S0.mem 1 0 8 == .load 0 80 8 &&
    loadSym w191.S0.mem 1 16 8 == .load 0 96 8 && writesWithin w191.S0 [(0, 8, 16), (1, 0, 24)] &&
    w191.S0.regions == [160, 24, 24] &&
    keeps w191.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w191.S1.reg .rdi == some (.reg .rbx) && w191.S1.reg .rsp == some (.ptr 0 8) &&
    w191.S1.reg .r14 == some (.load 0 72 8) && loadSym w191.S1.mem 0 8 8 == .retAddr &&
    writesWithin w191.S1 [(0, 8, 16)] && w191.S1.regions == [160, 24, 24]) = true := by
  decide +kernel

theorem w196_ok : (keeps w196.S0 [.rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w196.S0.reg .rax == some (.load 0 96 8) && w196.S0.reg .rbx == some (.load 2 8 8) &&
    w196.S0.reg .rcx == some (.lit 1) && w196.S0.reg .rdx == some (.load 2 16 8) &&
    w196.S0.reg .rsi == some (.load 2 8 8) && w196.S0.reg .rdi == some (.ptr 0 80) &&
    w196.S0.reg .rsp == some (.ptr 0 8) && w196.S0.reg .r8 == some (.reg .r13) &&
    w196.S0.reg .r9 == some (.reg .r12) && loadSym w196.S0.mem 0 8 8 == .retAddr &&
    loadSym w196.S0.mem 1 8 8 == .load 0 88 8 && loadSym w196.S0.mem 1 0 8 == .load 0 80 8 &&
    loadSym w196.S0.mem 1 16 8 == .load 0 96 8 && writesWithin w196.S0 [(0, 8, 16), (1, 0, 24)] &&
    w196.S0.regions == [160, 24, 24]) = true := by
  decide +kernel

theorem w209_ok : (keeps w209.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w209.S0.reg .rax == some (.load 0 96 8) && w209.S0.reg .rbx == some (.load 0 104 8) &&
    w209.S0.reg .rbp == some (.load 0 144 8) && w209.S0.reg .rsp == some (.ptr 0 160) &&
    w209.S0.reg .r12 == some (.load 0 112 8) && w209.S0.reg .r13 == some (.load 0 120 8) &&
    w209.S0.reg .r14 == some (.load 0 128 8) && w209.S0.reg .r15 == some (.load 0 136 8) &&
    loadSym w209.S0.mem 1 8 8 == .load 0 88 8 && loadSym w209.S0.mem 1 0 8 == .load 0 80 8 &&
    loadSym w209.S0.mem 1 16 8 == .load 0 96 8 && writesWithin w209.S0 [(1, 0, 24)] &&
    w209.S0.regions == [160, 24] && csOk w209.S1 && keeps w209.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w209.S1.reg .rdi == some (.reg .rbx) && w209.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w209.S1.mem 0 8 8 == .retAddr && writesWithin w209.S1 [(0, 8, 16)] &&
    w209.S1.regions == [160, 24]) = true := by
  decide +kernel

theorem w213_ok : (keeps w213.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w213.S0.reg .rax == some (.load 0 96 8) && w213.S0.reg .rbx == some (.load 0 104 8) &&
    w213.S0.reg .rbp == some (.load 0 144 8) && w213.S0.reg .rsp == some (.ptr 0 160) &&
    w213.S0.reg .r12 == some (.load 0 112 8) && w213.S0.reg .r13 == some (.load 0 120 8) &&
    w213.S0.reg .r14 == some (.load 0 128 8) && w213.S0.reg .r15 == some (.load 0 136 8) &&
    loadSym w213.S0.mem 1 8 8 == .load 0 88 8 && loadSym w213.S0.mem 1 0 8 == .load 0 80 8 &&
    loadSym w213.S0.mem 1 16 8 == .load 0 96 8 && writesWithin w213.S0 [(1, 0, 24)] &&
    w213.S0.regions == [160, 24]) = true := by
  decide +kernel

end

end X86.Pilot.DRdWalks
