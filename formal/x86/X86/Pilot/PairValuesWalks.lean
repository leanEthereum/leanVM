module

public import X86.Spec.Kit
public import X86.Code.F.Table_pair_values_4db91217
public meta import X86.Code.F.Table_pair_values_4db91217
public meta import X86.Sym

/-!
# The walks of `keccak_gkr::table::pair_values` (`Table_pair_values`)

Region 0 is the frame from `FB - 32` (RSP at offset 32, `PairValuesDefs.FB`), 5664 bytes up to the pushes' aligned
base; the pushes and the return address are a 56-byte region below the entry RSP (`S0`, `SX`). The cuts are the
prologue's end (10), the round head (67), past a round's halves (139), `Table`'s inner head (176), the tail (261) and
the restore (299). The walk after chunk `kq`'s `transpose_bytes` (`w93 kq`) runs with the counter a literal, so the
copy loop and the chunk test fold; after a `map_sums` (`w135`) the half's flag stays symbolic.
-/

namespace X86.Pilot.PairValuesWalks

open X86.Sym X86.Code.F.Table_pair_values_4db91217

@[expose] public section

def cuts : List Nat := [10, 36, 53, 67, 139, 176, 245, 261, 299]

/-- The entry: the pushes and the return address. -/
def S0 : SState := init [56] [(.rsp, .ptr 0 48)]
/-- The prologue's end: the frame, `Source` (1). -/
def S10 : SState := ((init [5664, 48] [(.rsp, .ptr 0 1600)]).withAlign 0 5).withAlias (.reg .rdx) 1 0
/-- `Source::Witness`: `Source` (1), the layer's words (2), the layer's header (3). -/
def S36 : SState := ((((init [5664, 48, 16, 56] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r10) 1 0).withAlias
  (.load 1 8 8) 2 0).withAlias (.load 2 0 8) 3 0
/-- A written block: `Source` (1), the layer's words (2). -/
def S53 : SState :=
  (((init [5664, 48, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r10) 1 0).withAlias (.reg .r8) 2 0
/-- The segment's padding element, as the executor builds it. -/
def padS : Sym := .bin .add .W64 (.load 1 32 8) (.bin .mul .W64 (.reg .rdx) (.lit 56))
def padS' : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .rdx) (.lit 56)) (.load 1 32 8)
/-- A padding block: `Source` (1), the padding element's length (2) and rows (3). -/
def S245 : SState := (((init [5664, 48, 8, 8] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r10) 1 0).withAlias
  padS 2 (-16) |>.withAlias padS' 3 (-8)
/-- Back from `Layer::state`. -/
def S60 : SState := (init [5664] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- The round head. -/
def S67 : SState := (init [5664] [(.rbx, .ptr 0 480), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Back from chunk `kq`'s `transpose_bytes`. -/
def S93 (kq : Nat) : SState := (init [5664] [(.rbx, .ptr 0 480), (.rsp, .ptr 0 32), (.r13, .lit (1024 * kq)),
  (.r15, .ptr 0 (1544 + 16 * kq))]).withAlign 0 5
/-- Back from a `map_sums`: the half's flag left symbolic (`B135.flag`), the second half's test cut at 139. -/
def S135 : SState := (init [5664] [(.rbx, .ptr 0 480), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Past both halves: the next round or the tail. -/
def S139 : SState := (init [5664] [(.rbx, .ptr 0 480), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Back from `memset`. -/
def S155 : SState := (init [5664] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- `Table`'s inner head: the turn's table rows (`l` 25696 below R14 + R15, `h` 96 below). -/
def S176 : SState := ((init [5664, 25728] [(.r12, .ptr 0 1536), (.rbx, .ptr 0 448), (.rsp, .ptr 0 32)]).withAlign 0
  5).withAlias (.bin .add .W64 (.reg .r14) (.reg .r15)) 1 25696
/-- Back from `mul_unreduced`. -/
def S200 : SState := (init [5664] [(.r12, .ptr 0 1536), (.rbx, .ptr 0 448), (.rsp, .ptr 0 32)]).withAlign 0 5
/-- Back from `reduce`: the turn's rows (96 below R13 + R15). -/
def S203 : SState := ((init [5664, 128] [(.r12, .ptr 0 1536), (.rbx, .ptr 0 448), (.rsp, .ptr 0 32)]).withAlign 0
  5).withAlias (.bin .add .W64 (.reg .r13) (.reg .r15)) 1 96
/-- Back from `Summand::pair`. -/
def S244 : SState := (init [5664] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Back from `memcpy`: the padding element. -/
def S258 : SState := ((init [5664, 56] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbx) 1 0
/-- The tail: `eq` (16 past RBP), the result. -/
def S261 : SState := (((init [5664, 32, 64] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rbp) 1 0).withAlias
  (.reg .r14) 2 0
/-- The exit: the pushes and the return address, through RBP. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w10 := run code jumps cuts 10 S10
sym_walk w36 := run code jumps cuts 36 S36
sym_walk w53 := run code jumps cuts 53 S53
sym_walk w60 := run code jumps cuts 60 S60
sym_walk w67 := run code jumps cuts 67 S67
/-! ## The tail's product (`PairValuesTail`) -/

def ld (r o : Nat) : VSym := .lanes4 (.load r o 8) (.lit 0) (.lit 0) (.lit 0)
def cl (a b : VSym) : VSym := .bin (.clmul 0) .W128 a b
/-- `a1 e1`. -/
def pT (j : Nat) : VSym := cl (ld 0 (136 + 16 * j)) (ld 1 24)
/-- `a1 e0 + a0 e1`. -/
def mT (j : Nat) : VSym := .bin .xor .W128 (cl (ld 0 (136 + 16 * j)) (ld 1 16)) (cl (ld 0 (128 + 16 * j)) (ld 1 24))
def lT (j : Nat) : VSym := .un .low .W128 (.bin .xor .W128 (pT j) (cl (ld 0 (128 + 16 * j)) (ld 1 16)))

/-- Value `j`'s product, word `e`, as the binary forms it. -/
def outT (j : Nat) : Nat → Sym
  | 0 => .vlane (lT j) 0
  | 1 => .vlane (lT j) 1
  | 2 => .bin .xor .W64 (.bin .add .W64 (.vlane (pT j) 0) (.vlane (pT j) 0)) (.vlane (mT j) 0)
  | _ => .bin .xor .W64 (.tern .shld .W64 (.vlane (pT j) 1) (.vlane (pT j) 0) (.lit 1)) (.vlane (mT j) 1)

/-! ## The short walks to the tail -/

/-! ## The written path -/

/-! ## The entry -/

/-- The magic division by 1600: `(rows >> 6) * ⌈2^64 / 25⌉ >> 64`. -/
def nchS : Sym := .bin .mulhi .W64 (.lit 737869762948382065) (.bin .shr .W64 (.reg .r9) (.lit 6))

/-- `Witness`'s block arithmetic as the executor builds it (`PairValuesWitArith`), the layer's header region 3. -/
def lgS : Sym := .bin .and .W32 (.load 3 24 8) (.lit 63)
def nbS : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) lgS) (.lit 9)
def segS : Sym := .bin .shr .W64 (.reg .rcx) (.bin .merge .W8 lgS (.bin .add .W8 (.lit 18446744073709551607) lgS))
def gS : Sym := .bin .and .W64 (.bin .sub .W64 nbS (.lit 1)) (.reg .rcx)

/-! ## `Table`'s turn -/

/-! ## A `Table` turn's stores and the loop control (`PairValuesTurn`) -/

/-- The rows' word `x` of a turn: `l`'s spill (`PairValuesDefs.lOff`) plus `reduce`'s output at frame 288. -/
def rowW (x : Nat) : Sym :=
  .bin .xor .W64 (.load 0 (32 + [64, 80, 128, 144, 192, 208, 160, 176].getD (x / 2) 0 + 8 * (x % 2)) 8)
    (.load 0 (320 + 8 * x) 8)

/-- The turn's 16 row words in region 1. -/
def rowsW (S : SState) : Bool := (List.range 16).all fun x => loadSym S.mem 1 (8 * x) 8 == rowW x

/-! ## A written round (`PairValuesHead`, `PairValuesChunk`, `PairValuesHalf`) -/

/-- Frame words a walk leaves. -/
def keepF (S : SState) (os : List Nat) : Bool := os.all fun o => loadSym S.mem 0 o 8 == .load 0 o 8

/-- Chunk 0's rows: the block (frame 128) plus `64 jj` positions of 64 bytes. -/
def tbS : Sym := .bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.reg .r12) (.lit 6))

/-- Chunk `kq`'s copy: `bytes[t]`'s words `2 kq`, `2 kq + 1` from column `t` of `transpose_bytes`' output, the
`bytes` words before the chunk's kept, the 16 bytes past the output zeroed. -/
def cpOk (S : SState) (kq : Nat) : Bool :=
  writesWithin S ((0, 24, 32) :: (0, 96, 104) :: (0, 1504, 1520) :: (List.range 64).map fun t =>
    (0, 1536 + 16 * kq + 64 * t, 1552 + 16 * kq + 64 * t)) && S.regions == [5664] &&
  (List.range 128).all (fun x => loadSym S.mem 0 (1536 + 16 * kq + 64 * (x / 2) + 8 * (x % 2)) 8 ==
    .load 0 (480 + 8 * x) 8) &&
  (List.range 64).all (fun t => (List.range (2 * kq)).all fun w =>
    loadSym S.mem 0 (1536 + 64 * t + 8 * w) 8 == .load 0 (1536 + 64 * t + 8 * w) 8)

/-- Back from chunk `kq`'s `transpose_bytes` to chunk `kq + 1`'s. -/
def tbOk (S : SState) (kq : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 24) && S.reg .rbp == some (.reg .rbp) && S.reg .r12 == some (.reg .r12) &&
  S.reg .r14 == some (.reg .r14) && S.reg .rbx == some (.ptr 0 480) && S.reg .rdi == some (.ptr 0 480) &&
  S.reg .rsi == some (.bin .add .W64 (.reg .r14) (.lit (1024 * (kq + 1)))) &&
  S.reg .r13 == some (.lit (1024 * (kq + 1))) && S.reg .r15 == some (.ptr 0 (1560 + 16 * kq)) &&
  keepF S [32, 40, 48, 56, 64, 96, 160] && cpOk S kq

/-- `map_sums`' output for half `h`: the rows (frame 0) plus `16 (64 jj + 1600 h)`. -/
def msS (h : Nat) : Sym :=
  .bin .add .W64 (.load 0 32 8) (.bin .shl .W64 (if h = 0 then .reg .r12 else .bin .add .W64 (.reg .r12) (.lit 1600))
    (.lit 4))

end

end X86.Pilot.PairValuesWalks
