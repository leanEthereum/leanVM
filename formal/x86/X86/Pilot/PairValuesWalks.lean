module

public import X86.Spec.Kit
public import X86.Code.F.Table_pair_values
public meta import X86.Code.F.Table_pair_values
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

open X86.Sym X86.Code.F.Table_pair_values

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
sym_walk w245 := run code jumps cuts 245 S245
sym_walk w60 := run code jumps cuts 60 S60
sym_walk w67 := run code jumps cuts 67 S67
sym_walk w93a := run code jumps cuts 93 (S93 0)
sym_walk w93b := run code jumps cuts 93 (S93 1)
sym_walk w93c := run code jumps cuts 93 (S93 2)
sym_walk w93d := run code jumps cuts 93 (S93 3)
sym_walk w135 := run code jumps cuts 135 S135
sym_walk w139 := run code jumps cuts 139 S139
sym_walk w155 := run code jumps cuts 155 S155
sym_walk w176 := run code jumps cuts 176 S176
sym_walk w200 := run code jumps cuts 200 S200
sym_walk w203 := run code jumps cuts 203 S203
sym_walk w244 := run code jumps cuts 244 S244
sym_walk w258 := run code jumps cuts 258 S258
sym_walk w261 := run code jumps cuts 261 S261
sym_walk wX := run code jumps cuts 299 SX

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) && wX.S0.reg .rbx == some (.load 0 0 8) &&
    wX.S0.reg .r12 == some (.load 0 8 8) && wX.S0.reg .r13 == some (.load 0 16 8) &&
    wX.S0.reg .r14 == some (.load 0 24 8) && wX.S0.reg .r15 == some (.load 0 32 8) &&
    wX.S0.reg .rbp == some (.load 0 40 8) && wX.S0.mem == []) = true := by decide +kernel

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

theorem w261_ok : (w261.S0.reg .rsp == some (.ptr 0 32) && w261.S0.reg .rbp == some (.reg .rbp) &&
    writesWithin w261.S0 [(0, 256, 320), (2, 0, 64)] && w261.S0.regions == [5664, 32, 64] &&
    (List.range 8).all (fun x => loadSym w261.S0.mem 2 (8 * x) 8 == outT (x / 4) (x % 4))) = true := by
  decide +kernel

/-! ## The short walks to the tail -/

theorem w155_ok : (w155.S0.reg .rsp == some (.ptr 0 32) && w155.S0.reg .rbp == some (.reg .rbp) &&
    w155.S0.reg .r14 == some (.reg .r14) && writesWithin w155.S0 [(0, 128, 160)] && w155.S0.regions == [5664] &&
    loadSym w155.S0.mem 0 32 8 == .load 0 32 8 && loadSym w155.S0.mem 0 64 8 == .load 0 64 8 &&
    (List.range 4).all (fun x => loadSym w155.S0.mem 0 (128 + 8 * x) 8 == .lit 0)) = true := by
  decide +kernel

theorem w258_ok : (w258.S0.reg .rsp == some (.ptr 0 32) && w258.S0.reg .rbp == some (.reg .rbp) &&
    w258.S0.reg .r14 == some (.reg .r14) && writesWithin w258.S0 [(0, 128, 160)] && w258.S0.regions == [5664, 56] &&
    loadSym w258.S0.mem 0 32 8 == .load 0 32 8 && loadSym w258.S0.mem 0 64 8 == .load 0 64 8 &&
    (List.range 4).all (fun x => loadSym w258.S0.mem 0 (128 + 8 * x) 8 == .load 1 (24 + 8 * x) 8)) = true := by
  decide +kernel

theorem w244_ok : (w244.S0.reg .rsp == some (.ptr 0 32) && w244.S0.reg .rbp == some (.reg .rbp) &&
    w244.S0.reg .r14 == some (.reg .r14) && w244.S0.mem == []) = true := by
  decide +kernel

/-! ## The written path -/

theorem w60_ok : (w60.S0.reg .rsp == some (.ptr 0 32) && w60.S0.reg .rbp == some (.reg .rbp) &&
    w60.S0.reg .rbx == some (.ptr 0 480) && w60.S0.reg .r12 == some (.lit 0) &&
    writesWithin w60.S0 [(0, 96, 104), (0, 160, 168)] && w60.S0.regions == [5664] &&
    loadSym w60.S0.mem 0 96 8 == .lit 25 && loadSym w60.S0.mem 0 160 8 == .reg .rax &&
    ([32, 64, 40, 48, 56] : List Nat).all (fun o => loadSym w60.S0.mem 0 o 8 == .load 0 o 8)) = true := by
  decide +kernel

/-! ## The entry -/

theorem w0_ok : (w0.S0.reg .rsp == some (.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584))
      (.lit 4064)) && w0.S0.reg .rbp == some (.ptr 0 40) &&
    ([Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9].all fun q => w0.S0.reg q == some (.reg q)) &&
    writesWithin w0.S0 [(0, 0, 48)] && w0.S0.regions == [56] && (List.range 6).all (fun i =>
      loadSym w0.S0.mem 0 (8 * i) 8 == .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax))) = true := by
  decide +kernel

/-- The magic division by 1600: `(rows >> 6) * ⌈2^64 / 25⌉ >> 64`. -/
def nchS : Sym := .bin .mulhi .W64 (.lit 737869762948382065) (.bin .shr .W64 (.reg .r9) (.lit 6))

theorem w10a_ok : (w10.S0.reg .rsp == some (.ptr 0 32) && w10.S0.reg .rbp == some (.reg .rbp) &&
    w10.S0.reg .r10 == some (.reg .rdx) && w10.S0.reg .r14 == some (.reg .rdi) &&
    ([Reg64.rsi, .rcx, .r9].all fun q => w10.S0.reg q == some (.reg q)) &&
    writesWithin w10.S0 [(0, 32, 40), (0, 64, 72), (0, 1600, 1608)] && w10.S0.regions == [5664, 48] &&
    loadSym w10.S0.mem 0 32 8 == .reg .r8 && loadSym w10.S0.mem 0 64 8 == .reg .r9) = true := by
  decide +kernel

theorem w10d_ok : (w10.S3.reg .rsp == some (.ptr 0 32) && w10.S3.reg .rbp == some (.reg .rbp) &&
    w10.S3.reg .rbx == some (.ptr 0 448) && w10.S3.reg .r12 == some (.ptr 0 1536) &&
    w10.S3.reg .r13 == some (.bin .add .W64 (.reg .r8) (.lit 96)) &&
    w10.S3.reg .r14 == some (.bin .add .W64 (.lit 25696) (.bin .add .W64 (.bin .mul .W64 (.reg .rcx) (.lit 102400))
      (.load 1 8 8))) && w10.S3.reg .r15 == some (.lit 0) &&
    w10.S3.reg .r10 == some (.bin .add .W64 (.lit 32) (.reg .rdx)) &&
    writesWithin w10.S3 [(0, 32, 128), (0, 1600, 1608)] && w10.S3.regions == [5664, 48] &&
    loadSym w10.S3.mem 0 32 8 == .reg .r8 && loadSym w10.S3.mem 0 64 8 == .reg .r9 &&
    loadSym w10.S3.mem 0 40 8 == .reg .rdi && loadSym w10.S3.mem 0 56 8 == .reg .rsi &&
    loadSym w10.S3.mem 0 72 8 == nchS && loadSym w10.S3.mem 0 80 8 == .lit 0 &&
    loadSym w10.S3.mem 0 88 8 == .bin .add .W64 (.lit 32) (.reg .rdx)) = true := by
  decide +kernel

theorem w10e_ok : (w10.S4.reg .rsp == some (.ptr 0 32) && w10.S4.reg .rbp == some (.reg .rbp) &&
    w10.S4.reg .r14 == some (.reg .rdi) && writesWithin w10.S4 [(0, 32, 160), (0, 1536, 1608)] &&
    w10.S4.regions == [5664, 48] && loadSym w10.S4.mem 0 32 8 == .reg .r8 &&
    loadSym w10.S4.mem 0 64 8 == .reg .r9 &&
    (List.range 4).all (fun x => loadSym w10.S4.mem 0 (128 + 8 * x) 8 == .lit 0)) = true := by
  decide +kernel

/-- `Witness`'s block arithmetic as the executor builds it (`PairValuesWitArith`), the layer's header region 3. -/
def lgS : Sym := .bin .and .W32 (.load 3 24 8) (.lit 63)
def nbS : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) lgS) (.lit 9)
def segS : Sym := .bin .shr .W64 (.reg .rcx) (.bin .merge .W8 lgS (.bin .add .W8 (.lit 18446744073709551607) lgS))
def gS : Sym := .bin .and .W64 (.bin .sub .W64 nbS (.lit 1)) (.reg .rcx)

theorem w36b_ok : (w36.S1.reg .rsp == some (.ptr 0 32) && w36.S1.reg .rbp == some (.reg .rbp) &&
    w36.S1.reg .r14 == some (.reg .r14) && writesWithin w36.S1 [(0, 128, 160)] &&
    w36.S1.regions == [5664, 48, 16, 56] && loadSym w36.S1.mem 0 32 8 == .load 0 32 8 &&
    loadSym w36.S1.mem 0 64 8 == .load 0 64 8 &&
    (List.range 4).all (fun x => loadSym w36.S1.mem 0 (128 + 8 * x) 8 == .lit 0)) = true := by
  decide +kernel

theorem w36c_ok : (w36.S2.reg .rsp == some (.ptr 0 24) && csOk w36.S2 && w36.S2.reg .rdi == some (.load 0 32 8) &&
    w36.S2.reg .rsi == some (.lit 0) && w36.S2.reg .rdx == some (.bin .shl .W64 (.reg .r9) (.lit 4)) &&
    writesWithin w36.S2 [(0, 24, 32)] && w36.S2.regions == [5664, 48, 16, 56] &&
    loadSym w36.S2.mem 0 32 8 == .load 0 32 8 && loadSym w36.S2.mem 0 64 8 == .load 0 64 8) = true := by
  decide +kernel

theorem w36d_ok : (w36.S3.reg .rsp == some (.ptr 0 32) && w36.S3.reg .rbp == some (.reg .rbp) &&
    ([Reg64.r9, .r10, .r14, .rsi].all fun q => w36.S3.reg q == some (.reg q)) &&
    w36.S3.reg .rdx == some segS && w36.S3.reg .rax == some gS &&
    w36.S3.reg .rdi == some (.load 2 0 8) && w36.S3.reg .r8 == some (.load 1 8 8) && w36.S3.mem == []) = true := by
  decide +kernel

theorem w53_ok : (w53.S0.reg .rsp == some (.ptr 0 24) && csOk w53.S0 && w53.S0.reg .rcx == some (.reg .rax) &&
    w53.S0.reg .rsi == some (.load 2 8 8) && ([Reg64.rdi, .rdx].all fun q => w53.S0.reg q == some (.reg q)) &&
    writesWithin w53.S0 [(0, 24, 32), (0, 40, 64)] && w53.S0.regions == [5664, 48, 16] &&
    loadSym w53.S0.mem 0 32 8 == .load 0 32 8 && loadSym w53.S0.mem 0 64 8 == .load 0 64 8 &&
    loadSym w53.S0.mem 0 40 8 == .reg .r14 && loadSym w53.S0.mem 0 48 8 == .load 1 16 8 &&
    loadSym w53.S0.mem 0 56 8 == .reg .rsi) = true := by
  decide +kernel

theorem w245_ok : (w245.S2.reg .rsp == some (.ptr 0 24) &&
    ([Reg64.rbp, .r12, .r13, .r14, .r15].all fun q => w245.S2.reg q == some (.reg q)) &&
    w245.S2.reg .rdi == some (.load 0 32 8) &&
    w245.S2.reg .rsi == some (.load 3 0 8) && w245.S2.reg .rdx == some (.bin .shl .W64 (.reg .r9) (.lit 4)) &&
    w245.S2.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.reg .rdx) (.lit 56)) (.load 1 32 8)) &&
    writesWithin w245.S2 [(0, 24, 32)] && w245.S2.regions == [5664, 48, 8, 8] &&
    loadSym w245.S2.mem 0 32 8 == .load 0 32 8 && loadSym w245.S2.mem 0 64 8 == .load 0 64 8) = true := by
  decide +kernel

/-! ## `Table`'s turn -/

theorem w176_ok : (w176.S0.reg .rsp == some (.ptr 0 24) &&
    ([Reg64.rbp, .r13, .r14, .r15].all fun q => w176.S0.reg q == some (.reg q)) &&
    w176.S0.reg .r12 == some (.ptr 0 1536) && w176.S0.reg .rbx == some (.ptr 0 448) &&
    w176.S0.reg .rdi == some (.ptr 0 1536) && w176.S0.reg .rsi == some (.reg .r10) &&
    w176.S0.reg .rdx == some (.ptr 0 448) &&
    writesWithin w176.S0 [(0, 24, 32), (0, 48, 56), (0, 96, 256), (0, 448, 576)] &&
    w176.S0.regions == [5664, 25728] &&
    loadSym w176.S0.mem 0 48 8 == .bin .add .W64 (.reg .r15) (.lit 128) &&
    (List.range 16).all (fun x => loadSym w176.S0.mem 0 (32 + [64, 80, 128, 144, 192, 208, 160, 176].getD (x / 2) 0 +
      8 * (x % 2)) 8 == .load 1 (8 * x) 8) &&
    (List.range 16).all (fun x => loadSym w176.S0.mem 0 (448 + 8 * x) 8 ==
      .bin .xor .W64 (.load 1 (8 * x) 8) (.load 1 (25600 + 8 * x) 8)) &&
    ([32, 64, 40, 56, 72, 80, 88] : List Nat).all (fun o => loadSym w176.S0.mem 0 o 8 == .load 0 o 8)) = true := by
  decide +kernel

theorem w200_ok : (w200.S0.reg .rsp == some (.ptr 0 24) &&
    ([Reg64.rbp, .r13, .r14, .r15].all fun q => w200.S0.reg q == some (.reg q)) &&
    w200.S0.reg .r12 == some (.ptr 0 1536) && w200.S0.reg .rbx == some (.ptr 0 448) &&
    w200.S0.reg .rdi == some (.ptr 0 320) &&
    w200.S0.reg .rsi == some (.ptr 0 1536) && writesWithin w200.S0 [(0, 24, 32)] && w200.S0.regions == [5664]) = true :=
  by decide +kernel

/-! ## A `Table` turn's stores and the loop control (`PairValuesTurn`) -/

/-- The rows' word `x` of a turn: `l`'s spill (`PairValuesDefs.lOff`) plus `reduce`'s output at frame 288. -/
def rowW (x : Nat) : Sym :=
  .bin .xor .W64 (.load 0 (32 + [64, 80, 128, 144, 192, 208, 160, 176].getD (x / 2) 0 + 8 * (x % 2)) 8)
    (.load 0 (320 + 8 * x) 8)

/-- The turn's 16 row words in region 1. -/
def rowsW (S : SState) : Bool := (List.range 16).all fun x => loadSym S.mem 1 (8 * x) 8 == rowW x

theorem w203a_ok : (w203.S0.reg .rsp == some (.ptr 0 32) && w203.S0.reg .rbp == some (.reg .rbp) &&
    ([Reg64.r13, .r14].all fun q => w203.S0.reg q == some (.reg q)) &&
    w203.S0.reg .r12 == some (.ptr 0 1536) && w203.S0.reg .rbx == some (.ptr 0 448) &&
    w203.S0.reg .r15 == some (.load 0 48 8) && w203.S0.reg .r10 == some (.load 0 88 8) &&
    writesWithin w203.S0 [(1, 0, 128)] && w203.S0.regions == [5664, 128] && rowsW w203.S0 &&
    ([32, 40, 56, 64, 72, 80, 88] : List Nat).all (fun o => loadSym w203.S0.mem 0 o 8 == .load 0 o 8)) = true := by
  decide +kernel

theorem w203b_ok : (w203.S1.reg .rsp == some (.ptr 0 32) && w203.S1.reg .rbp == some (.reg .rbp) &&
    w203.S1.reg .r13 == some (.bin .add .W64 (.lit 25600) (.reg .r13)) &&
    w203.S1.reg .r14 == some (.bin .add .W64 (.lit 51200) (.reg .r14)) &&
    w203.S1.reg .r12 == some (.ptr 0 1536) && w203.S1.reg .rbx == some (.ptr 0 448) &&
    w203.S1.reg .r15 == some (.lit 0) && w203.S1.reg .r10 == some (.load 0 88 8) &&
    writesWithin w203.S1 [(0, 80, 88), (1, 0, 128)] && w203.S1.regions == [5664, 128] && rowsW w203.S1 &&
    loadSym w203.S1.mem 0 80 8 == .bin .add .W64 (.load 0 80 8) (.lit 1) &&
    ([32, 40, 56, 64, 72, 88] : List Nat).all (fun o => loadSym w203.S1.mem 0 o 8 == .load 0 o 8)) = true := by
  decide +kernel

theorem w203c_ok : (w203.S2.reg .rsp == some (.ptr 0 24) && w203.S2.reg .rbp == some (.reg .rbp) &&
    w203.S2.reg .r14 == some (.load 0 40 8) && w203.S2.reg .rdi == some (.ptr 0 128) &&
    w203.S2.reg .rsi == some (.load 0 56 8) && w203.S2.reg .rdx == some (.load 0 32 8) &&
    w203.S2.reg .rcx == some (.bin .add .W64 (.load 0 32 8) (.lit 25600)) &&
    w203.S2.reg .r8 == some (.bin .add .W64 (.lit 18446744073709550016) (.load 0 64 8)) &&
    writesWithin w203.S2 [(0, 24, 32), (0, 1536, 1568), (1, 0, 128)] && w203.S2.regions == [5664, 128] &&
    rowsW w203.S2) = true := by
  decide +kernel

theorem w203d_ok : (w203.S3.reg .rsp == some (.ptr 0 32) && w203.S3.reg .rbp == some (.reg .rbp) &&
    w203.S3.reg .r14 == some (.load 0 40 8) &&
    writesWithin w203.S3 [(0, 128, 160), (0, 1536, 1568), (1, 0, 128)] && w203.S3.regions == [5664, 128] &&
    rowsW w203.S3 && (List.range 4).all (fun x => loadSym w203.S3.mem 0 (128 + 8 * x) 8 == .lit 0)) = true := by
  decide +kernel

/-! ## A written round (`PairValuesHead`, `PairValuesChunk`, `PairValuesHalf`) -/

/-- Frame words a walk leaves. -/
def keepF (S : SState) (os : List Nat) : Bool := os.all fun o => loadSym S.mem 0 o 8 == .load 0 o 8

/-- Chunk 0's rows: the block (frame 128) plus `64 jj` positions of 64 bytes. -/
def tbS : Sym := .bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.reg .r12) (.lit 6))

theorem w67_ok : (w67.S0.reg .rsp == some (.ptr 0 24) && w67.S0.reg .rbp == some (.reg .rbp) &&
    w67.S0.reg .r12 == some (.reg .r12) && w67.S0.reg .rbx == some (.ptr 0 480) &&
    w67.S0.reg .rdi == some (.ptr 0 480) && w67.S0.reg .rsi == some tbS && w67.S0.reg .r13 == some (.lit 0) &&
    w67.S0.reg .r14 == some tbS && w67.S0.reg .r15 == some (.ptr 0 1544) &&
    writesWithin w67.S0 [(0, 24, 32), (0, 1536, 5632)] && w67.S0.regions == [5664] &&
    keepF w67.S0 [32, 40, 48, 56, 64, 96, 160]) = true := by
  decide +kernel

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

theorem w93a_ok : tbOk w93a.S0 0 = true := by decide +kernel
theorem w93b_ok : tbOk w93b.S0 1 = true := by decide +kernel
theorem w93c_ok : tbOk w93c.S0 2 = true := by decide +kernel

/-- `map_sums`' output for half `h`: the rows (frame 0) plus `16 (64 jj + 1600 h)`. -/
def msS (h : Nat) : Sym :=
  .bin .add .W64 (.load 0 32 8) (.bin .shl .W64 (if h = 0 then .reg .r12 else .bin .add .W64 (.reg .r12) (.lit 1600))
    (.lit 4))

theorem w93d_ok : (w93d.S2.reg .rsp == some (.ptr 0 24) && w93d.S2.reg .rbp == some (.reg .rbp) &&
    w93d.S2.reg .r12 == some (.reg .r12) && w93d.S2.reg .rbx == some (.ptr 0 480) &&
    w93d.S2.reg .rdi == some (.load 0 48 8) && w93d.S2.reg .rsi == some (.lit 32) &&
    w93d.S2.reg .rdx == some (.ptr 0 1536) && w93d.S2.reg .rcx == some (.lit 512) &&
    w93d.S2.reg .r8 == some (.lit 8) && w93d.S2.reg .r9 == some (msS 0) && w93d.S2.reg .r13 == some (.load 0 64 8) &&
    w93d.S2.reg .r14 == some (.bin .add .W64 (.reg .r12) (.lit 64)) &&
    w93d.S2.reg .r15 == some (.bin .merge .W8 (.ptr 0 1608) (.lit 1)) &&
    keepF w93d.S2 [32, 40, 48, 56, 64, 160] &&
    loadSym w93d.S2.mem 0 96 8 == .bin .sub .W64 (.load 0 96 8) (.lit 1) && cpOk w93d.S2 3) = true := by
  decide +kernel

theorem w135_ok : (w135.S2.reg .rsp == some (.ptr 0 24) &&
    ([Reg64.rbp, .r12, .r13, .r14].all fun q => w135.S2.reg q == some (.reg q)) &&
    w135.S2.reg .rbx == some (.ptr 0 480) && w135.S2.reg .rdi == some (.load 0 48 8) &&
    w135.S2.reg .rsi == some (.lit 32) && w135.S2.reg .rdx == some (.ptr 0 3584) &&
    w135.S2.reg .rcx == some (.lit 256) && w135.S2.reg .r8 == some (.lit 8) && w135.S2.reg .r9 == some (msS 1) &&
    w135.S2.reg .r15 == some (.lit 0) && writesWithin w135.S2 [(0, 24, 32)] && w135.S2.regions == [5664] &&
    w135.S3.reg .rsp == some (.ptr 0 32) && w135.S3.reg .rbx == some (.ptr 0 480) &&
    ([Reg64.rbp, .r12, .r13, .r14].all fun q => w135.S3.reg q == some (.reg q)) && w135.S3.mem == []) = true := by
  decide +kernel

theorem w139_ok : (w139.S0.reg .rsp == some (.ptr 0 32) && w139.S0.reg .rbp == some (.reg .rbp) &&
    w139.S0.reg .rbx == some (.ptr 0 480) && w139.S0.reg .r12 == some (.reg .r14) && w139.S0.mem == [] &&
    w139.S1.reg .rsp == some (.ptr 0 24) && w139.S1.reg .rbp == some (.reg .rbp) &&
    w139.S1.reg .rdi == some (.ptr 0 128) && w139.S1.reg .rsi == some (.load 0 56 8) &&
    w139.S1.reg .rdx == some (.load 0 32 8) && w139.S1.reg .rcx == some (.bin .add .W64 (.load 0 32 8) (.lit 25600)) &&
    w139.S1.reg .r8 == some (.bin .add .W64 (.lit 18446744073709550016) (.reg .r13)) &&
    w139.S1.reg .r14 == some (.load 0 40 8) && writesWithin w139.S1 [(0, 24, 32)] &&
    w139.S1.regions == [5664]) = true := by
  decide +kernel

end

end X86.Pilot.PairValuesWalks
