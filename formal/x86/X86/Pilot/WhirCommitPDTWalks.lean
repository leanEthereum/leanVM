module

public import X86.Pilot.WhirCommitPDSWalks
public import X86.Code.F.New_call_26
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Code.F.New_call_26
public meta import X86.Sym

/-!
# `commit_words`: the walks of `top_layers`

`z328`: `top_layers`' constants (`g`, `run`, `n_runs`) to the division `len / slab` (351, `SD351`); `z352`: the runs'
`Vec` (`__rust_alloc`, its size tests); `z368`: the runs' header, to the division `len / (slab << g)` (385, `SD385`);
`z386`: to the division `(slab << g) / slab` (610, `SD610`); `z611`: the block loop's constants; `z626`: a block's
head, the slabs' `__rust_alloc`; `z636`: to the fill loop (657); `z657`: a turn of the fill loop (region 1 the slab's
`ChunksMut`), its exit to run 0 (678); `z678`: to slab 0 (686); `z686`: a slab's next chunk (region 1 the slab's
`ChunksMut`, region 2 the runs' slot), its push; `z718`: the next run (678) or the slabs' `free`; `z730`: the next
block (626) or the closure and `dispatch` (392); `z392`: `dispatch`; `z413`: the runs' `free`; `z417`: to 421.
-/

namespace X86.Pilot.WhirCommitPDTWalks

open X86.Sym X86.Code.F.Whir_commit_words
open X86.Pilot.WhirCommitWalks (keeps)

@[expose] public section

/-- `New_call_26`. -/
def t26L : Label := X86.Code.F.New_call_26.sym

/-- The frame, a walk's start. -/
def U0 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4

/-- The cuts. -/
def cs : List Nat := [351, 385, 392, 421, 610, 626, 657, 678, 686, 718]

/-- `g = (split - log_inv_rate) & 63` at 32 bits. -/
def tgS : Sym := .bin .and .W32 (.bin .sub .W32 (.reg .rdx) (.reg .rsi)) (.lit 63)
/-- `CHUNK >> g`. -/
def shS : Sym := .bin .shr .W64 (.lit 16384) tgS
/-- `run = max(CHUNK >> g, 64)`. -/
def runS : Sym := .ite (.not (.cmp .ult .W64 shS (.lit 65))) shS (.lit 64)
/-- `run - 1`. -/
def rm1S : Sym := .ite (.not (.cmp .ult .W64 shS (.lit 65))) (.bin .add .W64 shS (.lit 18446744073709551615))
  (.bin .add .W64 (.lit 64) (.lit 18446744073709551615))
/-- `n_runs = (slab >> tz(run)) + (slab & (run - 1) != 0)`. -/
def nrS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.reg .r8) (.un .tzcnt .W64 runS))
  (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.bin .and .W64 rm1S (.reg .r8)) (.lit 1)) (.lit 1) (.lit 0))

sym_walk z328 := run code jumps cs 328 U0

theorem z328_ok : (csOk z328.S1 && keeps z328.S1 [.rdi, .r8, .r9, .r10, .r11] && z328.S1.reg .rax == some (.reg .rbp) &&
    z328.S1.reg .rdx == some (.lit 0) && z328.S1.reg .rsi == some nrS && z328.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym z328.S1.mem 0 64 8 == .reg .r8 && loadSym z328.S1.mem 0 184 8 == tgS &&
    loadSym z328.S1.mem 0 72 8 == .reg .rdi && loadSym z328.S1.mem 0 280 8 == runS &&
    loadSym z328.S1.mem 0 336 8 == nrS &&
    writesWithin z328.S1 [(0, 64, 80), (0, 184, 192), (0, 280, 288), (0, 336, 344)] &&
    z328.S1.regions == [1168]) = true := by
  decide +kernel

/-- Past `len / slab`. -/
noncomputable def SD351 : SState := (divState .W64 .r8 z328.S1).getD U0

theorem sd351_eq : divState .W64 .r8 z328.S1 = some SD351 := by decide +kernel

theorem sd351_ok : (csOk SD351 && keeps SD351 [.rdi, .r8, .r9, .r10, .r11] &&
    SD351.reg .rax == some (.bin .udiv .W64 (.reg .rbp) (.reg .r8)) && SD351.reg .rsi == some nrS &&
    SD351.reg .rsp == some (.ptr 0 16) && loadSym SD351.mem 0 64 8 == .reg .r8 && loadSym SD351.mem 0 184 8 == tgS &&
    loadSym SD351.mem 0 72 8 == .reg .rdi && loadSym SD351.mem 0 280 8 == runS && loadSym SD351.mem 0 336 8 == nrS &&
    writesWithin SD351 [(0, 64, 80), (0, 184, 192), (0, 280, 288), (0, 336, 344)] &&
    SD351.regions == [1168]) = true := by
  decide +kernel

sym_walk z352 := run code jumps cs 352 U0
sym_walk z368 := run code jumps cs 368 U0

/-- Past `len / (slab << g)`. -/
noncomputable def SD385 : SState := (divState .W64 .rsi z368.S1).getD U0

theorem sd385_eq : divState .W64 .rsi z368.S1 = some SD385 := by decide +kernel

theorem sd385_ok : (csOk SD385 && keeps SD385 [.rcx, .rdi, .r9, .r10, .r11] &&
    SD385.reg .rax == some (.bin .udiv .W64 (.reg .rbp) (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8))) &&
    SD385.reg .rdx == some (.bin .umod .W64 (.reg .rbp) (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8))) &&
    SD385.reg .rsi == some (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)) && SD385.reg .rsp == some (.ptr 0 16) &&
    SD385.reg .r8 == some (.reg .rax) && loadSym SD385.mem 0 48 8 == .lit 0 &&
    loadSym SD385.mem 0 40 8 == .reg .rax && loadSym SD385.mem 0 32 8 == .reg .rbx &&
    writesWithin SD385 [(0, 32, 56)] && SD385.regions == [1168]) = true := by
  decide +kernel

sym_walk z386 := run code jumps cs 386 U0

/-- Past `(slab << g) / slab`. -/
noncomputable def SD610 : SState := (divState .W64 .rcx z386.S0).getD U0

theorem sd610_eq : divState .W64 .rcx z386.S0 = some SD610 := by decide +kernel

theorem sd610_ok : (keeps SD610 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    SD610.reg .rax == some (.bin .udiv .W64 (.reg .rsi) (.load 0 64 8)) &&
    SD610.reg .rdx == some (.bin .umod .W64 (.reg .rsi) (.load 0 64 8)) && SD610.reg .rcx == some (.load 0 64 8) &&
    SD610.reg .rsp == some (.ptr 0 16) && SD610.reg .r14 == some (.lit 0) &&
    loadSym SD610.mem 0 176 8 == .bin .sub .W64 (.reg .rbp) (.reg .rdx) && writesWithin SD610 [(0, 176, 184)] &&
    SD610.regions == [1168]) = true := by
  decide +kernel

sym_walk z611 := run code jumps cs 611 U0
sym_walk z626 := run code jumps cs 626 U0
sym_walk z636 := run code jumps cs 636 U0

/-- A fill turn: region 1 the slab's `ChunksMut` at `R10 - 16`. -/
def U657 : SState := ((init [1168, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r10) 1 16

sym_walk z657 := run code jumps cs 657 U657
sym_walk z678 := run code jumps cs 678 U0

/-- A slab's chunk: region 1 its `ChunksMut` at `RAX + R12`, region 2 the runs' slot at `R8 + R13 - 8`. -/
def U686 : SState := (((init [1168, 24, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rax) (.reg .r12)) 1 0).withAlias (.bin .add .W64 (.reg .r8) (.reg .r13)) 2 8

sym_walk z686 := run code jumps cs 686 U686
sym_walk z718 := run code jumps cs 718 U0
sym_walk z730 := run code jumps cs 730 U0
sym_walk z392 := run code jumps cs 392 U0
sym_walk z413 := run code jumps cs 413 U0
sym_walk z417 := run code jumps cs 417 U0

theorem z352_ok : (keeps z352.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    z352.S0.reg .rbx == some (.bin .mul .W64 (.reg .rax) (.reg .rsi)) &&
    z352.S0.reg .rdi == some (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.reg .rsi)) (.lit 4)) &&
    z352.S0.reg .rsp == some (.ptr 0 16) && loadSym z352.S0.mem 0 88 8 == .reg .rsi &&
    writesWithin z352.S0 [(0, 88, 96)] && z352.S0.regions == [1168] &&
    keeps z352.S1 [.rdx, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    z352.S1.reg .rax == some (.load 0 184 8) && z352.S1.reg .rbx == some (.lit 0) &&
    z352.S1.reg .rsi == some (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)) &&
    z352.S1.reg .rdi == some (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.reg .rsi)) (.lit 4)) &&
    z352.S1.reg .rsp == some (.ptr 0 16) && z352.S1.reg .r8 == some (.lit 8) &&
    loadSym z352.S1.mem 0 48 8 == .lit 0 && loadSym z352.S1.mem 0 40 8 == .lit 8 &&
    loadSym z352.S1.mem 0 32 8 == .lit 0 && loadSym z352.S1.mem 0 88 8 == .reg .rsi &&
    writesWithin z352.S1 [(0, 32, 56), (0, 88, 96)] && z352.S1.regions == [1168] &&
    keeps z352.S2 [.rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && z352.S2.reg .rax == some (.reg .rbp) &&
    z352.S2.reg .rbx == some (.lit 0) && z352.S2.reg .rdx == some (.lit 0) &&
    z352.S2.reg .rsi == some (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)) &&
    z352.S2.reg .rdi == some (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.reg .rsi)) (.lit 4)) &&
    z352.S2.reg .rsp == some (.ptr 0 16) && z352.S2.reg .r8 == some (.lit 8) &&
    loadSym z352.S2.mem 0 48 8 == .lit 0 && loadSym z352.S2.mem 0 40 8 == .lit 8 &&
    loadSym z352.S2.mem 0 32 8 == .lit 0 && loadSym z352.S2.mem 0 88 8 == .reg .rsi &&
    writesWithin z352.S2 [(0, 32, 56), (0, 88, 96)] && z352.S2.regions == [1168] &&
    keeps z352.S3 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    z352.S3.reg .rbx == some (.bin .mul .W64 (.reg .rax) (.reg .rsi)) && z352.S3.reg .rsi == some (.lit 8) &&
    z352.S3.reg .rdi == some (.bin .shl .W64 (.bin .mul .W64 (.reg .rax) (.reg .rsi)) (.lit 4)) &&
    z352.S3.reg .rsp == some (.ptr 0 8) && loadSym z352.S3.mem 0 8 8 == .retAddr &&
    loadSym z352.S3.mem 0 88 8 == .reg .rsi && writesWithin z352.S3 [(0, 8, 16), (0, 88, 96)] &&
    z352.S3.regions == [1168]) = true := by
  decide +kernel
theorem z368_ok : (csOk z368.S0 && keeps z368.S0 [.rcx, .rdx, .rdi, .r9, .r10, .r11] &&
    z368.S0.reg .rax == some (.load 0 184 8) &&
    z368.S0.reg .rsi == some (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)) &&
    z368.S0.reg .rsp == some (.ptr 0 16) && z368.S0.reg .r8 == some (.reg .rax) &&
    loadSym z368.S0.mem 0 48 8 == .lit 0 && loadSym z368.S0.mem 0 40 8 == .reg .rax &&
    loadSym z368.S0.mem 0 32 8 == .reg .rbx && writesWithin z368.S0 [(0, 32, 56)] && z368.S0.regions == [1168] &&
    csOk z368.S1 && keeps z368.S1 [.rcx, .rdi, .r9, .r10, .r11] && z368.S1.reg .rax == some (.reg .rbp) &&
    z368.S1.reg .rdx == some (.lit 0) && z368.S1.reg .rsi == some (.bin .shl .W64 (.load 0 64 8) (.load 0 184 8)) &&
    z368.S1.reg .rsp == some (.ptr 0 16) && z368.S1.reg .r8 == some (.reg .rax) &&
    loadSym z368.S1.mem 0 48 8 == .lit 0 && loadSym z368.S1.mem 0 40 8 == .reg .rax &&
    loadSym z368.S1.mem 0 32 8 == .reg .rbx && writesWithin z368.S1 [(0, 32, 56)] && z368.S1.regions == [1168] &&
    csOk z368.S2 && keeps z368.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11] &&
    z368.S2.reg .rsp == some (.ptr 0 16) && z368.S2.reg .r8 == some (.reg .rax) && z368.S2.mem == [] &&
    z368.S2.regions == [1168]) = true := by
  decide +kernel
theorem z386_ok : (keeps z386.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    z386.S0.reg .rax == some (.reg .rsi) && z386.S0.reg .rcx == some (.load 0 64 8) &&
    z386.S0.reg .rdx == some (.lit 0) && z386.S0.reg .rsp == some (.ptr 0 16) && z386.S0.reg .r14 == some (.lit 0) &&
    loadSym z386.S0.mem 0 176 8 == .bin .sub .W64 (.reg .rbp) (.reg .rdx) && writesWithin z386.S0 [(0, 176, 184)] &&
    z386.S0.regions == [1168] &&
    keeps z386.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    z386.S1.reg .rax == some (.bin .sub .W64 (.reg .rbp) (.reg .rdx)) && z386.S1.reg .rsp == some (.ptr 0 16) &&
    z386.S1.reg .r14 == some (.lit 0) && loadSym z386.S1.mem 0 176 8 == .bin .sub .W64 (.reg .rbp) (.reg .rdx) &&
    writesWithin z386.S1 [(0, 176, 184)] && z386.S1.regions == [1168]) = true := by
  decide +kernel
theorem z392_ok : (keeps z392.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    z392.S0.reg .rax == some (.bin .shl .W64 (.lit 1) (.load 0 184 8)) && z392.S0.reg .rcx == some (.ptr 0 336) &&
    z392.S0.reg .rdx == some (.ptr 0 352) &&
z392.S0.reg .rsi == some (.un .trunc .W32 (.label t26L)) &&
z392.S0.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184 8))
      (.reg .r14)) (.lit 1)) (.load 0 184 8)) && z392.S0.reg .rsp == some (.ptr 0 8) &&
    z392.S0.reg .r14 == some (.reg .r8) && loadSym z392.S0.mem 0 8 8 == .retAddr &&
loadSym z392.S0.mem 0 400 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.load 0 184
      8)) (.reg .r14)) (.lit 1)) (.load 0 184 8) && loadSym z392.S0.mem 0 392 8 == .reg .r14 &&
    loadSym z392.S0.mem 0 384 8 == .bin .shl .W64 (.lit 1) (.load 0 184 8) &&
    loadSym z392.S0.mem 0 376 8 == .reg .r8 && loadSym z392.S0.mem 0 368 8 == .ptr 0 336 &&
    loadSym z392.S0.mem 0 360 8 == .ptr 0 328 && loadSym z392.S0.mem 0 352 8 == .ptr 0 128 &&
    writesWithin z392.S0 [(0, 8, 16), (0, 352, 408)] && z392.S0.regions == [1168]) = true := by
  decide +kernel
theorem z413_ok : (keeps z413.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] &&
    z413.S0.reg .rdi == some (.load 0 72 8) && z413.S0.reg .rsp == some (.ptr 0 16) &&
    z413.S0.reg .r8 == some (.load 0 64 8) && z413.S0.reg .r14 == some (.lit 9223372036854775800) &&
    z413.S0.mem == [] && z413.S0.regions == [1168] && csOk z413.S1 &&
    keeps z413.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && z413.S1.reg .rdi == some (.reg .r14) &&
    z413.S1.reg .rsp == some (.ptr 0 8) && loadSym z413.S1.mem 0 8 8 == .retAddr &&
    writesWithin z413.S1 [(0, 8, 16)] && z413.S1.regions == [1168]) = true := by
  decide +kernel
theorem z417_ok : (keeps z417.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] &&
    z417.S0.reg .rdi == some (.load 0 72 8) && z417.S0.reg .rsp == some (.ptr 0 16) &&
    z417.S0.reg .r8 == some (.load 0 64 8) && z417.S0.reg .r14 == some (.lit 9223372036854775800) &&
    z417.S0.mem == [] && z417.S0.regions == [1168]) = true := by
  decide +kernel
theorem z611_ok : (keeps z611.S0 [.rax, .rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    z611.S0.reg .rcx == some (.lit 384307168202282325) &&
    z611.S0.reg .rdx == some (.bin .mul .W64 (.reg .rsi) (.lit 8)) &&
    z611.S0.reg .rdi == some (.bin .sub .W64 (.reg .rsi) (.reg .rdx)) && z611.S0.reg .rsp == some (.ptr 0 16) &&
    z611.S0.reg .r14 == some (.lit 0) && loadSym z611.S0.mem 0 168 8 == .reg .rax &&
    loadSym z611.S0.mem 0 96 8 == .reg .r15 && loadSym z611.S0.mem 0 232 8 == .bin .mul .W64 (.reg .rcx) (.lit 8) &&
    loadSym z611.S0.mem 0 248 8 == .bin .mul .W64 (.reg .rsi) (.lit 8) && loadSym z611.S0.mem 0 256 8 == .reg .rsi &&
loadSym z611.S0.mem 0 272 8 == .bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64
      (.reg .rax) (.lit 8)) (.lit 2)) && loadSym z611.S0.mem 0 264 8 == .bin .sub .W64 (.reg .rsi) (.reg .rdx) &&
    writesWithin z611.S0 [(0, 96, 104), (0, 168, 176), (0, 232, 240), (0, 248, 280)] &&
    z611.S0.regions == [1168]) = true := by
  decide +kernel
theorem z626_ok : (
    keeps z626.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    z626.S0.reg .rsp == some (.ptr 0 16) && z626.S0.reg .r13 == some (.load 0 280 8) && z626.S0.mem == [] &&
    z626.S0.regions == [1168] && keeps z626.S1 [.rbx, .rbp, .r8, .r11, .r12, .r14, .r15] &&
    z626.S1.reg .rax == some (.lit 8) && z626.S1.reg .rcx == some (.load 0 96 8) &&
    z626.S1.reg .rdx == some (.load 0 264 8) && z626.S1.reg .rsi == some (.load 0 64 8) &&
    z626.S1.reg .rdi == some (.load 0 232 8) && z626.S1.reg .rsp == some (.ptr 0 16) &&
    z626.S1.reg .r9 == some (.lit 0) && z626.S1.reg .r10 == some (.lit 24) &&
    z626.S1.reg .r13 == some (.load 0 280 8) && loadSym z626.S1.mem 0 240 8 == .lit 0 &&
    writesWithin z626.S1 [(0, 240, 248)] && z626.S1.regions == [1168] &&
    keeps z626.S2 [.rbx, .rsi, .rbp, .r8, .r10, .r11, .r12, .r14, .r15] &&
    z626.S2.reg .rax == some (.load 0 168 8) && z626.S2.reg .rcx == some (.lit 384307168202282325) &&
    z626.S2.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z626.S2.reg .rdi == some (.load 0 272 8) && z626.S2.reg .rsp == some (.ptr 0 16) &&
    z626.S2.reg .r9 == some (.lit 0) && z626.S2.reg .r13 == some (.load 0 192 8) &&
    loadSym z626.S2.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z626.S2.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym z626.S2.mem 0 104 8 == .reg .rbp && loadSym z626.S2.mem 0 56 8 == .reg .r15 &&
    loadSym z626.S2.mem 0 112 8 == .reg .r12 && loadSym z626.S2.mem 0 80 8 == .lit 0 &&
    loadSym z626.S2.mem 0 240 8 == .lit 0 &&
    writesWithin z626.S2 [(0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (0, 240, 248)] &&
    z626.S2.regions == [1168] && keeps z626.S3 [.rsi, .rbp, .r10, .r11, .r12, .r14, .r15] &&
    z626.S3.reg .rax == some (.load 0 168 8) && z626.S3.reg .rbx == some (.load 0 32 8) &&
    z626.S3.reg .rcx == some (.lit 384307168202282325) &&
    z626.S3.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z626.S3.reg .rdi == some (.load 0 272 8) && z626.S3.reg .rsp == some (.ptr 0 16) &&
    z626.S3.reg .r8 == some (.load 0 40 8) && z626.S3.reg .r9 == some (.lit 0) &&
    z626.S3.reg .r13 == some (.load 0 192 8) &&
    loadSym z626.S3.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z626.S3.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym z626.S3.mem 0 104 8 == .reg .rbp && loadSym z626.S3.mem 0 56 8 == .reg .r15 &&
    loadSym z626.S3.mem 0 112 8 == .reg .r12 && loadSym z626.S3.mem 0 80 8 == .lit 0 &&
    loadSym z626.S3.mem 0 240 8 == .lit 0 &&
    writesWithin z626.S3 [(0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (0, 240, 248)] &&
    z626.S3.regions == [1168] && keeps z626.S4 [.rbp, .r8, .r10, .r11, .r12, .r14, .r15] &&
    z626.S4.reg .rax == some (.lit 8) && z626.S4.reg .rbx == some (.lit 0) && z626.S4.reg .rcx == some (.lit 0) &&
    z626.S4.reg .rdx == some (.lit 0) && z626.S4.reg .rsi == some (.lit 0) &&
    z626.S4.reg .rdi == some (.load 0 272 8) && z626.S4.reg .rsp == some (.ptr 0 16) &&
    z626.S4.reg .r9 == some (.lit 0) && z626.S4.reg .r13 == some (.load 0 280 8) &&
    loadSym z626.S4.mem 0 104 8 == .reg .rbp && loadSym z626.S4.mem 0 56 8 == .reg .r15 &&
    loadSym z626.S4.mem 0 112 8 == .reg .r12 && loadSym z626.S4.mem 0 80 8 == .lit 0 &&
    loadSym z626.S4.mem 0 240 8 == .lit 0 &&
    writesWithin z626.S4 [(0, 56, 64), (0, 80, 88), (0, 104, 120), (0, 240, 248)] && z626.S4.regions == [1168] &&
    keeps z626.S5 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    z626.S5.reg .rbx == some (.reg .r8) && z626.S5.reg .rsi == some (.lit 8) &&
    z626.S5.reg .rdi == some (.load 0 272 8) && z626.S5.reg .rsp == some (.ptr 0 8) &&
    z626.S5.reg .r13 == some (.load 0 280 8) && loadSym z626.S5.mem 0 8 8 == .retAddr &&
    writesWithin z626.S5 [(0, 8, 16)] && z626.S5.regions == [1168]) = true := by
  decide +kernel
theorem z636_ok : (csOk z636.S0 && keeps z636.S0 [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] &&
    z636.S0.reg .rcx == some (.load 0 168 8) && z636.S0.reg .rsp == some (.ptr 0 16) &&
    z636.S0.reg .r8 == some (.reg .rbx) && z636.S0.mem == [] && z636.S0.regions == [1168] && csOk z636.S1 &&
    keeps z636.S1 [.rax, .r11] && z636.S1.reg .rcx == some (.load 0 96 8) &&
    z636.S1.reg .rdx == some (.load 0 264 8) && z636.S1.reg .rsi == some (.load 0 64 8) &&
    z636.S1.reg .rdi == some (.load 0 232 8) && z636.S1.reg .rsp == some (.ptr 0 16) &&
    z636.S1.reg .r8 == some (.reg .rbx) && z636.S1.reg .r9 == some (.lit 0) &&
    z636.S1.reg .r10 == some (.bin .add .W64 (.reg .rax) (.lit 16)) &&
    loadSym z636.S1.mem 0 240 8 == .load 0 168 8 && writesWithin z636.S1 [(0, 240, 248)] &&
    z636.S1.regions == [1168] && keeps z636.S2 [.rbx, .rsi, .rdi, .rbp, .r10, .r11, .r12, .r14, .r15] &&
    z636.S2.reg .rax == some (.load 0 168 8) && z636.S2.reg .rcx == some (.lit 384307168202282325) &&
    z636.S2.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z636.S2.reg .rsp == some (.ptr 0 16) && z636.S2.reg .r8 == some (.reg .rbx) &&
    z636.S2.reg .r9 == some (.lit 0) && z636.S2.reg .r13 == some (.load 0 192 8) &&
    loadSym z636.S2.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z636.S2.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym z636.S2.mem 0 104 8 == .reg .rbp && loadSym z636.S2.mem 0 56 8 == .reg .r15 &&
    loadSym z636.S2.mem 0 112 8 == .reg .r12 && loadSym z636.S2.mem 0 80 8 == .lit 0 &&
    loadSym z636.S2.mem 0 240 8 == .load 0 168 8 &&
    writesWithin z636.S2 [(0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (0, 240, 248)] &&
    z636.S2.regions == [1168] && keeps z636.S3 [.rsi, .rdi, .rbp, .r10, .r11, .r12, .r14, .r15] &&
    z636.S3.reg .rax == some (.load 0 168 8) && z636.S3.reg .rbx == some (.load 0 32 8) &&
    z636.S3.reg .rcx == some (.lit 384307168202282325) &&
    z636.S3.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z636.S3.reg .rsp == some (.ptr 0 16) && z636.S3.reg .r8 == some (.load 0 40 8) &&
    z636.S3.reg .r9 == some (.lit 0) && z636.S3.reg .r13 == some (.load 0 192 8) &&
    loadSym z636.S3.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z636.S3.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym z636.S3.mem 0 104 8 == .reg .rbp && loadSym z636.S3.mem 0 56 8 == .reg .r15 &&
    loadSym z636.S3.mem 0 112 8 == .reg .r12 && loadSym z636.S3.mem 0 80 8 == .lit 0 &&
    loadSym z636.S3.mem 0 240 8 == .load 0 168 8 &&
    writesWithin z636.S3 [(0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (0, 240, 248)] &&
    z636.S3.regions == [1168] && csOk z636.S4 && keeps z636.S4 [.rax, .rsi, .r10, .r11] &&
    z636.S4.reg .rcx == some (.load 0 168 8) && z636.S4.reg .rdx == some (.load 0 264 8) &&
    z636.S4.reg .rdi == some (.reg .rax) && z636.S4.reg .rsp == some (.ptr 0 8) &&
    z636.S4.reg .r8 == some (.reg .rbx) && z636.S4.reg .r9 == some (.lit 0) &&
    loadSym z636.S4.mem 0 8 8 == .retAddr && loadSym z636.S4.mem 0 104 8 == .reg .rbp &&
    loadSym z636.S4.mem 0 56 8 == .reg .r15 && loadSym z636.S4.mem 0 112 8 == .reg .r12 &&
    loadSym z636.S4.mem 0 80 8 == .lit 0 && loadSym z636.S4.mem 0 240 8 == .load 0 168 8 &&
    writesWithin z636.S4 [(0, 8, 16), (0, 56, 64), (0, 80, 88), (0, 104, 120), (0, 240, 248)] &&
    z636.S4.regions == [1168] && keeps z636.S5 [.rax, .rdi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    z636.S5.reg .rbx == some (.lit 0) && z636.S5.reg .rcx == some (.lit 0) && z636.S5.reg .rdx == some (.lit 0) &&
    z636.S5.reg .rsi == some (.lit 0) && z636.S5.reg .rsp == some (.ptr 0 16) &&
    z636.S5.reg .r8 == some (.reg .rbx) && z636.S5.reg .r9 == some (.lit 0) &&
    loadSym z636.S5.mem 0 104 8 == .reg .rbp && loadSym z636.S5.mem 0 56 8 == .reg .r15 &&
    loadSym z636.S5.mem 0 112 8 == .reg .r12 && loadSym z636.S5.mem 0 80 8 == .lit 0 &&
    loadSym z636.S5.mem 0 240 8 == .load 0 168 8 &&
    writesWithin z636.S5 [(0, 56, 64), (0, 80, 88), (0, 104, 120), (0, 240, 248)] &&
    z636.S5.regions == [1168]) = true := by
  decide +kernel
theorem z657_ok : (csOk z657.S0 && keeps z657.S0 [.rax, .rsi, .rdi, .r8, .r11] &&
    z657.S0.reg .rcx == some (.bin .add .W64 (.reg .rdi) (.reg .rcx)) &&
    z657.S0.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.reg .rsi)) && z657.S0.reg .rsp == some (.ptr 0 16) &&
    z657.S0.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    z657.S0.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && loadSym z657.S0.mem 1 16 8 == .reg .r13 &&
    loadSym z657.S0.mem 1 8 8 == .reg .rsi && loadSym z657.S0.mem 1 0 8 == .reg .rcx &&
    writesWithin z657.S0 [(1, 0, 24)] && z657.S0.regions == [1168, 24] &&
    keeps z657.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r11, .r12, .r14, .r15] &&
    z657.S1.reg .rax == some (.load 0 168 8) && z657.S1.reg .rcx == some (.lit 384307168202282325) &&
    z657.S1.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z657.S1.reg .rsp == some (.ptr 0 16) && z657.S1.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    z657.S1.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && z657.S1.reg .r13 == some (.load 0 192 8) &&
    loadSym z657.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z657.S1.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym z657.S1.mem 0 104 8 == .reg .rbp && loadSym z657.S1.mem 0 56 8 == .reg .r15 &&
    loadSym z657.S1.mem 0 112 8 == .reg .r12 && loadSym z657.S1.mem 0 80 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym z657.S1.mem 1 16 8 == .reg .r13 && loadSym z657.S1.mem 1 8 8 == .reg .rsi &&
    loadSym z657.S1.mem 1 0 8 == .reg .rcx &&
    writesWithin z657.S1 [(0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (1, 0, 24)] &&
    z657.S1.regions == [1168, 24] && keeps z657.S2 [.rsi, .rdi, .rbp, .r11, .r12, .r14, .r15] &&
    z657.S2.reg .rax == some (.load 0 168 8) && z657.S2.reg .rbx == some (.load 0 32 8) &&
    z657.S2.reg .rcx == some (.lit 384307168202282325) &&
    z657.S2.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z657.S2.reg .rsp == some (.ptr 0 16) && z657.S2.reg .r8 == some (.load 0 40 8) &&
    z657.S2.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    z657.S2.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && z657.S2.reg .r13 == some (.load 0 192 8) &&
    loadSym z657.S2.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z657.S2.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    loadSym z657.S2.mem 0 104 8 == .reg .rbp && loadSym z657.S2.mem 0 56 8 == .reg .r15 &&
    loadSym z657.S2.mem 0 112 8 == .reg .r12 && loadSym z657.S2.mem 0 80 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym z657.S2.mem 1 16 8 == .reg .r13 && loadSym z657.S2.mem 1 8 8 == .reg .rsi &&
    loadSym z657.S2.mem 1 0 8 == .reg .rcx &&
    writesWithin z657.S2 [(0, 56, 64), (0, 80, 88), (0, 96, 120), (0, 176, 184), (1, 0, 24)] &&
    z657.S2.regions == [1168, 24] && keeps z657.S3 [.rax, .rsi, .rbp, .r8, .r11, .r12, .r13, .r14, .r15] &&
    z657.S3.reg .rbx == some (.reg .r8) && z657.S3.reg .rcx == some (.bin .add .W64 (.reg .rdi) (.reg .rcx)) &&
    z657.S3.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.reg .rsi)) && z657.S3.reg .rdi == some (.reg .rax) &&
    z657.S3.reg .rsp == some (.ptr 0 8) && z657.S3.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    z657.S3.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && loadSym z657.S3.mem 0 8 8 == .retAddr &&
    loadSym z657.S3.mem 0 104 8 == .reg .rbp && loadSym z657.S3.mem 0 56 8 == .reg .r15 &&
    loadSym z657.S3.mem 0 112 8 == .reg .r12 && loadSym z657.S3.mem 0 80 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym z657.S3.mem 1 16 8 == .reg .r13 && loadSym z657.S3.mem 1 8 8 == .reg .rsi &&
    loadSym z657.S3.mem 1 0 8 == .reg .rcx &&
    writesWithin z657.S3 [(0, 8, 16), (0, 56, 64), (0, 80, 88), (0, 104, 120), (1, 0, 24)] &&
    z657.S3.regions == [1168, 24] && keeps z657.S4 [.rax, .rdi, .rbp, .r8, .r11, .r12, .r13, .r14, .r15] &&
z657.S4.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.reg .r9) (.lit 1)) (.lit 8)) (.bin .mul
      .W64 (.bin .mul .W64 (.bin .add .W64 (.reg .r9) (.lit 1)) (.lit 8)) (.lit 2))) &&
    z657.S4.reg .rcx == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    z657.S4.reg .rdx == some (.bin .mul .W64 (.bin .add .W64 (.reg .r9) (.lit 1)) (.lit 8)) &&
    z657.S4.reg .rsi == some (.lit 0) && z657.S4.reg .rsp == some (.ptr 0 16) &&
    z657.S4.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    z657.S4.reg .r10 == some (.bin .add .W64 (.lit 24) (.reg .r10)) && loadSym z657.S4.mem 0 104 8 == .reg .rbp &&
    loadSym z657.S4.mem 0 56 8 == .reg .r15 && loadSym z657.S4.mem 0 112 8 == .reg .r12 &&
    loadSym z657.S4.mem 0 80 8 == .bin .add .W64 (.reg .r9) (.lit 1) && loadSym z657.S4.mem 1 16 8 == .reg .r13 &&
    loadSym z657.S4.mem 1 8 8 == .reg .rsi && loadSym z657.S4.mem 1 0 8 == .reg .rcx &&
    writesWithin z657.S4 [(0, 56, 64), (0, 80, 88), (0, 104, 120), (1, 0, 24)] &&
    z657.S4.regions == [1168, 24]) = true := by
  decide +kernel
theorem z678_ok : (csOk z678.S0 && keeps z678.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    z678.S0.reg .rsp == some (.ptr 0 16) && loadSym z678.S0.mem 0 120 8 == .reg .rsi &&
    writesWithin z678.S0 [(0, 120, 128)] && z678.S0.regions == [1168] &&
    keeps z678.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    z678.S1.reg .rsp == some (.ptr 0 16) && z678.S1.reg .r12 == some (.lit 0) &&
    z678.S1.reg .r13 == some (.bin .or .W64 (.bin .shl .W64 (.reg .r14) (.lit 4)) (.lit 8)) &&
    loadSym z678.S1.mem 0 120 8 == .reg .rsi && writesWithin z678.S1 [(0, 120, 128)] &&
    z678.S1.regions == [1168]) = true := by
  decide +kernel
theorem z686_ok : (csOk z686.S0 && keeps z686.S0 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    z686.S0.reg .rsi == some (.load 1 8 8) && z686.S0.reg .rsp == some (.ptr 0 16) && z686.S0.mem == [] &&
    z686.S0.regions == [1168, 24, 16] &&
    keeps z686.S1 [.rax, .rbx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
z686.S1.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16
      8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8))) &&
z686.S1.reg .rsi == some (.bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8
      8) (.load 1 16 8))) &&
    z686.S1.reg .rbp == some (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)) &&
    z686.S1.reg .rsp == some (.ptr 0 16) && z686.S1.reg .r15 == some (.load 1 0 8) &&
loadSym z686.S1.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym z686.S1.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) && writesWithin z686.S1 [(1, 0, 16)] &&
    z686.S1.regions == [1168, 24, 16] && keeps z686.S2 [.rax, .rbx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
z686.S2.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16
      8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8))) &&
z686.S2.reg .rsi == some (.bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8
      8) (.load 1 16 8))) &&
    z686.S2.reg .rbp == some (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)) &&
    z686.S2.reg .rsp == some (.ptr 0 16) && z686.S2.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    z686.S2.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    z686.S2.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && z686.S2.reg .r15 == some (.load 1 0 8) &&
    loadSym z686.S2.mem 0 48 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym z686.S2.mem 2 8 8 == .ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8) &&
    loadSym z686.S2.mem 2 0 8 == .load 1 0 8 &&
loadSym z686.S2.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym z686.S2.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) && writesWithin z686.S2 [(0, 48, 56), (1, 0, 16), (2, 0, 16)] &&
    z686.S2.regions == [1168, 24, 16] && keeps z686.S3 [.rax, .rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13] &&
z686.S3.reg .rcx == some (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16
      8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8))) &&
z686.S3.reg .rsi == some (.bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8
      8) (.load 1 16 8))) && z686.S3.reg .rdi == some (.ptr 0 32) &&
    z686.S3.reg .rbp == some (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)) &&
    z686.S3.reg .rsp == some (.ptr 0 8) && z686.S3.reg .r14 == some (.reg .rax) &&
    z686.S3.reg .r15 == some (.load 1 0 8) && loadSym z686.S3.mem 0 8 8 == .retAddr &&
    loadSym z686.S3.mem 0 24 8 == .reg .r14 &&
loadSym z686.S3.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1
      8 8) (.load 1 16 8)) &&
loadSym z686.S3.mem 1 0 8 == .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1
      16 8)) (.load 1 8 8) (.load 1 16 8)) (.lit 8)) && writesWithin z686.S3 [(0, 8, 16), (0, 24, 32), (1, 0, 16)] &&
    z686.S3.regions == [1168, 24, 16]) = true := by
  decide +kernel
theorem z718_ok : (csOk z718.S0 && keeps z718.S0 [.rax, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    z718.S0.reg .rcx == some (.load 0 80 8) && z718.S0.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) &&
    z718.S0.reg .rsp == some (.ptr 0 16) && z718.S0.mem == [] && z718.S0.regions == [1168] &&
    keeps z718.S1 [.rbx, .rdi, .r8, .r9, .r10, .r11, .r14] && z718.S1.reg .rax == some (.load 0 168 8) &&
    z718.S1.reg .rcx == some (.lit 384307168202282325) &&
    z718.S1.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z718.S1.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) && z718.S1.reg .rbp == some (.load 0 104 8) &&
    z718.S1.reg .rsp == some (.ptr 0 16) && z718.S1.reg .r12 == some (.load 0 112 8) &&
    z718.S1.reg .r13 == some (.load 0 192 8) && z718.S1.reg .r15 == some (.load 0 56 8) &&
    loadSym z718.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z718.S1.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    writesWithin z718.S1 [(0, 96, 104), (0, 176, 184)] && z718.S1.regions == [1168] &&
    keeps z718.S2 [.rdi, .r9, .r10, .r11, .r14] && z718.S2.reg .rax == some (.load 0 168 8) &&
    z718.S2.reg .rbx == some (.load 0 32 8) && z718.S2.reg .rcx == some (.lit 384307168202282325) &&
    z718.S2.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z718.S2.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) && z718.S2.reg .rbp == some (.load 0 104 8) &&
    z718.S2.reg .rsp == some (.ptr 0 16) && z718.S2.reg .r8 == some (.load 0 40 8) &&
    z718.S2.reg .r12 == some (.load 0 112 8) && z718.S2.reg .r13 == some (.load 0 192 8) &&
    z718.S2.reg .r15 == some (.load 0 56 8) &&
    loadSym z718.S2.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z718.S2.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    writesWithin z718.S2 [(0, 96, 104), (0, 176, 184)] && z718.S2.regions == [1168] &&
    keeps z718.S3 [.rax, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    z718.S3.reg .rbx == some (.reg .r8) && z718.S3.reg .rcx == some (.load 0 80 8) &&
    z718.S3.reg .rsi == some (.bin .add .W64 (.load 0 120 8) (.lit 1)) && z718.S3.reg .rdi == some (.reg .rax) &&
    z718.S3.reg .rsp == some (.ptr 0 8) && loadSym z718.S3.mem 0 8 8 == .retAddr &&
    writesWithin z718.S3 [(0, 8, 16)] && z718.S3.regions == [1168]) = true := by
  decide +kernel
theorem z730_ok : (keeps z730.S0 [.rbx, .rsi, .rdi, .r9, .r10, .r11, .r14] &&
    z730.S0.reg .rax == some (.load 0 168 8) && z730.S0.reg .rcx == some (.lit 384307168202282325) &&
    z730.S0.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z730.S0.reg .rbp == some (.load 0 104 8) && z730.S0.reg .rsp == some (.ptr 0 16) &&
    z730.S0.reg .r8 == some (.reg .rbx) && z730.S0.reg .r12 == some (.load 0 112 8) &&
    z730.S0.reg .r13 == some (.load 0 192 8) && z730.S0.reg .r15 == some (.load 0 56 8) &&
    loadSym z730.S0.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z730.S0.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    writesWithin z730.S0 [(0, 96, 104), (0, 176, 184)] && z730.S0.regions == [1168] &&
    keeps z730.S1 [.rsi, .rdi, .r9, .r10, .r11, .r14] && z730.S1.reg .rax == some (.load 0 168 8) &&
    z730.S1.reg .rbx == some (.load 0 32 8) && z730.S1.reg .rcx == some (.lit 384307168202282325) &&
    z730.S1.reg .rdx == some (.bin .add .W64 (.load 0 248 8) (.load 0 96 8)) &&
    z730.S1.reg .rbp == some (.load 0 104 8) && z730.S1.reg .rsp == some (.ptr 0 16) &&
    z730.S1.reg .r8 == some (.load 0 40 8) && z730.S1.reg .r12 == some (.load 0 112 8) &&
    z730.S1.reg .r13 == some (.load 0 192 8) && z730.S1.reg .r15 == some (.load 0 56 8) &&
    loadSym z730.S1.mem 0 176 8 == .bin .sub .W64 (.load 0 176 8) (.load 0 256 8) &&
    loadSym z730.S1.mem 0 96 8 == .bin .add .W64 (.load 0 248 8) (.load 0 96 8) &&
    writesWithin z730.S1 [(0, 96, 104), (0, 176, 184)] && z730.S1.regions == [1168]) = true := by
  decide +kernel
theorem z718_ww0 : writesWithin z718.S0 [] = true := by decide +kernel

theorem z417_ww0 : writesWithin z417.S0 [] = true := by decide +kernel

end

end X86.Pilot.WhirCommitPDTWalks
