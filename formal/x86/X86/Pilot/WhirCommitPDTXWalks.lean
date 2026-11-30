module

public import X86.Pilot.WhirCommitPDTWalks
public import X86.Code.F.New_call_27
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Code.F.New_call_27
public meta import X86.Sym

/-!
# `commit_words`: the walks of `transform`'s blocks

`x421`: the blocks' count `out.len() >> (log_d - split)` to the division `len / slab` (434, `SD434`); `x435`: the
blocks' `Vec` (`__rust_alloc`, its size tests); `x456`: to the fill loop (474); `x474`: a turn of the fill loop
(region 1 the element), its exit (490); `x490`: the closure and `dispatch`; `x507`: the blocks' `free`; `x511`: the
rows' `free`; `x516`: the levels' `malloc`; `x521`: level 0, to the tree's loop (538, region 1 the levels' block).
-/

namespace X86.Pilot.WhirCommitPDTWalks

open X86.Sym X86.Code.F.Whir_commit_words
open X86.Pilot.WhirCommitWalks (keeps)

@[expose] public section

/-- `transform`'s pool task. -/
def t27L : Label := X86.Code.F.New_call_27.sym

/-- The blocks' cuts. -/
def cx : List Nat := [434, 474, 490, 511, 516, 538]

/-- The frame, a walk's start. -/
def V0 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- The frame and region 1 at RAX `- 24` (32 bytes). -/
def V1 : SState := ((init [1168, 32] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 24
/-- The frame and region 1 at RAX (24 bytes). -/
def V2 : SState := ((init [1168, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 0

/-- `(-2^58 - (1 << (log_d - split))) & out.len()`. -/
def nbS : Sym := .bin .and .W64 (.bin .sub .W64 (.lit 18158513697557839872) (.bin .shl .W64 (.lit 1) (.reg .rdi)))
  (.load 0 200 8)

sym_walk x421 := run code jumps cx 421 V0
sym_walk x435 := run code jumps cx 435 V0
sym_walk x456 := run code jumps cx 456 V0
sym_walk x474 := run code jumps cx 474 V1
sym_walk x490 := run code jumps cx 490 V0
sym_walk x507 := run code jumps cx 507 V0
sym_walk x511 := run code jumps cx 511 V0
sym_walk x516 := run code jumps cx 516 V0
sym_walk x521 := run code jumps cx 521 V2

theorem x421_ok : (keeps x421.S1 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    x421.S1.reg .rax == some (.reg .rbp) && x421.S1.reg .rcx == some nbS && x421.S1.reg .rdx == some (.lit 0) &&
    x421.S1.reg .rsi == some (.reg .r14) && x421.S1.reg .rsp == some (.ptr 0 16) &&
    x421.S1.reg .r14 == some (.bin .shl .W64 (.lit 1) (.reg .rdi)) && loadSym x421.S1.mem 0 56 8 == .reg .r15 &&
    loadSym x421.S1.mem 0 112 8 == .reg .r12 && writesWithin x421.S1 [(0, 56, 64), (0, 112, 120)] &&
    x421.S1.regions == [1168]) = true := by
  decide +kernel

/-- Past `len / slab`. -/
noncomputable def SD434 : SState := (divState .W64 .r8 x421.S1).getD V0

theorem sd434_eq : divState .W64 .r8 x421.S1 = some SD434 := by decide +kernel

theorem sd434_ok : (keeps SD434 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    SD434.reg .rax == some (.bin .udiv .W64 (.reg .rbp) (.reg .r8)) && SD434.reg .rcx == some nbS &&
    SD434.reg .rsi == some (.reg .r14) && SD434.reg .rsp == some (.ptr 0 16) &&
    SD434.reg .r14 == some (.bin .shl .W64 (.lit 1) (.reg .rdi)) && loadSym SD434.mem 0 56 8 == .reg .r15 &&
    loadSym SD434.mem 0 112 8 == .reg .r12 && writesWithin SD434 [(0, 56, 64), (0, 112, 120)] &&
    SD434.regions == [1168]) = true := by
  decide +kernel

theorem w435_ok : (keeps x435.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    x435.S0.reg .rax == some (.lit 0) && x435.S0.reg .rbx == some (.lit 8) && x435.S0.reg .rdi == some (.lit 0) &&
    x435.S0.reg .rsp == some (.ptr 0 16) && x435.S0.reg .r12 == some (.reg .r8) &&
x435.S0.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.reg .rax) (.bin
      .shr .W64 (.reg .rcx) (.reg .rdi))) && loadSym x435.S0.mem 0 24 8 == .lit 0 &&
    loadSym x435.S0.mem 0 72 8 == .reg .rdi && writesWithin x435.S0 [(0, 24, 32), (0, 72, 80)] &&
    x435.S0.regions == [1168] && keeps x435.S1 [.rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    x435.S1.reg .rax == some (.lit 32) && x435.S1.reg .rbx == some (.lit 8) &&
    x435.S1.reg .rcx == some (.bin .mul .W64 (.reg .r8) (.lit 8)) && x435.S1.reg .rdx == some (.load 0 56 8) &&
    x435.S1.reg .rdi == some (.lit 0) && x435.S1.reg .rsp == some (.ptr 0 16) &&
    x435.S1.reg .r12 == some (.reg .rdi) &&
x435.S1.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.reg .rax) (.bin
      .shr .W64 (.reg .rcx) (.reg .rdi))) && loadSym x435.S1.mem 0 24 8 == .lit 0 &&
    loadSym x435.S1.mem 0 72 8 == .reg .rdi && writesWithin x435.S1 [(0, 24, 32), (0, 72, 80)] &&
    x435.S1.regions == [1168] && keeps x435.S2 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    x435.S2.reg .rsi == some (.lit 8) &&
x435.S2.reg .rdi == some (.bin .shl .W64 (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi)))
      (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.lit 5)) && x435.S2.reg .rsp == some (.ptr 0 8) &&
    x435.S2.reg .r12 == some (.reg .r8) &&
x435.S2.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.reg .rax) (.bin
      .shr .W64 (.reg .rcx) (.reg .rdi))) && loadSym x435.S2.mem 0 8 8 == .retAddr &&
    loadSym x435.S2.mem 0 72 8 == .reg .rdi && writesWithin x435.S2 [(0, 8, 16), (0, 72, 80)] &&
    x435.S2.regions == [1168] && keeps x435.S3 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
x435.S3.reg .rdi == some (.bin .shl .W64 (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi)))
      (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.lit 5)) && x435.S3.reg .rsp == some (.ptr 0 16) &&
x435.S3.reg .r15 == some (.ite (.cmp .ult .W64 (.reg .rax) (.bin .shr .W64 (.reg .rcx) (.reg .rdi))) (.reg .rax) (.bin
      .shr .W64 (.reg .rcx) (.reg .rdi))) && loadSym x435.S3.mem 0 72 8 == .reg .rdi &&
    writesWithin x435.S3 [(0, 72, 80)] && x435.S3.regions == [1168]) = true := by
  decide +kernel
theorem w456_ok : (keeps x456.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x456.S0.reg .rax == some (.reg .r15) && x456.S0.reg .rbx == some (.reg .rax) &&
    x456.S0.reg .rsp == some (.ptr 0 16) && x456.S0.mem == [] && x456.S0.regions == [1168] &&
    keeps x456.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x456.S1.reg .rax == some (.reg .r15) && x456.S1.reg .rbx == some (.reg .rax) &&
    x456.S1.reg .rdi == some (.lit 0) && x456.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym x456.S1.mem 0 24 8 == .reg .r15 && writesWithin x456.S1 [(0, 24, 32)] && x456.S1.regions == [1168] &&
    keeps x456.S2 [.rsi, .rbp, .r9, .r10, .r11, .r13, .r14, .r15] &&
    x456.S2.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 24)) && x456.S2.reg .rbx == some (.reg .rax) &&
    x456.S2.reg .rcx == some (.bin .mul .W64 (.reg .r12) (.lit 8)) && x456.S2.reg .rdx == some (.load 0 56 8) &&
    x456.S2.reg .rdi == some (.lit 0) && x456.S2.reg .rsp == some (.ptr 0 16) &&
    x456.S2.reg .r8 == some (.reg .r12) && x456.S2.reg .r12 == some (.load 0 72 8) &&
    loadSym x456.S2.mem 0 24 8 == .reg .r15 && writesWithin x456.S2 [(0, 24, 32)] &&
    x456.S2.regions == [1168]) = true := by
  decide +kernel
theorem w474_ok : (csOk x474.S0 && keeps x474.S0 [.rcx, .r8, .r9, .r10, .r11] &&
    x474.S0.reg .rax == some (.bin .add .W64 (.lit 32) (.reg .rax)) &&
    x474.S0.reg .rdx == some (.bin .add .W64 (.reg .rcx) (.reg .rdx)) &&
x474.S0.reg .rsi == some (.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.bin .shl .W64 (.reg .rdi) (.reg .r12)) (.lit
      5))) && x474.S0.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    x474.S0.reg .rsp == some (.ptr 0 16) && loadSym x474.S0.mem 1 24 8 == .reg .r14 &&
loadSym x474.S0.mem 1 16 8 == .bin .add .W64 (.reg .r13) (.bin .shl .W64 (.bin .shl .W64 (.reg .rdi) (.reg .r12))
      (.lit 5)) && loadSym x474.S0.mem 1 8 8 == .reg .r8 && loadSym x474.S0.mem 1 0 8 == .reg .rdx &&
    writesWithin x474.S0 [(1, 0, 32)] && x474.S0.regions == [1168, 32]) = true := by
  decide +kernel
theorem w490_ok : (csOk x490.S0 && keeps x490.S0 [.rcx, .rdi, .r8, .r9, .r10, .r11] &&
    x490.S0.reg .rax == some (.ptr 0 304) && x490.S0.reg .rdx == some (.ptr 0 352) &&
    x490.S0.reg .rsi == some (.un .trunc .W32 (.label t27L)) && x490.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym x490.S0.mem 0 8 8 == .retAddr &&
    loadSym x490.S0.mem 0 416 8 == .reg .rdi && loadSym x490.S0.mem 0 408 8 == .reg .rdi &&
    loadSym x490.S0.mem 0 400 8 == .lit 1 && loadSym x490.S0.mem 0 392 8 == .reg .rbx &&
    loadSym x490.S0.mem 0 384 8 == .label ".Lanon.1857986d5c33f104646d32d847f0371c.5" &&
    loadSym x490.S0.mem 0 376 8 == .ptr 0 304 && loadSym x490.S0.mem 0 368 8 == .ptr 0 224 &&
    loadSym x490.S0.mem 0 360 8 == .ptr 0 320 && loadSym x490.S0.mem 0 352 8 == .ptr 0 128 &&
    writesWithin x490.S0 [(0, 8, 16), (0, 352, 424)] && x490.S0.regions == [1168]) = true := by
  decide +kernel
theorem w507_ok : (csOk x507.S0 && keeps x507.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    x507.S0.reg .rsp == some (.ptr 0 16) && x507.S0.mem == [] && x507.S0.regions == [1168] && csOk x507.S1 &&
    keeps x507.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && x507.S1.reg .rdi == some (.reg .rbx) &&
    x507.S1.reg .rsp == some (.ptr 0 8) && loadSym x507.S1.mem 0 8 8 == .retAddr &&
    writesWithin x507.S1 [(0, 8, 16)] && x507.S1.regions == [1168]) = true := by
  decide +kernel
theorem w511_ok : (csOk x511.S0 && keeps x511.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    x511.S0.reg .rsp == some (.ptr 0 16) && x511.S0.mem == [] && x511.S0.regions == [1168] && csOk x511.S1 &&
    keeps x511.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && x511.S1.reg .rdi == some (.load 0 136 8) &&
    x511.S1.reg .rsp == some (.ptr 0 8) && loadSym x511.S1.mem 0 8 8 == .retAddr &&
    writesWithin x511.S1 [(0, 8, 16)] && x511.S1.regions == [1168]) = true := by
  decide +kernel
theorem w516_ok : (keeps x516.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    x516.S0.reg .rdi == some (.lit 24) && x516.S0.reg .rsp == some (.ptr 0 8) &&
    x516.S0.reg .r14 == some (.lit 24) && loadSym x516.S0.mem 0 8 8 == .retAddr &&
    loadSym x516.S0.mem 0 104 8 == .reg .rbp && writesWithin x516.S0 [(0, 8, 16), (0, 104, 112)] &&
    x516.S0.regions == [1168]) = true := by
  decide +kernel
theorem w521_ok : (csOk x521.S0 && keeps x521.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    x521.S0.reg .rsp == some (.ptr 0 16) && x521.S0.mem == [] && x521.S0.regions == [1168, 24] &&
    keeps x521.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14] &&
    x521.S1.reg .rax == some (.bin .add .W64 (.lit 24) (.reg .rax)) && x521.S1.reg .rbx == some (.reg .rax) &&
    x521.S1.reg .rbp == some (.lit 1) && x521.S1.reg .rsp == some (.ptr 0 16) &&
    x521.S1.reg .r12 == some (.ptr 0 128) && x521.S1.reg .r13 == some (.ptr 0 352) &&
    x521.S1.reg .r15 == some (.reg .rax) && loadSym x521.S1.mem 0 48 8 == .lit 1 &&
    loadSym x521.S1.mem 0 40 8 == .reg .rax && loadSym x521.S1.mem 0 32 8 == .lit 1 &&
    loadSym x521.S1.mem 1 16 8 == .load 0 200 8 && loadSym x521.S1.mem 1 8 8 == .reg .r13 &&
    loadSym x521.S1.mem 1 0 8 == .load 0 200 8 && writesWithin x521.S1 [(0, 32, 56), (1, 0, 24)] &&
    x521.S1.regions == [1168, 24]) = true := by
  decide +kernel

end

end X86.Pilot.WhirCommitPDTWalks
