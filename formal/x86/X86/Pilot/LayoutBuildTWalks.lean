module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build
public import X86.Code.F.New_call_19
public import X86.Code.F.New_call_9
public meta import X86.Code.F.Layout_build
public meta import X86.Code.F.New_call_19
public meta import X86.Code.F.New_call_9
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks of the tail (directive 216 to the tables' loop)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`). `wT0` from 216 (region 1 the
execution's first 200 bytes, R8): the KECCAK rows, their count (`mulhi`), the inputs' size check, then 249 for no rows
or `__rust_alloc(200 nrows, 8)`; `wT1` from its return to 249 or the null trap; `wT2` from 249 to `dispatch(nrows,
New_call_19, &(rows, nrows, prog, exec, I))`; `wT3` from its return to 274 for no rows or `__rust_alloc`; `wT4` from
that return to 274 or the null trap; `wT5` from 274 to 281 or `memcpy(O, I, 200 nrows)`.
-/

namespace X86.Pilot.LayoutBuildTWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def ST0 : SState := (init [760, 200] [(.rsp, .ptr 0 8)]).withAlias (.reg .r8) 1 0
def ST : SState := init [760] [(.rsp, .ptr 0 8)]
sym_walk wT0 := run code jumps [249] 216 ST0
sym_walk wT1 := run code jumps [249] 241 ST
sym_walk wT2 := run code jumps [249] 249 ST
sym_walk wT3 := run code jumps [274] 262 ST
sym_walk wT4 := run code jumps [274] 267 ST
sym_walk wT5 := run code jumps [281] 274 ST
sym_walk wT6 := run code jumps [314] 293 ST

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- `nrows = len / 29` as the binary computes it (`mulhi` by the magic number), and the inputs' size. -/
def mhS : Sym := .bin .mulhi .W64 (.lit 1908283869694091547) (.load 1 192 8)
def nrS : Sym := .bin .shr .W64 (.bin .add .W64 mhS (.bin .shr .W64 (.bin .sub .W64 (.load 1 192 8) mhS) (.lit 1)))
  (.lit 4)
def szS : Sym := .bin .mul .W64 nrS (.lit 200)

theorem wT0_ok : (keeps wT0.S0 [.rbp, .r13] && wT0.S0.reg .rbx == some (.load 1 192 8) &&
    wT0.S0.reg .rcx == some (.lit 8) && wT0.S0.reg .r12 == some (.load 1 184 8) && wT0.S0.reg .r14 == some szS &&
    wT0.S0.reg .r15 == some nrS && wT0.S0.reg .rsp == some (.ptr 0 8) && loadSym wT0.S0.mem 0 200 8 == .lit 0 &&
    loadSym wT0.S0.mem 0 48 8 == .lit 8 && writesWithin wT0.S0 [(0, 48, 56), (0, 200, 208)] &&
    wT0.S0.regions == [760, 200] &&
    keeps wT0.S1 [.rbp, .r13] && wT0.S1.reg .rbx == some (.load 1 192 8) && wT0.S1.reg .r12 == some (.load 1 184 8) &&
    wT0.S1.reg .r14 == some szS && wT0.S1.reg .r15 == some nrS && wT0.S1.reg .rdi == some szS &&
    wT0.S1.reg .rsi == some (.lit 8) && wT0.S1.reg .rsp == some (.ptr 0 0) && loadSym wT0.S1.mem 0 48 8 == .lit 8 &&
    writesWithin wT0.S1 [(0, 0, 8), (0, 48, 56)] && wT0.S1.regions == [760, 200]) = true := by
  decide +kernel

theorem wT1_ok : (csOk wT1.S0 && wT1.S0.reg .rcx == some (.reg .rax) && wT1.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym wT1.S0.mem 0 200 8 == .reg .r15 && writesWithin wT1.S0 [(0, 200, 208)] && wT1.S0.regions == [760]) =
      true := by
  decide +kernel
theorem wT3_ok : (csOk wT3.S0 && wT3.S0.reg .rsp == some (.ptr 0 8) && loadSym wT3.S0.mem 0 192 8 == .lit 0 &&
    writesWithin wT3.S0 [(0, 192, 200)] && wT3.S0.regions == [760] &&
    csOk wT3.S1 && wT3.S1.reg .rdi == some (.reg .r14) && wT3.S1.reg .rsi == some (.lit 8) &&
    wT3.S1.reg .rsp == some (.ptr 0 0) && writesWithin wT3.S1 [(0, 0, 8)] && wT3.S1.regions == [760]) = true := by
  decide +kernel

theorem wT4_ok : (csOk wT4.S0 && wT4.S0.reg .rsp == some (.ptr 0 8) && loadSym wT4.S0.mem 0 48 8 == .reg .rax &&
    loadSym wT4.S0.mem 0 192 8 == .reg .r15 && writesWithin wT4.S0 [(0, 48, 56), (0, 192, 200)] &&
    wT4.S0.regions == [760]) = true := by
  decide +kernel

theorem wT5_ok : (csOk wT5.S0 && wT5.S0.reg .rsp == some (.ptr 0 8) && writesWithin wT5.S0 [] &&
    wT5.S0.regions == [760] &&
    csOk wT5.S1 && wT5.S1.reg .rdx == some (.reg .r14) && wT5.S1.reg .rsi == some (.load 0 96 8) &&
    wT5.S1.reg .rdi == some (.load 0 48 8) && wT5.S1.reg .rsp == some (.ptr 0 0) &&
    writesWithin wT5.S1 [(0, 0, 8)] && wT5.S1.regions == [760]) = true := by
  decide +kernel

theorem wT2_ok : (keeps wT2.S0 [.rbx, .rbp, .r13, .r14, .r15] && wT2.S0.reg .rdx == some (.ptr 0 272) &&
    wT2.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_19.sym)) &&
    wT2.S0.reg .rdi == some (.reg .r15) && wT2.S0.reg .rsp == some (.ptr 0 0) &&
    wT2.S0.reg .r12 == some (.load 0 24 8) && loadSym wT2.S0.mem 0 272 8 == .reg .r12 &&
    loadSym wT2.S0.mem 0 280 8 == .reg .r15 && loadSym wT2.S0.mem 0 288 8 == .load 0 24 8 &&
    loadSym wT2.S0.mem 0 296 8 == .load 0 72 8 && loadSym wT2.S0.mem 0 304 8 == .reg .rcx &&
    loadSym wT2.S0.mem 0 96 8 == .reg .rcx && writesWithin wT2.S0 [(0, 0, 8), (0, 96, 104), (0, 272, 312)] &&
    wT2.S0.regions == [760]) = true := by
  decide +kernel

/-- The table order's low 32 bits. -/
def t32 : Sym := .un .trunc .W32 (.reg .rbx)

theorem wT6_ok : (keeps wT6.S0 [.rbp, .r12, .r13, .r14, .r15] && wT6.S0.reg .rax == some (.lit 0) &&
    wT6.S0.reg .rdi == some (.lit 1) && wT6.S0.reg .r8 == some (.lit 15) && wT6.S0.reg .r9 == some (.lit 40) &&
    wT6.S0.reg .rsp == some (.ptr 0 8) && loadSym wT6.S0.mem 0 40 8 == .reg .r15 &&
    loadSym wT6.S0.mem 0 208 8 == .reg .r13 &&
    loadSym wT6.S0.mem 0 592 8 == .bin .shr .W64 (.reg .rbx) (.lit 32) && loadSym wT6.S0.mem 0 168 8 == .lit 0 &&
    loadSym wT6.S0.mem 0 152 8 == .lit 6 && loadSym wT6.S0.mem 0 696 8 == .reg .r12 &&
    loadSym wT6.S0.mem 0 688 8 == .load 0 392 8 && loadSym wT6.S0.mem 0 680 8 == .load 0 384 8 &&
    loadSym wT6.S0.mem 0 672 8 == .load 0 72 8 && loadSym wT6.S0.mem 0 664 8 == .load 0 216 8 &&
    (List.range 4).all (fun i => findWrite 0 (160 + i) wT6.S0.mem == some (t32, i)) &&
    (List.range 4).all (fun i => findWrite 0 (140 + i) wT6.S0.mem == some (t32, i)) &&
    (List.range 2).all (fun i => findWrite 0 (164 + i) wT6.S0.mem == some (.lit 1284, i)) &&
    writesWithin wT6.S0 [(0, 40, 48), (0, 140, 144), (0, 152, 166), (0, 168, 176), (0, 208, 216), (0, 592, 600),
      (0, 664, 704)] && wT6.S0.regions == [760]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildTWalks
