module

public import X86.Pilot.NC10RowWalks
public meta import X86.Pilot.NC10RowWalks

/-!
# `New_call_10`'s row: the operands and counts loops' walks

One operand (`w170`: region 1 `program`, 2 the stacked bytecode's word, 3 the slot, 4 and 5 the counts' switch
tables at the table) and one count (`w208`: region 1 `r[2 + q]`, 2 its `g`, 3 the slot).
-/

namespace X86.Pilot.NC10RowLoopWalks

open X86.Sym X86.Code.F.New_call_10 X86.Pilot.NC10StageWalks X86.Pilot.NC10RowWalks

@[expose] public section

/-- The row's switch tables: `swL ""` (`row_len`), `swL ".803"` (`row_len`), `.804` (`opEnd`), `.805`
(`cntEnd`), `.806` (`cntStart`). -/
def swL (sfx : String) : Label :=
  ".Lswitch.table._RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_10chunks_" ++
    "mutINtNtCsaWpKMZoDXGk_5alloc3vec3VecQSNtNtNtCskB3gjX9qNab_17stable_primitives5field6gf2_643F64ENCNvMs_NtCsa" ++
    "dhuIQTyA0g_19stable_lean_vm_core6tablesNtB35_7FillCtx4fills_0E0E0EB37_" ++ sfx

/-- A switch table's address. -/
abbrev swA [Labels] (sfx : String) : BitVec 64 := (Labels.label (swL sfx)).toBitVec

/-- Walk `w170` from directive 170, `.LNew_call_10_35:`; regions 1 at `.reg .r10`, 2 at the stacked bytecode's word,
3 at the slot (`r13 + 8 rdx - 16`), 4 and 5 at the counts' switch tables (`swL ".805"`, `swL ".806"`) at the table. -/
def S170 : SState := (((((init [392, 128, 8, 24, 1, 1] [(.rsp, .ptr 0 8)]).withAlias (.reg .r10) 1 0).withAlias (.bin
    .add .W64 (.load 1 112 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.load 1 16 8) (.reg .rdx)))
    (.lit 8))) 2 0).withAlias (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rdx) (.lit 8))) 3 16).withAlias (.bin
    .add .W64 (.reg .rcx) (.label (swL ".805"))) 4 0).withAlias (.bin .add .W64 (.reg .rcx) (.label (swL ".806"))) 5 0
/-- Walk `w208` from directive 208, `.LNew_call_10_41:`; regions 1 at `.bin .add .W64 (.reg .rsi) (.bin .mul .W64
(.reg .r11) (.lit 4))`, 2 at `.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.load 1 0 4) (.lit 8))`, 3 at `.bin
.add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .r11) (.lit 8))`. -/
def S208 : SState := (((init [392, 4, 8, 8] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rsi) (.bin .mul .W64
    (.reg .r11) (.lit 4))) 1 0).withAlias (.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.load 1 0 4) (.lit 8))) 2
    0).withAlias (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .r11) (.lit 8))) 3 0

sym_walk w170 := run code jumps rcuts 170 S170
sym_walk w208 := run code jumps rcuts 208 S208

theorem w170_ok : (
    keeps w170.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w170.S0.reg .rbx == some (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.load 1 16 8) (.reg .rdx))) &&
    w170.S0.reg .rsp == some (.ptr 0 8) && w170.S0.mem == [] && w170.S0.regions == [392, 128, 8, 24, 1, 1] &&
    keeps w170.S1 [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w170.S1.reg .rbx == some (.load 2 0 8) && w170.S1.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) &&
    w170.S1.reg .rsp == some (.ptr 0 8) && w170.S1.reg .r12 == some (.load 1 112 8) &&
    w170.S1.reg .r15 == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .r15)) &&
    loadSym w170.S1.mem 3 0 8 == .load 2 0 8 && writesWithin w170.S1 [(3, 0, 8)] &&
    w170.S1.regions == [392, 128, 8, 24, 1, 1] &&
    keeps w170.S2 [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w170.S2.reg .rbx == some (.ite (.cmp .eq .W64 (.reg .rcx) (.lit 5)) (.lit 25) (.lit 0)) &&
    w170.S2.reg .rdx == some (.lit 25) && w170.S2.reg .rsp == some (.ptr 0 8) &&
    w170.S2.reg .r12 == some (.load 1 112 8) &&
w170.S2.reg .r15 == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 4 0 1)) (.ite (.cmp .eq .W64 (.reg .rcx) (.lit
      5)) (.lit 25) (.lit 0))) && loadSym w170.S2.mem 3 0 8 == .load 2 0 8 && writesWithin w170.S2 [(3, 0, 8)] &&
    w170.S2.regions == [392, 128, 8, 24, 1, 1] &&
    keeps w170.S3 [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w170.S3.reg .rbx == some (.ite (.cmp .eq .W64 (.reg .rcx) (.lit 5)) (.lit 25) (.lit 0)) &&
w170.S3.reg .rdx == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 5 0 1)) (.ite (.cmp .eq .W64 (.reg .rcx) (.lit
      5)) (.lit 25) (.lit 0))) && w170.S3.reg .rsp == some (.ptr 0 8) && w170.S3.reg .r12 == some (.load 1 112 8) &&
w170.S3.reg .r15 == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 4 0 1)) (.ite (.cmp .eq .W64 (.reg .rcx) (.lit
      5)) (.lit 25) (.lit 0))) && loadSym w170.S3.mem 3 0 8 == .load 2 0 8 && writesWithin w170.S3 [(3, 0, 8)] &&
    w170.S3.regions == [392, 128, 8, 24, 1, 1] &&
    keeps w170.S4 [.rax, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w170.S4.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.reg .rbp) (.lit 4)) (.lit 18446744073709551608)) &&
w170.S4.reg .rdx == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 5 0 1)) (.ite (.cmp .eq .W64 (.reg .rcx) (.lit
      5)) (.lit 25) (.lit 0))) && w170.S4.reg .rsp == some (.ptr 0 8) && w170.S4.reg .r12 == some (.load 1 112 8) &&
    loadSym w170.S4.mem 3 0 8 == .load 2 0 8 && writesWithin w170.S4 [(3, 0, 8)] &&
    w170.S4.regions == [392, 128, 8, 24, 1, 1] && keeps w170.S5 [.rax, .rcx, .rdi, .r8, .r9, .r10, .r13, .r14] &&
    w170.S5.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.reg .rbp) (.lit 4)) (.lit 18446744073709551608)) &&
w170.S5.reg .rdx == some (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 5 0
      1)) (.ite (.cmp .eq .W64 (.reg .rcx) (.lit 5)) (.lit 25) (.lit 0))) (.lit 8))) &&
w170.S5.reg .rsi == some (.bin .add .W64 (.lit 8) (.bin .add .W64 (.reg .r11) (.bin .mul .W64 (.reg .rsi) (.load 0 104
      8)))) && w170.S5.reg .rsp == some (.ptr 0 8) && w170.S5.reg .r11 == some (.lit 0) &&
    w170.S5.reg .r12 == some (.load 1 112 8) && loadSym w170.S5.mem 3 0 8 == .load 2 0 8 &&
    writesWithin w170.S5 [(3, 0, 8)] && w170.S5.regions == [392, 128, 8, 24, 1, 1]) = true := by
  decide +kernel

/-- The skipped lanes, `KECCAK`'s inputs. -/
abbrev skS7 : Sym := .ite (.cmp .eq .W64 (.reg .rcx) (.lit 5)) (.lit 25) (.lit 0)
/-- The counts' end and start, less the skipped lanes. -/
abbrev ceS : Sym := .bin .sub .W64 (.un (.zext .W8) .W32 (.load 4 0 1)) skS7
abbrev csS : Sym := .bin .sub .W64 (.un (.zext .W8) .W32 (.load 5 0 1)) skS7
/-- `row_len - 2`, as `(4 row_len - 8) >> 2`. -/
abbrev rlS : Sym := .bin .shr .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .rbp) (.lit 4)) (.lit 18446744073709551608))
  (.lit 2)
/-- The counts' number, the smaller of `row_len - 2` and `ce - cs`. -/
abbrev cnS : Sym := .ite (.cmp .ult .W64 (.bin .sub .W64 ceS csS) rlS) (.bin .sub .W64 ceS csS) rlS

/-- The exit's counts' number. -/
theorem w170_rbp : (w170.S5.reg .rbp == some cnS) = true := by
  decide +kernel

theorem w208_ok : (
    keeps w208.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w208.S0.reg .rbx == some (.load 1 0 4) && w208.S0.reg .rsp == some (.ptr 0 8) && w208.S0.mem == [] &&
    w208.S0.regions == [392, 4, 8, 8] &&
    keeps w208.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r14, .r15] &&
    w208.S1.reg .rbx == some (.load 2 0 8) && w208.S1.reg .rsp == some (.ptr 0 8) &&
    w208.S1.reg .r11 == some (.bin .add .W64 (.reg .r11) (.lit 1)) && loadSym w208.S1.mem 3 0 8 == .load 2 0 8 &&
    writesWithin w208.S1 [(3, 0, 8)] && w208.S1.regions == [392, 4, 8, 8]) = true := by
  decide +kernel

end

end X86.Pilot.NC10RowLoopWalks
