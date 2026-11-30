module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_table_blocks_c7ee1e7c
public meta import X86.Code.F.Layout_table_blocks_c7ee1e7c
public meta import X86.Sym

/-!
# The walks of `cpu::layout::table_blocks`

Region 0 is the frame, 232 bytes from `G` (216 below the entry RSP): the callees' return slot at 8, the locals from 16,
the pushes from 168, the return address at 216, the stack argument (`&flushes`) at 224. Cuts: the outer loop's head
(27), the inner loop's head (53), the merge before the push (77), the push's store (85, also `grow_one`'s return).
Walks: the entry (`w0`), the outer head (`w27`: the empty flush to 77, or the call to `__rust_alloc`), back from it
(`w42`), the inner head (`w53`, the call to `coord_at`), back from it (`w59`), the merge (`w77`: the call to
`grow_one` or the store), the store (`w85`: the next flush, the return or the tail call to `free`).
-/

namespace X86.Pilot.TableBlocksWalks

open X86 X86.Sym X86.Code.F.Layout_table_blocks_c7ee1e7c

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def cuts : List Nat := [27, 53, 77, 85]
def anonL : Label := ".Lanon.d6ef6121ece7"
/-- `out`'s header, through the frame. -/
def outH : Sym := .load 0 96 8
/-- The pushed block's slot. -/
def slotS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rbx)
  (.bin .mul .W64 (.reg .rbx) (.lit 4))) (.lit 4))
/-- `GLOBAL_COLUMN_BASES[t]`. -/
def tabS : Sym := .bin .add .W64 (.bin .mul .W64 (.load 0 32 8) (.lit 8)) (.label anonL)
/-- The padding's slot `j`. -/
def padS : Sym := .bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.reg .r15) (.lit 8))
/-- The end of the flushes, `ptr + 24 len`. -/
def endS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.load 1 16 8)
  (.bin .mul .W64 (.load 1 16 8) (.lit 2))) (.lit 8))

def S0 : SState := ((init [232, 24] [(.rsp, .ptr 0 216)]).withAlign 0 4).withAlias (.load 0 224 8) 1 0
def S27 : SState := (((init [232, 24, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 0).withAlias
  outH 2 0
def S42 : SState := ((init [232, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias tabS 1 0
def S53 : SState := (init [232] [(.rsp, .ptr 0 16)]).withAlign 0 4
def S59 : SState := ((init [232, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias padS 1 0
def S77 : SState := ((init [232, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias outH 1 0
def S85 : SState := (((init [232, 24, 80] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0).withAlias
  slotS 2 0

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w27 := run code jumps cuts 27 S27
sym_walk w42 := run code jumps cuts 42 S42
sym_walk w53 := run code jumps cuts 53 S53
sym_walk w59 := run code jumps cuts 59 S59
sym_walk w77 := run code jumps cuts 77 S77
sym_walk w85 := run code jumps cuts 85 S85

/-- The pushes. -/
def pops : List (Reg64 × Nat) :=
  [(.rbx, 168), (.r12, 176), (.r13, 184), (.r14, 192), (.r15, 200), (.rbp, 208)]

/-- The entry's frame words, in every walk to the loop. -/
def entW (S : SState) : Bool :=
  loadSym S.mem 0 16 8 == .load 1 8 8 && loadSym S.mem 0 24 8 == endS && loadSym S.mem 0 72 8 == .load 1 0 8 &&
    loadSym S.mem 0 32 8 == .reg .rsi && loadSym S.mem 0 104 8 == .reg .rdx &&
    loadSym S.mem 0 112 8 == .reg .rcx && loadSym S.mem 0 168 8 == .reg .rbx &&
    loadSym S.mem 0 176 8 == .reg .r12 && loadSym S.mem 0 184 8 == .reg .r13 &&
    loadSym S.mem 0 192 8 == .reg .r14 && loadSym S.mem 0 200 8 == .reg .r15 &&
    loadSym S.mem 0 208 8 == .reg .rbp

theorem w0_ok : (entW w0.S0 && w0.S0.reg .rsp == some (.ptr 0 224) && csOk w0.S0 &&
    writesWithin w0.S0 [(0, 16, 40), (0, 72, 80), (0, 104, 120), (0, 168, 216)] && w0.S0.regions == [232, 24] &&
    entW w0.S1 && w0.S1.reg .rsp == some (.ptr 0 216) && csOk w0.S1 && w0.S1.reg .rdi == some (.load 1 8 8) &&
    writesWithin w0.S1 [(0, 16, 40), (0, 72, 80), (0, 104, 120), (0, 168, 216)] && w0.S1.regions == [232, 24] &&
    entW w0.S3 && keeps w0.S3 [.rdi, .rsi, .rdx, .r8, .r9] && w0.S3.reg .rax == some (.load 1 8 8) &&
    w0.S3.reg .rbp == some (.reg .r8) && w0.S3.reg .rsp == some (.ptr 0 16) &&
    loadSym w0.S3.mem 0 96 8 == .reg .rdi && loadSym w0.S3.mem 0 80 8 == .reg .r8 &&
    loadSym w0.S3.mem 0 88 8 == .reg .r9 &&
    writesWithin w0.S3 [(0, 16, 40), (0, 72, 120), (0, 168, 216)] && w0.S3.regions == [232, 24]) = true := by
  decide +kernel

theorem w27_ok : (keeps w27.S3 [.rbp] && w27.S3.reg .rax == some (.lit 8) && w27.S3.reg .rbx == some (.load 1 8 8) &&
    w27.S3.reg .r12 == some (.load 1 16 8) && w27.S3.reg .r15 == some (.lit 0) && w27.S3.reg .rsp == some (.ptr 0 16) &&
    loadSym w27.S3.mem 0 144 8 == .lit 0 && loadSym w27.S3.mem 0 64 8 == .lit 0 &&
    loadSym w27.S3.mem 0 56 8 == .lit 8 && loadSym w27.S3.mem 0 48 8 == .lit 0 &&
    loadSym w27.S3.mem 0 120 8 == .load 1 8 8 && loadSym w27.S3.mem 0 136 8 == .bin .add .W64 (.reg .rax) (.lit 24) &&
    loadSym w27.S3.mem 0 128 8 == .load 1 0 8 && writesWithin w27.S3 [(0, 48, 72), (0, 120, 152)] &&
    w27.S3.regions == [232, 24, 24] &&
    keeps w27.S4 [.rbp] && w27.S4.reg .rbx == some (.load 1 8 8) && w27.S4.reg .r14 == some (.load 1 16 8) &&
    w27.S4.reg .rdi == some (.bin .mul .W64 (.load 1 16 8) (.lit 8)) && w27.S4.reg .rsi == some (.lit 8) &&
    w27.S4.reg .rsp == some (.ptr 0 8) && loadSym w27.S4.mem 0 8 8 == .retAddr &&
    loadSym w27.S4.mem 0 120 8 == .load 1 8 8 && loadSym w27.S4.mem 0 136 8 == .bin .add .W64 (.reg .rax) (.lit 24) &&
    loadSym w27.S4.mem 0 128 8 == .load 1 0 8 && writesWithin w27.S4 [(0, 8, 16), (0, 120, 144)] &&
    w27.S4.regions == [232, 24, 24]) = true := by
  decide +kernel

theorem w42_ok : (keeps w42.S1 [.rbx, .rbp, .r14] && w42.S1.reg .rax == some (.load 0 32 8) &&
    w42.S1.reg .r12 == some (.load 0 88 8) && w42.S1.reg .r13 == some (.load 1 0 8) &&
    w42.S1.reg .r15 == some (.lit 0) && w42.S1.reg .rsp == some (.ptr 0 16) &&
    loadSym w42.S1.mem 0 64 8 == .lit 0 && loadSym w42.S1.mem 0 56 8 == .reg .rax &&
    loadSym w42.S1.mem 0 48 8 == .reg .r14 && loadSym w42.S1.mem 0 40 8 == .reg .rax &&
    writesWithin w42.S1 [(0, 40, 72)] && w42.S1.regions == [232, 8]) = true := by
  decide +kernel

theorem w53_ok : (keeps w53.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w53.S0.reg .rdi == some (.reg .rbx) &&
    w53.S0.reg .rsi == some (.reg .rbp) && w53.S0.reg .rdx == some (.reg .r12) &&
    w53.S0.reg .rcx == some (.reg .r13) && w53.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w53.S0.mem 0 8 8 == .retAddr && writesWithin w53.S0 [(0, 8, 16)] && w53.S0.regions == [232]) = true := by
  decide +kernel

theorem w59_ok : (keeps w59.S0 [.rbp, .r12, .r13, .r14] &&
    w59.S0.reg .rbx == some (.bin .add .W64 (.lit 32) (.reg .rbx)) &&
    w59.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && w59.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w59.S0.mem 1 0 8 == .reg .rax && writesWithin w59.S0 [(1, 0, 8)] && w59.S0.regions == [232, 8] &&
    keeps w59.S1 [.rbp, .r13, .r14] && w59.S1.reg .rax == some (.load 0 56 8) &&
    w59.S1.reg .r12 == some (.reg .r14) && w59.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    w59.S1.reg .rsp == some (.ptr 0 16) && loadSym w59.S1.mem 1 0 8 == .reg .rax &&
    loadSym w59.S1.mem 0 144 8 == .load 0 48 8 && writesWithin w59.S1 [(1, 0, 8), (0, 144, 152)] &&
    w59.S1.regions == [232, 8]) = true := by
  decide +kernel

theorem w77_ok : (keeps w77.S0 [.rbp, .r12, .r15] && w77.S0.reg .rbx == some (.load 1 16 8) &&
    w77.S0.reg .r14 == some (.load 0 96 8) && w77.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w77.S0.mem 0 160 8 == .reg .r15 && loadSym w77.S0.mem 0 152 8 == .reg .rax &&
    writesWithin w77.S0 [(0, 152, 168)] && w77.S0.regions == [232, 24] &&
    keeps w77.S1 [.rbp, .r12, .r15] && w77.S1.reg .rbx == some (.load 1 16 8) &&
    w77.S1.reg .r14 == some (.load 0 96 8) && w77.S1.reg .rdi == some (.load 0 96 8) &&
    w77.S1.reg .rsp == some (.ptr 0 8) && loadSym w77.S1.mem 0 8 8 == .retAddr &&
    loadSym w77.S1.mem 0 160 8 == .reg .r15 && loadSym w77.S1.mem 0 152 8 == .reg .rax &&
    writesWithin w77.S1 [(0, 8, 16), (0, 152, 168)] && w77.S1.regions == [232, 24]) = true := by
  decide +kernel

/-- The pushed block's words and the length, in each of `w85`'s leaves. -/
def pushW (S : SState) : Bool :=
  loadSym S.mem 1 16 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym S.mem 2 72 8 == .load 0 112 8 &&
    loadSym S.mem 2 64 8 == .load 0 104 8 && loadSym S.mem 2 56 8 == .load 0 160 8 &&
    loadSym S.mem 2 48 8 == .load 0 152 8 && loadSym S.mem 2 40 8 == .load 0 144 8 &&
    loadSym S.mem 2 32 8 == .reg .r12 && loadSym S.mem 2 24 8 == .load 0 120 8 &&
    loadSym S.mem 2 16 8 == .load 0 128 8 && loadSym S.mem 2 8 8 == .load 0 32 8 &&
    loadSym S.mem 2 0 8 == .lit 1 && writesWithin S [(1, 16, 24), (2, 0, 80)] && S.regions == [232, 24, 80]

theorem w85_ok : (pushW w85.S0 && keeps w85.S0 [.rbp] && w85.S0.reg .rax == some (.load 0 136 8) &&
    w85.S0.reg .rsp == some (.ptr 0 16) &&
    pushW w85.S1 && w85.S1.reg .rsp == some (.ptr 0 224) && popsOk w85.S1 0 pops &&
    pushW w85.S2 && w85.S2.reg .rsp == some (.ptr 0 216) && popsOk w85.S2 0 pops &&
    w85.S2.reg .rdi == some (.load 0 16 8)) = true := by
  decide +kernel

end

end X86.Pilot.TableBlocksWalks
