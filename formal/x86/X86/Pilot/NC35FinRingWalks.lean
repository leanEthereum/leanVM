module

public import X86.Spec.Kit
public import X86.Code.F.New_call_35
public meta import X86.Code.F.New_call_35
public meta import X86.Sym
public import X86.Pilot.NC35BodyWalks
public meta import X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the rings' walks

`finish`'s rings loop (724 to 834), cut at its heads (724, 735, 775, 782, 818) and inside the transposition's inner
loop at its indexed `OR` (790), walked from the cuts and from the calls' returns (733, 740, 760, 771, 809). Region 0 is
the frame from 32 below RSP (5920 bytes), so RSP-relative `n` is region offset `n + 32`. The reductions' stores at
`3744 + r12` are a family over `r12 = 128 j` (`w740`, `j_ok`); the transposition's `OR` at slot `r9 < 128`
(`withBound`); the row's store at `r12 + 2 rax` a region of its own (`W818`).
-/

namespace X86.Pilot.NC35FinRingWalks

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks

@[expose] public section

/-- `Acc8::reduce`. -/
def redL : Label := "_RNvMs0_NtNtNtCskB3gjX9qNab_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

def fc : List Nat := [600, 633, 649, 702, 724, 735, 775, 782, 790, 818, 835, 852, 865]

/-- The reductions' copy for sum `j`: R12 `128 j`. -/
def W740 (j : Nat) : SState := (init [5920] [(.rsp, .ptr 0 32), (.r12, .lit (128 * j))]).withAlign 0 5
/-- The ring `b` (region 1) at `rings + 88 b`. -/
def W760 : SState := ((init [5920, 88] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.load 0 160 8) (.reg .r14)) 1 0
def W775 : SState := SF.withBound (.reg .rcx) 1024
def W790 : SState := SF.withBound (.reg .r9) 128
/-- The row's element (region 1) at `r12 + 2 rax`. -/
def W818 : SState := (((init [5920, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withBound (.reg .rax) 1025).withAlias
  (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rax) (.lit 2))) 1 0

sym_walk w724 := run code jumps fc 724 SF
sym_walk w733 := run code jumps fc 733 SF
sym_walk w735 := run code jumps fc 735 SF
sym_walk w760 := run code jumps fc 760 W760
sym_walk w771 := run code jumps fc 771 SF
sym_walk w775 := run code jumps fc 775 W775
sym_walk w809 := run code jumps fc 809 SF
sym_walk w818 := run code jumps fc 818 W818

def w740 (j : Nat) : Option (List Leaf) := run code jumps fc 740 (W740 j)

theorem w724_ok : (w724.S0.reg .rdi == some (.ptr 0 1728) && w724.S0.reg .rsi == some (.bin .add .W64 (.lit 1056)
    (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rax) (.lit 3136)))) && w724.S0.reg .rdx == some (.lit 2048) &&
    w724.S0.reg .rsp == some (.ptr 0 24) && w724.S0.reg .r14 == some (.ptr 0 1728) && kps w724.S0 [.rbp, .r13, .r15] &&
    loadSym w724.S0.mem 0 128 8 == .reg .rax && writesWithin w724.S0 [(0, 24, 32), (0, 128, 136)] &&
    w724.S0.regions == [5920]) = true := by
  decide +kernel

theorem w733_ok : (w733.S0.reg .rsi == some (.reg .r14) && w733.S0.reg .r12 == some (.lit 0) &&
    w733.S0.reg .rsp == some (.ptr 0 32) && kps w733.S0 [.rbp, .r13, .r15] && writesWithin w733.S0 []) = true := by
  decide +kernel

theorem w735_ok : (w735.S0.reg .rdi == some (.reg .r13) && w735.S0.reg .rsp == some (.ptr 0 24) &&
    kps w735.S0 [.rsi, .rbp, .r12, .r13, .r15] && w735.S0.reg .r14 == some (.bin .add .W64 (.reg .rsi) (.lit 256)) &&
    writesWithin w735.S0 [(0, 24, 32)] && w735.S0.regions == [5920]) = true := by
  decide +kernel

/-- Sum `j`'s reduced elements copied to `3744 + 128 j`. -/
def cpOk (j : Nat) (S : SState) : Bool :=
  (List.range 16).all fun i => loadSym S.mem 0 (3776 + 128 * j + 8 * i) 8 == .load 0 (4800 + 8 * i) 8

/-- Sum `j < 7`: back at 735; sum 7: the slices copied to 4768 by `memcpy`. -/
def jOk (j : Nat) : Bool :=
  match w740 j with
  | some [lf] =>
    cpOk j lf.S && lf.S.regions == [5920] && kps lf.S [.rbp, .r15] &&
    if j < 7 then
      lf.stop == .at 735 && lf.S.reg .rsi == some (.reg .r14) && lf.S.reg .r12 == some (.lit (128 * j + 128)) &&
        lf.S.reg .rsp == some (.ptr 0 32) && kps lf.S [.r13, .r14] &&
        writesWithin lf.S [(0, 3776 + 128 * j, 3904 + 128 * j)]
    else
      lf.stop == .call "memcpy" 760 && lf.S.reg .rbx == some (.load 0 128 8) && lf.S.reg .rdx == some (.lit 1024) &&
        lf.S.reg .rsi == some (.ptr 0 3776) && lf.S.reg .rdi == some (.reg .r13) &&
        lf.S.reg .rsp == some (.ptr 0 24) && lf.S.reg .r13 == some (.ptr 0 3776) &&
        lf.S.reg .r14 == some (.bin .mul .W64 (.load 0 128 8) (.lit 88)) &&
        writesWithin lf.S [(0, 24, 32), (0, 4672, 4800)]
  | _ => false

theorem j_ok : ∀ j < 8, jOk j = true := by decide +kernel

theorem w760_ok : (w760.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w760.S1.reg .rdx == some (.lit 1024) && w760.S1.reg .rsi == some (.lit 0) && w760.S1.reg .rdi == some (.reg .r13) &&
    w760.S1.reg .rsp == some (.ptr 0 24) && w760.S1.reg .r12 == some (.load 1 80 8) &&
    w760.S1.reg .r14 == some (.load 0 256 8) && kps w760.S1 [.rbp, .r13, .r15] &&
    loadSym w760.S1.mem 0 128 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    writesWithin w760.S1 [(0, 24, 32), (0, 128, 136)] && w760.S1.regions == [5920, 88]) = true := by
  decide +kernel

theorem w771_ok : (w771.S0.reg .rax == some (.lit 0) && w771.S0.reg .rcx == some (.lit 0) &&
    w771.S0.reg .rsp == some (.ptr 0 32) && w771.S0.reg .r10 == some (.lit 1) &&
    w771.S0.reg .r13 == some (.ptr 0 4800) &&
    kps w771.S0 [.rbp, .r12, .r14, .r15] && writesWithin w771.S0 []) = true := by
  decide +kernel

theorem w775_ok : (w775.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w775.S0.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) && w775.S0.reg .rsp == some (.ptr 0 32) &&
    kps w775.S0 [.rbp, .r10, .r12, .r13, .r14, .r15] && writesWithin w775.S0 [] &&
    w775.S1.reg .rdx == some (.lit 1024) && w775.S1.reg .rsi == some (.ptr 0 3776) &&
    w775.S1.reg .rdi == some (.ptr 0 1760) && w775.S1.reg .rsp == some (.ptr 0 24) &&
    kps w775.S1 [.rbp, .r12, .r13, .r14, .r15] && writesWithin w775.S1 [(0, 24, 32)] &&
    w775.S1.regions == [5920] &&
    w775.S2.reg .rdx == some (.loadx 0 4800 (.reg .rcx) 8) && w775.S2.reg .rsi == some (.loadx 0 4808 (.reg .rcx) 8) &&
    w775.S2.reg .rdi == some (.bin .shl .W64 (.reg .r10) (.reg .rax)) && w775.S2.reg .rsp == some (.ptr 0 32) &&
    kps w775.S2 [.rax, .rcx, .rbp, .r10, .r12, .r13, .r14, .r15] && writesWithin w775.S2 []) = true := by
  decide +kernel

theorem w809_ok : (w809.S0.reg .rax == some (.load 0 128 8) && w809.S0.reg .rcx == some (.load 0 64 8) &&
    w809.S0.reg .rdi == some (.load 0 56 8) && w809.S0.reg .rsp == some (.ptr 0 32) &&
    kps w809.S0 [.rbp, .r13, .r15] && writesWithin w809.S0 [(0, 2784, 2800)] && w809.S0.regions == [5920] &&
    w809.S1.reg .rax == some (.lit 0) && w809.S1.reg .rsi == some (.load 0 288 8) &&
    w809.S1.reg .r12 == some (.bin .add .W64 (.load 0 448 8) (.bin .shl .W64 (.reg .r12) (.lit 4))) &&
    w809.S1.reg .rsp == some (.ptr 0 32) && kps w809.S1 [.rbp, .r13, .r15] &&
    writesWithin w809.S1 [(0, 2784, 2800)] && w809.S1.regions == [5920]) = true := by
  decide +kernel

theorem w818_ok : (w818.S0.reg .rax == some (.load 0 128 8) && w818.S0.reg .rcx == some (.load 0 64 8) &&
    w818.S0.reg .rdi == some (.load 0 56 8) && w818.S0.reg .rsp == some (.ptr 0 32) &&
    kps w818.S0 [.rbp, .r13, .r15] && writesWithin w818.S0 [] &&
    w818.S1.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) && w818.S1.reg .rsp == some (.ptr 0 32) &&
    kps w818.S1 [.rsi, .rbp, .r12, .r13, .r15] && loadSym w818.S1.mem 1 0 8 == .loadx 0 1760 (.reg .rax) 8 &&
    loadSym w818.S1.mem 1 8 8 == .lit 0 && writesWithin w818.S1 [(1, 0, 16)] && w818.S1.regions == [5920, 16] &&
    w818.S2.reg .rax == some (.load 0 128 8) && w818.S2.reg .rcx == some (.load 0 64 8) &&
    w818.S2.reg .rdi == some (.load 0 56 8) && w818.S2.reg .rsp == some (.ptr 0 32) &&
    kps w818.S2 [.rbp, .r13, .r15] && loadSym w818.S2.mem 1 0 8 == .loadx 0 1760 (.reg .rax) 8 &&
    loadSym w818.S2.mem 1 8 8 == .lit 0 && writesWithin w818.S2 [(1, 0, 16)] &&
    w818.S2.regions == [5920, 16]) = true := by
  decide +kernel

sym_walk w782 := run code jumps fc 782 SF
sym_walk w790 := run code jumps fc 790 W790

/-- The lowest set bit's index (`TZCNT`, `CMOVNE`). -/
def idxS : Sym := .ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)))
  (.un .trunc .W32 (.un .tzcnt .W64 (.reg .rdx))) (.bin .add .W32 (.lit 64) (.un .tzcnt .W64 (.reg .rsi)))
def m1S : Sym := .lit 18446744073709551615
/-- The lowest set bit cleared, with the borrow into the high word. -/
def loS : Sym := .bin .and .W64 (.reg .rdx) (.bin .add .W64 m1S (.reg .rdx))
def hiS : Sym := .bin .and .W64 (.reg .rsi) (.bin .add .W64 (.bin .add .W64 m1S (.reg .rsi))
  (.ite (.cmp .addC .W64 m1S (.reg .rdx)) (.lit 1) (.lit 0)))

/-- The table's 128 words after the indexed `OR` at slot R9. -/
def orOk (S : SState) : Bool :=
  (List.range 128).all fun k => loadSym S.mem 0 (3776 + 8 * k) 8 == .ite (.cmp .eq .W64 (.reg .r9) (.lit k))
    (.bin .or .W64 (.loadx 0 3776 (.bin .mul .W64 (.reg .r9) (.lit 8)) 8) (.reg .rdi)) (.load 0 (3776 + 8 * k) 8)

theorem w782_ok : (w782.S0.reg .r9 == some idxS && w782.S0.reg .rsp == some (.ptr 0 32) &&
    kps w782.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15] && writesWithin w782.S0 []) =
    true := by
  decide +kernel

theorem w790_ok : (w790.S0.reg .rdx == some loS && w790.S0.reg .rsi == some hiS &&
    w790.S0.reg .rsp == some (.ptr 0 32) && kps w790.S0 [.rax, .rcx, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15] &&
    orOk w790.S0 && writesWithin w790.S0 [(0, 3776, 4800)] && w790.S0.regions == [5920] &&
    w790.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w790.S1.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) && w790.S1.reg .rsp == some (.ptr 0 32) &&
    kps w790.S1 [.rdi, .rbp, .r10, .r12, .r13, .r14, .r15] && orOk w790.S1 &&
    writesWithin w790.S1 [(0, 3776, 4800)] && w790.S1.regions == [5920] &&
    w790.S2.reg .rdx == some (.lit 1024) && w790.S2.reg .rsi == some (.ptr 0 3776) &&
    w790.S2.reg .rdi == some (.ptr 0 1760) && w790.S2.reg .rsp == some (.ptr 0 24) &&
    kps w790.S2 [.rbp, .r12, .r13, .r14, .r15] && orOk w790.S2 && writesWithin w790.S2 [(0, 24, 32), (0, 3776, 4800)] &&
    w790.S2.regions == [5920]) = true := by
  decide +kernel

end

end X86.Pilot.NC35FinRingWalks
