module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Cfg.Tac2Kit
public import X86.Code.F.Log_below_bcb8c248
public meta import X86.Code.F.Log_below_bcb8c248
public meta import X86.Sym

/-!
# The walks of `GPow::log_below` (`Log_below`)

Cuts at the resolve loop's head (30), the join before `note` (67) and the exit (77). Region 0 is the frame (`F`, 120
bytes): the callees' return slot, `bound` at 8, `x` at 16, `dlog`'s result at 24, the pushes from 64, the return
address at 112. `w0` the entry, to `get` on the index; `w15` back from it (to 77 on a hit, else 30; `self` region 1);
`w30` to `get` on the coarse map; `w35` back from it (to 67, 30, or `dlog`); `w59` back from `dlog` (77 or 67); `w67`
(77, or `note`); `w73` back from `note`; `w77` the exit.
-/

namespace X86.Pilot.LogBelowWalks

open X86.Sym X86.Code.F.Log_below_bcb8c248

@[expose] public section

def cuts : List Nat := [30, 67, 77]

/-- The entry: `self` region 1. -/
def S0 : SState := (init [120, 96] [(.rsp, .ptr 0 112)]).withAlias (.reg .rdi) 1 0
/-- Back from the first `get`: `self` region 1. -/
def S15 : SState := (init [120, 96] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0
def S30 : SState := init [120] [(.rsp, .ptr 0 8)]
/-- Back from `dlog`: R15 its result's slot. -/
def S59 : SState := init [120] [(.rsp, .ptr 0 8), (.r15, .ptr 0 24)]

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w15 := run code jumps cuts 15 S15
sym_walk w30 := run code jumps cuts 30 S30
sym_walk w35 := run code jumps cuts 35 S30
sym_walk w59 := run code jumps cuts 59 S59
sym_walk w67 := run code jumps cuts 67 S30
sym_walk w73 := run code jumps cuts 73 S30
sym_walk w77 := run code jumps cuts 77 S30

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The pushes the entry writes. -/
def entryTbl : List (Nat × Sym) :=
  [(64, .reg .rbx), (72, .reg .r12), (80, .reg .r13), (88, .reg .r14), (96, .reg .r15), (104, .reg .rbp)]

/-- The pops of the exit. -/
def pops : List (Reg64 × Nat) := [(.rbx, 64), (.r12, 72), (.r13, 80), (.r14, 88), (.r15, 96), (.rbp, 104)]

/-- `bound > k` as `SETA` leaves it in EBP. -/
def gtS (k : Sym) : Sym := .bin .merge .W8 (.lit 0) (.ite (.and (.not (.cmp .ult .W64 (.reg .rbx) k))
  (.not (.cmp .eq .W64 (.reg .rbx) k))) (.lit 1) (.lit 0))

/-- `div_by_g` as the binary computes it (RBX the constant). -/
def divS : Sym := .ite (.not (.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.reg .r12)) (.lit 1)) (.lit 0)))
  (.bin .xor .W64 (.bin .shr .W64 (.reg .r12) (.lit 1)) (.reg .rbx)) (.bin .shr .W64 (.reg .r12) (.lit 1))

/-- `log2_ceil(bound)` as the binary computes it. -/
def nbS (b : Sym) : Sym := .ite (.cmp .ult .W64 b (.lit 2)) (.lit 0)
  (.bin .sub .W32 (.lit 64) (.un .lzcnt .W64 (.bin .add .W64 b (.lit 18446744073709551615))))

theorem w0_ok : (w0.S0.reg .rdi == some (.load 1 32 8) && w0.S0.reg .rsi == some (.load 1 40 8) &&
    w0.S0.reg .rdx == some (.reg .rsi) && w0.S0.reg .rsp == some (.ptr 0 0) && w0.S0.reg .rbx == some (.reg .rdx) &&
    w0.S0.reg .r12 == some (.reg .rsi) && w0.S0.reg .r14 == some (.reg .rdi) &&
    keeps w0.S0 [.rbp, .r13, .r15] && loadSym w0.S0.mem 0 0 8 == .retAddr &&
    X86.Cfg.symsAt w0.S0 0 120 entryTbl && writesWithin w0.S0 [(0, 0, 112)] && w0.S0.regions == [120, 96]) = true := by
  decide +kernel

theorem w15_ok : (w15.S0.reg .rbx == some (.lit 9223372036854775821) && w15.S0.reg .rbp == some (.load 1 72 8) &&
    w15.S0.reg .r13 == some (.load 1 64 8) && w15.S0.reg .r15 == some (.lit 0) &&
    w15.S0.reg .rsp == some (.ptr 0 8) && keeps w15.S0 [.r12, .r14] && loadSym w15.S0.mem 0 8 8 == .reg .rbx &&
    loadSym w15.S0.mem 0 16 8 == .reg .r12 && writesWithin w15.S0 [(0, 8, 24)] && w15.S0.regions == [120, 96] &&
    w15.S1.reg .rbp == some (gtS (.un .trunc .W32 (.reg .rdx))) &&
    w15.S1.reg .r15 == some (.un .trunc .W32 (.reg .rdx)) && w15.S1.reg .rsp == some (.ptr 0 8) &&
    keeps w15.S1 [.r12, .r13, .r14] && w15.S1.mem == [] && w15.S1.regions == [120, 96]) = true := by
  decide +kernel

theorem w30_ok : (w30.S0.reg .rdi == some (.reg .r13) && w30.S0.reg .rsi == some (.reg .rbp) &&
    w30.S0.reg .rdx == some (.reg .r12) && w30.S0.reg .rsp == some (.ptr 0 0) && csOk w30.S0 &&
    loadSym w30.S0.mem 0 0 8 == .retAddr && writesWithin w30.S0 [(0, 0, 8)] && w30.S0.regions == [120]) = true := by
  decide +kernel

theorem w35_ok : (w35.S0.reg .rbx == some (.load 0 8 8) &&
    w35.S0.reg .r15 == some (.bin .add .W64 (.un .trunc .W32 (.reg .rdx)) (.reg .r15)) &&
    w35.S0.reg .rsp == some (.ptr 0 8) && keeps w35.S0 [.r14] && w35.S0.mem == [] && w35.S0.regions == [120] &&
    w35.S1.reg .r12 == some divS && w35.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    w35.S1.reg .rsp == some (.ptr 0 8) && keeps w35.S1 [.rbx, .rbp, .r13, .r14] && w35.S1.mem == [] &&
    w35.S1.regions == [120] &&
    w35.S2.reg .rdi == some (.ptr 0 24) && w35.S2.reg .rsi == some (.reg .r14) &&
    w35.S2.reg .rdx == some (.load 0 16 8) && w35.S2.reg .rcx == some (nbS (.load 0 8 8)) &&
    w35.S2.reg .rbx == some (.load 0 8 8) && w35.S2.reg .rbp == some (.lit 0) &&
    w35.S2.reg .r15 == some (.ptr 0 24) && w35.S2.reg .rsp == some (.ptr 0 0) && keeps w35.S2 [.r14] &&
    loadSym w35.S2.mem 0 0 8 == .retAddr && writesWithin w35.S2 [(0, 0, 8)] && w35.S2.regions == [120]) = true := by
  decide +kernel

theorem w59_ok : (w59.S0.reg .rsp == some (.ptr 0 8) && keeps w59.S0 [.rbx, .rbp, .r14] && w59.S0.mem == [] &&
    w59.S0.regions == [120] &&
    w59.S1.reg .r15 == some (.load 0 40 8) && w59.S1.reg .rsp == some (.ptr 0 8) &&
    keeps w59.S1 [.rbx, .rbp, .r14] && w59.S1.mem == [] && w59.S1.regions == [120]) = true := by
  decide +kernel

theorem w67_ok : (w67.S0.reg .rbp == some (.lit 0) && w67.S0.reg .rsp == some (.ptr 0 8) &&
    keeps w67.S0 [.rbx, .r14, .r15] && w67.S0.mem == [] && w67.S0.regions == [120] &&
    w67.S1.reg .rdi == some (.reg .r14) && w67.S1.reg .rsi == some (.reg .r15) &&
    w67.S1.reg .rsp == some (.ptr 0 0) && keeps w67.S1 [.rbx, .r14, .r15] &&
    loadSym w67.S1.mem 0 0 8 == .retAddr && writesWithin w67.S1 [(0, 0, 8)] && w67.S1.regions == [120]) = true := by
  decide +kernel

theorem w73_ok : (w73.S0.reg .rbp == some (.lit 1) && w73.S0.reg .rsp == some (.ptr 0 8) &&
    keeps w73.S0 [.r15] && w73.S0.mem == [] && w73.S0.regions == [120]) = true := by
  decide +kernel

theorem w77_ok : (w77.S0.reg .rax == some (.un .trunc .W32 (.reg .rbp)) &&
    w77.S0.reg .rdx == some (.un .trunc .W32 (.reg .r15)) && w77.S0.reg .rsp == some (.ptr 0 120) &&
    X86.popsOk w77.S0 0 pops && w77.S0.mem == [] && w77.S0.regions == [120]) = true := by
  decide +kernel

end

end X86.Pilot.LogBelowWalks
