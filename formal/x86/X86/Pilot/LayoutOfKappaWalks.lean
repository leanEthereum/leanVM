module

public import X86.Spec.Kit
public import X86.Code.F.Layout_layout_of
public meta import X86.Code.F.Layout_layout_of
public meta import X86.Sym

/-!
# `cpu::layout::layout_of`: the walks of `col_kappas` (block 42 to block 56)

To `col_kappa_sources` (`k306`), to `__rust_alloc` (`k318`), to the map's head (`k327`), a column's head
(`k333`, a `None` entry; `k333b`, a source known below 8), past the loop to `free` (`k352`). Region 0 is the
frame from 16 below RSP (960 bytes, to the return address's end), so frame offset `o` is region offset `o + 16`.
In the loop region 1 is the source entry (24 bytes, RCX 16 into it), region 2 the kappa entry (RAX 8 into it).
-/

namespace X86.Pilot.LayoutOfKappaWalks

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

/-- The cuts: past each call, the loop's head, past the bound, past the loop, `.LLayout_layout_of_6` (empty sources),
the end. -/
def kc : List Nat := [318, 327, 333, 339, 352, 353, 362]

/-- The frame. -/
def SF : SState := (init [960] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- The frame, RBX the sources' `Vec` (frame 144). -/
def SB : SState := (init [960] [(.rsp, .ptr 0 16), (.rbx, .ptr 0 160)]).withAlign 0 4
/-- The loop: the source entry and the kappa entry. -/
def SL : SState := (((init [960, 24, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rcx) 1 16).withAlias
  (.reg .rax) 2 8

sym_walk k306 := run code jumps kc 306 SF
sym_walk k318 := run code jumps kc 318 SB
sym_walk k327 := run code jumps kc 327 SF
sym_walk k333 := run code jumps kc 333 SL
/-- The cuts of a column whose source is known below 8: past the bound in one walk. -/
def kcb : List Nat := [318, 327, 333, 352, 353, 362]
/-- The loop, the source below 8. -/
def SLb : SState := SL.withBound (.load 1 8 8) 8
sym_walk k333b := run code jumps kcb 333 SLb
sym_walk k352 := run code jumps kc 352 SF

/-- The registers a state leaves as they were. -/
def kps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem k306_ok : (kps k306.S0 [.rbp, .r12, .r13, .r14, .r15] && k306.S0.reg .rbx == some (.ptr 0 160) &&
    k306.S0.reg .rdi == some (.ptr 0 160) && k306.S0.reg .rsi == some (.load 0 88 8) &&
    k306.S0.reg .rsp == some (.ptr 0 8) && loadSym k306.S0.mem 0 8 8 == .retAddr &&
    loadSym k306.S0.mem 0 520 8 == .lit 0 && loadSym k306.S0.mem 0 528 8 == .load 0 248 8 &&
    ((List.range 6).all fun t => loadSym k306.S0.mem 0 (536 + 8 * t) 8 == .load 0 (472 + 8 * t) 8) &&
    writesWithin k306.S0 [(0, 8, 16), (0, 520, 584)] && k306.S0.regions == [960]) = true := by decide +kernel

theorem k318_ok : (kps k318.S1 [.rbp, .r12, .r13] && k318.S1.reg .rbx == some (.load 0 176 8) &&
    k318.S1.reg .rdi == some (.bin .shl .W64 (.load 0 176 8) (.lit 4)) && k318.S1.reg .rsi == some (.lit 8) &&
    k318.S1.reg .r14 == some (.bin .shl .W64 (.load 0 176 8) (.lit 4)) &&
    k318.S1.reg .r15 == some (.load 0 168 8) && k318.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym k318.S1.mem 0 8 8 == .retAddr && writesWithin k318.S1 [(0, 8, 16)] &&
    k318.S1.regions == [960]) = true := by decide +kernel

theorem k327_ok : (kps k327.S1 [.rbx, .r12, .r13, .r14, .r15] &&
    k327.S1.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    k327.S1.reg .rcx == some (.bin .add .W64 (.reg .r15) (.lit 16)) && k327.S1.reg .rdx == some (.reg .rbx) &&
    k327.S1.reg .rbp == some (.reg .rax) && k327.S1.reg .rsp == some (.ptr 0 16) && k327.S1.mem == [] &&
    k327.S1.regions == [960]) = true := by decide +kernel

theorem k333_ok : (kps k333.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    k333.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    k333.S0.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) &&
    k333.S0.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) && k333.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym k333.S0.mem 2 0 8 == .lit 0 && writesWithin k333.S0 [(2, 0, 16)] && k333.S0.regions == [960, 24, 16] &&
    kps k333.S1 [.rax, .rbx, .rcx, .rdx, .rbp, .r12, .r13, .r14, .r15] &&
    k333.S1.reg .rsi == some (.load 1 8 8) && k333.S1.reg .rsp == some (.ptr 0 16) && k333.S1.mem == [] &&
    k333.S1.regions == [960, 24, 16]) = true := by decide +kernel

/-- The kappa: the adjustment plus `values[source]`. -/
def kv : Sym := .bin .add .W64 (.load 1 16 8) (.loadx 0 520 (.bin .mul .W64 (.load 1 8 8) (.lit 8)) 8)

theorem k333b_ok : (kps k333b.S2 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    k333b.S2.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    k333b.S2.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) &&
    k333b.S2.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) && k333b.S2.reg .rsp == some (.ptr 0 16) &&
    loadSym k333b.S2.mem 2 0 8 == .lit 1 && loadSym k333b.S2.mem 2 8 8 == kv &&
    writesWithin k333b.S2 [(2, 0, 16)] && k333b.S2.regions == [960, 24, 16]) = true := by decide +kernel

theorem k352_ok : (kps k352.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && k352.S1.reg .rdi == some (.reg .r15) &&
    k352.S1.reg .rsp == some (.ptr 0 8) && loadSym k352.S1.mem 0 8 8 == .retAddr &&
    loadSym k352.S1.mem 0 80 8 == .reg .rbx && writesWithin k352.S1 [(0, 8, 16), (0, 80, 88)] &&
    k352.S1.regions == [960]) = true := by decide +kernel

end

end X86.Pilot.LayoutOfKappaWalks
