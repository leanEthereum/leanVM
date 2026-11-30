module

public import X86.Pilot.LayoutOfFinWalks
public meta import X86.Pilot.LayoutOfFinWalks
public import X86.Spec.CallFrame

/-!
# `cpu::layout::layout_of`: the walks from `stack_offsets` to the return

Back from `stack_offsets` to `__rust_alloc` (`f407`), back from it to the placements' loop (`f426`), a column of the
loop (`f438`: regions 1 its kappa entry at `RBP + R14 - 8`, 2 its placement at `RAX + R14 - 8`; `f443`, a committed
column, region 3 its offset at RSI), the three `free`s (`f463`, `f473`, `f478`), the shape, the result and the return
(`f483`: region 1 the result at frame word 224, region 2 `rows` at frame word 128).
-/

namespace X86.Pilot.LayoutOfFinWalks

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

def S438 : SState := (((init [960, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rbp) (.reg .r14)) 1 8).withAlias (.bin .add .W64 (.reg .rax) (.reg .r14)) 2 8
def S443 : SState := ((((init [960, 16, 16, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rbp) (.reg .r14)) 1 8).withAlias (.bin .add .W64 (.reg .rax) (.reg .r14)) 2 8).withAlias
  (.reg .rsi) 3 0
def S483 : SState := (((init [960, 208, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.load 0 240 8) 1 0).withAlias (.load 0 144 8) 2 0

sym_walk f407 := run code jumps fc 407 SF
sym_walk f426 := run code jumps fc 426 SF
sym_walk f438 := run code jumps fc 438 S438
sym_walk f443 := run code jumps fc 443 S443
sym_walk f463 := run code jumps fc 463 SF
sym_walk f473 := run code jumps fc 473 SF
sym_walk f478 := run code jumps fc 478 SF
sym_walk f483 := run code jumps fc 483 S483

theorem f407_ok : (kps f407.S1 [.rbp, .r12] && f407.S1.reg .rbx == some (.load 0 536 8) &&
    f407.S1.reg .rsi == some (.lit 8) && f407.S1.reg .rdi == some (.bin .sub .W64 (.reg .r15) (.reg .rbp)) &&
    f407.S1.reg .rsp == some (.ptr 0 8) && f407.S1.reg .r10 == some (.load 0 520 8) &&
    f407.S1.reg .r13 == some (.load 0 528 8) && f407.S1.reg .r14 == some (.lit 8) &&
    f407.S1.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .rbp)) && loadSym f407.S1.mem 0 8 8 == .retAddr &&
    loadSym f407.S1.mem 0 40 8 == .load 0 544 8 && loadSym f407.S1.mem 0 88 8 == .load 0 520 8 &&
    writesWithin f407.S1 [(0, 8, 16), (0, 40, 48), (0, 88, 96)] && f407.S1.regions == [960]) = true := by
  decide +kernel

theorem f426_ok : (kps f426.S1 [.rax, .rbp, .r12, .r13, .r14] && f426.S1.reg .rbx == some (.load 0 40 8) &&
    f426.S1.reg .rcx == some (.lit 0) &&
    f426.S1.reg .rdx == some (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rbx) (.lit 8))) &&
    f426.S1.reg .rsi == some (.reg .r13) && f426.S1.reg .rsp == some (.ptr 0 16) &&
    f426.S1.reg .r10 == some (.load 0 88 8) && f426.S1.reg .r15 == some (.bin .shr .W64 (.reg .r15) (.lit 4)) &&
    loadSym f426.S1.mem 0 520 8 == .bin .shr .W64 (.reg .r15) (.lit 4) &&
    loadSym f426.S1.mem 0 528 8 == .reg .rax && loadSym f426.S1.mem 0 536 8 == .lit 0 &&
    writesWithin f426.S1 [(0, 520, 544)] && f426.S1.regions == [960]) = true := by
  decide +kernel

theorem f438_ok : (kps f438.S0 [.rax, .rbx, .rdx, .rsi, .rbp, .r10, .r12, .r13, .r15] &&
    f438.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    f438.S0.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) && f438.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym f438.S0.mem 2 0 8 == .lit 18446744073709551615 && loadSym f438.S0.mem 2 8 8 == .lit 0 &&
    writesWithin f438.S0 [(2, 0, 16)] && f438.S0.regions == [960, 16, 16] &&
    kps f438.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r10, .r12, .r13, .r14, .r15] &&
    f438.S1.reg .rsp == some (.ptr 0 16) && f438.S1.mem == [] && f438.S1.regions == [960, 16, 16]) = true := by
  decide +kernel

theorem f443_ok : (kps f443.S0 [.rax, .rbx, .rdx, .rbp, .r10, .r12, .r13, .r15] &&
    f443.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    f443.S0.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) &&
    f443.S0.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) && f443.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym f443.S0.mem 2 0 8 == .load 1 8 8 && loadSym f443.S0.mem 2 8 8 == .load 3 0 8 &&
    writesWithin f443.S0 [(2, 0, 16)] && f443.S0.regions == [960, 16, 16, 8]) = true := by
  decide +kernel

theorem f463_ok : (kps f463.S1 [.rbx, .rcx, .rbp, .r10, .r12, .r13, .r14, .r15] &&
    f463.S1.reg .rdi == some (.reg .r13) && f463.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym f463.S1.mem 0 8 8 == .retAddr && loadSym f463.S1.mem 0 256 8 == .load 0 520 8 &&
    loadSym f463.S1.mem 0 264 8 == .load 0 528 8 && loadSym f463.S1.mem 0 272 8 == .reg .rcx &&
    writesWithin f463.S1 [(0, 8, 16), (0, 256, 280)] && f463.S1.regions == [960]) = true := by
  decide +kernel

theorem f473_ok : (kps f473.S1 [.rbx, .rcx, .rbp, .r10, .r12, .r13, .r14, .r15] &&
    f473.S1.reg .rdi == some (.reg .r12) && f473.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym f473.S1.mem 0 8 8 == .retAddr && writesWithin f473.S1 [(0, 8, 16)] && f473.S1.regions == [960]) =
    true := by
  decide +kernel

theorem f478_ok : (kps f478.S1 [.rbx, .rcx, .rbp, .r10, .r12, .r13, .r14, .r15] &&
    f478.S1.reg .rdi == some (.reg .rbp) && f478.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym f478.S1.mem 0 8 8 == .retAddr && writesWithin f478.S1 [(0, 8, 16)] && f478.S1.regions == [960]) =
    true := by
  decide +kernel

/-! ## The shape's symbols -/

/-- `mu = max(rbx, 16)` as the walk computes it. -/
def muS : Sym := .ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 17))) (.reg .rbx) (.lit 16)
/-- `mu + 58` truncated to 32 bits: the shift count. -/
def shS : Sym := .un .trunc .W32 (.ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 17)))
  (.bin .add .W64 (.reg .rbx) (.lit 58)) (.bin .add .W64 (.lit 16) (.lit 58)))
/-- `placed >> (mu - 6)`. -/
def qS : Sym := .bin .shr .W64 (.load 0 32 8) shS
/-- `placed`'s low `mu - 6` bits nonzero, as a byte. -/
def rS : Sym := .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64
  (.bin .bzhi .W64 (.load 0 32 8) (.bin .and .W32 shS (.lit 63))) (.lit 0))) (.lit 1) (.lit 0))
/-- `n_lanes`: `q + r`, at least 1. -/
def lanesS : Sym := .bin .add .W64 (.bin .add .W64 rS qS)
  (.ite (.cmp .ult .W64 (.bin .add .W64 qS rS) (.lit 1)) (.lit 1) (.lit 0))

/-- The result's words: frame offsets (region 0) copied to the result (region 1), `rows`' words (region 2). -/
def outW : List (Nat × Sym) :=
  [(0, .load 0 288 8), (8, .load 0 296 8), (16, .load 0 304 8), (24, .load 0 312 8), (32, .load 0 320 8),
    (40, .load 0 328 8), (48, .load 0 336 8), (56, .load 0 344 8), (64, .load 0 352 8), (72, .load 0 256 8),
    (80, .load 0 264 8), (88, .load 0 272 8), (96, muS), (104, lanesS), (112, .load 0 472 8), (120, .load 0 480 8),
    (128, .load 0 488 8), (136, .load 0 496 8), (144, .load 0 504 8), (152, .load 0 512 8), (160, .load 2 0 8),
    (168, .load 2 8 8), (176, .load 2 16 8), (184, .load 2 24 8), (192, .load 2 32 8), (200, .load 2 40 8)]

theorem f483_ok : (X86.popsOk f483.S0 0
    [(.rbx, 904), (.r12, 912), (.r13, 920), (.r14, 928), (.r15, 936), (.rbp, 944)] &&
    f483.S0.reg .rsp == some (.ptr 0 960) &&
    outW.all (fun p => loadSym f483.S0.mem 1 p.1 8 == p.2) &&
    writesWithin f483.S0 [(1, 0, 208)] && f483.S0.regions == [960, 208, 48]) = true := by
  decide +kernel

theorem f483_taus : ((List.range 6).all fun t => loadSym f483.S0.mem 1 (112 + 8 * t) 8 == .load 0 (472 + 8 * t) 8) =
    true := by
  decide +kernel

theorem f483_rows : ((List.range 6).all fun t => loadSym f483.S0.mem 1 (160 + 8 * t) 8 == .load 2 (8 * t) 8) =
    true := by
  decide +kernel

end

end X86.Pilot.LayoutOfFinWalks
