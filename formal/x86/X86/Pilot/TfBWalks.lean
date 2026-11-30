module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Transform_block_d4d1c2fa
public import X86.Pilot.NC35FinDiv
public import X86.Cfg.Tac2Kit
public meta import X86.Code.F.Transform_block_d4d1c2fa
public meta import X86.Sym
public meta import X86.Pilot.NC35FinDiv

/-!
# `AdditiveNttF64::transform_block::<[u8; 32]>`, the walks

Region 0 is the stack: 216 bytes from 176 below the entry's RSP (the recursive call's arguments and return address
at 0..40, this frame at 40..128, the pushes at 128..176, the return address at 176, the caller's four stack
arguments `layer`, `index`, `done`'s data and vtable at 184..216). The cuts are the three divisions (21, 65, 113)
and the two loop heads (89, the slices' loop; 135, the recursive calls' loop). The tail jump to `done` reads the
vtable's `call` entry, region 1 at the vtable, its word at 40 the closure's label (`withKnownBytes`).
-/

namespace X86.Pilot.TfB

open X86.Sym X86.Code.F.Transform_block_d4d1c2fa X86.Pilot.NC35FinDiv X86.Cfg

@[expose] public section

/-- `commit_words`' closure, the only `done` this instance is called with. -/
def clL : Label := "_RNCNvNtCs7AEUeLLfiuW_10stable_pcs4whir12commit_words0B5_"
def ticL : Label := "_RNvMNtCs7AEUeLLfiuW_10stable_pcs3nttNtB2_14AdditiveNttF6418transform_in_cache"
def lyL : Label := "_RNvMNtCs7AEUeLLfiuW_10stable_pcs3nttNtB2_14AdditiveNttF646layers"
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def selfL : Label :=
  "_RINvMNtCs7AEUeLLfiuW_10stable_pcs3nttNtB3_14AdditiveNttF6415transform_blockAhj20_EB5_"

def cuts : List Nat := [21, 65, 89, 113, 135]

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S0 : SState := init [216] [(.rsp, .ptr 0 176)]
def SF : SState := init [216] [(.rsp, .ptr 0 40)]
/-- After `transform_in_cache`: the vtable, region 1, its `call` entry the closure. -/
def S33 : SState := (init [216, 48] [(.rsp, .ptr 0 40)] [] [] [(.load 0 104 8, 1, 0)]).withKnownBytes 1 40 8
  (.label clL)
/-- The slices' loop head: the slice written this turn, region 1 at R10 - 8. -/
def S89 : SState := init [216, 16] [(.rsp, .ptr 0 40)] [] [] [(.reg .r10, 1, 8)]
def S150 : SState := init [216] [(.rsp, .ptr 0 8)]
/-- The operand of the division at 113. -/
def d8 : RegOrMem .W64 := .mem (AddrExpr.mk (some (RegOrRip.reg .rsp)) none (ConstExpr.int64 8))
/-- The binary's `ilog2 rows` before the `cmov`. -/
def lzS : Sym := .bin .xor .W32 (.un .lzcnt .W64 (.bin .udiv .W64 (.reg .rdx) (.reg .r9))) (.lit 63)
/-- `g`. -/
def gS : Sym := .ite (.cmp .ult .W32 lzS (.lit 3)) lzS (.lit 3)
/-- `rows >> g`, the divisor at 113. -/
def rgS : Sym := .bin .shr .W64 (.load 0 48 8) (.load 0 88 8)
/-- The recursive calls' count. -/
def cntS : Sym := .ite (.cmp .ult .W64 (.load 0 96 8) (.bin .udiv .W64 (.load 0 72 8) rgS)) (.load 0 96 8)
  (.bin .udiv .W64 (.load 0 72 8) rgS)

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w22 := run code jumps cuts 22 ((divState .W64 .r15 (leafState (run code jumps cuts 0 S0) 1 S0)).getD S0)
sym_walk w33 := run code jumps cuts 33 S33
sym_walk w66 := run code jumps cuts 66 ((divState .W64 .r12 SF).getD SF)
sym_walk w72 := run code jumps cuts 72 SF
sym_walk w89 := run code jumps cuts 89 S89
sym_walk w104 := run code jumps cuts 104 SF
sym_walk w106 := run code jumps cuts 106 SF
sym_walk w114 := run code jumps cuts 114
  ((divStateRM .W64 d8 (leafState (run code jumps cuts 106 SF) 1 SF)).getD SF)
sym_walk w135 := run code jumps cuts 135 SF
sym_walk w150 := run code jumps cuts 150 S150

/-! ## Path A's facts -/

theorem w0_d : (divState .W64 .r15 w0.S1).isSome = true := by decide +kernel
theorem w0_l1 : leafState (run code jumps cuts 0 S0) 1 S0 = w0.S1 := by rw [w0]; rfl
theorem w0_ok : (w0.S1.reg .rdx == some (.lit 0) && w0.S1.reg .r15 == some (.reg .r9)) = true := by decide +kernel

/-- The call to `transform_in_cache`. -/
theorem w22_c : (w22.S2.reg .rsi == some (.reg .rsi) && w22.S2.reg .rdx == some (.reg .rdx) &&
    w22.S2.reg .rdi == some (.reg .rdi) && w22.S2.reg .rcx == some (.reg .r9) &&
    w22.S2.reg .r8 == some (.load 0 184 8) && w22.S2.reg .r9 == some (.load 0 192 8) &&
    w22.S2.reg .rsp == some (.ptr 0 32) &&
    w22.S2.reg .rbx == some (.reg .rcx) && w22.S2.reg .rbp == some (.reg .r8) &&
    w22.S2.reg .r12 == some (.load 0 200 8) && w22.S2.reg .r13 == some (.reg .rdx) &&
    w22.S2.reg .r14 == some (.reg .rsi) && w22.S2.reg .r15 == some (.reg .r9) &&
    loadSym w22.S2.mem 0 104 8 == .load 0 208 8 && loadSym w22.S2.mem 0 128 8 == .reg .rbx &&
    loadSym w22.S2.mem 0 136 8 == .reg .r12 && loadSym w22.S2.mem 0 144 8 == .reg .r13 &&
    loadSym w22.S2.mem 0 152 8 == .reg .r14 && loadSym w22.S2.mem 0 160 8 == .reg .r15 &&
    loadSym w22.S2.mem 0 168 8 == .reg .rbp && loadSym w22.S2.mem 0 176 8 == .load 0 176 8 &&
    writesWithin w22.S2 [(0, 32, 40), (0, 104, 112), (0, 128, 176)] && w22.S2.regions == [216]) = true := by
  decide +kernel

/-- The tail jump into `done`. -/
theorem w33_c : (w33.S0.reg .rdi == some (.reg .r12) && w33.S0.reg .rsi == some (.reg .r14) &&
    w33.S0.reg .rdx == some (.reg .r13) && w33.S0.reg .rcx == some (.reg .rbx) &&
    w33.S0.reg .r8 == some (.reg .rbp) && w33.S0.reg .rsp == some (.ptr 0 176) &&
    popsOk w33.S0 0 [(.rbx, 128), (.r12, 136), (.r13, 144), (.r14, 152), (.r15, 160), (.rbp, 168)] &&
    w33.S0.mem == []) = true := by
  decide +kernel

/-! ## Path B's facts -/

/-- At 65. -/
theorem w22_1 : (w22.S1.reg .rax == some (.reg .rdx) && w22.S1.reg .rbx == some (.reg .rcx) &&
    w22.S1.reg .rdx == some (.lit 0) && w22.S1.reg .rdi == some (.reg .rdi) && w22.S1.reg .rsp == some (.ptr 0 40) &&
    w22.S1.reg .r12 == some (.bin .shr .W64 (.reg .rdx) gS) && w22.S1.reg .r13 == some (.reg .rdx) &&
    w22.S1.reg .r14 == some (.reg .rsi) && w22.S1.reg .r15 == some (.reg .r9) &&
    symsAt w22.S1 0 216 [(48, .bin .udiv .W64 (.reg .rdx) (.reg .r9)), (56, .load 0 192 8), (64, .load 0 184 8),
      (72, .reg .r8), (80, .reg .rdi), (88, gS), (104, .load 0 208 8), (120, .load 0 200 8), (128, .reg .rbx),
      (136, .reg .r12), (144, .reg .r13), (152, .reg .r14), (160, .reg .r15), (168, .reg .rbp),
      (176, .load 0 176 8), (184, .load 0 184 8), (192, .load 0 192 8), (200, .load 0 200 8), (208, .load 0 208 8)] &&
    writesWithin w22.S1 [(0, 48, 176)] && w22.S1.regions == [216]) = true := by
  decide +kernel

theorem w66_d : (divState .W64 .r12 SF).isSome = true := by decide +kernel

/-- The call to `__rust_alloc`. -/
theorem w66_c : (w66.S0.reg .rdi == some (.bin .shl .W64 (.bin .udiv .W64 (.reg .rax) (.reg .r12)) (.lit 4)) &&
    w66.S0.reg .rsi == some (.lit 8) && w66.S0.reg .rsp == some (.ptr 0 32) &&
    w66.S0.reg .rbp == some (.bin .umod .W64 (.reg .rax) (.reg .r12)) && keeps w66.S0 [.rbx, .r12, .r13, .r14, .r15] &&
    symsAt w66.S0 0 216 [(96, .bin .udiv .W64 (.reg .rax) (.reg .r12))] &&
    writesWithin w66.S0 [(0, 32, 40), (0, 96, 104)] && w66.S0.regions == [216]) = true := by
  decide +kernel

/-- To the slices' loop. -/
theorem w72_1 : (keeps w72.S1 [.rax, .rbx, .r12, .r14, .r15] && w72.S1.reg .rcx == some (.load 0 64 8) &&
    w72.S1.reg .rdx == some (.lit 0) && w72.S1.reg .rdi == some (.load 0 80 8) &&
    w72.S1.reg .rsp == some (.ptr 0 40) && w72.S1.reg .r8 == some (.load 0 56 8) &&
    w72.S1.reg .r9 == some (.bin .mul .W64 (.reg .r12) (.lit 8)) &&
    w72.S1.reg .r10 == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    w72.S1.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.reg .rbp)) &&
    symsAt w72.S1 0 216 [(112, .reg .r14)] && writesWithin w72.S1 [(0, 112, 120)] &&
    w72.S1.regions == [216]) = true := by
  decide +kernel

/-- A slice, and the next. -/
theorem w89_0 : (keeps w89.S0 [.rax, .rbx, .rcx, .rdi, .r8, .r9, .r12, .r15] &&
    w89.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w89.S0.reg .rsp == some (.ptr 0 40) &&
    w89.S0.reg .r10 == some (.bin .add .W64 (.lit 16) (.reg .r10)) &&
    w89.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.reg .r12)) &&
    w89.S0.reg .r14 == some (.bin .add .W64 (.reg .r9) (.reg .r14)) &&
    symsAt w89.S0 1 16 [(0, .reg .r14), (8, .reg .r12)] && writesWithin w89.S0 [(1, 0, 16)] &&
    w89.S0.regions == [216, 16]) = true := by
  decide +kernel

/-- The last slice, and the call to `layers`. -/
theorem w89_1 : (keeps w89.S1 [.rbx, .rcx, .rdi, .r8, .r12, .r15] &&
    w89.S1.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && w89.S1.reg .rsp == some (.ptr 0 32) &&
    w89.S1.reg .rsi == some (.reg .rax) && w89.S1.reg .rbp == some (.reg .r12) &&
    w89.S1.reg .r13 == some (.reg .rax) && w89.S1.reg .r14 == some (.reg .rbx) &&
    symsAt w89.S1 1 16 [(0, .reg .r14), (8, .reg .r12)] && writesWithin w89.S1 [(0, 32, 40), (1, 0, 16)] &&
    w89.S1.regions == [216, 16]) = true := by
  decide +kernel

/-- The call to `free`. -/
theorem w104_c : (w104.S0.reg .rdi == some (.reg .r13) && w104.S0.reg .rsp == some (.ptr 0 32) &&
    keeps w104.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && writesWithin w104.S0 [(0, 32, 40)] &&
    w104.S0.regions == [216]) = true := by
  decide +kernel

theorem w106_l1 : leafState (run code jumps cuts 106 SF) 1 SF = w106.S1 := by rw [w106]; rfl
theorem w106_d : (divStateRM .W64 d8 w106.S1).isSome = true := by decide +kernel

/-- To the division at 113. -/
theorem w106_1 : (w106.S1.readRM d8 == some rgS && w106.S1.reg .rdx == some (.lit 0) &&
    w106.S1.reg .rax == some (.load 0 72 8) && w106.S1.reg .rcx == some (.load 0 88 8) &&
    w106.S1.reg .rsp == some (.ptr 0 40) && keeps w106.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15]) = true := by
  decide +kernel

/-- To the recursive calls' loop. -/
theorem w114_1 : (keeps w114.S1 [.rbp, .r14, .r15] && w114.S1.reg .rax == some cntS &&
    w114.S1.reg .rbx == some (.load 0 80 8) && w114.S1.reg .rsp == some (.ptr 0 40) &&
    w114.S1.reg .r10 == some (.bin .add .W64 (.load 0 88 8) (.load 0 64 8)) && w114.S1.reg .r11 == some (.lit 0) &&
    w114.S1.reg .r12 == some (.reg .r15) && w114.S1.reg .r13 == some (.load 0 112 8) &&
    symsAt w114.S1 0 216 [(48, rgS), (56, .bin .shl .W64 rgS (.lit 5)),
      (64, .bin .shl .W64 (.load 0 56 8) (.load 0 88 8)), (72, .reg .rbp),
      (88, .bin .mul .W64 (.reg .rbp) (.lit 8)), (96, cntS)] &&
    writesWithin w114.S1 [(0, 48, 104)] && w114.S1.regions == [216]) = true := by
  decide +kernel

/-- The recursive call. -/
theorem w135_c : (keeps w135.S0 [.rbx, .r12, .r13, .r14] && w135.S0.reg .rdi == some (.reg .rbx) &&
    w135.S0.reg .rsi == some (.reg .r13) && w135.S0.reg .rdx == some (.load 0 72 8) &&
    w135.S0.reg .rcx == some (.reg .r14) && w135.S0.reg .r8 == some (.load 0 48 8) &&
    w135.S0.reg .r9 == some (.reg .r12) && w135.S0.reg .rbp == some (.reg .r10) &&
    w135.S0.reg .rsp == some (.ptr 0 0) && w135.S0.reg .r15 == some (.bin .add .W64 (.reg .r11) (.lit 1)) &&
    symsAt w135.S0 0 216 [(8, .reg .r10), (16, .bin .or .W64 (.reg .r11) (.load 0 64 8)), (24, .load 0 120 8),
      (32, .load 0 104 8)] && writesWithin w135.S0 [(0, 0, 40)] && w135.S0.regions == [216]) = true := by
  decide +kernel

/-- The next chunk, or the return. -/
theorem w150_c : (keeps w150.S0 [.rbx, .r12] && w150.S0.reg .rsp == some (.ptr 0 40) &&
    w150.S0.reg .r10 == some (.reg .rbp) && w150.S0.reg .r11 == some (.reg .r15) &&
    w150.S0.reg .r13 == some (.bin .add .W64 (.load 0 88 8) (.reg .r13)) &&
    w150.S0.reg .r14 == some (.bin .add .W64 (.load 0 56 8) (.reg .r14)) && w150.S0.mem == [] &&
    w150.S1.reg .rsp == some (.ptr 0 184) &&
    popsOk w150.S1 0 [(.rbx, 128), (.r12, 136), (.r13, 144), (.r14, 152), (.r15, 160), (.rbp, 168)] &&
    w150.S1.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.TfB
