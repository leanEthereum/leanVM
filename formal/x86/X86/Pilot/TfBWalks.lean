module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Transform_block
public import X86.Pilot.NC35FinDiv
public meta import X86.Code.F.Transform_block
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

open X86.Sym X86.Code.F.Transform_block X86.Pilot.NC35FinDiv

@[expose] public section

/-- `commit_words`' closure, the only `done` this instance is called with. -/
def clL : Label := "_RNCNvNtCs0YqWd25m9hN_10stable_pcs4whir12commit_words0B5_"
def ticL : Label := "_RNvMNtCs0YqWd25m9hN_10stable_pcs3nttNtB2_14AdditiveNttF6418transform_in_cache"
def lyL : Label := "_RNvMNtCs0YqWd25m9hN_10stable_pcs3nttNtB2_14AdditiveNttF646layers"
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def selfL : Label :=
  "_RINvMNtCs0YqWd25m9hN_10stable_pcs3nttNtB3_14AdditiveNttF6415transform_blockAhj20_EB5_"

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

end

end X86.Pilot.TfB
