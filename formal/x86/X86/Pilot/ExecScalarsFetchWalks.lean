module

public import X86.Spec.Kit
public import X86.Code.F.Execute_execute_scalars
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the fetch's walks

Region 0 is the frame from its return slot (`F8`, 1752 bytes, a frame offset `o` at `o + 8`). `wG` (291): `upto =
max(pc + 2, fp)` against the powers' length (frame word 656), to the fetch (301) or `GPow::extend`'s call (back at
301). `wA0` to `wA5` (301), one per tag `t`: the bytecode count (region 1, its `u32` at `ptr + 4 pc`), the
instruction's record (region 3, at `prog.ptr + 40 pc`, the `prog` header region 2 through frame word 24), the row
zeroed, `pc + 1` at 60, the jump through `.LJTI171_0`'s entry `t` (region 4, its label known) to the arm; the two
bounds checks' `ud2` (228) a cut.
-/

namespace X86.Pilot.ExecScalarsFetch

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- The frame with its return slot, RSP at the frame. -/
def SF : SState := init [1752] [(.rsp, .ptr 0 8)]

sym_walk wG := run code jumps [301] 291 SF

/-- `max(pc + 2, fp)`, RBX `pc`, R14 `fp`. -/
def nS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 2)) (.un .trunc .W32 (.reg .r14))))
      (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rbx) (.lit 2)) (.un .trunc .W32 (.reg .r14)))))
    (.bin .add .W64 (.reg .rbx) (.lit 2)) (.un .trunc .W32 (.reg .r14))

/-- No call: `upto` below the length. -/
theorem wG_f0 : (wG.S0.reg .rsp == some (.ptr 0 8) && wG.S0.regions == [1752] && wG.S0.mem.isEmpty &&
    wG.S0.reg .rbp == some (.un .trunc .W32 (.reg .r14)) &&
    ([Reg64.rbx, .r14].all fun q => wG.S0.reg q == some (.reg q))) = true := by
  decide +kernel

theorem wG_w0 : writesWithin wG.S0 [] = true := by decide +kernel

/-- `extend(&g, upto)`'s call. -/
theorem wG_f1 : (wG.S1.reg .rsp == some (.ptr 0 0) && wG.S1.regions == [1752] && writesWithin wG.S1 [(0, 0, 8)] &&
    wG.S1.reg .rdi == some (.ptr 0 648) && wG.S1.reg .rsi == some nS &&
    wG.S1.reg .rbp == some (.un .trunc .W32 (.reg .r14)) &&
    ([Reg64.rbx, .r14].all fun q => wG.S1.reg q == some (.reg q))) = true := by
  decide +kernel

/-- The count's address: frame word 888 plus `4 pc`. -/
def bcS : Sym := .bin .add .W64 (.load 0 896 8) (.bin .mul .W64 (.reg .rbx) (.lit 4))
/-- The record's address: `prog.ptr + 40 pc`. -/
def opS : Sym := .bin .add .W64 (.load 2 8 8)
  (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 4))) (.lit 8))
/-- The jump table's entry at tag `t`. -/
def jS (t : Nat) : Sym := .bin .add .W64
  (.bin .mul .W64 (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg .r10) (.lit t))) (.lit 8)) (.label ".LJTI171_0")

/-- Arm `t`'s label and directive. -/
def armL : Nat → Label
  | 0 => ".LExecute_execute_scalars_49" | 1 => ".LExecute_execute_scalars_49" | 2 => ".LExecute_execute_scalars_71"
  | 3 => ".LExecute_execute_scalars_60" | 4 => ".LExecute_execute_scalars_96" | _ => ".LExecute_execute_scalars_74"
def armD : Nat → Nat
  | 0 => 337 | 1 => 337 | 2 => 517 | 3 => 441 | 4 => 658 | _ => 540

/-- The fetch at tag `t`. -/
def SA (t : Nat) : SState :=
  ((((((init [1752, 4, 24, 40, 8] [(.rsp, .ptr 0 8)]).withAlias bcS 1 0).withAlias (.load 0 32 8) 2 0).withAlias
    opS 3 0).withKnownBytes 3 0 1 (.lit t)).withAlias (jS t) 4 0).withKnownBytes 4 0 8 (.label (armL t))

sym_walk wA0 := run code ((336, 337) :: jumps) [228, 337] 301 (SA 0)
sym_walk wA1 := run code ((336, 337) :: jumps) [228, 337] 301 (SA 1)
sym_walk wA2 := run code ((336, 517) :: jumps) [228, 517] 301 (SA 2)
sym_walk wA3 := run code ((336, 441) :: jumps) [228, 441] 301 (SA 3)
sym_walk wA4 := run code ((336, 658) :: jumps) [228, 658] 301 (SA 4)
sym_walk wA5 := run code ((336, 540) :: jumps) [228, 540] 301 (SA 5)

/-- The arm's leaf: the record's fields in registers, the count bumped, the row zeroed, `pc + 1` at 60. -/
def aLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.regions == [1752, 4, 24, 40, 8] &&
    writesWithin S [(0, 16, 24), (0, 68, 72), (0, 520, 636), (1, 0, 4)] &&
    loadSym S.mem 0 16 8 == .bin .shr .W64 (.load 3 8 8) (.lit 32) &&
    loadSym S.mem 0 68 4 == .bin .add .W32 (.load 0 432 8) (.lit 1) &&
    loadSym S.mem 1 0 4 == .un .trunc .W32 (.bin .add .W64 (.load 1 0 4) (.lit 1)) &&
    S.reg .rax == some (.load 3 4 4) && S.reg .r12 == some (.load 3 8 8) && S.reg .rcx == some (.load 3 16 8) &&
    S.reg .r11 == some (.load 1 0 4) &&
    S.reg .r13 == some (.un (.zext .W8) .W32 (.bin .merge .W8 (.load 0 896 8) (.un .trunc .W8 (.load 3 1 1)))) &&
    ([Reg64.rbx, .rbp, .r14].all fun q => S.reg q == some (.reg q))

/-- The arm's leaf, the fields `KECCAK` reads: RSI, RDI, R8 the `u32`s at 24, 28, 32, R15's and RDX's low bytes bytes 2
and 3; the row's counts zero (frame offsets 512 to 628). -/
def aK (S : SState) : Bool :=
  S.reg .rsi == some (.load 3 24 4) && S.reg .rdi == some (.load 3 28 4) && S.reg .r8 == some (.load 3 32 4) &&
    S.reg .r15 == some (.bin .merge .W8 (.reg .r15) (.un .trunc .W8 (.load 3 2 1))) &&
    S.reg .rdx == some (.bin .merge .W8 (.load 0 32 8) (.un .trunc .W8 (.load 3 3 1))) &&
    (List.range 29).all fun i => loadSym S.mem 0 (520 + 4 * i) 4 == .lit 0

/-- R10's low byte: the tag. -/
def aR10 (S : SState) (t : Nat) : Bool := S.reg .r10 == some (.bin .merge .W8 (.reg .r10) (.lit t))

theorem wA_r10 : aR10 wA0.S2 0 = true ∧ aR10 wA1.S2 1 = true ∧ aR10 wA2.S2 2 = true ∧ aR10 wA3.S2 3 = true ∧
    aR10 wA4.S2 4 = true ∧ aR10 wA5.S2 5 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem wA_k : aK wA0.S2 = true ∧ aK wA1.S2 = true ∧ aK wA2.S2 = true ∧ aK wA3.S2 = true ∧ aK wA4.S2 = true ∧
    aK wA5.S2 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem wA_f : aLeaf wA0.S2 = true ∧ aLeaf wA1.S2 = true ∧ aLeaf wA2.S2 = true ∧ aLeaf wA3.S2 = true ∧
    aLeaf wA4.S2 = true ∧ aLeaf wA5.S2 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end

end X86.Pilot.ExecScalarsFetch
