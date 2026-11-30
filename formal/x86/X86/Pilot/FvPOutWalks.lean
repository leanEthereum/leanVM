module

public import X86.Spec.Kit
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the walks of its tail

From the encodings' return (1547) to the error's code (1102) or the epilogue (1104), one walk per call site: region 0
the stack from 16 below the frame to the return address's end (19680 bytes), RSP at 16 at each start. `wA` from
1547 (the claims' vector at RBX, the proof's at R12): the checks, to the first error drop (1566) or the writes (1621);
`wB` from 1621 (region 1 the output's first word): the claims' length written, to the first `memcpy`. Each walk after
a call ends at the next call, or at the cut after a skipped `free`.
-/

namespace X86.Pilot.FvPOutWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove

@[expose] public section

/-- A start: RSP at 16. -/
def S0 : SState := init [19680] [(.rsp, .ptr 0 16)]

/-- At 1547: RBX the claims' vector, R12 the proof's. -/
def SA : SState := init [19680] [(.rsp, .ptr 0 16), (.rbx, .ptr 0 6400), (.r12, .ptr 0 472)]

/-- At 1621: region 1 the output's first word (its pointer at 256). -/
def SB : SState := (init [19680, 4] [(.rsp, .ptr 0 16)]).withAlias (.load 0 272 8) 1 0

sym_walk wA := run code jumps [1566, 1621] 1547 SA
sym_walk wB := run code jumps [] 1621 SB
sym_walk w1566 := run code jumps [1571] 1566 S0
sym_walk w1571 := run code jumps [1576] 1571 S0
sym_walk w1576 := run code jumps [] 1576 S0
sym_walk w1579 := run code jumps [] 1579 S0
sym_walk w1581 := run code jumps [] 1581 S0
sym_walk w1616 := run code jumps [1254] 1616 S0
sym_walk w1620 := run code jumps [1254] 1620 S0
sym_walk w1254 := run code jumps [] 1254 S0
sym_walk w1258 := run code jumps [1102] 1258 S0
sym_walk w1631 := run code jumps [] 1631 S0
sym_walk w1635 := run code jumps [1639] 1635 S0
sym_walk w1639 := run code jumps [1644] 1639 S0
sym_walk w1644 := run code jumps [] 1644 S0
sym_walk w1647 := run code jumps [] 1647 S0
sym_walk w1649 := run code jumps [] 1649 S0
sym_walk w1652 := run code jumps [1656] 1652 S0
sym_walk w1656 := run code jumps [] 1656 S0
sym_walk w1659 := run code jumps [1104] 1659 S0

/-! ## The leaves' facts -/

/-- The callee-saved registers kept. -/
def csK (S : SState) : Bool := [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r => S.reg r == some (.reg r)

theorem f1566 : (w1566.S0.reg .rsp == some (.ptr 0 16) && w1566.S0.mem == [] && csK w1566.S0 &&
    w1566.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1566.S1 [(0, 8, 16)] && csK w1566.S1 &&
    w1566.S1.reg .rdi == some (.reg .r14)) = true := by decide +kernel
theorem f1571 : (w1571.S0.reg .rsp == some (.ptr 0 16) && w1571.S0.mem == [] && csK w1571.S0 &&
    w1571.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1571.S1 [(0, 8, 16)] && csK w1571.S1 &&
    w1571.S1.reg .rdi == some (.load 0 6408 8)) = true := by decide +kernel
theorem f1576 : (w1576.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1576.S0 [(0, 8, 16)] && csK w1576.S0 &&
    w1576.S0.reg .rdi == some (.ptr 0 1936)) = true := by decide +kernel
theorem f1579 : (w1579.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1579.S0 [(0, 8, 16)] && csK w1579.S0 &&
    w1579.S0.reg .rdi == some (.ptr 0 11808)) = true := by decide +kernel
theorem f1581 : (w1581.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1581.S0 [(0, 8, 16)] &&
    w1581.S0.reg .rdi == some (.load 0 40 8) && w1581.S0.reg .rsi == some (.load 0 56 8) &&
    w1581.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 3)) &&
    ([Reg64.rbp, .r12, .r13, .r14, .r15].all fun r => w1581.S0.reg r == some (.reg r))) = true := by decide +kernel
theorem f1616 : (w1616.S0.reg .rsp == some (.ptr 0 16) && w1616.S0.mem == [] && csK w1616.S0 &&
    w1616.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1616.S1 [(0, 8, 16)] && csK w1616.S1 &&
    w1616.S1.reg .rdi == some (.load 0 40 8)) = true := by decide +kernel
theorem f1620 : (w1620.S0.reg .rsp == some (.ptr 0 16) && w1620.S0.mem == [] && csK w1620.S0) = true := by
  decide +kernel
theorem f1254 : (w1254.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1254.S0 [(0, 8, 16)] && csK w1254.S0 &&
    w1254.S0.reg .rdi == some (.ptr 0 6168)) = true := by decide +kernel
theorem f1258 : (w1258.S0.reg .rsp == some (.ptr 0 16) && w1258.S0.mem == [] && csK w1258.S0 &&
    w1258.S0.reg .rax == some (.un (.zext .W8) .W32 (.reg .rbx))) = true := by decide +kernel
theorem f1631 : (w1631.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1631.S0 [(0, 8, 16)] && csK w1631.S0 &&
    w1631.S0.reg .rdi == some (.reg .r12) && w1631.S0.reg .rsi == some (.reg .r14) &&
    w1631.S0.reg .rdx == some (.reg .r15)) = true := by decide +kernel
theorem f1635 : (w1635.S0.reg .rsp == some (.ptr 0 16) && w1635.S0.mem == [] && csK w1635.S0 &&
    w1635.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1635.S1 [(0, 8, 16)] && csK w1635.S1 &&
    w1635.S1.reg .rdi == some (.reg .r14)) = true := by decide +kernel
theorem f1639 : (w1639.S0.reg .rsp == some (.ptr 0 16) && w1639.S0.mem == [] && csK w1639.S0 &&
    w1639.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1639.S1 [(0, 8, 16)] && csK w1639.S1 &&
    w1639.S1.reg .rdi == some (.load 0 48 8)) = true := by decide +kernel
theorem f1644 : (w1644.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1644.S0 [(0, 8, 16)] && csK w1644.S0 &&
    w1644.S0.reg .rdi == some (.ptr 0 1936)) = true := by decide +kernel
theorem f1647 : (w1647.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1647.S0 [(0, 8, 16)] && csK w1647.S0 &&
    w1647.S0.reg .rdi == some (.ptr 0 11808)) = true := by decide +kernel
theorem f1649 : (w1649.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1649.S0 [(0, 8, 16)] && csK w1649.S0 &&
    w1649.S0.reg .rdi == some (.load 0 40 8) && w1649.S0.reg .rsi == some (.load 0 56 8)) = true := by
  decide +kernel
theorem f1652 : (w1652.S0.reg .rsp == some (.ptr 0 16) && w1652.S0.mem == [] && csK w1652.S0 &&
    w1652.S1.reg .rsp == some (.ptr 0 8) && writesWithin w1652.S1 [(0, 8, 16)] && csK w1652.S1 &&
    w1652.S1.reg .rdi == some (.load 0 40 8)) = true := by decide +kernel
theorem f1656 : (w1656.S0.reg .rsp == some (.ptr 0 8) && writesWithin w1656.S0 [(0, 8, 16)] && csK w1656.S0 &&
    w1656.S0.reg .rdi == some (.ptr 0 6168)) = true := by decide +kernel
theorem f1659 : (w1659.S0.reg .rsp == some (.ptr 0 16) && w1659.S0.mem == [] && csK w1659.S0) = true := by
  decide +kernel

/-- The checks' sum: `4 + claims + proof`. -/
def totS : Sym := .bin .add .W64 (.lit 4) (.bin .add .W64 (.load 0 6416 8) (.load 0 488 8))

theorem fA : (wA.S0.reg .rsp == some (.ptr 0 16) && wA.S0.mem == [] && wA.S0.reg .rbp == some (.reg .rbp) &&
    wA.S0.reg .r13 == some (.load 0 472 8) && wA.S0.reg .r14 == some (.load 0 480 8) &&
    wA.S2.reg .rsp == some (.ptr 0 16) && wA.S2.mem == [] && wA.S2.reg .rbp == some (.reg .rbp) &&
    wA.S2.reg .rbx == some totS && wA.S2.reg .rdx == some (.load 0 6416 8) &&
    wA.S2.reg .r13 == some (.load 0 472 8) && wA.S2.reg .r14 == some (.load 0 480 8) &&
    wA.S2.reg .r15 == some (.load 0 488 8)) = true := by
  decide +kernel

theorem fB : (wB.S0.regions == [19680, 4] && wB.S0.reg .rsp == some (.ptr 0 8) &&
    writesWithin wB.S0 [(0, 8, 16), (0, 48, 56), (1, 0, 4)] &&
    ([Reg64.rbx, .rbp, .r13, .r14, .r15].all fun r => wB.S0.reg r == some (.reg r)) &&
    wB.S0.reg .rdi == some (.bin .add .W64 (.lit 4) (.load 0 272 8)) &&
    wB.S0.reg .rsi == some (.load 0 6408 8) && wB.S0.reg .rdx == some (.reg .rdx) &&
    wB.S0.reg .r12 == some (.bin .add .W64 (.lit 4) (.bin .add .W64 (.load 0 272 8) (.reg .rdx))) &&
    loadSym wB.S0.mem 0 48 8 == .load 0 6408 8 &&
    ((List.range 4).all fun i => findWrite 1 (0 + i) wB.S0.mem ==
      some (.un .trunc .W32 (.bin .shr .W64 (.reg .rax) (.lit 32)), i))) = true := by decide +kernel

/-- The checks' conditions: the sum above the output's capacity, at most 3, the claims' length a `u32`. -/
def gtS : SBool := .and (.not (.cmp .ult .W64 totS (.load 0 280 8))) (.not (.cmp .eq .W64 totS (.load 0 280 8)))
def le3S : SBool := .or (.cmp .ult .W64 totS (.lit 3)) (.cmp .eq .W64 totS (.lit 3))
def u32X : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 (.load 0 6416 8) (.lit 32))
    (.bin .shr .W64 (.load 0 6416 8) (.lit 32))) (.lit 0)) (.bin .shl .W64 (.load 0 6416 8) (.lit 32)) (.lit 769)
def u32S : SBool := .cmp .eq .W8 (.bin .and .W8 u32X u32X) (.lit 0)

theorem fA2 : (wA.S2.reg .rax == some u32X) = true := by decide +kernel

theorem cA : (run code jumps [1566, 1621] 1547 SA).map (List.map Leaf.conds) = some [[(gtS, true)],
    [(le3S, true), (gtS, false)], [(u32S, true), (le3S, false), (gtS, false)],
    [(u32S, false), (le3S, false), (gtS, false)]] := by
  rw [wA]; rfl

end

end X86.Pilot.FvPOutWalks
