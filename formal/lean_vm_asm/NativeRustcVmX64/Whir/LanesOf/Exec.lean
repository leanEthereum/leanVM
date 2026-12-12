module

public import NativeRustcVmX64.Whir.Common
public import NativeRustcVmX64.Field.Frame
public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Code.Vm.LanesOf
public meta import NativeRustcVmX64.Code.Vm.LanesOf
public meta import NativeRustcVmX64.Whir.Common
public meta import NativeRustcVmX64.Field.Frame
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `lanes_of`'s blocks, run by the symbolic executor (x86-64)

A leaf without pushes: region 0 is the return address (`Transcript.frameEnv m0 _ 0`), RSP at it
throughout. From the entry (`entryS`) the blocks before a loop run in the entry's environment: a
later level `b0`, `b1` (no pair `b13`), `b2`, then one pair (`b3`, on to `b12`) or the pairs' loop
(`b9`); level `0` `b0`, `b4` (no lane `b14`), `b5`. Each loop turn runs in its own environment,
the return address and the bytes it reads and writes:
- `headA` (`b6`, `b7`): region 1 the row's word `len - 1 - i` at RSI + RDI, region 2 lane `i` at
  RCX;
- `headB` (`b10`): region 1 the row's pairs `2j`, `2j + 1` at RSI + R9 - 24, region 2 their lanes
  at RCX + R9 - 24;
- `tailS` (`b12`, `b13`): region 1 the row's pair `e` at RSI + 16 RDI, region 2 its lane;
- `midS0` (`b8`, `b11`, `b13`): the return address only.
-/

namespace NativeRustcVmX64.Whir.LanesOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LanesOf NativeRustcVmX64.Field
open NativeRustcVmX64.Transcript (Slots MidOk EpiOk)

@[expose] public section

/-- At the entry: the return address, RSP at it. -/
abbrev entryS : SState := frameS 0
/-- After `b0`. -/
def s0 : SState := after b0 entryS
/-- A later level: after `b1`, `b2`. -/
def s1 : SState := after b1 s0
def s2 : SState := after b2 s1
/-- Level `0`: after `b4`. -/
def s4 : SState := after b4 s0

/-- The return address only, RSP at it. -/
def midS0 : SState := init [8] [(.rsp, .ptr 0 0)]
/-- Level `0`'s loop: the row's word at RSI + RDI, the lane at RCX. -/
def headA : SState := init [8, 8, 16] [(.rsp, .ptr 0 0)] [] []
  [(.bin .add .W64 (.reg .rsi) (.reg .rdi), 1, 0), (.reg .rcx, 2, 0)]
/-- The pairs' loop: two pairs at RSI + R9 - 24, their lanes at RCX + R9 - 24. -/
def headB : SState := init [8, 32, 32] [(.rsp, .ptr 0 0)] [] []
  [(.bin .add .W64 (.reg .rsi) (.reg .r9), 1, 24), (.bin .add .W64 (.reg .rcx) (.reg .r9), 2, 24)]
/-- The last pair: at RSI + 16 RDI, its lane at RCX + 16 RDI. -/
def tailS : SState := init [8, 16, 16] [(.rsp, .ptr 0 0)] [] []
  [(.bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.reg .rdi) (.lit 4)), 1, 0),
    (.bin .add .W64 (.reg .rcx) (.bin .shl .W64 (.reg .rdi) (.lit 4)), 2, 0)]

/-- No slots: nothing pushed. -/
def slots : Slots := []

/-- The writes of a block, all in region `r`, below `n`. -/
def writesBelow (S : SState) (r n : Nat) : Bool := S.mem.all fun w ↦ w.r == r && decide (w.off + w.n ≤ n)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 s0
sym_block run_b13z := exec b13 s1
sym_block run_b2 := exec b2 s1
sym_block run_b3 := exec b3 s2
sym_block run_b9 := exec b9 s2
sym_block run_b4 := exec b4 s0
sym_block run_b14 := exec b14 s4
sym_block run_b5 := exec b5 s4
sym_block run_b6 := exec b6 headA
sym_block run_b7 := exec b7 (after b6 headA)
sym_block run_b8 := exec b8 midS0
sym_block run_b10 := exec b10 headB
sym_block run_b11 := exec b11 midS0
sym_block run_b13m := exec b13 midS0
sym_block run_b12 := exec b12 tailS
sym_block run_b13t := exec b13 (after b12 tailS)

/-! ## Returns and starts from the entry's environment -/

public theorem epi_b13z : EpiOk 0 slots (after b13 s1) = true ∧ writesBelow (after b13 s1) 0 0 = true :=
  by decide +kernel
public theorem epi_b14 : EpiOk 0 slots (after b14 s4) = true ∧ writesBelow (after b14 s4) 0 0 = true :=
  by decide +kernel
public theorem start_b3 : MidOk 0 0 slots (after b3 s2) = true ∧
    writesBelow (after b3 s2) 0 0 = true := by decide +kernel
public theorem start_b9 : MidOk 0 0 slots (after b9 s2) = true ∧
    writesBelow (after b9 s2) 0 0 = true := by decide +kernel
public theorem start_b5 : MidOk 0 0 slots (after b5 s4) = true ∧
    writesBelow (after b5 s4) 0 0 = true := by decide +kernel

/-! ## The loops and the returns -/

public theorem mid_b6 : MidOk 0 0 slots (after b6 headA) = true ∧
    writesBelow (after b6 headA) 2 16 = true := by decide +kernel
public theorem mid_b7 : MidOk 0 0 slots (after b7 (after b6 headA)) = true ∧
    writesBelow (after b7 (after b6 headA)) 2 16 = true := by decide +kernel
public theorem mid_b10 : MidOk 0 0 slots (after b10 headB) = true ∧
    writesBelow (after b10 headB) 2 32 = true := by decide +kernel

public theorem lane_b6 : (∀ t < 8, findWrite 2 (0 + t) (after b6 headA).mem = some (.load 1 0 8, t)) ∧
    (∀ t < 8, findWrite 2 (0 + 8 + t) (after b6 headA).mem = some (.lit 0, t)) := by decide +kernel
public theorem lane_b7 :
    (∀ t < 8, findWrite 2 (0 + t) (after b7 (after b6 headA)).mem = some (.load 1 0 8, t)) ∧
    (∀ t < 8, findWrite 2 (0 + 8 + t) (after b7 (after b6 headA)).mem = some (.lit 0, t)) := by
  decide +kernel
public theorem lane_b10 :
    (∀ t < 8, findWrite 2 (0 + t) (after b10 headB).mem = some (.load 1 0 8, t)) ∧
    (∀ t < 8, findWrite 2 (0 + 8 + t) (after b10 headB).mem = some (.load 1 8 8, t)) ∧
    (∀ t < 8, findWrite 2 (16 + t) (after b10 headB).mem = some (.load 1 16 8, t)) ∧
    (∀ t < 8, findWrite 2 (16 + 8 + t) (after b10 headB).mem = some (.load 1 24 8, t)) := by
  decide +kernel
public theorem lane_b12 :
    (∀ t < 8, findWrite 2 (0 + t) (after b13 (after b12 tailS)).mem = some (.load 1 0 8, t)) ∧
    (∀ t < 8, findWrite 2 (0 + 8 + t) (after b13 (after b12 tailS)).mem = some (.load 1 8 8, t)) := by
  decide +kernel

public theorem epi_b8 : EpiOk 0 slots (after b8 midS0) = true ∧ (after b8 midS0).mem = [] := by
  decide +kernel
public theorem mid_b11 : MidOk 0 0 slots (after b11 midS0) = true ∧ (after b11 midS0).mem = [] := by
  decide +kernel
public theorem epi_b13m : EpiOk 0 slots (after b13 midS0) = true ∧ (after b13 midS0).mem = [] := by
  decide +kernel
public theorem epi_b13t : EpiOk 0 slots (after b13 (after b12 tailS)) = true ∧
    writesBelow (after b13 (after b12 tailS)) 2 16 = true := by decide +kernel

end NativeRustcVmX64.Whir.LanesOf
