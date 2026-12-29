module

public import ProverAsm.Bus.X64.LayoutTables.LL.W2
public meta import ProverAsm.Bus.X64.LayoutTables.LL.W2
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Recs.Move

/-!
# `layout_limb`'s walks: the sum

From the array (`cR`) and after each `add` (`cS`): the next element set, `add(sum, element)`; none left, the drop
glue of the emptied array; after it (`cG`), the sum written to the result and the return.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP movedOk)

set_option Elab.async false

@[expose] public section

/-! ## The sum's loop

The array's elements' tags `ts`: `[1, 1, 0]` (`a` set, `b` unset or `a`), `[1, 1, 1]`, `[0, 0, 1]` (`a` unset). The
`add`s take the sum (the frame's 160, `Form::default()` at the first) and element `i` (moved from `64 + 32 i` to
184) and write their sum at 216. -/

/-- The ranges an `add` writes: the result at 216, `self` at 160, `other` at 184. -/
def addW : List (Nat × Nat × Nat) := [(216, 24), (160, 24), (184, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)

/-- The empty form at the frame's 160: root, height and length `0`. -/
def emptyOk (S : SState) : Bool := wrote S 0 160 (.lit 0) && wrote S 0 168 (.lit 0) && wrote S 0 176 (.lit 0)

/-- An `add`'s registers: RDI the frame's 216, RSI 160, RDX 184. -/
def addRegs (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 0 216) && S.reg .rsi == some (.ptr 0 160) &&
    S.reg .rdx == some (.ptr 0 184)

/-! ### `ts = [true, true, false]` -/

sym_walk wR110 := run code jt cuts (cR [true, true, false]).i (cR [true, true, false]).S

theorem r110_regs : addRegs wR110.S0 = true ∧ emptyOk wR110.S0 = true := by decide +kernel
theorem r110_call : callOk2 [] [] sumRes (cR [true, true, false]) (cS 1 [true, true, false] 255) 7 wR110.S0
    [(0, 0, 544)] addW [] = true := by
  decide +kernel
theorem r110_mv : movedOk wR110.S0 64 184 = true := by decide +kernel
theorem r110_un : untouched wR110.S0 0 96 24 = true := by decide +kernel

sym_walk wS110_1 := run code jt cuts (cS 1 [true, true, false] 255).i (cS 1 [true, true, false] 255).S

theorem s110_1_regs : addRegs wS110_1.S0 = true := by decide +kernel
theorem s110_1_call : callOk2 [] [] sumRes (cS 1 [true, true, false] 255) (cS 2 [true, true, false] 268) 7 wS110_1.S0
    [(0, 0, 544)] addW [] = true := by
  decide +kernel
theorem s110_1_mv : Recs.movedRe (cS 1 [true, true, false] 255) wS110_1.S0 216 160 = true ∧
    movedOk wS110_1.S0 96 184 = true := by decide +kernel

sym_walk wS110_2 := run code jt cuts (cS 2 [true, true, false] 268).i (cS 2 [true, true, false] 268).S

theorem s110_2_regs : wS110_2.S0.reg .rsp = some (.ptr 0 0) ∧ wS110_2.S0.reg .rdi = some (.ptr 0 40) :=
    by decide +kernel
/-- The emptied range at the glue's call: `start` written `3`, `end` (the cut's `3`) left alone. -/
theorem s110_2_it : wrote wS110_2.S0 0 40 (.lit 3) = true ∧ untouched wS110_2.S0 0 48 8 = true := by
  decide +kernel
theorem s110_2_mv : keptK (cS 2 [true, true, false] 268) wS110_2.S0 216 = true := by decide +kernel
theorem s110_2_call : callOk2 [] [] [] (cS 2 [true, true, false] 268) (cG [true, true, false]) 7
    wS110_2.S0 [(0, 0, 544)] [(0, 0, 0)] [] = true := by
  decide +kernel

sym_walk wG110 := run code jt cuts (cG [true, true, false]).i (cG [true, true, false]).S

theorem g110_exit : exitOk 544 (cG [true, true, false]).toCut wG110.S0 (.var 16) [(1, 0, 24)] = true :=
    by decide +kernel
theorem g110_un : untouched wG110.S0 0 216 24 = true := by decide +kernel
theorem g110_res : wrote wG110.S0 1 0 (.var 71) = true ∧ wrote wG110.S0 1 8 (.var 72) = true ∧
    wrote wG110.S0 1 16 (.var 73) = true := by
  decide +kernel

/-! ### `ts = [true, true, true]` -/

sym_walk wR111 := run code jt cuts (cR [true, true, true]).i (cR [true, true, true]).S

theorem r111_regs : addRegs wR111.S0 = true ∧ emptyOk wR111.S0 = true := by decide +kernel
theorem r111_call : callOk2 [] [] sumRes (cR [true, true, true]) (cS 1 [true, true, true] 255) 7 wR111.S0
    [(0, 0, 544)] addW [] = true := by
  decide +kernel
theorem r111_mv : movedOk wR111.S0 64 184 = true := by decide +kernel
theorem r111_un : untouched wR111.S0 0 96 24 = true ∧ untouched wR111.S0 0 128 24 = true := by decide +kernel

sym_walk wS111_1 := run code jt cuts (cS 1 [true, true, true] 255).i (cS 1 [true, true, true] 255).S

theorem s111_1_regs : addRegs wS111_1.S0 = true := by decide +kernel
theorem s111_1_call : callOk2 [] [] sumRes (cS 1 [true, true, true] 255) (cS 2 [true, true, true] 255) 7 wS111_1.S0
    [(0, 0, 544)] addW [] = true := by
  decide +kernel
theorem s111_1_mv : Recs.movedRe (cS 1 [true, true, true] 255) wS111_1.S0 216 160 = true ∧
    movedOk wS111_1.S0 96 184 = true := by decide +kernel
theorem s111_1_un : untouched wS111_1.S0 0 128 24 = true := by decide +kernel

sym_walk wS111_2 := run code jt cuts (cS 2 [true, true, true] 255).i (cS 2 [true, true, true] 255).S

theorem s111_2_regs : addRegs wS111_2.S0 = true := by decide +kernel
theorem s111_2_call : callOk2 [] [] sumRes (cS 2 [true, true, true] 255) (cS 3 [true, true, true] 268) 7 wS111_2.S0
    [(0, 0, 544)] addW [] = true := by
  decide +kernel
theorem s111_2_mv : Recs.movedRe (cS 2 [true, true, true] 255) wS111_2.S0 216 160 = true ∧
    movedOk wS111_2.S0 128 184 = true := by decide +kernel

sym_walk wS111_3 := run code jt cuts (cS 3 [true, true, true] 268).i (cS 3 [true, true, true] 268).S

theorem s111_3_regs : wS111_3.S0.reg .rsp = some (.ptr 0 0) ∧ wS111_3.S0.reg .rdi = some (.ptr 0 40) :=
    by decide +kernel
/-- The emptied range at the glue's call: `start` written `3`, `end` (the cut's `3`) left alone. -/
theorem s111_3_it : wrote wS111_3.S0 0 40 (.lit 3) = true ∧ untouched wS111_3.S0 0 48 8 = true := by
  decide +kernel
theorem s111_3_mv : keptK (cS 3 [true, true, true] 268) wS111_3.S0 216 = true := by decide +kernel
theorem s111_3_call : callOk2 [] [] [] (cS 3 [true, true, true] 268) (cG [true, true, true]) 7
    wS111_3.S0 [(0, 0, 544)] [(0, 0, 0)] [] = true := by
  decide +kernel

sym_walk wG111 := run code jt cuts (cG [true, true, true]).i (cG [true, true, true]).S

theorem g111_exit : exitOk 544 (cG [true, true, true]).toCut wG111.S0 (.var 16) [(1, 0, 24)] = true := by decide +kernel
theorem g111_un : untouched wG111.S0 0 216 24 = true := by decide +kernel
theorem g111_res : wrote wG111.S0 1 0 (.var 71) = true ∧ wrote wG111.S0 1 8 (.var 72) = true ∧
    wrote wG111.S0 1 16 (.var 73) = true := by
  decide +kernel

/-! ### `ts = [false, false, true]` -/

sym_walk wR001 := run code jt cuts (cR [false, false, true]).i (cR [false, false, true]).S

theorem r001_regs : addRegs wR001.S0 = true ∧ emptyOk wR001.S0 = true := by decide +kernel
theorem r001_call : callOk2 [] [] sumRes (cR [false, false, true]) (cS 3 [false, false, true] 268) 7 wR001.S0
    [(0, 0, 544)] addW [] = true := by
  decide +kernel
theorem r001_mv : movedOk wR001.S0 128 184 = true := by decide +kernel

sym_walk wS001_3 := run code jt cuts (cS 3 [false, false, true] 268).i (cS 3 [false, false, true] 268).S

theorem s001_3_regs : wS001_3.S0.reg .rsp = some (.ptr 0 0) ∧ wS001_3.S0.reg .rdi = some (.ptr 0 40) :=
    by decide +kernel
/-- The emptied range at the glue's call: `start` written `3`, `end` (the cut's `3`) left alone. -/
theorem s001_3_it : wrote wS001_3.S0 0 40 (.lit 3) = true ∧ untouched wS001_3.S0 0 48 8 = true := by
  decide +kernel
theorem s001_3_mv : keptK (cS 3 [false, false, true] 268) wS001_3.S0 216 = true := by decide +kernel
theorem s001_3_call : callOk2 [] [] [] (cS 3 [false, false, true] 268) (cG [false, false, true]) 7
    wS001_3.S0 [(0, 0, 544)] [(0, 0, 0)] [] = true := by
  decide +kernel

sym_walk wG001 := run code jt cuts (cG [false, false, true]).i (cG [false, false, true]).S

theorem g001_exit : exitOk 544 (cG [false, false, true]).toCut wG001.S0 (.var 16) [(1, 0, 24)] = true :=
    by decide +kernel
theorem g001_un : untouched wG001.S0 0 216 24 = true := by decide +kernel
theorem g001_res : wrote wG001.S0 1 0 (.var 71) = true ∧ wrote wG001.S0 1 8 (.var 72) = true ∧
    wrote wG001.S0 1 16 (.var 73) = true := by
  decide +kernel



end

end ProverAsm.Bus.X64.LayoutTables.LL
