/-
  Rv64mc.Tactic.TStep

  Stepping `rvIsa.Total p stmtCtx (WinOk p) Q` goals, the judgement `HoldsT` asks of a function's
  body: the `Total.*` rules (`Total/Judgement.lean`) with the obligation `WinOk` discharged in
  each, and for a load or store the operation's result given, so that the side goals left are
  about the address: in a window (`inWindow`), aligned for its width, and, for a store, over no
  code (`Windows.noCodeAt`). SP1's range check follows from the window (`valid_of_inWindow`).

  `tnorm` computes the state's register values, so that the register file stays a chain of writes
  of values over the entry's rather than of expressions over the previous files. A doubleword load
  is `ld8`; a store, a call, a return and an `ECALL` are left to the `Total.*` rules.

  ## Main results

  * `valid_of_inWindow`: an access in a window passes SP1's range check
  * `label`: `Total.label` with `WinOk` discharged
  * `ld8`: a doubleword load
  * `tnorm`, `tomega`
-/

import Rv64mc.Core.HoldsT

namespace Rv64mc.TotalRv

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

variable {p : Lprog (Op Reg) Reg} {fd : Lfundef (Op Reg) Reg} {fn pc : Nat} {rv top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState} {Q : State rvIsa → Prop}

/-- An access in a window passes SP1's range check. -/
theorem valid_of_inWindow {a : Word} {w : Nat} (h : inWindow a w = true) : isValidMemAddrSp1 a = true := by
  have := inWindow_iff.1 h
  exact decide_eq_true (show a.toNat < SP1_MAX_MEMORY by unfold SP1_MAX_MEMORY; omega)

/-- `Total.label` with `WinOk` discharged. -/
theorem label {kd : LabelKind} {l : LLabel} (hf : p[fn]? = some fd) (hi : fd.body[pc]? = some (.Llabel kd l))
    (h : rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc + 1, rv, top⟩ :: rest, regs, m⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  Total.label hf hi (WinOk.of_ne hf hi nofun) h

/-- A doubleword load, in a window and 8-byte aligned. -/
theorem ld8 {d : Reg} {a : Expr Reg} (hf : p[fn]? = some fd)
    (hi : fd.body[pc]? = some (.Lopn (.load d .b8 false a))) (hw : inWindow (a.eval regs) 8 = true)
    (hal : (a.eval regs).toNat % 8 = 0)
    (h : rvIsa.Total p stmtCtx (WinOk p) Q
      ⟨⟨fn, pc + 1, rv, top⟩ :: rest, updReg regs d (m.getMem (a.eval regs)), m⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, regs, m⟩ :=
  Total.opn hf hi
    (by simp [Op.eval, rvMem, valid_of_inWindow hw, alignedFor, isAligned8, hal, Width.bytes])
    (WinOk.of_opn hf hi (by simpa [opWin, Width.bytes] using hw)) h

end Rv64mc.TotalRv

/-- The state's register values computed: each `Expr.eval` of a register write unfolded, and a read of a register
    file through its writes resolved, so that the register file stays a chain of writes of values over the entry's.
    Also the side goals' addresses, and `noCodeAt` through a store. `tnorm at h` does the same in `h`. -/
syntax "tnorm" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| tnorm $[$loc]?) => `(tactic| simp only [Lprog.Expr.eval, Lprog.BinOp.eval, Lprog.updReg_apply,
      reduceCtorEq, ↓reduceIte, BitVec.add_zero, BitVec.zero_add, Lprog.RiscV.noCodeAt_setMem] $[$loc]?)

/-- A side goal about numbers: `tnorm`, then `omega` on what is left. -/
macro "tomega" : tactic => `(tactic| ((try tnorm) <;> omega))
