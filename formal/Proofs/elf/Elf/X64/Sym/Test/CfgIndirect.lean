module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# Calls and jumps through a symbolic target

`callq *40(%r8)`, a dyn call through a vtable word, is not a label: the walk stops at it with
`Stop.callAt t i` (`t` the target's value, here the word at offset 40 of the region `R8` points to,
`i` the directive after), a tail `jmpq *40(%r8)` with `Stop.jmpAt t`. The proof then has the fact
that `t`'s value is a function's address (the precondition says the vtable word is `f`'s): `callAt_leaf`
and `At2.callAt` take that fact and the callee's `Spec (label! f)`; `callAt_leaf'` takes a `Spec` for
the value's address itself.
-/

namespace NativeRustcX64.Sym.Cfg.Test.Indirect

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

/-- `off(%r8)`. -/
abbrev r8 (off : Int64) : AddrExpr := ⟨some (.reg .r8), none, .int64 off⟩

/-- A call through the word at 40 and a store after it, then a tail jump through the word at 48. -/
def code : List Directive := [
  .instr (.regular .W64 .W64 (.call (.mem (r8 40)))),
  .instr (.regular .W64 .W64 (.mov (.mem (r8 8)) (.imm (.int64 1)))),
  .instr (.regular .W64 .W64 (.jmp (.mem (r8 48))))]

/-- At the entry: region 0 the frame (RSP at 48), region 1 the vtable (R8). -/
def entryS : SState := init [56, 64] [(.rsp, .ptr 0 48), (.r8, .ptr 1 0)]

sym_walk w := run code [] [] 0 entryS

/-- The walk stops at the call, through the vtable's word at 40, returning to directive 1. -/
example : (run code [] [] 0 entryS).map (·.map (·.stop)) =
    some [.callAt (.load 1 40 8) 1] := by
  rw [w]
  rfl

/-- A register target, and a tail jump (after the step that follows a call is a new walk). -/
example : (run [.instr (.regular .W64 .W64 (.call (.reg (.low .rax .W64))))] [] [] 0 entryS).map
    (·.map (·.stop)) = some [.callAt (.reg .rax) 1] := by
  rfl

example : (run [.instr (.regular .W64 .W64 (.jmp (.mem (r8 48))))] [] [] 0 entryS).map
    (·.map (·.stop)) = some [.jmpAt (.load 1 48 8)] := by
  rfl

/-- The call pushed its return address: RSP is 8 lower, the word there is the return address. -/
example : ((run code [] [] 0 entryS).bind (·.head?)).map (·.S.reg .rsp) =
    some (some (.ptr 0 40)) := by
  rfl

/-- info: 'NativeRustcX64.Sym.callAt_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms callAt_leaf

/-- info: 'NativeRustcX64.Sym.stepCallVal_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepCallVal_ok

/-- info: 'NativeRustcX64.Sym.Cfg.At2.callAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms At2.callAt

end NativeRustcX64.Sym.Cfg.Test.Indirect
