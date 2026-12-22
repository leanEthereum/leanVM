module

public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `lock cmpxchg` whose exchange may fail, through the walk

lane B's `RowSet::append`: `movl $1, %ecx; xorl %eax, %eax; lock cmpxchgl %ecx, 536(%r13); jne contended`.
RAX is the literal 0 and the word at 536 a load, so the exchange is not known to succeed: the walk
forks on `load = 0`. Where it holds the word becomes `ecx` (1) and ZF is set, so `jne` falls through;
where not, EAX is the word (zero-extended), memory is as it was and ZF is clear, so `jne` is taken.
-/

namespace NativeRustcX64.Sym.Test.Cmpxchg

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

/-- `536(%r13)`. -/
abbrev lockw : AddrExpr := ⟨some (.reg .r13), none, .int64 536⟩

def code : List Directive := [
  .instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.imm (.int64 1)))),
  .instr (.regular .W64 .W32 (.xor (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rax .W32))))),
  .instr (.regular .W64 .W32 (.lock (.cmpxchg (.low .rcx .W32)) lockw)),
  .instr (.regular .W64 .W64 (.jcc .nz ".Lcontended")),
  .label ".Lacquired",
  .label ".Lcontended"]

/-- R13 at a 600-byte region. -/
def entryS : SState := init [600] [(.r13, .ptr 0 0)]

-- The cuts: the fall-through (directive 4) and the contended label (directive 5).
sym_walk w := run code [(3, 5)] [4, 5] 0 entryS

/-- Two leaves: the exchange succeeded (the word was 0) and `jne` fell through; the word was not 0 and
`jne` was taken. -/
example : (run code [(3, 5)] [4, 5] 0 entryS).map (·.map (·.stop)) = some [.at 4, .at 5] := by
  rw [w]
  rfl

/-- The conditions: the word is 0 (the first leaf), the word is not 0. -/
example : ((run code [(3, 5)] [4, 5] 0 entryS).map (·.map (·.conds))) =
    some [[((SBool.cmp .eq .W32 (.lit 0) (.load 0 536 4)), true)],
      [((SBool.cmp .eq .W32 (.lit 0) (.load 0 536 4)), false)]] := by
  rw [w]
  rfl

/-- The leaf that took the exchange has 1 in the word and EAX 0; the other has EAX the word, memory kept. -/
example : ((run code [(3, 5)] [4, 5] 0 entryS).map (·.map fun lf =>
    (loadSym lf.S.mem 0 536 4, lf.S.reg .rax))) =
    some [(.lit 1, some (.lit 0)), (.load 0 536 4, some (.load 0 536 4))] := by
  rw [w]
  rfl

/-- info: 'NativeRustcX64.Sym.walk_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_ok

/-- info: 'NativeRustcX64.Sym.stepCmpxchg_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepCmpxchg_ok

end NativeRustcX64.Sym.Test.Cmpxchg
