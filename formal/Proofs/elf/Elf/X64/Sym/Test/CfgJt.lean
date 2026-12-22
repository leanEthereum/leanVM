module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

namespace NativeRustcX64.Sym.Cfg.Test.Jt

set_option Elab.async false

/-!
# Jumps through a relative jump table (`.LJTI`)

`jmpq *%rcx` after `leaq .LJTI(%rip), %rax; movslq (%rax,%rdi,4), %rcx; addq %rax, %rcx` goes to
`L + sext32 (word k of the table)`. The table's words are in the initial state's `known`
(`.long .LT - .LJTI`, `T - L`), and the walk forks over the distinct labels they name: a path where
the jump's value is that label's address (the condition `value = label`) goes on there, and the last
path, where it is none of them, stops at `jmpAt`. The conditions compare values, so no fact of the
layout (that the distance fits 32 bits) is assumed: the proof that goes on from the last path shows
it unreachable from it.
-/

/-- A switch through a relative jump table over three cases. -/
def code : List Directive := [
  .instr (.regular .W64 .W64 (.lea (.low .rax .W64) ⟨some .rip, none, .sub (.label "LJT") .after_current_instruction⟩)),
  .instr (.regular .W64 .W64 (.movsx (w' := .W32) (.reg (.low .rcx .W64))
    (.mem ⟨some (.reg .rax), some ⟨.rdi, .W32⟩, .int64 0⟩))),
  .instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.reg (.low .rax .W64)))),
  .instr (.regular .W64 .W64 (.jmp (.reg .rcx))),
  .label "C0",
  .instr (.regular .W64 .W64 .ret),
  .label "C1",
  .instr (.regular .W64 .W64 .ret),
  .label "LJT",
  .word 4 (.sub (.label "C0") (.label "LJT")),
  .word 4 (.sub (.label "C1") (.label "LJT")),
  .word 4 (.sub (.label "C1") (.label "LJT"))]

def tbl (t : Label) (k : Nat) : Write := ⟨0, 4 * k, 4, .bin .sub .W64 (.label t) (.label "LJT")⟩

def entryS : SState :=
  { init [12] [(.rdi, .var 0)] [("LJT", 0)] [(.var 0, 3)] with
    known := [tbl "C0" 0, tbl "C1" 1, tbl "C1" 2], roRegions := [0] }

-- The walk, cut at the two cases.
sym_walk w := run code [] [4, 6] 0 entryS

/-- The two cases, and the path where the value is neither. -/
example : (run code [] [4, 6] 0 entryS).map (·.map (·.stop)) =
    some [.at 4, .at 6, .jmpAt (.bin .add .W64 (.label "LJT")
      (.un (.sext .W32) .W64 (.loadx 0 0 (.bin .mul .W64 (.var 0) (.lit 4)) 4)))] := by
  rw [w]
  rfl

/-- Each path's conditions: the jump's value is the case's address, or it is not any. -/
example : (run code [] [4, 6] 0 entryS).map (·.map (·.conds.map (·.2))) =
    some [[true], [true, false], [false, false]] := by
  rw [w]
  rfl

/-- A jump through a value that is not a table's word is unchanged. -/
example : (run [.instr (.regular .W64 .W64 (.jmp (.reg .rcx)))] [] [] 0 entryS).map
    (·.map (·.stop)) = some [.jmpAt (.reg .rcx)] := by
  rfl

end NativeRustcX64.Sym.Cfg.Test.Jt
