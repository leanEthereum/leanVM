module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `New_call`: the OOD scalar's tag (1563) and the bus's rows (1572)

`w1563c`: back from `next_scalar`, its tag nonzero to the heights' free (1615), else the bus's rows started
(`r15S`: `(1 << log_memory) + (1 << log_bytecode) + 1`), to the rows' loop. `w1572_c`: the loop at iteration
`c < 5`, region 1 the heights (RDI), region 2 the push blocks' table: `push_blocks[c] << heights[c]` added
(`acc2S`). Written by `scratchpad/nc0c/genw1563.py`.
-/

namespace X86.Pilot.NewCall0CW1563

open X86.Sym X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0WBase

@[expose] public section

/-- The bus's rows before the tables. -/
def r15S : Sym := .bin .add .W64 (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.load 0 64 8))
  (.bin .shl .W64 (.reg .rbp) (.reg .r12))) (.lit 1)

/-- The rows after the term at offset `o`. -/
def acc2S (o : Nat) : Sym := .bin .add .W64 (.bin .shl .W64 (.load 2 o 8) (.bin .merge .W8 (.reg .rcx)
  (.un .trunc .W8 (.load 1 o 1)))) (.reg .r15)

/-- From 1563. -/
def S1563c : SState := (init [3392] [(.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4

/-- The rows' loop at iteration 0. -/
def S1572_0 : SState := ((init [3392, 48, 48] [(.rax, .lit 0), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr
    0 16)] [(".Lanon.945f222a5424", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- The rows' loop at iteration 1. -/
def S1572_1 : SState := ((init [3392, 48, 48] [(.rax, .lit 8), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr
    0 16)] [(".Lanon.945f222a5424", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- The rows' loop at iteration 2. -/
def S1572_2 : SState := ((init [3392, 48, 48] [(.rax, .lit 16), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp,
    .ptr 0 16)] [(".Lanon.945f222a5424", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- The rows' loop at iteration 3. -/
def S1572_3 : SState := ((init [3392, 48, 48] [(.rax, .lit 24), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp,
    .ptr 0 16)] [(".Lanon.945f222a5424", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- The rows' loop at iteration 4. -/
def S1572_4 : SState := ((init [3392, 48, 48] [(.rax, .lit 32), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp,
    .ptr 0 16)] [(".Lanon.945f222a5424", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

end

end X86.Pilot.NewCall0CW1563
