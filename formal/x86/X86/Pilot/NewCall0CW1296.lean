module

public import X86.Pilot.NewCall0WBase
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `New_call`: the heights (1267), the stack's words (1296) and the heights' free (1615)

`w1267c`: from `__rust_alloc(48, 8)`'s return, region 1 the rows' block (RBX), region 2 the heights' (RAX): leaf
0 the null block (`ud2`), leaf 1 each height `max(64 - lzcnt(rows[k] - 1, saturated), floors[k])` stored, the sum
started, to 1296. `w1296_c`: the stack words' loop at iteration `c`, region 1 the heights' block (RDI), region 2
the stacked widths' table: for `c < 5` back to 1296; for `c = 5` leaf 0 `stack_log` outside 16 to 30, to 1615;
leaf 1 `skip_scalars(2)`. `w1615`: `free` of the heights. The values as `lcS`, `mxS`, ... Written by
`scratchpad/nc0c/genw1296.py`.
-/

namespace X86.Pilot.NewCall0CW1296

open X86.Sym X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0WBase

@[expose] public section

/-- `64 - lzcnt(x - 1, saturated)`. -/
def lcS (X : Sym) : Sym := .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.ite (.not (.cmp .ult .W64 X (.lit 1)))
  (.bin .sub .W64 X (.lit 1)) (.lit 0)))

/-- `max(a, f)` by `cmovbe`. -/
def mxS (A F : Sym) : Sym := .ite (.or (.cmp .ult .W64 A F) (.cmp .eq .W64 A F)) F A

/-- `max(a, f) + 6`, the add pushed into the select. -/
def mx6S (A F : Sym) : Sym :=
  .ite (.or (.cmp .ult .W64 A F) (.cmp .eq .W64 A F)) (.bin .add .W64 F (.lit 6)) (.bin .add .W64 A (.lit 6))

/-- Height `k`: row `k` (region 1), floor `k` (the frame's copy at 624). -/
def htS (k : Nat) : Sym := mxS (lcS (.load 1 (8 * k) 8)) (.load 0 (624 + 8 * k) 8)

/-- The sum's start: `3 << log_memory`, `1 << log_bytecode`, `1 << (heights[5] + 6)`. -/
def raxS0 : Sym := .bin .add .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 3) (.reg .r15))
  (.bin .shl .W64 (.reg .rbp) (.reg .r12))) (.bin .shl .W64 (.reg .rbp) (.un .trunc .W32 (mx6S (lcS (.load 1 40 8))
  (.load 0 664 8))))

/-- The loop's term at offset `o`: the table's word shifted by the height's low byte. -/
def shS (o : Nat) : Sym := .bin .shl .W64 (.load 2 o 8) (.bin .merge .W8 (.reg .rdx) (.un .trunc .W8 (.load 1 o 1)))

/-- The sum after the term at offset `o`. -/
def accS (o : Nat) : Sym := .bin .add .W64 (shS o) (.reg .rax)

/-- `stack_log`: `max(16, 64 - lzcnt(x - 1))` by `cmovb` below 17. -/
def slS (X : Sym) : Sym := .ite (.cmp .ult .W64 (lcS X) (.lit 17)) (.lit 16) (lcS X)

/-- `stack_log - 16`, the add pushed into the select, as 32 bits. -/
def eS (X : Sym) : Sym := .un .trunc .W32 (.ite (.cmp .ult .W64 (lcS X) (.lit 17))
  (.bin .add .W64 (.lit 16) (.lit 18446744073709551600)) (.bin .add .W64 (lcS X) (.lit 18446744073709551600)))

/-- The range check's JA: `stack_log - 16 > 14` (32 bits). -/
def ckS (X : Sym) : SBool := .and (.not (.cmp .ult .W32 (eS X) (.lit 14))) (.not (.cmp .eq .W32 (eS X) (.lit 14)))

/-- From `__rust_alloc`'s return. -/
def S1267c : SState := (((init [3392, 48, 48] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.reg .rbx) 1 0).withAlias (.reg .rax) 2 0

/-- The loop's start at iteration 0. -/
def S1296_0 : SState := ((init [3392, 48, 48] [(.rcx, .lit 0), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.8326bf15d5f4", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- The loop's start at iteration 1. -/
def S1296_1 : SState := ((init [3392, 48, 48] [(.rcx, .lit 8), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.8326bf15d5f4", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- The loop's start at iteration 2. -/
def S1296_2 : SState := ((init [3392, 48, 48] [(.rcx, .lit 16), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.8326bf15d5f4", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- The loop's start at iteration 3. -/
def S1296_3 : SState := ((init [3392, 48, 48] [(.rcx, .lit 24), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.8326bf15d5f4", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- The loop's start at iteration 4. -/
def S1296_4 : SState := ((init [3392, 48, 48] [(.rcx, .lit 32), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.8326bf15d5f4", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- The loop's start at iteration 5. -/
def S1296_5 : SState := ((init [3392, 48, 48] [(.rcx, .lit 40), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
    [(".Lanon.8326bf15d5f4", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

/-- At the heights' `free`. -/
def S1615 : SState := (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4

end

end X86.Pilot.NewCall0CW1296
