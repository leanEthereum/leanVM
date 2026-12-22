module

public import Elf.X64.Sym.Cfg.Cut

/-!
# A cut's pointer into a region new at the edge (`ptrSub`)

A frame realigned with `andq $-32, %rsp` is a region new at the edge whose base ghost `σ` gives as
`x - c`. A pointer `o` bytes into it, `0 < o ≤ c`, is `x - (c - o)` (`x` itself when `o = c`);
`Cfg.tsub` maps it so (its correctness is `tsub_eval`). Elsewhere the edge is refused: an offset of
zero is the base ghost's value (`baseSub`), an offset past `c`, or a base that is not a difference
of a literal, is not followed.
-/

namespace NativeRustcX64.Sym.Cfg.Test.PtrSub

/-- The source cut: region 0, the entry's frame. -/
def A : Cut := { i := 0, rs := [(1, 64)], regs := [], words := [] }

/-- The target cut: region 1 is new at the edge, its base ghost 5. -/
def B : Cut := { i := 1, rs := [(1, 64), (5, 64)], regs := [], words := [] }

/-- `σ`: the new region's base is the entry's ghost 7 less 40. -/
def σ : List (Nat × Sym) := [(5, .bin .sub .W64 (.var 7) (.lit 40))]

example : tsub σ [] A B (.ptr 1 8) = some (.bin .sub .W64 (.var 7) (.lit 32)) := by decide +kernel

/-- Past the base by the whole 40 bytes: ghost 7 itself. -/
example : tsub σ [] A B (.ptr 1 40) = some (.var 7) := by decide +kernel

/-- The base itself (offset 0) is the base ghost's value. -/
example : tsub σ [] A B (.ptr 1 0) = some (.bin .sub .W64 (.var 7) (.lit 40)) := by decide +kernel

/-- Past the 40 bytes the offset is refused, and so is a negative one. -/
example : tsub σ [] A B (.ptr 1 41) = none := by decide +kernel

example : tsub σ [] A B (.ptr 1 (-8)) = none := by decide +kernel

/-- A base that is not a difference of a literal is refused at a nonzero offset. -/
example : tsub [(5, .var 7)] [] A B (.ptr 1 8) = none := by decide +kernel


end NativeRustcX64.Sym.Cfg.Test.PtrSub
