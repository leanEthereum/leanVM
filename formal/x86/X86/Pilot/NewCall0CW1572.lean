module

public import X86.Pilot.NewCall0CW1296
public import X86.Pilot.NewCall0CW1563
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `New_call`: the bus's rows' last iteration (1572 at 5)

`w1572_5`: the last term added (`acc2S 40`), then the depth `log2_ceil(rows)` (`lcS`): leaf 0 the depth 64 (`lzcnt`
zero), to the heights' free (1615); leaf 1 the depth stored at frame 80 and `grind_check(grinding_bits(1 << depth))`,
the bits by `u128` arithmetic (`gbS`: `hiS`, `loS` the high and low words of `(1 << depth) - 1`, `clzS` its leading
zeros), zero below two rows.
-/

namespace X86.Pilot.NewCall0CW1572

open X86.Sym X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0WBase X86.Pilot.NewCall0CW1296 X86.Pilot.NewCall0CW1563

@[expose] public section

/-- `v - 1`, saturated. -/
def satS (A : Sym) : Sym := .ite (.not (.cmp .ult .W64 A (.lit 1))) (.bin .sub .W64 A (.lit 1)) (.lit 0)

/-- The high word of `(1 << d) - 1` as a `u128`, bitwise negated twice over: `!(d & 64 ? -1 << d : -1)`. -/
def hiS (D : Sym) : Sym := .un .not .W64 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 D (.lit 64)) (.lit 0)))
  (.bin .shl .W64 (.lit 18446744073709551615) D) (.lit 18446744073709551615))

/-- The low word of `(1 << d) - 1`: `!(d & 64 ? 0 : -1 << d)`. -/
def loS (D : Sym) : Sym := .un .not .W64 (.ite (.cmp .eq .W8 (.bin .and .W8 D (.lit 64)) (.lit 0))
  (.bin .shl .W64 (.lit 18446744073709551615) D) (.lit 0))

/-- The `u128`'s leading zeros. -/
def clzS (D : Sym) : Sym := .ite (.not (.cmp .eq .W64 (.bin .and .W64 (hiS D) (hiS D)) (.lit 0)))
  (.un .trunc .W32 (.un .lzcnt .W64 (hiS D))) (.bin .add .W32 (.lit 64) (.un .lzcnt .W64 (loS D)))

/-- `grinding_bits(1 << d)`, zero below two rows `A`. -/
def gbS (A D : Sym) : Sym := .ite (.cmp .ult .W64 A (.lit 2)) (.lit 0) (.un .trunc .W32
  (.ite (.cmp .ult .W32 (.lit 125) (clzS D)) (.lit 0) (.bin .sub .W32 (.lit 125) (clzS D))))

theorem lcS_sat (A : Sym) : lcS A = .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (satS A)) := rfl

/-- The rows' loop at iteration 5. -/
def S1572_5 : SState := ((init [3392, 48, 48] [(.rax, .lit 40), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr
    0 16)] [(".Lanon.945f222a5424", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

end

end X86.Pilot.NewCall0CW1572
