module

public import X86.Pilot.NewCall0CW1296
public import X86.Pilot.NewCall0CW1563
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's rows' last iteration (1572 at 5)

`w1572_5`: the last term added (`acc2S 40`), then the depth `log2_ceil(rows)` (`lcS`): leaf 0 the depth 64 (`lzcnt`
zero), to the heights' free (1615); leaf 1 the depth stored at frame 80 and `grind_check(grinding_bits(1 << depth))`,
the bits by `u128` arithmetic (`gbS`: `hiS`, `loS` the high and low words of `(1 << depth) - 1`, `clzS` its leading
zeros), zero below two rows.
-/

namespace X86.Pilot.NewCall0CW1572

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase X86.Pilot.NewCall0CW1296 X86.Pilot.NewCall0CW1563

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
    0 16)] [(".Lanon.3825c34f5a8ce124acc549245dc313b3.13", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0

sym_walk w1572_5 := run code jumps [42, 97, 153, 242, 264, 268, 334, 374, 425, 478, 549, 635, 654, 682, 782, 790, 895,
    917, 1038, 1067, 1092, 1218, 1296, 1367, 1482, 1496, 1524, 1572, 1615, 1628,
    1661, 1694, 1820, 1923, 1969, 2058, 2089, 2122, 2166, 2241, 2262, 2332, 2417, 2451, 2517, 2547, 2657,
    2714] 1572 S1572_5

theorem w1572_5_ok : (keeps w1572_5.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w1572_5.S0.reg .r15 == some (acc2S 40) && w1572_5.S0.reg .rsp == some (.ptr 0 16) &&
    w1572_5.S0.reg .r13 == some (.ptr 0 1247) && w1572_5.S0.reg .r14 == some (.ptr 0 1232) && w1572_5.S0.mem == []
    && w1572_5.S0.regions == [3392, 48, 48] &&
    keeps w1572_5.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12] && w1572_5.S1.reg .rdi == some (.ptr 0 1232) &&
    w1572_5.S1.reg .rsp == some (.ptr 0 8) && w1572_5.S1.reg .r13 == some (.ptr 0 1247) &&
    w1572_5.S1.reg .r14 == some (.ptr 0 1232) && w1572_5.S1.reg .r15 == some (acc2S 40) &&
    w1572_5.S1.reg .rsi == some (gbS (acc2S 40) (lcS (acc2S 40))) && loadSym w1572_5.S1.mem 0 8 8 == .retAddr &&
    loadSym w1572_5.S1.mem 0 80 8 == lcS (acc2S 40) && writesWithin w1572_5.S1 [(0, 8, 16), (0, 80, 88)] &&
    w1572_5.S1.regions == [3392, 48, 48]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0CW1572
