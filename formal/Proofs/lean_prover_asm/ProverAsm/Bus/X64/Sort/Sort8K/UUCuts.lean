module

public import ProverAsm.Bus.X64.Sort.Sort8K.Cuts
public import ProverAsm.Bus.X64.Sort.InsUU.Facts

/-!
# `sort8_stable<(usize, usize)>`'s shape and edges

As the ingested code `ProverX64V3Clmul.Std.UsizeUsizeLt3.code`: `is_less(x, y)` the byte `lessF` of the four words
(`x.0 < y.0`, or `x.0 = y.0` and `x.1 < y.1`). The ghosts each edge gives (`σA`, `σB`, `σM`) as the code computes
them.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K.UU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Sort.InsUU (lessF)

@[expose] public section

/-- The pushed `rbp`, `r15`, `r14`, `r12`, `rbx` and the return address. -/
def pushW : List Write :=
  [⟨0, 40, 8, .var 16⟩, ⟨0, 32, 8, .var 7⟩, ⟨0, 24, 8, .var 15⟩, ⟨0, 16, 8, .var 14⟩, ⟨0, 8, 8, .var 12⟩,
    ⟨0, 0, 8, .var 1⟩]

/-- `b`'s address in the group from `g`, as `ca` has it. -/
def pB (g : Nat) : Sym := if g = 0 then at1 (.var 19) else at1g g (.var 19)

def regsA (g : Nat) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .ptr 3 0), (.rcx, .var 18), (.r9, .var 19),
    (.rax, pB g), (.r10, .var 20), (.r8, .var 21)]

def regsB (g : Nat) : List (Reg64 × Sym) :=
  (if g = 0 then [(.rdi, .ptr 1 0)] else []) ++
  [(.rsp, .ptr 0 0), (.rsi, .ptr 2 0), (.rdx, .ptr 3 0), (.rcx, at1 (.var 22)), (.rax, at1 (.var 23)),
    (.r10, at1 (.var 24)), (.r9, at1 (.var 25))]

def regsM : Nat → List (Reg64 × Sym)
  | 1 => [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0), (.rdi, .var 30), (.r8, .var 31), (.r14, .var 32),
      (.r10, .ptr 3 0), (.r9, .ptr 4 0), (.rax, .ptr 5 0), (.rcx, .bin .add .W64 (.ptr 6 0) (.lit 16))]
  | 2 => [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.rdx, .bin .add .W64 (.ptr 6 0) (.lit 16)), (.rax, .ptr 5 0),
      (.rdi, .ptr 4 0), (.r8, .ptr 3 0), (.r11, .ptr 6 0), (.rbx, .var 33), (.r9, .var 34), (.r15, .var 35),
      (.r10, .var 36), (.r12, .var 37), (.rcx, .var 38)]
  | _ => [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.rax, .ptr 5 0), (.r9, .ptr 4 0), (.r10, .ptr 3 0), (.r11, .ptr 6 0),
      (.rcx, .bin .add .W64 (.ptr 6 0) (.lit 16)), (.r14, .var 33), (.rdi, .var 34), (.r15, .var 35),
      (.r8, .var 36), (.rbx, .var 37), (.rdx, .var 38)]

def aliasesM : Nat → List (Sym × Nat × Int)
  | 1 => [(.bin .add .W64 (.ptr 2 0) (.var 30), 4, -64), (.bin .add .W64 (.ptr 2 0) (.var 31), 3, 0),
      (.bin .add .W64 (.var 32) (.ptr 2 0), 6, -96),
      (.bin .add .W64 (.bin .add .W64 (.var 32) (.ptr 2 0)) (.lit 96), 6, 0)]
  | _ => [(.bin .add .W64 (.var 33) (.var 34), 4, 0), (.bin .add .W64 (.var 35) (.var 36), 3, 0),
      (.bin .add .W64 (.var 37) (.var 38), 6, 32)]

/-- **The shape.** -/
def shape : Shape where
  pushW := pushW
  iA1 := 36
  iB1 := 67
  iA2 := 119
  iB2 := 151
  iM j := if j = 1 then 214 else if j = 2 then 256 else 297
  regsA := regsA
  regsB := regsB
  regsM := regsM
  aliasesM := aliasesM
  panic := 354
  keep := .r13

/-! ## The edges' ghosts -/

/-- `is_less(x, y)`, the words `x0`, `x1` of `x` and `y0`, `y1` of `y`. -/
def lt (x0 x1 y0 y1 : Sym) : Sym := lessF x0 x1 y0 y1

/-- The complement's index byte: `c` merged with `c ^ 1` (`xor $1` of the low byte). -/
def nb (c : Sym) : Sym := .bin .merge .W8 c (.bin .xor .W8 c (.lit 1))

/-- A word of `v` at a fixed offset. -/
def w1 (o : Nat) : Sym := .load 1 o 8

/-- The edge into `ca g`: `c1 = is_less(v[1], v[0])`, `c2 = is_less(v[3], v[2])` of the group. -/
def c1 (g : Nat) : Sym := lt (w1 (g + 16)) (w1 (g + 24)) (w1 g) (w1 (g + 8))
def c2 (g : Nat) : Sym := lt (w1 (g + 48)) (w1 (g + 56)) (w1 (g + 32)) (w1 (g + 40))

def σA (g : Nat) : List (Nat × Sym) :=
  [(18, sh4 (zb (c1 g))), (19, sh4 (zb (nb (zb (c1 g))))), (20, sh4 (zb (c2 g))),
    (21, sh4 (.bin .xor .W32 (zb (c2 g)) (.lit 3)))]

/-- A word of `v` at an offset ghost. -/
def wx (o j : Nat) : Sym := .loadx 1 o (.var j) 8

/-- `c3 = is_less(c, a)`, `c4 = is_less(d, b)`, at `ca g`. -/
def c3 (g : Nat) : Sym := lt (wx (g + 32) 20) (wx (g + 40) 20) (wx g 18) (wx (g + 8) 18)
def c4 (g : Nat) : Sym := lt (wx g 21) (wx (g + 8) 21) (wx g 19) (wx (g + 8) 19)

/-- The addresses of `a`, `c`, `d` at `ca g`, as the code computes them. -/
def pA (g : Nat) : Sym := if g = 0 then at1 (.var 18) else .bin .add .W64 (.lit g) (at1 (.var 18))
def pC (g : Nat) : Sym := .bin .add .W64 (at1 (.var 20)) (.lit (g + 32))
def pD (g : Nat) : Sym := if g = 0 then at1 (.var 21) else at1g g (.var 21)

/-- The minimum, the maximum, `unknown_left`, `unknown_right`. -/
def pMin (g : Nat) : Sym := .ite (tst (c3 g)) (pC g) (pA g)
def pMax (g : Nat) : Sym := .ite (tstz (c4 g)) (pD g) (pB g)
def pUL (g : Nat) : Sym := .ite (tst (c3 g)) (pA g) (.ite (tst (c4 g)) (pC g) (pB g))
def pUR (g : Nat) : Sym := .ite (tst (c4 g)) (pD g) (.ite (tst (c3 g)) (pB g) (pC g))

/-- An address's offset in `v`. -/
def offV (p : Sym) : Sym := .bin .sub .W64 p (.ptr 1 0)

def σB (g : Nat) : List (Nat × Sym) :=
  [(22, offV (pMin g)), (23, offV (pMax g)), (24, offV (pUL g)), (25, offV (pUR g))]

/-- The merge's first step from the front, `is_less(r[0], l[0])`, and from the back, `is_less(r[3], l[3])`: `r` is
`sort4_stable`'s minimum and maximum of the second group as `cb 64` has them; `l` the scratch's first four. -/
def m0f : Sym := lt (wx 0 22) (wx 8 22) (.load 3 0 8) (.load 3 8 8)
def m0b : Sym := lt (wx 0 23) (wx 8 23) (.load 3 48 8) (.load 3 56 8)

def σM1 : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.ptr 3 0) (sh4 (zb (nb m0f)))),
    (27, .bin .add .W64 (.lit 64) (.bin .add .W64 (.ptr 3 0) (sh4 (zb m0f)))),
    (28, .bin .sub .W64 (.ptr 3 48) (sh4 (zb m0b))),
    (29, .bin .add .W64 (.bin .add .W64 (sh4 (zb m0b)) (.ptr 3 0)) (.lit 96)),
    (30, sh4 (zb m0f)), (31, sh4 (zb (nb m0f))), (32, sh4 (zb m0b))]

/-- A merge step from the front, `is_less(*right, *left)`, and from the back, `is_less(*right_rev, *left_rev)`. -/
def mf : Sym := lt (.load 4 0 8) (.load 4 8 8) (.load 3 0 8) (.load 3 8 8)
def mb : Sym := lt (.load 6 0 8) (.load 6 8 8) (.load 5 0 8) (.load 5 8 8)

def σM : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.ptr 3 0) (sh4 (zb (nb mf)))), (27, .bin .add .W64 (.ptr 4 0) (sh4 (zb mf))),
    (28, .bin .sub .W64 (.ptr 5 0) (sh4 (zb mb))),
    (29, .bin .add .W64 (.bin .add .W64 (sh4 (zb mb)) (.bin .add .W64 (.ptr 6 0) (.lit 16))) (.lit (2 ^ 64 - 32))),
    (33, sh4 (zb mf)), (34, .ptr 4 0), (35, sh4 (zb (nb mf))), (36, .ptr 3 0), (37, sh4 (zb mb)),
    (38, .bin .add .W64 (.ptr 6 0) (.lit 16))]

end

end ProverAsm.Bus.X64.Sort.Sort8K.UU
