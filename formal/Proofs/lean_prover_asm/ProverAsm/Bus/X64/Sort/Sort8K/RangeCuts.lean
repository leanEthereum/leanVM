module

public import ProverAsm.Bus.X64.Sort.Sort8K.Cuts

/-!
# `sort8_stable<Range<usize>>`'s shape and edges

As the ingested code `ProverX64V3Clmul.Bus.Closure10Closure2Closure03.code`: `is_less(x, y)` is `x.start < y.start`,
the carry of one compare. The ghosts each edge gives (`σA`, `σB`, `σM`) as the code computes them.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K.Range

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The pushed `r15`, `r14`, `r13`, `r12`, `rbx` and the return address. -/
def pushW : List Write :=
  [⟨0, 40, 8, .var 16⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩,
    ⟨0, 0, 8, .var 1⟩]

/-- An address `v + x` in the group from `g`, as the code computes it. -/
def pg (g : Nat) (x : Sym) : Sym := if g = 0 then at1 x else at1g g x

def regsA (g : Nat) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .ptr 3 0), (.rax, pg g (.var 18)),
    (.r11, .var 19), (.rcx, pg g (.var 19)), (.rbx, .var 20), (.r8, .var 21)] ++
  if g = 0 then [(.r9, .var 18), (.r10, at1g 32 (.var 20))] else [(.r10, .var 18), (.r9, at1g 96 (.var 20))]

def regsB (g : Nat) : List (Reg64 × Sym) :=
  (if g = 0 then [(.rdi, .ptr 1 0), (.r10, at1 (.var 25))] else [(.r9, at1 (.var 25))]) ++
  [(.rsp, .ptr 0 0), (.rsi, .ptr 2 0), (.rdx, .ptr 3 0), (.rax, at1 (.var 22)), (.rcx, at1 (.var 23)),
    (.r15, at1 (.var 24))]

def regsM : Nat → List (Reg64 × Sym)
  | 1 => [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0), (.rdi, .ptr 4 0), (.r8, .ptr 3 0), (.r11, .var 30),
      (.rcx, .var 31), (.r9, .var 32), (.r10, .var 33)]
  | 2 => [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.r9, .ptr 4 0), (.r10, .ptr 3 0), (.r11, .var 33), (.rdi, .var 34),
      (.r15, .var 35), (.r8, .var 36), (.rcx, .var 37), (.r14, .var 38), (.rdx, .var 39), (.rbx, .var 40)]
  | _ => [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.r15, .ptr 4 0), (.rbx, .ptr 3 0), (.r12, .var 33), (.r9, .var 34),
      (.r11, .var 35), (.r10, .var 36), (.rdi, .var 37), (.rcx, .var 38), (.r8, .var 39), (.rdx, .var 40)]

def aliasesM : Nat → List (Sym × Nat × Int)
  | 1 => [(.bin .add .W64 (.ptr 2 0) (.var 30), 4, -64), (.bin .add .W64 (.ptr 2 0) (.var 31), 3, 0),
      (.bin .add .W64 (.ptr 2 0) (.var 32), 6, -112), (.bin .add .W64 (.ptr 2 0) (.var 33), 5, -48),
      (.bin .add .W64 (.bin .add .W64 (.ptr 2 0) (.var 32)) (.lit 112), 6, 0),
      (.bin .add .W64 (.bin .add .W64 (.ptr 2 0) (.var 33)) (.lit 48), 5, 0)]
  | _ => [(.bin .add .W64 (.var 33) (.var 34), 4, 0), (.bin .add .W64 (.var 35) (.var 36), 3, 0),
      (.bin .add .W64 (.var 37) (.var 38), 6, 0), (.bin .add .W64 (.var 39) (.var 40), 5, 0),
      (.bin .add .W64 (.var 38) (.var 37), 6, 0), (.bin .add .W64 (.var 40) (.var 39), 5, 0)]

/-- **The shape.** -/
def shape : Shape where
  pushW := pushW
  iA1 := 26
  iB1 := 40
  iA2 := 75
  iB2 := 89
  iM j := if j = 1 then 134 else if j = 2 then 164 else 195
  regsA := regsA
  regsB := regsB
  regsM := regsM
  aliasesM := aliasesM
  panic := 246
  keep := .rbp

/-! ## The edges' ghosts -/

/-- `is_less(x, y)`, the starts `x0` of `x` and `y0` of `y`: the carry of `CMP x0, y0`. -/
def lt (x0 y0 : Sym) : SBool := .cmp .ult .W64 x0 y0

/-- A condition's byte, as `SETcc` leaves it in a cleared register. -/
def bt (c : SBool) : Sym := .bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))

/-- A word of `v` at a fixed offset. -/
def w1 (o : Nat) : Sym := .load 1 o 8

/-- The edge into `ca g`: `c1 = is_less(v[1], v[0])`, `c2 = is_less(v[3], v[2])` of the group. -/
def c1 (g : Nat) : SBool := lt (w1 (g + 16)) (w1 g)
def c2 (g : Nat) : SBool := lt (w1 (g + 48)) (w1 (g + 32))

def σA (g : Nat) : List (Nat × Sym) :=
  [(18, sh4 (bt (c1 g))), (19, sh4 (bt (.not (c1 g)))), (20, sh4 (.un .trunc .W32 (bt (c2 g)))),
    (21, sh4 (.bin .xor .W32 (bt (c2 g)) (.lit 3)))]

/-- A word of `v` at an offset ghost. -/
def wx (o j : Nat) : Sym := .loadx 1 o (.var j) 8

/-- `c3 = is_less(c, a)`, `c4 = is_less(d, b)`, at `ca g`. -/
def c3 (g : Nat) : SBool := lt (wx (g + 32) 20) (wx g 18)
def c4 (g : Nat) : SBool := lt (wx g 21) (wx g 19)

/-- The addresses of `a`, `b`, `c`, `d` at `ca g`. -/
def pA (g : Nat) : Sym := pg g (.var 18)
def pB (g : Nat) : Sym := pg g (.var 19)
def pC (g : Nat) : Sym := at1g (g + 32) (.var 20)
def pD (g : Nat) : Sym := pg g (.var 21)

/-- The minimum, the maximum, `unknown_left`, `unknown_right`. -/
def pMin (g : Nat) : Sym := .ite (c3 g) (pC g) (pA g)
def pMax (g : Nat) : Sym := .ite (.not (c4 g)) (pD g) (pB g)
def pUL (g : Nat) : Sym := .ite (c3 g) (pA g) (.ite (c4 g) (pC g) (pB g))
def pUR (g : Nat) : Sym := .ite (c4 g) (pD g) (.ite (c3 g) (pB g) (pC g))

/-- An address's offset in `v`. -/
def offV (p : Sym) : Sym := .bin .sub .W64 p (.ptr 1 0)

def σB (g : Nat) : List (Nat × Sym) :=
  [(22, offV (pMin g)), (23, offV (pMax g)), (24, offV (pUL g)), (25, offV (pUR g))]

/-- The back's step of `right_rev`, `0` or `-16`: `(c - 1) << 4` (`ADC $-1` of zero). -/
def dR (c : SBool) : Sym := .bin .shl .W64 (.bin .add .W64 (.lit (2 ^ 64 - 1)) (.ite c (.lit 1) (.lit 0))) (.lit 4)

/-- The back's step of `left_rev`, `-16` or `0`: `-c << 4` (`SBB` of itself). -/
def dL (c : SBool) : Sym := .bin .shl .W64 (.bin .sub .W64 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.lit 4)

/-- The merge's first step from the front, `is_less(r[0], l[0])`, and from the back, `is_less(r[3], l[3])`. -/
def m0f : SBool := lt (wx 0 22) (.load 3 0 8)
def m0b : SBool := lt (wx 0 23) (.load 3 48 8)

def σM1 : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.ptr 3 0) (sh4 (bt (.not m0f)))),
    (27, .bin .add .W64 (.lit 64) (.bin .add .W64 (.ptr 3 0) (sh4 (bt m0f)))),
    (28, .bin .add .W64 (.bin .add .W64 (.ptr 3 0) (dL m0b)) (.lit 48)),
    (29, .bin .add .W64 (.bin .add .W64 (.ptr 3 0) (dR m0b)) (.lit 112)),
    (30, sh4 (bt m0f)), (31, sh4 (bt (.not m0f))), (32, dR m0b), (33, dL m0b)]

/-- A merge step from the front, `is_less(*right, *left)`, and from the back, `is_less(*right_rev, *left_rev)`. -/
def mf : SBool := lt (.load 4 0 8) (.load 3 0 8)
def mb : SBool := lt (.load 6 0 8) (.load 5 0 8)

/-- The ghosts of a merge step after the first, `rr` and `lr` the old `right_rev` and `left_rev` as the code has
them. -/
def σMs (rr lr : Sym) : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.ptr 3 0) (sh4 (bt (.not mf)))), (27, .bin .add .W64 (.ptr 4 0) (sh4 (bt mf))),
    (28, .bin .add .W64 (dL mb) (.ptr 5 0)), (29, .bin .add .W64 (dR mb) (.ptr 6 0)),
    (33, sh4 (bt mf)), (34, .ptr 4 0), (35, sh4 (bt (.not mf))), (36, .ptr 3 0), (37, dR mb), (38, rr),
    (39, dL mb), (40, lr)]

def σM12 : List (Nat × Sym) :=
  σMs (.bin .add .W64 (.bin .add .W64 (.ptr 2 0) (.var 32)) (.lit 112))
    (.bin .add .W64 (.bin .add .W64 (.ptr 2 0) (.var 33)) (.lit 48))

def σM23 : List (Nat × Sym) :=
  σMs (.bin .add .W64 (.var 38) (.var 37)) (.bin .add .W64 (.var 40) (.var 39))

end

end ProverAsm.Bus.X64.Sort.Sort8K.Range
