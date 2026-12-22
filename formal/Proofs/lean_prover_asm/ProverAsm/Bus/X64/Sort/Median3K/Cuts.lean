module

public import Elf.X64.Sym.Cfg.Got

/-!
# The cuts of a `median3_rec` that reads its elements in place

`median3_rec(a, b, c, n)` of elements of `sz` bytes whose comparison reads only the elements (`(usize, usize)`,
`Range<usize>`, `(usize, Placement)`). From `n ≥ 8` it calls itself three times, on the runs of `n / 8` at `a`,
`a + 4 (n / 8)`, `a + 7 (n / 8)` (and at `b`, at `c`), then takes the median of the three results; below `8` the
median of `a`, `b`, `c`. The three monomorphs compile to one shape (`Shape`): seven pushes, the frame (region 0) 64
bytes below the return address; `b` and then the second result in one callee-saved register (`rB`), `c` in another
(`rC`); R13, R15, R12 the run's length `n / 8` and its offsets `4 sz (n / 8)`, `7 sz (n / 8)`.

The cuts, with their directives:
- `entry` (0): the first call returns to `i1`;
- `k1` (`i1`), `k2` (`i2`), `k3` (`i3`): after each call, RAX its result (ghosts 25, 29, 30), the first in RBP;
  ghosts 26 to 28 the run's length and offsets;
- `md` (`im`): the median's block, `a`, `b`, `c` (regions 1 to 3, ghosts 19 to 21) in RDI, `rB`, `rC`.
-/

namespace ProverAsm.Bus.X64.Sort.Median3K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A monomorph's shape: the element's size, the registers of `b` and `c`, the cuts' directives. -/
structure Shape where
  sz : Nat
  rB : Reg64
  rC : Reg64
  i1 : Nat
  i2 : Nat
  i3 : Nat
  im : Nat

variable (s : Shape)

/-- The entry: the frame; the first call returns to `i1`. -/
def entry : Cut2 := Cut2.entry 64 [] [] [] s.i1 []

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩,
    ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩]

/-- The region every cut has: the frame. -/
def rs0 : List (Nat × Nat) := [(17, 72)]

/-- The registers the calls keep: the run's length `n / 8` and its offsets. -/
def runR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r13, .var 26), (.r15, .var 27), (.r12, .var 28)]

/-- After the first call: RAX its result (ghost 25), `rB` `b`, `rC` `c`; the second returns to `i2`. -/
def k1 : Cut2 where
  i := s.i1
  rs := rs0
  regs := runR ++ [(.rax, .var 25), (s.rB, .var 4), (s.rC, .var 3)]
  words := pushW
  dirty := [(0, 0, 64)]
  ret := s.i2

/-- After the second call: RAX its result (ghost 29), RBP the first's, `rC` `c`; the third returns to `i3`. -/
def k2 : Cut2 where
  i := s.i2
  rs := rs0
  regs := runR ++ [(.rax, .var 29), (.rbp, .var 25), (s.rC, .var 3)]
  words := pushW
  dirty := [(0, 0, 64)]
  ret := s.i3

/-- After the third call: RAX its result (ghost 30), RBP the first's, `rB` the second's. -/
def k3 : Cut2 where
  i := s.i3
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 30), (.rbp, .var 25), (s.rB, .var 29)]
  words := pushW
  dirty := [(0, 0, 64)]

/-- The median's block: RDI, `rB`, `rC` `a`, `b`, `c` (regions 1 to 3, an element each). -/
def md : Cut2 where
  i := s.im
  rs := rs0 ++ [(19, s.sz), (20, s.sz), (21, s.sz)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (s.rB, .ptr 2 0), (s.rC, .ptr 3 0)]
  words := pushW
  dirty := [(0, 0, 64)]
  ro := [1, 2, 3]

/-- The cuts' directives. -/
def cuts : List Nat := [s.i1, s.i2, s.i3, s.im]

/-! ## The edges' ghosts -/

/-- The edge from the entry or `k3` to `md`: `a`, `b`, `c`. -/
def σM (a b c : Sym) : List (Nat × Sym) := [(19, a), (20, b), (21, c)]

/-- `n / 8`, as the code computes it. -/
def q8 : Sym := .bin .shr .W64 (.var 2) (.lit 3)

/-- The first call's ghosts: the run's length and its offsets `o4`, `o7`, as the monomorph computes them. -/
def σK1 (o4 o7 : Sym) : List (Nat × Sym) := [(26, q8), (27, o4), (28, o7)]

/-- The second call's ghosts. -/
def σK2 : List (Nat × Sym) := [(25, .var 25), (26, .var 26), (27, .var 27), (28, .var 28)]

/-- The third call's ghosts. -/
def σK3 : List (Nat × Sym) := [(25, .var 25), (29, .var 29)]

/-- The frame's writes. -/
def frW : List (Nat × Nat × Nat) := [(0, 0, 64)]

end

end ProverAsm.Bus.X64.Sort.Median3K
