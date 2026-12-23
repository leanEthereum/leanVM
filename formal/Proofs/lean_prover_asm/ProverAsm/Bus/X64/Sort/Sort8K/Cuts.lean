module

public import Elf.X64.Sym.Cfg.Got

/-!
# The cuts of a `sort8_stable` that reads its elements in place

`sort8_stable(v, dst, scratch)` of 16-byte elements whose comparison reads only the elements (`(usize, usize)`,
`Range<usize>`): no loop and no call but `panic_on_ord_violation`. It runs `sort4_stable` on `v[0..4]` into
`scratch[0..4]`, on `v[4..8]` into `scratch[4..8]`, then `bidirectional_merge` of the scratch's two runs into `dst`,
unrolled: four steps from the front, four from the back, then the check that they met. The two monomorphs compile to
one shape (`Shape`): five pushes, the frame (region 0) 40 bytes below the return address; they differ in the
directives and in the registers that hold each pointer and offset.

The regions: until the merge, 1 the 128 bytes of `v` at RDI (read only), 2 `dst` at RSI, 3 the scratch at RDX. In
the merge, 1 `dst`, 2 the scratch (read only), and four of its elements, each a region of its own (3 to 6, read only):
`left`, `right`, `left_rev`, `right_rev`. A region per element, its base a ghost, makes each read through a pointer
the code computes from a comparison a read at a fixed offset (by an alias for the sum it reads at).

The cuts, with their ghosts:
- `ca g` (`iA1`, `iA2`): `sort4_stable` on `v[g/16 ..]` after its first two comparisons: the offsets in the group
  of `a`, `b`, `c`, `d` (ghosts 18 to 21);
- `cb g` (`iB1`, `iB2`): before its fifth: the offsets in `v` of the minimum, the maximum, `unknown_left`,
  `unknown_right` (ghosts 22 to 25);
- `cm j` (`iM j`, `j = 1, 2, 3`): the merge after `j` steps from each end: the four elements' bases (ghosts 26
  to 29), and the shape's offset ghosts from 30.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A monomorph's shape: its pushes' words, the cuts' directives, registers and aliases. -/
structure Shape where
  /-- The pushed callee-saved registers and the return address. -/
  pushW : List Write
  iA1 : Nat
  iB1 : Nat
  iA2 : Nat
  iB2 : Nat
  iM : Nat → Nat
  regsA : Nat → List (Reg64 × Sym)
  regsB : Nat → List (Reg64 × Sym)
  regsM : Nat → List (Reg64 × Sym)
  aliasesM : Nat → List (Sym × Nat × Int)
  /-- The panic block. -/
  panic : Nat
  /-- The callee-saved register the code never writes, kept at every cut. -/
  keep : Reg64

variable (s : Shape)

/-- The entry: the frame, `v` (read only), `dst`, the scratch. -/
def entry : Cut2 := Cut2.entry 40 [(5, 128), (4, 128), (3, 128)] [] [] 0 [1]

/-- The regions until the merge. -/
def rs0 : List (Nat × Nat) := [(17, 48), (5, 128), (4, 128), (3, 128)]

/-- An address in `v`: `v + x`. -/
def at1 (x : Sym) : Sym := .bin .add .W64 (.ptr 1 0) x

/-- An address in `v`'s group from `g`: `v + x + g`. -/
def at1g (g : Nat) (x : Sym) : Sym := .bin .add .W64 (at1 x) (.lit g)

/-- `sort4_stable` on the group from `g` after its first two comparisons. -/
def ca (i g : Nat) : Cut2 where
  i := i
  rs := rs0
  regs := s.regsA g ++ [(s.keep, .var s.keep.idx)]
  words := s.pushW
  dirty := [(0, 0, 40)]
  ro := [1]
  bounds := [(.var 18, 17), (.var 19, 17), (.var 20, 17), (.var 21, 49)]

/-- `sort4_stable` on the group from `g` before its fifth comparison. -/
def cb (i g : Nat) : Cut2 where
  i := i
  rs := rs0
  regs := s.regsB g ++ [(s.keep, .var s.keep.idx)]
  words := s.pushW
  dirty := [(0, 0, 40)]
  ro := [1]
  bounds := [(.var 22, g + 49), (.var 23, g + 49), (.var 24, g + 49), (.var 25, g + 49)]

/-- The merge's regions: the frame, `dst`, the scratch, `left`, `right`, `left_rev`, `right_rev`. -/
def rsM : List (Nat × Nat) := [(17, 48), (4, 128), (3, 128), (26, 16), (27, 16), (28, 16), (29, 16)]

/-- The merge after `j` steps from each end. -/
def cm (j : Nat) : Cut2 where
  i := s.iM j
  rs := rsM
  regs := s.regsM j ++ [(s.keep, .var s.keep.idx)]
  words := s.pushW
  dirty := [(0, 0, 40)]
  ro := [2, 3, 4, 5, 6]
  aliases := s.aliasesM j

def a1 : Cut2 := ca s s.iA1 0
def b1 : Cut2 := cb s s.iB1 0
def a2 : Cut2 := ca s s.iA2 64
def b2 : Cut2 := cb s s.iB2 64

/-- The cuts' directives. -/
def cuts : List Nat := [s.iA1, s.iB1, s.iA2, s.iB2, s.iM 1, s.iM 2, s.iM 3, s.panic]

/-! ## The comparisons' bits -/

/-- A byte zero-extended. -/
def zb (c : Sym) : Sym := .un (.zext .W8) .W32 c

/-- An offset of `16` times a bit (`shl $4` of a 32-bit register). -/
def sh4 (c : Sym) : Sym := .bin .shl .W32 c (.lit 4)

/-- A byte's test: not zero (`TEST r8, r8` then `CMOVNE`). -/
def tst (v : Sym) : SBool := SBool.not (.cmp .eq .W8 (.bin .and .W8 v v) (.lit 0))

/-- A byte's test: zero (`TEST r8, r8` then `CMOVE`). -/
def tstz (v : Sym) : SBool := .cmp .eq .W8 (.bin .and .W8 v v) (.lit 0)

end

end ProverAsm.Bus.X64.Sort.Sort8K
