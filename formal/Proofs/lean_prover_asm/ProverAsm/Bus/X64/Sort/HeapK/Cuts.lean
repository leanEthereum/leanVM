module

public import Elf.X64.Sym.Cfg.Got

/-!
# The cuts of a `heapsort` that reads its elements in place

`core::slice::sort::unstable::heapsort(v, len)` of elements of `sz` bytes whose comparison reads only the elements
(`(usize, usize)`, `Range<usize>`, `(usize, Placement)`):

```text
for i in (0..len + len / 2).rev() {
    let sift_idx = if i >= len { i - len } else { v.swap(0, i); 0 };
    sift_down(&mut v[..min(i, len)], sift_idx, is_less);
}
```

The three monomorphs compile to one shape (`Shape`): RAX the turns left, `sift_down` inlined with the node, the
heap's length and the child picked in registers `rN`, `rM`, `rP`. The swap of a turn keeps element `0` in the 16
bytes `24` below RSP (`vmovaps`, 16-byte aligned) and, for 24-byte elements, its last word `8` below RSP: the frame
(region 0) is the `F` bytes below the return address, RSP at its offset `24`, with the pushed registers' words.

The cuts, with their directives:
- `top` (`iTop`): the loop's head, RAX the turns `c` left (ghost 18);
- `sw`, `sw0` (`iSw`): the turn `i = c - 1 < len` (ghost 18) swaps the elements `0` and `i` (regions 1 and 2; one
  region when `i = 0`);
- `sf` (`iSf`): `sift_down` of the first `n` (`rM`, ghost 21) elements at `node` (`rN`, ghost 22), R8 and R10
  `2 node + 1` and `2 node` (ghosts 23, 24);
- `sf2` (`iSf2`): the node's two children `2 node + 1` and `2 node + 2` (regions 1 and 2, R10 ghost 25);
- `c7` (`iC7`): the node and the child `sift_down` picked (regions 1 and 2, `rP` ghost 26).
-/

namespace ProverAsm.Bus.X64.Sort.HeapK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A monomorph's shape: the element's size, the frame, RSP's offset in it, the kept registers, the registers of the
node, the heap's length and the child picked, element `x`'s address as the code computes it, the cuts' directives;
at `sf` the register of `2 node`, at `sf2` the further registers and the right child's address as the code forms it
(an alias of region 2). -/
structure Shape where
  sz : Nat
  F : Nat
  sp : Nat := 24
  pushW : List Write
  saved : List (Reg64 × Sym)
  rN : Reg64
  rM : Reg64
  rP : Reg64
  elemAt : Sym → Sym
  iTop : Nat
  iSw : Nat
  iSf : Nat
  iSf2 : Nat
  iC7 : Nat
  rT : Reg64 := .r10
  k2 : Sym := .bin .add .W64 (.lit 2) (.var 24)
  sf2R : List (Reg64 × Sym) := [(.r10, .var 25)]
  al2 : Sym × Int := (elemAt (.var 25), 0)

variable (s : Shape)

/-- The entry: the frame. -/
def entry : Cut2 := Cut2.entry s.F [] [] []

/-- The return address and the pushed registers. -/
def words : List Write := ⟨0, s.F, 8, .var 16⟩ :: s.pushW

/-- The frame's region. -/
def rs0 : List (Nat × Nat) := [(17, s.F + 8)]

/-- The frame's dirty range. -/
def frD : List (Nat × Nat × Nat) := [(0, 0, s.F)]

/-- The registers every cut has: RSP, the slice, its length, RAX the turns (ghost 18). -/
def base : List (Reg64 × Sym) := [(.rsp, .ptr 0 s.sp), (.rdi, .var 5), (.rsi, .var 4), (.rax, .var 18)] ++ s.saved

/-- The loop's head. -/
def top : Cut2 where
  i := s.iTop
  rs := rs0 s
  regs := base s
  words := words s
  dirty := frD s

/-- The swap's slot below RSP is 16-byte aligned. -/
def alignSw : List (Sym × Nat) := [alignFactAt 0 0 16]

/-- The swap of the elements `0` and `i > 0`. -/
def sw : Cut2 where
  i := s.iSw
  rs := rs0 s ++ [(5, s.sz), (19, s.sz)]
  regs := base s
  words := words s
  dirty := frD s
  bounds := alignSw
  aliases := [(.var 5, 1, 0), (s.elemAt (.var 18), 2, 0)]

/-- The swap of the element `0` with itself. -/
def sw0 : Cut2 where
  i := s.iSw
  rs := rs0 s ++ [(5, s.sz)]
  regs := base s
  words := words s
  dirty := frD s
  bounds := alignSw
  aliases := [(.var 5, 1, 0), (s.elemAt (.var 18), 1, 0)]

/-- The sift's registers. -/
def sfR : List (Reg64 × Sym) := base s ++ [(s.rM, .var 21), (s.rN, .var 22), (.r8, .var 23)]

/-- `sift_down` at `node`. -/
def sf : Cut2 where
  i := s.iSf
  rs := rs0 s
  regs := sfR s ++ [(s.rT, .var 24)]
  words := words s
  dirty := frD s

/-- The node's two children. -/
def sf2 : Cut2 where
  i := s.iSf2
  rs := rs0 s ++ [(27, s.sz), (28, s.sz)]
  regs := sfR s ++ s.sf2R
  words := words s
  dirty := frD s
  ro := [1, 2]
  aliases := [(s.elemAt (.var 23), 1, 0), (s.al2.1, 2, s.al2.2)]

/-- The node and the child picked. -/
def c7 : Cut2 where
  i := s.iC7
  rs := rs0 s ++ [(27, s.sz), (28, s.sz)]
  regs := base s ++ [(s.rM, .var 21), (s.rN, .var 22), (s.rP, .var 26)]
  words := words s
  dirty := frD s
  aliases := [(s.elemAt (.var 22), 1, 0), (s.elemAt (.var 26), 2, 0)]

/-- The cuts' directives. -/
def cuts : List Nat := [s.iTop, s.iSw, s.iSf, s.iSf2, s.iC7]

end

end ProverAsm.Bus.X64.Sort.HeapK
