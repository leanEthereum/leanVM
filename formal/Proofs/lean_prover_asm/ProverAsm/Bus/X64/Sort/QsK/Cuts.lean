module

public import Elf.X64.Sym.Cfg.Got

/-!
# The cuts of a `quicksort` over 16-byte elements with its small sort inlined

`core::slice::sort::unstable::quicksort::quicksort(v, len, ancestor_pivot, limit)` for `(usize, usize)` and
`Range<usize>` (by `start`). The two monomorphs compile to one shape (`Shape`): six pushes and a frame of `F` bytes
below the return address (region 0, RSP at its offset `8`), whose 16-aligned slot `copyO` keeps the element a swap or
the partition holds (`vmovaps`, `bd0`); below `33` elements the small sort, inlined (`ss`). They differ in the
directives, the registers each cut keeps its values in, and how the comparisons compute.

The loop over the suffix `v` (ghost 20) of `n` elements (ghost 21), the limit (ghost 22), the ancestor pivot (23):

- `lp`: the limit spent: `heapsort` (tail call); from `64` elements `median3_rec`, returning to `m3`; below, the
  median of `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` (regions 1 to 3, ghosts 20, 25, 26);
- `an`: the pivot at offset RAX (ghost 24; region 1) against the ancestor pivot (region 2): outside the slice the
  function was called on (`an`), or a pivot it placed (`anB`);
- `pl`, `pe`: the pivot to `v[0]`, `v[1]` to the copy; the partition by `is_less(x, pivot)` or by
  `!is_less(pivot, x)`. `v[0..2)` is region 1; the pivot region 2 (`plA`, `peA`) or at `0` or `16` in region 1;
- `m1`, `e1`: the unrolled loop's first turn: the left count `k` (ghost 30); the gap and the next element (region 1
  from the gap, ghost 31; the next element's address ghost 44); the element at the count (region 2, ghost 36, or
  the gap: `m1S`, `e1S`); `end - 16` (ghost 32), `16 n` (ghost 38), the pivot's words (33, 34), the copy's (45, 46);
- `m2`, `e2`: its second turn, the count after the first `s.k2` (the first turn's bit ghost 48): the gap and the next
  element (region 1 from the gap, the next element's address ghost 44); the element at the count as in `m1`;
- `t`, `u`: a turn of the tail loop, after its `cmov`: on an element (`tE`, `uE`; region 1 the gap and the element,
  its address ghost 37) or on the copy (`tC`, `uC`; region 1 the gap, the copy at `copyO`); the end (ghost 39);
- `fs`, `fe`: after the partition, the count `k` (ghost 30): the pivot back to it, `v[0]` region 1 and `v[k]`
  region 2 (ghost 40) or region 1 (`fs0`, `fe0`); `fs` calls `quicksort` on the left part, returning to `rq` with
  the pivot's address, the right part and its length (ghosts 41 to 43);
- `ss`: the small sort of `v` (ghost 20) of `n < 33` elements (ghost 21).

The slice's regions are born (`born`): the function's outer memory holds the slice, which its recursive call writes.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A monomorph's shape: the frame, the copy's slot, the cuts' directives, the registers each cut keeps its values
in, the words the partition's cuts know, and the count after a turn as the second turn computes it. -/
structure Shape where
  /-- The frame: the six pushes, the locals and the callee's return slot. -/
  F : Nat
  /-- The copy's offset in the frame. -/
  copyO : Nat
  iLp : Nat
  iM3 : Nat
  iAn : Nat
  iPl : Nat
  iPe : Nat
  iM1 : Nat
  iM2 : Nat
  iT : Nat
  iFs : Nat
  iRq : Nat
  iE1 : Nat
  iE2 : Nat
  iU : Nat
  iFe : Nat
  iSs : Nat
  lpR : List (Reg64 × Sym)
  m3R : List (Reg64 × Sym)
  anR : List (Reg64 × Sym)
  m1R : List (Reg64 × Sym)
  m2R : List (Reg64 × Sym)
  tR : List (Reg64 × Sym)
  fsR : List (Reg64 × Sym)
  rqR : List (Reg64 × Sym)
  e1R : List (Reg64 × Sym)
  e2R : List (Reg64 × Sym)
  uR : List (Reg64 × Sym)
  feR : List (Reg64 × Sym)
  ssR : List (Reg64 × Sym)
  /-- The words the `is_less` partition's cuts know besides the pushes (`(usize, usize)`: the ancestor pivot). -/
  ltW : List Write
  /-- The count after the second turn's first: `k` plus the first turn's bit. -/
  k2 : Sym
  /-- The equal partition's. -/
  k2e : Sym

/-- `n / 8`. -/
def q8Of (n : Sym) : Sym := .bin .shr .W64 n (.lit 3)

/-- `v[4 (n / 8)]`'s address, `v + 64 (n / 8)`. -/
def vBOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .shl .W64 (q8Of n) (.lit 6))

/-- `v[7 (n / 8)]`'s address, `v + 112 (n / 8)`. -/
def vCOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .mul .W64 (q8Of n) (.lit 112))

variable (s : Shape)

/-- The copy's slot is 16-aligned (RSP 8 past a multiple of 16 at the entry): its `vmovaps`. -/
def bd0 : List (Sym × Nat) := [alignFactAt 0 s.copyO 16]

/-- The entry: the frame. -/
def entry : Cut2 := Cut2.entry s.F [] [] [] 0 [] (bd0 s)

/-- The return address and the pushed callee-saved registers. -/
def pushW : List Write :=
  [⟨0, s.F, 8, .var 16⟩, ⟨0, s.F - 8, 8, .var 7⟩, ⟨0, s.F - 16, 8, .var 15⟩, ⟨0, s.F - 24, 8, .var 14⟩,
    ⟨0, s.F - 32, 8, .var 13⟩, ⟨0, s.F - 40, 8, .var 12⟩, ⟨0, s.F - 48, 8, .var 1⟩]

/-- The copy's two words (ghosts 45, 46). -/
def copyW : List Write := [⟨0, s.copyO, 8, .var 45⟩, ⟨0, s.copyO + 8, 8, .var 46⟩]

/-- The frame. -/
def rs0 : List (Nat × Nat) := [(17, s.F + 8)]

/-- The frame's dirty bytes. -/
def frD : List (Nat × Nat × Nat) := [(0, 0, s.F)]

/-- The loop's head. -/
def lp : Cut2 where
  i := s.iLp
  rs := rs0 s ++ [(20, 16), (25, 16), (26, 16)]
  regs := s.lpR
  words := pushW s
  dirty := frD s
  born := [1, 2, 3]
  bounds := bd0 s
  ro := [1, 2, 3]
  aliases := [(.var 20, 1, 0), (vBOf (.var 20) (.var 21), 2, 0), (vCOf (.var 20) (.var 21), 3, 0)]
  ret := s.iM3

/-- After `median3_rec`: RAX the pivot's address (ghost 28). -/
def m3 : Cut2 where
  i := s.iM3
  rs := rs0 s
  regs := s.m3R
  words := pushW s
  dirty := frD s
  bounds := bd0 s

/-- The pivot's address, `v` plus its offset. -/
def pvA : Sym := .bin .add .W64 (.var 20) (.var 24)

/-- The ancestor pivot (region 2) against the pivot (region 1). -/
def anC (ancBorn : Bool) : Cut2 where
  i := s.iAn
  rs := rs0 s ++ [(29, 16), (23, 16)]
  regs := s.anR
  words := pushW s
  dirty := frD s
  born := if ancBorn then [1, 2] else [1]
  bounds := bd0 s
  ro := [1, 2]
  aliases := [(pvA, 1, 0), (.var 23, 2, 0)]

/-- The ancestor pivot outside the slice the function was called on. -/
def an : Cut2 := anC s false

/-- The ancestor pivot a pivot of the function's own, in its slice. -/
def anB : Cut2 := anC s true

/-- A partition's start at `i`: `v[0..2)` region 1; the pivot region 2, or at `o` in region 1. -/
def pc (i r : Nat) (o : Int) : Cut2 where
  i := i
  rs := rs0 s ++ [(20, 32)] ++ (if r = 2 then [(29, 16)] else [])
  regs := s.anR
  words := pushW s
  dirty := frD s
  born := if r = 2 then [1, 2] else [1]
  bounds := bd0 s
  aliases := [(.var 20, 1, 0), (pvA, r, o)]

def pl0 : Cut2 := pc s s.iPl 1 0
def pl1 : Cut2 := pc s s.iPl 1 16
def plA : Cut2 := pc s s.iPl 2 0
def pe0 : Cut2 := pc s s.iPe 1 0
def pe1 : Cut2 := pc s s.iPe 1 16
def peA : Cut2 := pc s s.iPe 2 0

/-- `v + 16`, the partitioned slice's start. -/
def vb : Sym := .bin .add .W64 (.var 20) (.lit 16)

/-- The element at the count `k`, `vb + 16 k`. -/
def leftOf (k : Sym) : Sym := .bin .add .W64 vb (.bin .shl .W64 k (.lit 4))

/-- A turn's regions: the gap from ghost 31 (`a` bytes); the element at the count region 2, or the gap. -/
def turnRs (a : Nat) (same : Bool) : List (Nat × Nat) :=
  rs0 s ++ [(31, a)] ++ (if same then [] else [(36, 16)])

/-- A turn at `i` with the registers `regs`, the words `w`, the regions `turnRs a same`, the count `k`, the next
element at `o` in region 1. -/
def turn (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write) (a : Nat) (k : Sym) (o : Int)
    (same : Bool) (more : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := turnRs s a same
  regs := regs
  words := w
  dirty := frD s
  born := if same then [1] else [1, 2]
  bounds := bd0 s
  aliases := [(.var 44, 1, o), (leftOf k, if same then 1 else 2, 0)] ++ more

def m1 (same : Bool) : Cut2 := turn s s.iM1 s.m1R (pushW s ++ s.ltW ++ copyW s) 32 (.var 30) 16 same
def m2 (same : Bool) : Cut2 := turn s s.iM2 s.m2R (pushW s ++ s.ltW ++ copyW s) 32 s.k2 0 same
def e1 (same : Bool) : Cut2 := turn s s.iE1 s.e1R (pushW s ++ copyW s) 32 (.var 30) 16 same
def e2 (same : Bool) : Cut2 := turn s s.iE2 s.e2R (pushW s ++ copyW s) 32 s.k2e 0 same

def m1S : Cut2 := m1 s true
def m1A : Cut2 := m1 s false
def m2S : Cut2 := m2 s true
def m2A : Cut2 := m2 s false
def e1S : Cut2 := e1 s true
def e1A : Cut2 := e1 s false
def e2S : Cut2 := e2 s true
def e2A : Cut2 := e2 s false

/-- A tail turn on an element: the gap and the element (region 1, the element ghost 37 at `16`). -/
def tailE (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write) (same : Bool) : Cut2 :=
  turn s i regs w 32 (.var 30) 16 same [(.var 37, 1, 16), (.var 31, 1, 0)]

/-- A tail turn on the copy: the gap (region 1), the copy at `copyO` (ghost 37). -/
def tailC (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write) (same : Bool) : Cut2 :=
  { turn s i regs w 16 (.var 30) 0 same with
    aliases := [(leftOf (.var 30), if same then 1 else 2, 0), (.var 37, 0, s.copyO), (.var 31, 1, 0)] }

def tES : Cut2 := tailE s s.iT s.tR (pushW s ++ s.ltW ++ copyW s) true
def tEA : Cut2 := tailE s s.iT s.tR (pushW s ++ s.ltW ++ copyW s) false
def tCS : Cut2 := tailC s s.iT s.tR (pushW s ++ s.ltW ++ copyW s) true
def tCA : Cut2 := tailC s s.iT s.tR (pushW s ++ s.ltW ++ copyW s) false
def uES : Cut2 := tailE s s.iU s.uR (pushW s ++ copyW s) true
def uEA : Cut2 := tailE s s.iU s.uR (pushW s ++ copyW s) false
def uCS : Cut2 := tailC s s.iU s.uR (pushW s ++ copyW s) true
def uCA : Cut2 := tailC s s.iU s.uR (pushW s ++ copyW s) false

/-- The element at the count `k` (ghost 30), `v + 16 k`. -/
def cntA : Sym := .bin .add .W64 (.var 20) (.bin .shl .W64 (.var 30) (.lit 4))

/-- The pivot back to the count at `i`: `v[0]` region 1, `v[k]` region 2 or region 1. -/
def fin (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write) (zero : Bool) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0 s ++ [(20, 16)] ++ (if zero then [] else [(40, 16)])
  regs := regs
  words := w
  dirty := frD s
  born := if zero then [1] else [1, 2]
  bounds := bd0 s
  aliases := [(.var 20, 1, 0), (cntA, if zero then 1 else 2, 0)]
  ret := ret

def fs0 : Cut2 := fin s s.iFs s.fsR (pushW s ++ s.ltW) true s.iRq
def fsA : Cut2 := fin s s.iFs s.fsR (pushW s ++ s.ltW) false s.iRq
def fe0 : Cut2 := fin s s.iFe s.feR (pushW s) true
def feA : Cut2 := fin s s.iFe s.feR (pushW s) false

/-- After the call on the left part. -/
def rq : Cut2 where
  i := s.iRq
  rs := rs0 s
  regs := s.rqR
  words := pushW s
  dirty := frD s
  bounds := bd0 s

/-- The small sort. -/
def ss : Cut2 where
  i := s.iSs
  rs := rs0 s
  regs := s.ssR
  words := pushW s
  dirty := frD s
  bounds := bd0 s

/-- The cuts' directives. -/
def cuts : List Nat :=
  [s.iLp, s.iM3, s.iAn, s.iPl, s.iPe, s.iM1, s.iM2, s.iT, s.iFs, s.iRq, s.iE1, s.iE2, s.iU, s.iFe, s.iSs]

end

end ProverAsm.Bus.X64.Sort.QsK
