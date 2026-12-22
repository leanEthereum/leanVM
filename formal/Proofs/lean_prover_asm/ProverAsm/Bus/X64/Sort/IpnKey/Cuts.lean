module

public import Elf.X64.Sym.Cfg.Got

/-!
# The cuts of an `ipnsort`'s scan

`ipnsort(v, len)` scans the run at the slice's head before it reverses the run, returns or tail-calls its
`quicksort`. Each monomorph compiles the scan to one shape of cuts (`Shape`), but for its frame (`F` bytes below the
return address), the registers and words each cut keeps, and the directives. The cuts, with their ghosts:
- `entry` (directive 0); `c0` (1): the first two elements (region 1, read only), RDI the slice (ghost 5);
- `dn`, `up`: the scan of a strictly descending, or a non-descending, run at element `i` (ghost 20), its window of
  `rsz` bytes at `ko` (region 1, base ghost 22); the monomorph's compare keeps its own ghosts besides (`ScanElem.G`);
- `fin`: the run is the whole slice.
-/

namespace ProverAsm.Bus.X64.Sort.IpnKey

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A monomorph's scan cuts: the frame's `F` bytes below the return address, the registers and words `c0` keeps
(before any push), the scan's and `fin`'s, the scan's window and its aliases, the directives. -/
structure Shape where
  F : Nat
  c0R : List (Reg64 × Sym)
  c0W : List Write
  scanR : List (Reg64 × Sym)
  finR : List (Reg64 × Sym)
  words : List Write
  rsz : Nat
  al : List (Sym × Nat × Int)
  dnI : Nat
  upI : Nat
  finI : Nat

variable (H : Shape)

/-- The entry: the return address, `F` bytes of frame below it. -/
def entry : Cut2 := Cut2.entry H.F [] [] []

/-- The first two elements (region 1, at the slice). -/
def c0 (sz : Nat) : Cut2 where
  i := 1
  rs := [(17, H.F + 8), (5, 2 * sz)]
  regs := H.c0R
  words := H.c0W
  dirty := [(0, 0, H.F)]
  ro := [1]
  aliases := [(.var 5, 1, 0)]

/-- The scan of a strictly descending run. -/
def dn : Cut2 where
  i := H.dnI
  rs := [(17, H.F + 8), (22, H.rsz)]
  regs := H.scanR
  words := H.words
  dirty := [(0, 0, H.F)]
  ro := [1]
  aliases := H.al

/-- The scan of a non-descending run. -/
def up : Cut2 := { dn H with i := H.upI }

/-- The scan's cut: a strictly descending run's, or a non-descending one's. -/
def scanCut : Bool → Cut2
  | true => dn H
  | false => up H

/-- The run is the whole slice. -/
def fin : Cut2 where
  i := H.finI
  rs := [(17, H.F + 8)]
  regs := H.finR
  words := H.words
  dirty := [(0, 0, H.F)]

/-- The quicksort's limit, as the code computes it from the length: `2 ⌊log₂ (n | 1)⌋`. -/
def limS : Sym :=
  .bin .xor .W32 (.bin .add .W32 (.un .clz .W64 (.bin .or .W64 (.var 4) (.lit 1)))
    (.un .clz .W64 (.bin .or .W64 (.var 4) (.lit 1)))) (.lit 126)

/-! ## The monomorphs by a key word

`ipnsort<(usize, Placement)>` and `ipnsort<Range<usize>>` compare the word at `ko` in each element, and compile the
scan alike, without a push: the frame (region 0) is the return address alone. Their scan keeps RAX, RCX the first two
keys (ghosts 18, 19), R9 the key before `i` (21), RDX `i`, R8 `i`'s key's word (region 1, `8` bytes). -/

/-- The return address. -/
def keyRetW : List Write := [⟨0, 0, 8, .var 16⟩]

/-- The callee-saved registers, which the function keeps. -/
def keySaved : List (Reg64 × Sym) :=
  [(.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

/-- The registers every cut has: RSP at the return address, the slice and its length. -/
def keyBase : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rsi, .var 4)] ++ keySaved ++ [(.rdi, .var 5)]

/-- The cuts, at directives `9`, `20` and `33`. -/
def keyShape : Shape where
  F := 0
  c0R := keyBase
  c0W := keyRetW
  scanR := keyBase ++ [(.rax, .var 18), (.rcx, .var 19), (.rdx, .var 20), (.r9, .var 21), (.r8, .ptr 1 0)]
  finR := keyBase ++ [(.rax, .var 18), (.rcx, .var 19)]
  words := keyRetW
  rsz := 8
  al := []
  dnI := 9
  upI := 20
  finI := 33

end

end ProverAsm.Bus.X64.Sort.IpnKey
