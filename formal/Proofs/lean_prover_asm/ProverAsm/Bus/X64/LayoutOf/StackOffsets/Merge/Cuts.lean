module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure03

/-!
# `bidirectional_merge`'s cuts

`bidirectional_merge(v, len, dst, is_less)` for `stack_offsets`' closure, as the ingested code
`ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code`: one loop of `len / 2` iterations,
each writing the next word from the front and the next from the back; for an odd `len` the middle
word after it; then the check that the two merges met.

The frame (region 0) is the six pushes and 24 bytes of locals below the return address, 72 bytes
(80 with it): `len` at offset 0, the back's first word `dst + 8 (len - 1)` at 8, `-(len / 2)` at 16.
Region 1 is the closure's reference to `sizes` at RCX: `sizes`' pointer and length, read only.

The cuts, with their directives:
- `entry` (0): the frame, the closure;
- `lh` (22): the loop's head. The four words it reads (`left`, `right`, `left_rev`, `right_rev`,
  regions 2 to 5, read only, which may overlap) and the two it writes (`dst` at RDX, region 6; the
  back's at `dst + 8 (len - 1) - 8 i`, region 7). Ghosts: 19 to 22 the four words' addresses, 23 RDX,
  24 R12 (`-i`), 25 and 26 the frame's locals, 31 the back's word;
- `lb` (30): after the bounds checks of `*right` and `*left` (ghosts 33, 34): the four words' sizes
  (regions 8 to 11, read only, at `sizes.ptr + 8 x`, ghosts 27 to 30). A region's address read from
  memory is a ghost the edge into the cut sets, so the sizes need a cut of their own;
- `x` (76): the loop's exit: `left`, `right`, `left_rev`, `right_rev`, RDX (ghosts 19 to 23);
- `o` (96): an odd `len`'s middle word: `left` and `right` (regions 1 and 2, read only), one of
  which it copies (`left` if the left run is not done), and the word it writes (region 3, at RDX);
  R10 and R11 the runs' ends (ghosts 21, 22).

The panic blocks are cuts too (`panics`): their paths end before the `call`. A bounds check's is
refuted by the words' bounds, `panic_on_ord_violation`'s by the merges' meeting.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry: the frame, the closure's reference at RCX (read only). -/
def entry : Cut2 := Cut2.entry 72 [(2, 16)] [] [] 0 [1]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 72, 8, .var 16⟩, ⟨0, 64, 8, .var 7⟩, ⟨0, 56, 8, .var 15⟩, ⟨0, 48, 8, .var 14⟩,
    ⟨0, 40, 8, .var 13⟩, ⟨0, 32, 8, .var 12⟩, ⟨0, 24, 8, .var 1⟩]

/-- The frame's locals: `len`, the back's first word, `-(len / 2)`. -/
def localW : List Write := [⟨0, 0, 8, .var 4⟩, ⟨0, 8, 8, .var 25⟩, ⟨0, 16, 8, .var 26⟩]

/-- The address of `sizes[x]`, `sizes`' pointer read from the closure's reference (region 1). -/
def sizeAt (x : Sym) : Sym := .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 x (.lit 8))

/-- The back's word: `dst + 8 (len - 1)` plus `8 R12`. -/
def backAt : Sym := .bin .add .W64 (.var 25) (.bin .mul .W64 (.var 24) (.lit 8))

/-- The loop's head's regions: the frame, the closure's reference, the four words it reads, the two
it writes. -/
def rsL : List (Nat × Nat) :=
  [(17, 80), (2, 16), (19, 8), (20, 8), (21, 8), (22, 8), (23, 8), (31, 8)]

/-- The loop's head's registers. -/
def regsL : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rcx, .ptr 1 0), (.rdi, .ptr 2 0), (.rbx, .ptr 3 0), (.r10, .ptr 4 0),
    (.r11, .ptr 5 0), (.rdx, .ptr 6 0), (.r12, .var 24)]

/-- The loop's head: `left`, `right`, `left_rev`, `right_rev` (regions 2 to 5, read only), `dst`'s
words from the front (region 6, at RDX) and from the back (region 7). -/
def lh : Cut2 where
  i := 22
  rs := rsL
  regs := regsL
  words := pushW ++ localW
  dirty := [(0, 0, 72)]
  ro := [1, 2, 3, 4, 5]
  aliases := [(backAt, 7, 0)]

/-- After the bounds checks of `*right` (RAX, ghost 33) and `*left` (R8, ghost 34): the four words'
sizes (regions 8 to 11, read only). -/
def lb : Cut2 where
  i := 30
  rs := rsL ++ [(27, 8), (28, 8), (29, 8), (30, 8)]
  regs := regsL ++ [(.rax, .var 33), (.r8, .var 34)]
  words := pushW ++ localW
  dirty := [(0, 0, 72)]
  ro := [1, 2, 3, 4, 5, 8, 9, 10, 11]
  aliases := [(backAt, 7, 0), (sizeAt (.var 34), 8, 0), (sizeAt (.var 33), 9, 0),
    (sizeAt (.load 4 0 8), 10, 0), (sizeAt (.load 5 0 8), 11, 0)]

/-- The loop's exit: `left`, `right`, `left_rev`, `right_rev`, RDX. -/
def x : Cut2 where
  i := 76
  rs := [(17, 80)]
  regs := [(.rsp, .ptr 0 0), (.rdi, .var 19), (.rbx, .var 20), (.r10, .var 21), (.r11, .var 22),
    (.rdx, .var 23)]
  words := pushW ++ [⟨0, 0, 8, .var 4⟩]
  dirty := [(0, 0, 72)]

/-- An odd `len`'s middle word: the words it may copy, `left` and `right` (regions 1 and 2, read
only), the word it writes (region 3). -/
def o : Cut2 where
  i := 96
  rs := [(17, 80), (19, 8), (20, 8), (23, 8)]
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rbx, .ptr 2 0), (.r10, .var 21), (.r11, .var 22),
    (.rdx, .ptr 3 0)]
  words := pushW
  dirty := [(0, 0, 72)]
  ro := [1, 2]

/-- The panic blocks: `panic_on_ord_violation`, then the two bounds checks'. -/
def panics : List Nat := [116, 118, 123]

/-- The cuts' directives. -/
def cuts : List Nat := lh.i :: lb.i :: x.i :: o.i :: panics

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge
