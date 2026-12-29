module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure06

/-!
# `quicksort`'s cuts

`core::slice::sort::stable::quicksort::quicksort(v, scratch, limit, left_ancestor_pivot, is_less)`
for `stack_offsets`' closure, as the ingested code
`ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code`. Directive numbers are the code's
(`code[i]`), labels and alignments counted.

The frame (region 0) is the six pushes, 72 bytes of locals and a callee's return slot below the
return address: 128 bytes, 136 with it. A local at `x(%rsp)` is at the frame's offset `x + 8`.
Region 1 is `memcpy`'s GOT slot. The closure `&mut F` comes as a stack argument, the word above the
return address: region 2 (ghost 19, the frame's offset 136), read only. Its word `e` (ghost 20) is
the closure's address, region 3, whose word `c` (ghost 21) is the address of the captured `sizes`'
pointer and length, region 4. A region's base must be a ghost an edge sets from the source cut's
regions, so the entry places them in three steps, `c0` to `c2`; every later cut has the five
(`rs0`). A value the code reads from memory and keeps in a register is a ghost too, set by the edges
where it is read: `c` (42), `sizes`' pointer and length (43, 44).

`v` and the scratch are the function's outer memory: a region in them is born (`Cut2.born`), and
the callees write them.

The cuts, with their directives:
- `entry` (0); `c0` (8), `c1` (9), `c2` (10): the stack argument, then `e`, then `c`;
- `25`: the partition loop's head, its cuts in `CutsP` (`partCuts`);
- `ss` (618): the small sort, at most `32` words. RBP the slice `v` (ghost 22), R13 its length `n`
  (ghost 23), RBX the scratch (ghost 3, the entry's RDX);
- `k1` to `k6` (636, 642, 647, 654, 661, 666): from `16` words, after the calls of the presort: two
  `sort8_stable`s, each two `sort4_stable`s and a `bidirectional_merge`;
- `s4` (671): below `16` words; `j1`, `j2` (685, 690): from `8`, after its two `sort4_stable`s;
- `t1` (692): below `8` words, `v[0]` and `v[n / 2]` (regions 5, 6) copied to the scratch's words
  `0` and `n / 2` (regions 7, 8);
- `ia` (720), `ib` (728), `z1` (711), `ic` (744), `id` (747): the insertion of the first half's words
  past the presorted ones into the scratch: the head, after the bounds checks, the hole at `0`, the
  inner loop's read and its bounds check;
- `ja` (792), `jb` (801), `z2` (780), `jc` (818), `jd` (821): the same for the second half;
- `x` (841): the return; `bidirectional_merge` of the two halves from the scratch into `v` returns
  to it.

The panic blocks are cuts too (`panics`): their paths end before the `call`, refuted by the words'
bounds.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The GOT slot `quicksort` calls through. -/
def syms : List Label := ["memcpy"]

/-- The GOT slot's word. -/
def gotW : List Write := gotWords 0 syms

/-- The entry: the frame, `memcpy`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot 128 [] syms

/-- The GOT slot's label region. -/
def labels0 : List (Label × Nat) := [(gotLabel "memcpy", 1)]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 128, 8, .var 16⟩, ⟨0, 120, 8, .var 7⟩, ⟨0, 112, 8, .var 15⟩, ⟨0, 104, 8, .var 14⟩,
    ⟨0, 96, 8, .var 13⟩, ⟨0, 88, 8, .var 12⟩, ⟨0, 80, 8, .var 1⟩]

/-- The arguments at the entry, which `c0` to `c2` keep. -/
def argR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, .var 5), (.rsi, .var 4), (.rdx, .var 3), (.rcx, .var 2), (.r8, .var 8),
    (.r9, .var 9)]

/-- The stack argument at `rsp + 8`, region 2. -/
def stackA : List (Sym × Nat × Int) := [(.ptr 0 136, 2, 0)]

/-- After the prologue: the stack argument (region 2). -/
def c0 : Cut2 where
  i := 8
  rs := [(17, 136), (18, 8), (19, 8)]
  regs := argR
  words := pushW ++ gotW
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := [1, 2]
  aliases := stackA

/-- The closure's address `e` (region 3), the stack argument's word. -/
def c1 : Cut2 where
  i := 9
  rs := [(17, 136), (18, 8), (19, 8), (20, 8)]
  regs := argR
  words := pushW ++ gotW ++ [⟨0, 32, 8, .var 9⟩]
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := [1, 2, 3]
  aliases := stackA ++ [(.load 2 0 8, 3, 0)]

/-- The regions every later cut has: the frame, the GOT slot, the stack argument, `e`, `c`. -/
def rs0 : List (Nat × Nat) := [(17, 136), (18, 8), (19, 8), (20, 8), (21, 16)]

/-- The read-only regions every later cut has. -/
def ro0 : List Nat := [1, 2, 3, 4]

/-- How every later cut reaches the closure: the stack argument's word is `e`, `e`'s is `c`. -/
def clos : List (Sym × Nat × Int) := stackA ++ [(.load 2 0 8, 3, 0), (.load 3 0 8, 4, 0)]

/-- `clos`, and ghost 42 is `c`. -/
def clos2 : List (Sym × Nat × Int) := clos ++ [(.var 42, 4, 0)]

/-- The captured `sizes` (region 4), `e`'s word. -/
def c2 : Cut2 where
  i := 10
  rs := rs0
  regs := argR
  words := pushW ++ gotW ++ [⟨0, 32, 8, .var 9⟩, ⟨0, 48, 4, .un (.trunc) .W32 (.var 8)⟩]
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := ro0
  aliases := clos2

/-- `a + b`. -/
def add64 (a b : Sym) : Sym := .bin .add .W64 a b

/-- `8 x`. -/
def mul8 (x : Sym) : Sym := .bin .mul .W64 x (.lit 8)

/-- `-8`. -/
def m8 : Sym := .lit 18446744073709551608

/-- `-16`. -/
def m16 : Sym := .lit 18446744073709551600

/-- `c` in a register: ghost 42, region 4's base by the alias `clos2`. A value the code reads from
memory and keeps is a ghost the edges set where it is read. -/
def cAddr : Sym := .var 42

/-- `sizes`' pointer and length, `c`'s words, in registers: ghosts 43 and 44. -/
def szPtr : Sym := .var 43
def szLen : Sym := .var 44

/-- The address of `sizes[x]`. -/
def sizeAt (x : Sym) : Sym := add64 szPtr (mul8 x)

/-- `n / 2`. -/
def half : Sym := .bin .shr .W64 (.var 23) (.lit 1)

/-- The scratch's word `n`: where the 16-word presort sorts its runs. -/
def scrN : Sym := add64 (.var 3) (mul8 (.var 23))

/-- The small sort's registers: RSP the frame, RBP `v` (ghost 22), R13 `n` (ghost 23), RBX the
scratch. -/
def smallR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 22), (.r13, .var 23), (.rbx, .var 3)]

/-- The words every cut knows: the pushes, the GOT slot, the scratch's length `k`. -/
def words0 : List Write := pushW ++ gotW ++ [⟨0, 40, 8, .var 2⟩]

/-- The small sort's words: `c` in the frame. -/
def wordsS : List Write := words0 ++ [⟨0, 32, 8, cAddr⟩]

/-- A cut of the small sort with the regions `rs0` and `c` in the frame. -/
def smallCut (i ret : Nat) (regs : List (Reg64 × Sym)) (w : List Write := []) : Cut2 where
  i := i
  rs := rs0
  regs := smallR ++ regs
  words := wordsS ++ w
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := ro0
  aliases := clos2
  ret := ret

/-- The small sort: `v` (ghost 22) of `n` (ghost 23) words, at most `32`. -/
def ss : Cut2 where
  i := 618
  rs := rs0
  regs := smallR
  words := words0
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := ro0
  aliases := clos2
  ret := 636

/-- The 16-word presort's calls: R15 `n / 2`, R14 `c`, R12 the scratch's word `n`, then `n + 8`. -/
def presR (r12 : Sym) : List (Reg64 × Sym) := [(.r15, half), (.r14, cAddr), (.r12, r12)]

def k1 : Cut2 := smallCut 636 642 (presR scrN)
def k2 : Cut2 := smallCut 642 647 (presR scrN)
def k3 : Cut2 := smallCut 647 654 (presR scrN)
def k4 : Cut2 := smallCut 654 661 (presR (add64 scrN (.lit 64)))
def k5 : Cut2 := smallCut 661 666 (presR (add64 scrN (.lit 64)))
def k6 : Cut2 := smallCut 666 841 (presR (add64 scrN (.lit 64)))

/-- `v`'s word `n / 2`. -/
def vHalf : Sym := add64 (.var 22) (mul8 half)

/-- Below `16` words: R15 `n / 2`, RAX `c`; `sort4_stable` (`n ≥ 8`) returns to 685. -/
def s4 : Cut2 := smallCut 671 685 [(.r15, half), (.rax, cAddr)]

/-- The 8-word presort's calls: R14 `v`, R12 `v`'s word `n / 2`, RBP `c`. -/
def j1 : Cut2 where
  i := 685
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbp, cAddr), (.r13, .var 23), (.rbx, .var 3), (.r15, half),
    (.r14, .var 22), (.r12, vHalf)]
  words := wordsS
  dirty := [(0, 0, 128)]
  labels := labels0
  ro := ro0
  aliases := clos2
  ret := 690

def j2 : Cut2 := { j1 with i := 690, ret := 841 }

/-- Below `8` words: `v[0]`, `v[n / 2]` (regions 5, 6, ghost 24 the latter), the
scratch's words `0` and `n / 2` (regions 7, 8, ghost 25 the latter). -/
def t1 : Cut2 where
  i := 692
  rs := rs0 ++ [(22, 8), (24, 8), (3, 8), (25, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 22), (.r13, .var 23), (.rbx, .var 3), (.r15, half),
    (.r14, .var 22), (.r12, .var 24), (.rcx, .var 25)]
  words := wordsS
  dirty := [(0, 0, 128)]
  born := [5, 6, 7, 8]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(.var 22, 5, 0), (.var 24, 6, 0), (.var 3, 7, 0), (.var 25, 8, 0)]
  ret := 841

/-- The first half's insertion: R15 `n / 2`, RDX `i` (ghost 24), RCX `8 i` (ghost 25), RAX and RSI
`sizes`' pointer and length. -/
def insR : List (Reg64 × Sym) :=
  [(.r15, half), (.rdx, .var 24), (.rcx, .var 25), (.rax, szPtr), (.rsi, szLen)]

/-- The presorted length (ghost 32) in the frame. -/
def presW : List Write := [⟨0, 24, 8, .var 32⟩]

/-- The first half's head: `v[i]` (region 5, ghost 26), the scratch's words `i - 1`
and `i` (region 6, ghost 27). -/
def ia : Cut2 where
  i := 720
  rs := rs0 ++ [(26, 8), (27, 16)]
  regs := smallR ++ insR
  words := wordsS ++ presW
  dirty := [(0, 0, 128)]
  born := [5, 6]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(add64 (.var 22) (mul8 (.var 24)), 5, 0), (add64 (.var 3) (mul8 (.var 24)), 6, 8)]
  ret := 841

/-- After the bounds checks: R12 `v[i]` (ghost 30), RDI the scratch's word `i - 1` (ghost 31), their
sizes' words (regions 7, 8, ghosts 28, 29). -/
def ib : Cut2 where
  i := 728
  rs := ia.rs ++ [(28, 8), (29, 8)]
  regs := ia.regs ++ [(.r12, .var 30), (.rdi, .var 31)]
  words := ia.words ++ [⟨6, 8, 8, .var 30⟩]
  dirty := [(0, 0, 128)]
  born := [5, 6]
  labels := labels0
  ro := ia.ro ++ [7, 8]
  aliases := ia.aliases ++ [(sizeAt (.var 30), 7, 0), (sizeAt (.var 31), 8, 0), (add64 (.var 3) (.var 25), 6, 8)]
  ret := 841

/-- The hole at the scratch's word `0`: R12 `v[i]` (ghost 30), the word (region 5). -/
def z1 : Cut2 where
  i := 711
  rs := rs0 ++ [(3, 8)]
  regs := smallR ++ insR ++ [(.r12, .var 30)]
  words := wordsS ++ presW
  dirty := [(0, 0, 128)]
  born := [5]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(.var 3, 5, 0)]
  ret := 841

/-- The inner loop's read, the hole at `j ≥ 2` (R9 `8 j`, ghost 33): R8 `v[i]`'s size (ghost 34), the
scratch's words `j - 2` and `j - 1` (region 5, ghost 35). -/
def ic : Cut2 where
  i := 744
  rs := rs0 ++ [(35, 16)]
  regs := smallR ++ insR ++ [(.r12, .var 30), (.r8, .var 34), (.r9, .var 33)]
  words := wordsS ++ presW
  dirty := [(0, 0, 128)]
  born := [5]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(add64 (.var 3) (.var 33), 5, 16)]
  ret := 841

/-- After the bounds check: RDI the scratch's word `j - 2` (ghost 37), its size's word (region 6,
ghost 36). -/
def id : Cut2 where
  i := 747
  rs := ic.rs ++ [(36, 8)]
  regs := ic.regs ++ [(.rdi, .var 37)]
  words := ic.words
  dirty := [(0, 0, 128)]
  born := [5]
  labels := labels0
  ro := ic.ro ++ [6]
  aliases := ic.aliases ++ [(sizeAt (.var 37), 6, 0),
    (add64 (.var 3) (add64 m8 (.var 33)), 5, 8)]
  ret := 841

/-- The scratch's word `n / 2`. -/
def scrH : Sym := add64 (.var 3) (mul8 half)

/-- The second half's words in the frame: the scratch's word `n / 2`, `v`, `v`'s word `n / 2`,
`n - n / 2`, the presorted length (ghost 32), `c`. -/
def wordsH : List Write :=
  pushW ++ gotW ++ [⟨0, 16, 8, scrH⟩, ⟨0, 40, 8, .var 22⟩, ⟨0, 48, 8, add64 (.var 22) (mul8 half)⟩,
    ⟨0, 56, 8, .bin .sub .W64 (.var 23) half⟩, ⟨0, 24, 8, .var 32⟩, ⟨0, 32, 8, cAddr⟩]

/-- The second half's registers: R15 `i` (ghost 24), R9 `8 p` (ghost 25), RCX and RDX the loop's
counters (ghosts 26, 27), R8 and RSI `sizes`' pointer and length. -/
def insR2 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r13, .var 23), (.r15, .var 24), (.r9, .var 25),
    (.rcx, .var 26), (.rdx, .var 27), (.r8, szPtr), (.rsi, szLen)]

/-- The second half's head: `v[n / 2 + i]` (region 5, ghost 28), the scratch's words
`n / 2 + i - 1` and `n / 2 + i` (region 6, ghost 29). -/
def ja : Cut2 where
  i := 792
  rs := rs0 ++ [(28, 8), (29, 16)]
  regs := insR2 ++ [(.rbp, .var 22), (.rdi, scrH)]
  words := wordsH
  dirty := [(0, 0, 128)]
  born := [5, 6]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(add64 (add64 (.var 22) (mul8 half)) (mul8 (.var 24)), 5, 0),
    (add64 scrH (mul8 (.var 24)), 6, 8)]
  ret := 841

/-- After the bounds checks: R12 the word (ghost 33), RDI the scratch's word before it (ghost 34),
their sizes' words (regions 7, 8, ghosts 30, 31). -/
def jb : Cut2 where
  i := 801
  rs := ja.rs ++ [(30, 8), (31, 8)]
  regs := insR2 ++ [(.rbp, .var 22), (.r12, .var 33), (.rdi, .var 34)]
  words := wordsH ++ [⟨6, 8, 8, .var 33⟩]
  dirty := [(0, 0, 128)]
  born := [5, 6]
  labels := labels0
  ro := ja.ro ++ [7, 8]
  aliases := ja.aliases ++ [(sizeAt (.var 33), 7, 0), (sizeAt (.var 34), 8, 0),
    (add64 (.var 27) (.var 25), 6, 8)]
  ret := 841

/-- The hole at the second half's first word: R12 the word (ghost 33), the scratch's word `n / 2`
(region 5). -/
def z2 : Cut2 where
  i := 780
  rs := rs0 ++ [(35, 8)]
  regs := insR2 ++ [(.r12, .var 33)]
  words := wordsH
  dirty := [(0, 0, 128)]
  born := [5]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(scrH, 5, 0)]
  ret := 841

/-- The second half's inner read: R11 the hole less `8 p` (ghost 36), R10 its counter (ghost 37), R12
the word (33), RBP its size (38); the scratch's two words before the hole (region 5, ghost 39). -/
def jc : Cut2 where
  i := 818
  rs := rs0 ++ [(39, 16)]
  regs := insR2 ++ [(.r12, .var 33), (.rbp, .var 38), (.r11, .var 36), (.r10, .var 37)]
  words := wordsH
  dirty := [(0, 0, 128)]
  born := [5]
  labels := labels0
  ro := ro0
  aliases := clos2 ++ [(add64 (.var 36) (.var 25), 5, 16)]
  ret := 841

/-- After the bounds check: RDI the word before the hole (ghost 40), its size's word (region 6,
ghost 41). -/
def jd : Cut2 where
  i := 821
  rs := jc.rs ++ [(41, 8)]
  regs := jc.regs ++ [(.rdi, .var 40)]
  words := wordsH
  dirty := [(0, 0, 128)]
  born := [5]
  labels := labels0
  ro := ro0 ++ [6]
  aliases := jc.aliases ++ [(sizeAt (.var 40), 6, 0),
    (add64 (add64 m8 (.var 36)) (.var 25), 5, 8),
    (add64 (.var 25) (add64 m8 (.var 36)), 5, 8)]
  ret := 841

/-- The return: the frame. -/
def x : Cut2 where
  i := 841
  rs := [(17, 136)]
  regs := [(.rsp, .ptr 0 8)]
  words := pushW
  dirty := [(0, 0, 128)]

/-- The panic blocks: `panic_fmt`, then the bounds checks', the partition's (857) and its abort (889). -/
def panics : List Nat := [851, 861, 865, 870, 885, 891, 896, 901, 857, 889]

/-- The partition loop's cuts after its head (`CutsP`). -/
def partCuts : List Nat :=
  [47, 82, 97, 109, 116, 149, 153, 164, 180, 196, 214, 230, 234, 246, 255, 270, 296, 323, 338, 360, 365,
    392, 396, 407, 423, 439, 457, 477, 484, 488, 507, 524, 548, 574, 590, 606, 615]

/-- The cuts' directives. -/
def cuts : List Nat :=
  [c0.i, c1.i, c2.i, 25, ss.i, k1.i, k2.i, k3.i, k4.i, k5.i, k6.i, s4.i, j1.i, j2.i, t1.i, ia.i, ib.i,
    z1.i, ic.i, id.i, z2.i, ja.i, jb.i, jc.i, jd.i, x.i] ++ panics ++ partCuts


/-! ## The edges' ghosts -/

/-- Where a walk from a cut may write: the frame below the return address and the cut's born regions,
whole. -/
def writable (A : Cut2) : List (Nat × Nat × Nat) :=
  (0, 0, 128) :: A.born.map fun r => (r, 0, Cfg.sizeAt A.toCut r)

/-- The edge into `c0`: the stack argument, at the frame's offset 136. -/
def σC0 : List (Nat × Sym) := [(19, .ptr 0 136)]

/-- The edge into `c1`: `e`, the stack argument's word. -/
def σC1 : List (Nat × Sym) := [(20, .load 2 0 8)]

/-- The edge into `c2`: `c`, `e`'s word, as a region's base and as a value. -/
def σC2 : List (Nat × Sym) := [(21, .load 3 0 8), (42, .load 3 0 8)]

/-- The edge into the small sort: `v`, `n`. -/
def σSs : List (Nat × Sym) := [(22, .var 5), (23, .var 4)]

/-- An edge whose leaf has read `c` again. -/
def σSc : List (Nat × Sym) := [(42, .load 3 0 8)]

/-- An edge whose leaf has read `sizes`' pointer and length again. -/
def σSz : List (Nat × Sym) := [(43, .load 4 0 8), (44, .load 4 8 8)]

/-- The edge into `t1`: `v`'s and the scratch's words `n / 2`. -/
def σT1 : List (Nat × Sym) := [(24, vHalf), (25, scrH)]

/-- The edge into the first half's insertion, `i` words presorted. -/
def σIa (i : Nat) : List (Nat × Sym) :=
  [(24, .lit i), (25, .lit (8 * i)), (26, add64 (.var 22) (.lit (8 * i))),
    (27, add64 (.var 3) (.lit (8 * i - 8))), (32, .lit i)] ++ σSz

/-- The first half's next word. -/
def σIaN : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.var 24) (.lit 1)), (25, .bin .add .W64 (.lit 8) (.var 25)),
    (26, add64 (.var 26) (.lit 8)), (27, add64 (.var 27) (.lit 8))]

/-- The edge into `ib`: the two words, their sizes' addresses. -/
def σIb : List (Nat × Sym) :=
  [(28, sizeAt (.load 5 0 8)), (29, sizeAt (.load 6 0 8)), (30, .load 5 0 8), (31, .load 6 0 8)]

/-- The edge into the first half's inner loop: the hole `8 i`, the word's size, the two words
before the hole. -/
def σIc : List (Nat × Sym) :=
  [(33, .var 25), (34, .load 7 0 8), (35, add64 (add64 (.var 3) (.var 25)) m16)]

/-- The edge into `id`: the word before the hole, its size's address. -/
def σId : List (Nat × Sym) := [(36, sizeAt (.load 5 0 8)), (37, .load 5 0 8)]

/-- The hole one word left. -/
def σIdc : List (Nat × Sym) := [(33, .bin .add .W64 m8 (.var 33)), (35, add64 (.var 35) m8)]

/-- The edge into the second half's insertion, `pres` words presorted (`pres8` their bytes, as the
code computes them). -/
def σJa (pres pres8 : Sym) : List (Nat × Sym) :=
  [(24, pres), (25, pres8), (26, .lit 8), (27, scrH),
    (28, add64 (add64 (.var 22) (mul8 half)) (mul8 pres)),
    (29, add64 (add64 scrH (mul8 pres)) m8), (32, pres)] ++ σSz

/-- The presorted length as `ib`, `z1` and `id` have it, and its bytes. -/
def σJaG : List (Nat × Sym) := σJa (.var 32) (.un .trunc .W32 (.bin .mul .W64 (.var 32) (.lit 8)))

/-- The second half's next word. -/
def σJaN : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.var 24) (.lit 1)), (26, .bin .add .W64 m8 (.var 26)),
    (27, .bin .add .W64 (.lit 8) (.var 27)), (28, add64 (.var 28) (.lit 8)),
    (29, add64 (.var 29) (.lit 8))]

/-- The edge into `jb`: the two words, their sizes' addresses. -/
def σJb : List (Nat × Sym) :=
  [(30, sizeAt (.load 5 0 8)), (31, sizeAt (.load 6 0 8)), (33, .load 5 0 8), (34, .load 6 0 8)]

/-- The edge into `z2`: the second half's first scratch word. -/
def σZ2 : List (Nat × Sym) := [(35, scrH)]

/-- The edge into the second half's inner loop: its counters, the word's size, the two words before
the hole. -/
def σJc : List (Nat × Sym) :=
  [(36, .var 27), (37, .var 26), (38, .load 7 0 8), (39, add64 (add64 (.var 27) (.var 25)) m16)]

/-- The edge into `jd`: the word before the hole, its size's address. -/
def σJd : List (Nat × Sym) := [(40, .load 5 0 8), (41, sizeAt (.load 5 0 8))]

/-- The hole one word left. -/
def σJdc : List (Nat × Sym) :=
  [(36, .bin .add .W64 m8 (.var 36)), (37, .bin .add .W64 (.lit 8) (.var 37)), (39, add64 (.var 39) m8)]

/-- A call's arguments: RSP the frame's base, RDI, RSI, RDX, RCX. -/
def Args (S : SState) (rdi rsi rdx rcx : Sym) : Prop :=
  S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some rdi ∧ S.reg .rsi = some rsi ∧
    S.reg .rdx = some rdx ∧ S.reg .rcx = some rcx

instance (S : SState) (rdi rsi rdx rcx : Sym) : Decidable (Args S rdi rsi rdx rcx) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A leaf writes `v` over the word at `off` of region `r`. -/
def WritesW (S : SState) (r off : Nat) (v : Sym) : Prop := ∀ t < 8, findWrite r (off + t) S.mem = some (v, t)

instance (S : SState) (r off : Nat) (v : Sym) : Decidable (WritesW S r off v) :=
  inferInstanceAs (Decidable (∀ t < 8, _))

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
