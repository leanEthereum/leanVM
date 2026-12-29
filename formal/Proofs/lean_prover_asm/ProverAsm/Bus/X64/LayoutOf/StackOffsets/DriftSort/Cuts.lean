module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Div
public import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure05

/-!
# `drift::sort`'s cuts

`core::slice::sort::stable::drift::sort(v, scratch, eager_sort, is_less)` for `stack_offsets`'
closure, as the ingested code `ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code`.
Directive numbers are the code's (`code[i]`), labels and alignments counted.

The frame (region 0) is the six pushes, 760 bytes of locals and a callee's return slot below the
return address: 816 bytes, 824 with it. A local at `x(%rsp)` is at the frame's offset `x + 8`; the run
stack's lengths are at 240 (`232(%rsp)`, 66 words), its depths at 174 (`166(%rsp)`, 66 bytes).
Region 1 is `memcpy`'s GOT slot. The closure `&mut F` comes in R9: region 2 (ghost 19), read only.
Its word `c` (ghost 20) is the address of the captured `sizes`' pointer and length, region 3. A value
the code reads from memory and keeps in a register is a ghost too, set by the edges where it is read:
`sizes`' pointer and length and `c` (66 to 68).

`v` and the scratch are the function's outer memory: a region in them is born (`Cut2.born`), and the
callees write them.

The entry divides `2^62 - 1 + len` by `len` (`scale_factor`, ghost 21; `div` stops the walks, its
results the ghosts 21 and 22). A run is encoded as `2 len + sorted`.

The cuts, with their directives:
- `entry` (0); `c0` (8), `c1` (9): `e`, then `c`;
- `hd` (84): a run's creation from the scan (ghost 23), the rest (24) at R13, the previous run (25),
  the stack's length (26), the good run's length (27) in the frame;
- `f` (127), `f1` (137): `find_existing_run` from two words, after their bounds checks; `a0`, `a1`
  (176, 182) the non-descending scan, `d0`, `d1` (201, 207) the strictly descending one; `rn` (224)
  the run's end; `sw` (161) and `rv` (249) the reverse, a word and eight words at a time;
- `q1r` (106): after eager `quicksort` of `min rest 32` words;
- `dp` (269): the run's depth; `mh` (314), `mh2` (319): the merge loop's head;
- `m51` (338): a merge of the top run and the right run: logical when both unsorted and fitting in
  the scratch, else `quicksort` of either unsorted (`qa` 352, `ql` 371, `qb` 376, `qr` 394) and the
  physical merge (`cp` 398): `memcpy` of the shorter run into the scratch (`mc` 420), then the merge
  from the end (`md` 428, `md1` 435) or from the start (`mu` 462, `mu1` 469), the rest copied back by
  `memcpy` (`mf` 305);
- `ps` (494): the push; the final `quicksort` of `v` when its one run is unsorted; `x` (517): the
  return.

The panic blocks are cuts too (`panics`): their paths end before the `call`, refuted by the words'
bounds.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The GOT slot `drift::sort` calls through. -/
def syms : List Label := ["memcpy"]

/-- The GOT slot's word. -/
def gotW : List Write := gotWords 0 syms

/-- The entry: the frame, `memcpy`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot 816 [] syms

/-- The GOT slot's label region. -/
def labels0 : List (Label × Nat) := [(gotLabel "memcpy", 1)]

/-- `a + b`. -/
def add64 (a b : Sym) : Sym := .bin .add .W64 a b

/-- `8 x`. -/
def mul8 (x : Sym) : Sym := .bin .mul .W64 x (.lit 8)

/-- `x >> 1`. -/
def shr1 (x : Sym) : Sym := .bin .shr .W64 x (.lit 1)

/-- `-8`. -/
def m8 : Sym := .lit 18446744073709551608

/-- `-32`. -/
def m32 : Sym := .lit 18446744073709551584

/-- `2 x + 1`: a sorted run of `x` words, encoded. -/
def sortedS (x : Sym) : Sym := add64 (.bin .mul .W64 x (.lit 2)) (.lit 1)

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 816, 8, .var 16⟩, ⟨0, 808, 8, .var 7⟩, ⟨0, 800, 8, .var 15⟩, ⟨0, 792, 8, .var 14⟩,
    ⟨0, 784, 8, .var 13⟩, ⟨0, 776, 8, .var 12⟩, ⟨0, 768, 8, .var 1⟩]

/-- The arguments at the entry, which `c0` and `c1` keep. -/
def argR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, .var 5), (.rsi, .var 4), (.rdx, .var 3), (.rcx, .var 2), (.r8, .var 8),
    (.r9, .var 9)]

/-- After the prologue: the closure `e` (region 2, ghost 19), R9. -/
def c0 : Cut2 where
  i := 8
  rs := [(17, 824), (18, 8), (19, 8)]
  regs := argR
  words := pushW ++ gotW
  dirty := [(0, 0, 816)]
  labels := labels0
  ro := [1, 2]
  aliases := [(.var 9, 2, 0)]

/-- The regions every later cut has: the frame, the GOT slot, `e`, `c`. -/
def rs0 : List (Nat × Nat) := [(17, 824), (18, 8), (19, 8), (20, 16)]

/-- The read-only regions every later cut has. -/
def ro0 : List Nat := [1, 2, 3]

/-- How every later cut reaches the closure: R9 at the entry is `e`, `e`'s word is `c`. -/
def clos : List (Sym × Nat × Int) := [(.var 9, 2, 0), (.load 2 0 8, 3, 0), (.var 20, 3, 0)]

/-- The captured `sizes`' pointer and length `c` (region 3, ghost 20), `e`'s word. -/
def c1 : Cut2 where
  i := 9
  rs := rs0
  regs := argR
  words := pushW ++ gotW ++ [⟨0, 16, 8, .var 9⟩]
  dirty := [(0, 0, 816)]
  labels := labels0
  ro := ro0
  aliases := clos

/-- The frame words every cut after the divisions knows: `e`, the scratch's length `k`, `v`, the good
run's length (27), the scratch, `len`, the eager flag, the scale (21, the division's quotient),
`v - 32`, `v + 32`, `v - 8`. -/
def wordsC : List Write := pushW ++ gotW ++
  [⟨0, 16, 8, .var 9⟩, ⟨0, 32, 8, .var 2⟩, ⟨0, 40, 8, .var 5⟩, ⟨0, 48, 8, .var 27⟩, ⟨0, 56, 8, .var 3⟩,
   ⟨0, 64, 8, .var 4⟩, ⟨0, 76, 4, .un .trunc .W32 (.var 8)⟩, ⟨0, 80, 8, .var 21⟩,
   ⟨0, 88, 8, add64 (.var 5) m32⟩, ⟨0, 96, 8, add64 (.var 5) (.lit 32)⟩, ⟨0, 104, 8, add64 m8 (.var 5)⟩]

/-- A cut after the divisions: the regions `rs0` and `rs`, the words `wordsC` and `w`. -/
def mcut (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write := []) (rs : List (Nat × Nat) := [])
    (born ro : List Nat := []) (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := [])
    (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0 ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := wordsC ++ w
  dirty := [(0, 0, 816)]
  born := born
  labels := labels0
  ro := ro0 ++ ro
  aliases := clos ++ al
  bounds := bd
  ret := ret

/-- The main loop's registers: R12 the scan's index (23), R9 the stack's length (26), R14 the
scratch. -/
def loopR : List (Reg64 × Sym) := [(.r12, .var 23), (.r9, .var 26), (.r14, .var 3)]

/-- `hd` (84): a run's creation: R13 the rest's length (24), RSI the previous run (25). -/
def hd : Cut2 := mcut 84 (loopR ++ [(.r13, .var 24), (.rsi, .var 25)]) (ret := 106)

/-- The previous run in the frame. -/
def prevW : List Write := [⟨0, 24, 8, .var 25⟩]

/-- `f` (127): `find_existing_run` from two words: RDI the run's start (28), its first two words
(region 4). -/
def f : Cut2 := mcut 127 (loopR ++ [(.r13, .var 24), (.rdi, .var 28)]) prevW [(28, 16)] [4] []
  [(.var 28, 4, 0)]

/-- `sizes`' pointer and length, `c`'s words, and `c`, in registers: ghosts 66 to 68. A value the code
reads from memory and keeps is a ghost the edges set where it is read. -/
def szP : Sym := .var 66
def szN : Sym := .var 67
def cS : Sym := .var 68

/-- The address of `sizes[x]`, `sizes`' pointer read from `c`. -/
def szL (x : Sym) : Sym := add64 (.load 3 0 8) (mul8 x)

/-- The address of `sizes[x]`, `sizes`' pointer in a register (ghost 66). -/
def szG (x : Sym) : Sym := add64 szP (mul8 x)

/-- `f1` (137): after the bounds checks: RAX the second word (29), RCX the first (30), their sizes'
words (regions 5, 6). -/
def f1 : Cut2 := mcut 137 (loopR ++ [(.r13, .var 24), (.rdi, .var 28), (.rax, .var 29), (.rcx, .var 30),
    (.rsi, szN), (.rdx, cS)]) prevW [(28, 16), (31, 8), (32, 8)] [4] [5, 6]
  [(.var 28, 4, 0), (szL (.var 29), 5, 0), (szL (.var 30), 6, 0), (cS, 3, 0)]

/-- The run detection's registers: RDI the run's start (28), R12, R13, R14, R15 the stack's length. -/
def runR : List (Reg64 × Sym) :=
  [(.rdi, .var 28), (.r12, .var 23), (.r13, .var 24), (.r14, .var 3), (.r15, .var 26)]

/-- A scan's registers: RDX `i` (35), RAX the word before (29), R10 its size (36), R8 the run's
direction (37), R9 and RSI `sizes`' pointer and length. -/
def scanR : List (Reg64 × Sym) := runR ++ [(.rdx, .var 35), (.rax, .var 29), (.r10, .var 36), (.r8, .var 37),
  (.r9, szP), (.rsi, szN)]

/-- A scan's head: the run's word `i` (region 4, ghost 38). -/
def scanH (i : Nat) : Cut2 := mcut i scanR prevW [(38, 8)] [4] [] [(add64 (.var 28) (mul8 (.var 35)), 4, 0)]

/-- After a scan's bounds checks: RCX the word (39), its size's word (region 5). -/
def scanC (i : Nat) : Cut2 := mcut i (scanR ++ [(.rcx, .var 39)]) prevW [(38, 8), (40, 8)] [4] [5]
  [(add64 (.var 28) (mul8 (.var 35)), 4, 0), (szG (.var 39), 5, 0)]

/-- The non-descending scan (176, 182) and the strictly descending one (201, 207). -/
def a0 : Cut2 := scanH 176
def a1 : Cut2 := scanC 182
def d0 : Cut2 := scanH 201
def d1 : Cut2 := scanC 207

/-- `rn` (224): the run's end: RDX its length (35), R8 its direction (37). -/
def rn : Cut2 := mcut 224 (runR ++ [(.rdx, .var 35), (.r8, .var 37)]) prevW (ret := 106)

/-- `sw` (161): the reverse's swaps one word at a time: RSI `j` (35), RCX the mirror word (38), RAX
the swaps (39), RDX the run's length (40); the run's word `j` (region 4, ghost 41) and its mirror
(region 5). -/
def sw : Cut2 := mcut 161 (runR ++ [(.rsi, .var 35), (.rcx, .var 38), (.rax, .var 39), (.rdx, .var 40)])
  prevW [(41, 8), (38, 8)] [4, 5] [] [(add64 (.var 28) (mul8 (.var 35)), 4, 0), (.var 38, 5, 0)]

/-- `rv` (249): the reverse's swaps eight words at a time: RDX the run's length (40), RAX the swaps
(39), RSI and R8 the vector swaps and their negation (41, 42), R9 the front (43), R10 and R11 the back
(44, 45), RCX the run's end (46); the front's and the back's 64 bytes (regions 4, 5, ghosts 47, 48). -/
def rv : Cut2 := mcut 249 (runR ++ [(.rdx, .var 40), (.rax, .var 39), (.rsi, .var 41), (.r8, .var 42),
    (.r9, .var 43), (.r10, .var 44), (.r11, .var 45), (.rcx, .var 46)]) prevW [(47, 64), (48, 64)] [4, 5] []
  [(.var 43, 4, 32), (add64 (.var 44) (mul8 (.var 45)), 5, 32)]

/-- `dp` (269): the run's depth: RSI the previous run (25), R13 the next (33). -/
def dp : Cut2 := mcut 269 (loopR ++ [(.r13, .var 33), (.rsi, .var 25)])

/-- `q1r` (106): after eager `quicksort` of the run (R13, 34). -/
def q1r : Cut2 :=
  mcut 106 [(.r12, .var 23), (.rbx, .var 26), (.r14, .var 3), (.r13, .var 34), (.r15, .var 25)]

/-- The merge loop's frame words: the depth (49), the scan's end and its last word, the scan, the next
run. -/
def wordsM : List Write := [⟨0, 24, 8, .var 49⟩, ⟨0, 120, 8, add64 (.var 5) (mul8 (.var 23))⟩,
  ⟨0, 112, 8, add64 (add64 m8 (.var 5)) (mul8 (.var 23))⟩, ⟨0, 160, 8, .var 23⟩, ⟨0, 152, 8, .var 33⟩]

/-- `mh` (314): the merge loop's head: R9 the stack's length (26), at most `66`, RSI the right run
(25), R13 the next run (33). -/
def mh : Cut2 := mcut 314 (loopR ++ [(.r13, .var 33), (.rsi, .var 25)]) wordsM (bd := [(.var 26, 67)])

/-- `mh2` (319): R9 the top's index (50). -/
def mh2 : Cut2 := mcut 319 [(.r12, .var 23), (.r9, .var 50), (.r14, .var 3), (.r13, .var 33), (.rsi, .var 25)]
  wordsM (bd := [(.var 50, 66)])

/-- The merge's registers: R15 and R14 the left and right runs' lengths (52, 53), RDI their sum (54),
R9 the top's index (50), RSI the right run (25). -/
def mrgR : List (Reg64 × Sym) :=
  [(.r9, .var 50), (.rsi, .var 25), (.r15, .var 52), (.r14, .var 53), (.rdi, .var 54)]

/-- `m51` (338): a merge of the top run (RAX, 51) and the right run. -/
def m51 : Cut2 := mcut 338 (mrgR ++ [(.r12, .var 23), (.r13, .var 33), (.rax, .var 51)]) wordsM

/-- `qa` (352): `quicksort` of the left run: R12 the merge's start (55). -/
def qa : Cut2 := mcut 352 (mrgR ++ [(.r12, .var 55), (.rax, .var 51)]) wordsM (ret := 371)

/-- `ql` (371): after `quicksort` of the left run. -/
def ql : Cut2 := mcut 371 [(.rbx, .var 25), (.r13, .var 54), (.rbp, .var 50), (.r12, .var 55), (.r15, .var 52),
  (.r14, .var 53)] wordsM

/-- `qb` (376): `quicksort` of the right run. -/
def qb : Cut2 := mcut 376 (mrgR ++ [(.r12, .var 55)]) wordsM (ret := 394)

/-- `qr` (394): after `quicksort` of the right run. -/
def qr : Cut2 := mcut 394 [(.rbp, .var 54), (.r13, .var 50), (.r12, .var 55), (.r15, .var 52), (.r14, .var 53)]
  wordsM

/-- `cp` (398): the physical merge, both runs sorted. -/
def cp : Cut2 := mcut 398 [(.r9, .var 50), (.r15, .var 52), (.r14, .var 53), (.rdi, .var 54), (.r12, .var 55)]
  wordsM (ret := 420)

/-- The physical merge's frame words: the sum, the top's index, `c`. -/
def wordsP : List Write := wordsM ++ [⟨0, 128, 8, .var 54⟩, ⟨0, 136, 8, .var 50⟩, ⟨0, 144, 8, cS⟩]

/-- `c` in the frame, region 3's base. -/
def cAl : List (Sym × Nat × Int) := [(cS, 3, 0)]

/-- `mc` (420): after `memcpy` of the shorter run into the scratch: R13 its length (56), RBP the right
run (57). -/
def mc : Cut2 := mcut 420 [(.r13, .var 56), (.rbx, .var 3), (.rbp, .var 57), (.r12, .var 55), (.r15, .var 52),
  (.r14, .var 53)] wordsP (al := cAl)

/-- The merges' registers: RCX and RSI `sizes`' pointer and length, RBX the scratch. -/
def mgR : List (Reg64 × Sym) := [(.rcx, szP), (.rsi, szN), (.rbx, .var 3)]

/-- `md` (428): the merge from the end: RAX the output (58), R13 the scratch's end (59), RBP the left
run's end (57), R12 the merge's start (55); the scratch's last word (region 4, ghost 60), the left run's
(region 5, ghost 61), the output (region 6). -/
def md : Cut2 := mcut 428 (mgR ++ [(.rax, .var 58), (.r13, .var 59), (.rbp, .var 57), (.r12, .var 55)]) wordsP
  [(60, 8), (61, 8), (58, 8)] [4, 5, 6] [] ([(.var 59, 4, 8), (.var 57, 5, 8), (.var 58, 6, 0)] ++ cAl)
  (ret := 305)

/-- `md1` (435): after the bounds checks: RDI the scratch's word (62), RDX the left run's (63), their
sizes' words (regions 7, 8). -/
def md1 : Cut2 := mcut 435 (mgR ++ [(.rax, .var 58), (.r13, .var 59), (.rbp, .var 57), (.r12, .var 55),
    (.rdi, .var 62), (.rdx, .var 63)]) wordsP [(60, 8), (61, 8), (58, 8), (64, 8), (65, 8)] [4, 5, 6] [7, 8]
  ([(.var 59, 4, 8), (.var 57, 5, 8), (.var 58, 6, 0), (szG (.var 63), 7, 0), (szG (.var 62), 8, 0)] ++ cAl)
  (ret := 305)

/-- The merge from the start's registers: RBP the right run (57), RBX the scratch (59), R12 the output
(58), R13 the scratch's end (60), R11 the right run's end (61). -/
def muR : List (Reg64 × Sym) := [(.rcx, szP), (.rsi, szN), (.rbp, .var 57), (.rbx, .var 59),
  (.r12, .var 58), (.r13, .var 60), (.r11, .var 61)]

/-- `mu` (462): the merge from the start: the right run's word, the scratch's, the output (regions 4
to 6). -/
def mu : Cut2 := mcut 462 muR wordsP [(57, 8), (59, 8), (58, 8)] [4, 5, 6] []
  ([(.var 57, 4, 0), (.var 59, 5, 0), (.var 58, 6, 0)] ++ cAl) (ret := 305)

/-- `mu1` (469): after the bounds checks: RDI the right run's word (62), RDX the scratch's (63), their
sizes' words (regions 7, 8). -/
def mu1 : Cut2 := mcut 469 (muR ++ [(.rdi, .var 62), (.rdx, .var 63)]) wordsP
  [(57, 8), (59, 8), (58, 8), (64, 8), (65, 8)] [4, 5, 6] [7, 8]
  ([(.var 57, 4, 0), (.var 59, 5, 0), (.var 58, 6, 0), (szG (.var 62), 7, 0), (szG (.var 63), 8, 0)] ++ cAl)
  (ret := 305)

/-- `mf` (305): after the merge's last `memcpy`. -/
def mf : Cut2 := mcut 305 [] wordsP (al := cAl)

/-- `ps` (494): the push: R9 the stack's length (26), RSI the run (25), R13 the next run (33), the
depth (49). -/
def ps : Cut2 := mcut 494 (loopR ++ [(.r13, .var 33), (.rsi, .var 25)]) [⟨0, 24, 8, .var 49⟩]
  (bd := [(.var 26, 66)]) (ret := 517)

/-- `x` (517): the return. -/
def x : Cut2 where
  i := 517
  rs := [(17, 824)]
  regs := [(.rsp, .ptr 0 8)]
  words := pushW
  dirty := [(0, 0, 816)]

/-- The panic blocks: the merges' bounds checks (527 to 535), the run detection's (541, 546). -/
def panics : List Nat := [527, 529, 533, 535, 541, 546]

/-- The cuts' directives. -/
def cuts : List Nat :=
  [c0.i, c1.i, hd.i, q1r.i, f.i, f1.i, sw.i, a0.i, a1.i, d0.i, d1.i, rn.i, rv.i, dp.i, mf.i, mh.i, mh2.i,
    m51.i, qa.i, ql.i, qb.i, qr.i, cp.i, mc.i, md.i, md1.i, mu.i, mu1.i, ps.i, x.i] ++ panics

/-- A walk's state writes no byte of the frame from `174` to `768`: the run stack's depths and
encodings. -/
def StackKept (Sy : SState) : Bool :=
  (List.range 594).all fun o => (findWrite 0 (174 + o) Sy.mem).isNone

/-! ## The edges' ghosts -/

/-- Where a walk from a cut may write: the frame below the return address and the cut's born regions,
whole. -/
def writable (A : Cut2) : List (Nat × Nat × Nat) :=
  (0, 0, 816) :: A.born.map fun r => (r, 0, Cfg.sizeAt A.toCut r)

/-- The edge into `c0`: `e`, R9. -/
def σC0 : List (Nat × Sym) := [(19, .var 9)]

/-- The edge into `c1`: `c`, `e`'s word. -/
def σC1 : List (Nat × Sym) := [(20, .load 2 0 8)]

/-- `bsr x`, or `y` when `x` is zero (the register keeps its value). -/
def bsrS (x y : Sym) : Sym := .ite (.cmp .eq .W64 x (.lit 0)) y (.un .bsr .W64 x)

/-- From `4097` words: `ilog2 (len | 1)`, as the code computes it. -/
def lgS : Sym :=
  bsrS (.bin .or .W64 (.var 4) (.lit 1))
    (.bin .shr .W64 (.bin .or .W64 (.bin .add .W64 (.var 4) (.lit 4611686018427387903)) (.var 4)) (.lit 32))

/-- `ilog2 (len | 1)` less its half: the shift of `sqrt_approx`. -/
def shS : Sym := .bin .sub .W32 lgS (.bin .shr .W32 (.un .trunc .W32 lgS) (.lit 1))

/-- The good run's length from `4097` words: `sqrt_approx len`. -/
def mgBig : Sym := shr1 (add64 (.bin .shl .W64 (.lit 1) shS) (.bin .shr .W64 (.var 4) shS))

/-- `len - len / 2`. -/
def halfUp : Sym := .bin .sub .W64 (.var 4) (shr1 (.var 4))

/-- The good run's length below `4097` words: `min (len - len / 2) 64`. -/
def mgSmall : Sym := .ite (.cmp .ult .W64 halfUp (.lit 64)) halfUp (.lit 64)

/-- The edge from the divisions into `hd`: the scan at `0`, the rest `len`, the previous run sorted
and empty, the stack empty, the good run's length `mg`. -/
def σHd0 (mg : Sym) : List (Nat × Sym) :=
  [(23, .lit 0), (24, .var 4), (25, .lit 1), (26, .lit 0), (27, mg)]

/-- The edge into `f`: the run's start. -/
def σF : List (Nat × Sym) := [(28, add64 (.var 5) (mul8 (.var 23)))]

/-- `min rest mg`, as the code computes it. -/
def minMg : Sym := .ite (.not (.cmp .ult .W64 (.var 24) (.var 27))) (.var 27) (.var 24)

/-- An unsorted run of `min rest mg` words. -/
def σLazy : List (Nat × Sym) := [(33, add64 minMg minMg)]

/-- `min rest 32`, the eager run. -/
def min32 : Sym := .ite (.not (.cmp .ult .W64 (.var 24) (.lit 32))) (.lit 32) (.var 24)

/-- The call of eager `quicksort`: the run's length. -/
def σQ1 : List (Nat × Sym) := [(34, min32)]

/-- After it: the sorted run. -/
def σQ1r : List (Nat × Sym) := [(33, sortedS (.un .trunc .W32 (.var 34)))]

/-- A sorted run of `x` words. -/
def σSorted (x : Sym) : List (Nat × Sym) := [(33, sortedS x)]

/-- The edge into `f1`: the two words, their sizes' addresses. -/
def σF1 : List (Nat × Sym) :=
  [(29, .load 4 8 8), (30, .load 4 0 8), (31, szL (.load 4 8 8)), (32, szL (.load 4 0 8)), (67, .load 3 8 8),
    (68, .load 2 0 8)]

/-- Whether the run descends strictly: the second word below the first (`is_less`). -/
def descS : Sym :=
  .ite (.not (.cmp .eq .W64 (.load 6 0 8) (.load 5 0 8)))
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.load 6 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))))
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 29) (.var 30)) (.lit 1) (.lit 0))))

/-- The edge into a scan, from `i = 2`. -/
def σScan0 : List (Nat × Sym) :=
  [(35, .lit 2), (36, .load 5 0 8), (37, descS), (38, add64 (.var 28) (mul8 (.lit 2))), (66, .load 3 0 8)]

/-- The edge into a scan's check: the word, its size's address. -/
def σScanC : List (Nat × Sym) := [(39, .load 4 0 8), (40, szG (.load 4 0 8))]

/-- `i + 1`. -/
def inc35 : Sym := .bin .add .W64 (.var 35) (.lit 1)

/-- The scan's next word. -/
def σScanN : List (Nat × Sym) :=
  [(35, inc35), (29, .var 39), (36, .load 5 0 8), (38, add64 (.var 28) (mul8 inc35))]

/-- The scan to the rest's end. -/
def σRnEnd : List (Nat × Sym) := [(35, .var 24)]

/-- Two words strictly descending: one swap. -/
def σSw2 : List (Nat × Sym) :=
  [(35, .lit 0), (38, add64 (.var 28) (.lit 8)), (39, .lit 1), (40, .lit 2), (41, .var 28)]

/-- The reverse from its start, one word at a time. -/
def σSw : List (Nat × Sym) :=
  [(35, .lit 0), (38, add64 m8 (add64 (.var 28) (mul8 (.var 35)))), (39, shr1 (.var 35)), (40, .var 35),
    (41, .var 28)]

/-- The next swap. -/
def σSwN : List (Nat × Sym) :=
  [(35, inc35), (38, add64 m8 (.var 38)), (41, add64 (.var 28) (mul8 inc35))]

/-- The vector swaps' count, `(len / 2) & -8`. -/
def v8S : Sym := .bin .and .W64 (shr1 (.var 35)) (.lit 18446744073709551608)

/-- The front's and the back's pointers. -/
def frontS : Sym := add64 (add64 (.var 5) (.lit 32)) (mul8 (.var 23))
def backS : Sym := add64 (add64 (.var 5) m32) (add64 (mul8 (.var 35)) (mul8 (.var 23)))

/-- The reverse from its start, eight words at a time. -/
def σRv : List (Nat × Sym) :=
  [(40, .var 35), (39, shr1 (.var 35)), (41, v8S), (42, .un .neg .W64 v8S), (43, frontS), (44, backS),
    (45, .lit 0), (46, add64 (.var 28) (mul8 (.var 35))), (47, add64 frontS m32), (48, add64 backS m32)]

/-- `-8 + x`. -/
def dec8 (x : Sym) : Sym := add64 m8 x

/-- The next eight swaps. -/
def σRvN : List (Nat × Sym) :=
  [(43, add64 (.lit 64) (.var 43)), (45, dec8 (.var 45)), (47, add64 (.var 47) (.lit 64)),
    (48, add64 (.var 48) (.lit 18446744073709551552))]

/-- From the vector swaps to the single ones. -/
def σRvSw : List (Nat × Sym) :=
  [(35, .var 41), (38, add64 m8 (.bin .sub .W64 (.var 46) (.bin .mul .W64 (.var 41) (.lit 8)))),
    (41, add64 (.var 28) (mul8 (.var 41)))]

/-- The depth of the run between the previous and the next (`merge_tree_depth`), as the code computes
it: the leading zeros of the scaled midpoints' `xor`. -/
def xorS : Sym :=
  .bin .xor .W64 (.bin .mul .W64 (add64 (shr1 (.var 33)) (.bin .mul .W64 (.var 23) (.lit 2))) (.var 21))
    (.bin .mul .W64 (.bin .sub .W64 (add64 (.var 23) (.var 23)) (shr1 (.var 25))) (.var 21))

def depthS : Sym := .bin .xor .W32 (bsrS xorS (.lit 127)) (.lit 63)

/-- The edge from `dp`: the depth. -/
def σDp : List (Nat × Sym) := [(49, depthS)]

/-- The edge into `mh2`: the top's index. -/
def σMh2 : List (Nat × Sym) := [(50, .bin .sub .W64 (.var 26) (.lit 1))]

/-- The top run, read from the stack. -/
def topS : Sym := .loadx 0 240 (.bin .mul .W64 (.var 50) (.lit 8)) 8

/-- The merged length. -/
def sumS : Sym := add64 (shr1 topS) (shr1 (.var 25))

/-- The edge into `m51`: the top run, the lengths, their sum. -/
def σM51 : List (Nat × Sym) := [(51, topS), (52, shr1 topS), (53, shr1 (.var 25)), (54, sumS)]

/-- Two unsorted runs that fit the scratch: one unsorted run, the stack one shorter. -/
def σJoin (r9 : Sym) : List (Nat × Sym) := [(26, r9), (25, add64 sumS sumS)]

/-- The merge's start. -/
def startS : Sym := add64 (.var 5) (mul8 (.bin .sub .W64 (.var 23) (.var 54)))

/-- The edge into `qa`, `qb` and `cp` from `m51`. -/
def σStart : List (Nat × Sym) := [(55, startS)]

/-- After a merge: the sorted run, the stack one shorter. -/
def σMerged (r9 : Sym) : List (Nat × Sym) := [(26, r9), (25, sortedS (.var 54))]

/-- `min left right`. -/
def shortS : Sym := .ite (.cmp .ult .W64 (.var 53) (.var 52)) (.var 53) (.var 52)

/-- The call of `memcpy` of the shorter run: its length, the right run's start. -/
def σMc : List (Nat × Sym) := [(56, shortS), (57, add64 (.var 55) (mul8 (.var 52))), (68, .load 2 0 8)]

/-- The scratch's end. -/
def scrEnd : Sym := add64 (.var 3) (mul8 (.var 56))

/-- The edge into `md`: the output at the merge's last word, the scratch's end. -/
def σMd : List (Nat × Sym) :=
  [(58, add64 (add64 m8 (.var 5)) (mul8 (.var 23))), (59, scrEnd), (60, add64 scrEnd m8), (61, dec8 (.var 57)),
    (66, .load 3 0 8), (67, .load 3 8 8)]

/-- The edge into a merge's check: the two words, their sizes' addresses. -/
def σMd1 : List (Nat × Sym) :=
  [(62, .load 4 0 8), (63, .load 5 0 8), (64, szG (.load 5 0 8)), (65, szG (.load 4 0 8))]

/-- The edge into `mu`: the scratch, the right run, the output at the merge's start. -/
def σMu : List (Nat × Sym) :=
  [(59, .var 3), (58, .var 55), (60, scrEnd), (61, add64 (.var 5) (mul8 (.var 23))), (66, .load 3 0 8),
    (67, .load 3 8 8)]

/-- The edge into `mu1`: the two words, their sizes' addresses. -/
def σMu1 : List (Nat × Sym) :=
  [(62, .load 4 0 8), (63, .load 5 0 8), (64, szG (.load 4 0 8)), (65, szG (.load 5 0 8))]

/-- The merge from the end's step: `is_less` of the scratch's word and the left run's. -/
def t32 (x : Sym) : Sym := .un .trunc .W32 x
def bit8 (c : SBool) : Sym := .bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))
def mdFlag : Sym :=
  .ite (.cmp .eq .W64 (.load 7 0 8) (.load 8 0 8)) (t32 (bit8 (.cmp .ult .W64 (.var 62) (.var 63))))
    (t32 (bit8 (.cmp .ult .W64 (.load 7 0 8) (.load 8 0 8))))
def zx8 (x : Sym) : Sym := .un (.zext .W8) .W32 x
def notB (x : Sym) : Sym := .bin .merge .W8 x (.bin .xor .W8 x (.lit 1))
def mdR13 : Sym := add64 (dec8 (.var 59)) (.bin .mul .W64 (zx8 mdFlag) (.lit 8))
def mdRbp : Sym := add64 (dec8 (.var 57)) (.bin .mul .W64 (zx8 (notB mdFlag)) (.lit 8))
def σMdN : List (Nat × Sym) :=
  [(58, dec8 (.var 58)), (59, mdR13), (57, mdRbp), (60, add64 mdR13 m8), (61, add64 mdRbp m8)]

/-- The merge from the start's step: `is_less` of the right run's word and the scratch's. -/
def muFlag : Sym :=
  .ite (.cmp .eq .W64 (.load 8 0 8) (.load 7 0 8)) (t32 (bit8 (.cmp .ult .W64 (.var 62) (.var 63))))
    (t32 (bit8 (.cmp .ult .W64 (.load 8 0 8) (.load 7 0 8))))
def σMuN : List (Nat × Sym) :=
  [(57, add64 (.var 57) (.bin .mul .W64 (zx8 muFlag) (.lit 8))),
    (59, add64 (.var 59) (.bin .mul .W64 (zx8 (notB (t32 muFlag))) (.lit 8))), (58, add64 (.lit 8) (.var 58))]

/-- The push's next run: the scan past it, the stack one longer. -/
def nextScan : Sym := add64 (shr1 (.var 33)) (.var 23)

def σPsHd : List (Nat × Sym) :=
  [(26, add64 (.var 26) (.lit 1)), (23, nextScan), (24, .bin .sub .W64 (.var 4) nextScan), (25, .var 33)]

/-- The last push: the empty run, depth `0`. -/
def σPsEnd : List (Nat × Sym) :=
  [(26, add64 (.var 26) (.lit 1)), (23, nextScan), (25, .var 33), (33, .lit 1), (49, .lit 0)]

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
