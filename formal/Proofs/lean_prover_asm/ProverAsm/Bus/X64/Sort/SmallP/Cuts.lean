module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure03

/-!
# `small_sort_general<(usize, Placement)>`'s cuts

`small_sort_general(v, len)` for `split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)`, as the ingested code
`ProverX64V3Clmul.Witness.SplitStackClosure1Closure03.code`: 24-byte elements, the key the word at `16`; RBX the slice
`v`, R14 its length `n`, RAX `h = n / 2` (`hS`). Five pushes: the frame (region 0) is the 40 bytes below the return
address and it. The 1152-byte scratch below it (RSP, `spS`) is outer memory: each part of it a cut uses is a born
region at a ghost, and an alias places each address the code forms in it. An element the code reaches through a
pointer it selected (`cmov`) is a read-only region of its own at a ghost.

The cuts, with their directives:
- `entry` (0): below `2` elements the return;
- `s8` (15): from `8` elements, the two `sort4_stable`s: `v[0..4)` region 1, `v[h..h + 4)` region 2 (ghost 18), the
  scratch's `[0..4)` region 3 (ghost 19, 16-aligned for `vmovaps`), `[h..h + 4)` region 4 (ghost 20);
- `q1` (45): the first `sort4_stable` before its fifth comparison: its minimum, `unknown_left`, `unknown_right` and
  maximum (regions 5 to 8, ghosts 21 to 24);
- `q2` (97): the second's, after the first's minimum and middle two are stored: the first's maximum (ghost 24), the
  second's `unknown_right`, `unknown_left`, minimum, maximum (ghosts 25 to 28);
- `s2` (126): below `8` elements, `v[0]` and `v[h]` to the scratch;
- `la` (161), `lb` (181), `lz` (149): `insert_tail` of the left half's element `i` (R8, ghost 22) past the presorted
  `p0` (RDX, ghost 21), RCX `24 i` (ghost 29): the head, `v[i]` (region 1, ghost 23) and the scratch's `[i - 1, i + 1)`
  (region 2, ghost 24); the inner loop's hole (R11 `24 p`, ghost 25; region 2 the scratch's `[p - 2, p)`), `tmp`'s
  key R9 (ghost 26); the hole at `0` (region 2 the scratch's `[0]`);
- `ra` (210), `rb` (230), `rz` (198): the same for the right half, `v + 24 h` (RDI, ghost 27) into the scratch's
  `[h..)` (RCX, ghost 28), RDX `i`, R8 `24 i` (ghost 29);
- `mg` (246): `bidirectional_merge`'s loop: the left run's front (RDI, ghost 31) and back (RDX, 33), the right run's
  front (RCX, 30) and back (RSI, 32), each a region (1 to 4, read only), the output's front (R8, 34) and back (R9, 35)
  regions 5 and 6, RAX the steps left (36);
- `od` (282): after the loop, the fronts (RDI 38, RCX 37; regions 1, 2), the backs (RDX 40, RSI 39), the output's
  front (R8, 41; region 3): for an odd `n` the last element, then the check that the ends met;
- `panicI` (321): the call of `panic_on_ord_violation`; the facts rule it out.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The return address and the pushed callee-saved registers. -/
def pushW : List Write :=
  [⟨0, 40, 8, .var 16⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩,
    ⟨0, 0, 8, .var 1⟩]

/-- The frame. -/
def fr : Nat × Nat := (17, 48)

/-- The frame's dirty bytes. -/
def frD : List (Nat × Nat × Nat) := [(0, 0, 40)]

/-- The entry: the frame's 40 bytes below the return address, the pushes' bytes dirty. -/
def entry : Cut2 := { Cut2.entry 40 [] [] [] with dirty := frD }

/-- RSP: the scratch, below the frame. -/
def spS : Sym := .ptr 0 (-1152)

/-- `h = n / 2`. -/
def hS : Sym := .bin .shr .W64 (.var 4) (.lit 1)

/-- `8 x`, as `lea (, x, 8)` computes it. -/
def x8 (x : Sym) : Sym := .bin .mul .W64 x (.lit 8)

/-- `3 x`, as `lea (x, x, 2)` computes it. -/
def x3 (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- `24 x`, as `lea (, x, 8)` then `lea (y, y, 2)` compute it. -/
def x24 (x : Sym) : Sym := x3 (x8 x)

/-- The registers every cut keeps: RSP, `v`, `n`, RBP. -/
def keep : List (Reg64 × Sym) := [(.rsp, spS), (.rbx, .var 5), (.r14, .var 4), (.rbp, .var 7)]

/-- An address of the scratch at offset `o`, as RSP plus a literal gives it, in region `r` at `o'`. -/
def spAt (o : Nat) (r : Nat) (o' : Int) : Sym × Nat × Int := (.ptr 0 (-1152 + o), r, o')

/-- The scratch's words from `0` to `n` in region 3. -/
def spWords (n : Nat) : List (Sym × Nat × Int) := (List.range (n / 8)).map fun j => spAt (8 * j) 3 (8 * j)

/-- `x + c`. -/
def addL (x : Sym) (c : Nat) : Sym := .bin .add .W64 x (.lit c)

/-- `v + 24 h`, `v[h]`'s address. -/
def vH : Sym := .bin .add .W64 (.var 5) (x24 hS)

/-- A comparison's bit, `setb`/`setae` into a zeroed register. -/
def bitS (c : SBool) : Sym := .bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))

/-- `3 b`, an element's index times `3`. -/
def t3 (c : SBool) : Sym := x3 (bitS c)

/-- `sort4_stable`'s first comparison in region `r`: `v[1] < v[0]`. -/
def c1 (r : Nat) : SBool := .cmp .ult .W64 (.load r 40 8) (.load r 16 8)

/-- The scratch's alignment (region 3) and the first comparisons' indices, `0` or `3`. -/
def bd : List (Sym × Nat) :=
  [alignFact 3 16, (t3 (c1 1), 4), (t3 (.not (c1 1)), 4), (t3 (c1 2), 4), (t3 (.not (c1 2)), 4)]

/-- From `8` elements: `v[0..4)`, `v[h..h + 4)` (read only), the scratch's `[0..4)` and `[h..h + 4)`. -/
def s8 : Cut2 where
  i := 15
  rs := [fr, (5, 96), (18, 96), (19, 96), (20, 96)]
  regs := keep ++ [(.rax, hS), (.rdi, .var 5), (.rsi, .var 4)]
  words := pushW
  dirty := frD
  born := [3, 4]
  ro := [1, 2]
  bounds := bd
  aliases := [(.var 5, 1, 0), (addL (.var 5) 24, 1, 24), (addL (.var 5) 48, 1, 48), (addL (.var 5) 72, 1, 72),
    (vH, 2, 0), (addL vH 48, 2, 48), (addL vH 72, 2, 72), (.bin .add .W64 spS (x24 hS), 4, 0)] ++ spWords 96

/-- The four groups' regions: `v[0..4)`, `v[h..h + 4)` (read only), the scratch's `[0..4)` and `[h..h + 4)`. -/
def rsG : List (Nat × Nat) := [fr, (5, 96), (18, 96), (19, 96), (20, 96)]

/-- Their aliases. -/
def alG : List (Sym × Nat × Int) :=
  [(.var 5, 1, 0), (vH, 2, 0), (addL vH 48, 2, 48), (addL vH 72, 2, 72), (.bin .add .W64 spS (x24 hS), 4, 0)] ++
    spWords 96

/-- `sort4_stable` of `v[0..4)` before its fifth comparison: the minimum (RSI), `unknown_left` (R15),
`unknown_right` (RDX), the maximum (RCX), each an element of `v[0..4)` (regions 5 to 8, ghosts 21 to 24). -/
def q1 : Cut2 where
  i := 45
  rs := rsG ++ [(21, 24), (22, 24), (23, 24), (24, 24)]
  regs := keep ++ [(.rax, hS), (.rsi, .var 21), (.r15, .var 22), (.rdx, .var 23), (.rcx, .var 24)]
  words := pushW
  dirty := frD
  born := [3, 4]
  ro := [1, 2, 5, 6, 7, 8]
  bounds := [alignFact 3 16, (t3 (c1 2), 4), (t3 (.not (c1 2)), 4)]
  aliases := alG ++ [(.var 21, 5, 0), (.var 22, 6, 0), (.var 23, 7, 0), (.var 24, 8, 0)]

/-- `sort4_stable` of `v[h..h + 4)` before its fifth comparison: the first group's maximum (RCX, ghost 24), then the
second's `unknown_right` (RDI), `unknown_left` (R12), minimum (R8), maximum (RSI) (regions 5 to 9, ghosts 24 to 28);
RDX `24 h`. The first group's three below its maximum are in the scratch, and its maximum's key (ghost 29) at the
scratch's byte `88`. -/
def q2 : Cut2 where
  i := 97
  rs := rsG ++ [(24, 24), (25, 24), (26, 24), (27, 24), (28, 24)]
  regs := keep ++ [(.rax, hS), (.rdx, x24 hS), (.rcx, .var 24), (.rdi, .var 25), (.r12, .var 26), (.r8, .var 27),
    (.rsi, .var 28)]
  words := pushW ++ [⟨3, 88, 8, .var 29⟩]
  dirty := frD
  born := [3, 4]
  ro := [1, 2, 5, 6, 7, 8, 9]
  bounds := [alignFact 3 16]
  aliases := alG ++ [(.var 24, 5, 0), (.var 25, 6, 0), (.var 26, 7, 0), (.var 27, 8, 0), (.var 28, 9, 0)]

/-- Below `8` elements: `v[0]`, `v[h]`, the scratch's `[0]` and `[h]`. -/
def s2 : Cut2 where
  i := 126
  rs := [fr, (5, 24), (18, 24), (19, 24), (20, 24)]
  regs := keep ++ [(.rax, hS), (.rdi, .var 5), (.rsi, .var 4)]
  words := pushW
  dirty := frD
  born := [3, 4]
  ro := [1, 2]
  bounds := [alignFact 3 16]
  aliases := [(.var 5, 1, 0), (vH, 2, 0), (.bin .add .W64 spS (x24 hS), 4, 0)] ++ spWords 24

/-! ## The left half's insertion -/

/-- The insertion's registers: `h`, `n - h`, the presorted count. -/
def insR : List (Reg64 × Sym) := keep ++ [(.rax, hS), (.rsi, .bin .sub .W64 (.var 4) hS), (.rdx, .var 21)]

/-- The left half's: the scratch in RDI, `i` in R8, `24 i` in RCX. -/
def leftR : List (Reg64 × Sym) := insR ++ [(.rdi, spS), (.r8, .var 22), (.rcx, .var 29)]

/-- The head: `v[i]` (region 1), the scratch's `[i - 1, i + 1)` (region 2). -/
def la : Cut2 where
  i := 161
  rs := [fr, (23, 24), (24, 48)]
  regs := leftR
  words := pushW
  dirty := frD
  born := [2]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 5) (x24 (.var 22)), 1, 0), (.bin .add .W64 spS (x24 (.var 22)), 2, 24),
    (.bin .add .W64 spS (.var 29), 2, 24)]

/-- The inner loop, the hole at `p - 1` (R11 `24 p`): `v[i]` (region 1, R10), the scratch's `[p - 2, p)` (region 2). -/
def lb : Cut2 where
  i := 181
  rs := [fr, (23, 24), (24, 48)]
  regs := leftR ++ [(.r10, .var 23), (.r11, .var 25), (.r9, .var 26)]
  words := pushW
  dirty := frD
  born := [2]
  ro := [1]
  aliases := [(.var 23, 1, 0), (.bin .add .W64 spS (.var 25), 2, 48),
    (.bin .add .W64 spS (addL (.var 25) (2 ^ 64 - 24)), 2, 24)]

/-- The hole at `0`: `v[i]` (region 1, R10), the scratch's `[0]` (region 2). -/
def lz : Cut2 where
  i := 149
  rs := [fr, (23, 24), (24, 24)]
  regs := leftR ++ [(.r10, .var 23), (.r11, .var 25), (.r9, .var 26)]
  words := pushW
  dirty := frD
  born := [2]
  ro := [1]
  aliases := [(.var 23, 1, 0), spAt 0 2 0, spAt 8 2 8, (.bin .add .W64 spS (.var 25), 2, 24)]

/-! ## The right half's insertion -/

/-- The right half's: `v + 24 h` in RDI, the scratch's `[h..)` in RCX, `i` in RDX, `24 i` in R8. -/
def rightR : List (Reg64 × Sym) :=
  keep ++ [(.rax, hS), (.rsi, .bin .sub .W64 (.var 4) hS), (.rdi, .var 27), (.rcx, .var 28), (.rdx, .var 22),
    (.r8, .var 29)]

def ra : Cut2 where
  i := 210
  rs := [fr, (23, 24), (24, 48)]
  regs := rightR
  words := pushW
  dirty := frD
  born := [2]
  ro := [1]
  aliases := [(.bin .add .W64 (.var 27) (x24 (.var 22)), 1, 0), (.bin .add .W64 (.var 28) (x24 (.var 22)), 2, 24),
    (.bin .add .W64 (.var 28) (.var 29), 2, 24)]

def rb : Cut2 where
  i := 230
  rs := [fr, (23, 24), (24, 48)]
  regs := rightR ++ [(.r10, .var 23), (.r11, .var 25), (.r9, .var 26)]
  words := pushW
  dirty := frD
  born := [2]
  ro := [1]
  aliases := [(.var 23, 1, 0), (.bin .add .W64 (.var 28) (.var 25), 2, 48),
    (.bin .add .W64 (.var 28) (addL (.var 25) (2 ^ 64 - 24)), 2, 24)]

def rz : Cut2 where
  i := 198
  rs := [fr, (23, 24), (24, 24)]
  regs := rightR ++ [(.r10, .var 23), (.r11, .var 25), (.r9, .var 26)]
  words := pushW
  dirty := frD
  born := [2]
  ro := [1]
  aliases := [(.var 23, 1, 0), (.var 28, 2, 0), (.bin .add .W64 (.var 28) (.var 25), 2, 24)]

/-! ## The merge -/

/-- The merge's loop: the four runs' ends (regions 1 to 4, read only), the output's two (regions 5, 6). -/
def mg : Cut2 where
  i := 246
  rs := [fr, (31, 24), (30, 24), (33, 24), (32, 24), (34, 24), (35, 24)]
  regs := keep ++ [(.rcx, .var 30), (.rdi, .var 31), (.rsi, .var 32), (.rdx, .var 33), (.r8, .var 34),
    (.r9, .var 35), (.rax, .var 36)]
  words := pushW
  dirty := frD
  born := [1, 2, 3, 4]
  ro := [1, 2, 3, 4]
  aliases := [(.var 31, 1, 0), (.var 30, 2, 0), (.var 33, 3, 0), (.var 32, 4, 0), (.var 34, 5, 0), (.var 35, 6, 0)]

/-- After the loop: the fronts (regions 1, 2, read only), the output's front (region 3). -/
def od : Cut2 where
  i := 282
  rs := [fr, (38, 24), (37, 24), (41, 24)]
  regs := keep ++ [(.rcx, .var 37), (.rdi, .var 38), (.rsi, .var 39), (.rdx, .var 40), (.r8, .var 41)]
  words := pushW
  dirty := frD
  born := [1, 2]
  ro := [1, 2]
  aliases := [(.var 38, 1, 0), (.var 37, 2, 0), (.var 41, 3, 0)]

/-- The panic block, `panic_on_ord_violation`'s call: a cut the facts rule out. -/
def panicI : Nat := 321

/-- The cuts' directives. -/
def cuts : List Nat := [s8.i, q1.i, q2.i, s2.i, la.i, lb.i, lz.i, ra.i, rb.i, rz.i, mg.i, od.i, panicI]

end

end ProverAsm.Bus.X64.Sort.SmallP
