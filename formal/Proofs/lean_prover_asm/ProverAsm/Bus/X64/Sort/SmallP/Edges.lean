module

public import ProverAsm.Bus.X64.Sort.SmallP.Cuts

/-!
# `small_sort_general<(usize, Placement)>`'s edges

The ghosts each edge sets (`σ...`), from the leaf's state `S`, and the bytes each leaf writes (`lim...`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A register of a leaf. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- `x - c`, as an addition. -/
def subL (x : Sym) (c : Nat) : Sym := addL x (2 ^ 64 - c)

/-- Into the presort of `8`: `v[h..)`, the scratch, the scratch's `[h..)`. -/
def σS : List (Nat × Sym) := [(18, vH), (19, spS), (20, .bin .add .W64 spS (x24 hS))]

/-! ## `sort4_stable`'s picks

In region `r` (the group's four elements, keys at `16`, `40`, `64`, `88`), the group at `b`: `a = v[c1]`, `b = v[!c1]`
(`c1 = is_less(v[1], v[0])`, by an index `0` or `3` times `8`), `c`, `d` the pair `v[2]`, `v[3]` by `c2`; then the
minimum, `unknown_left`, `unknown_right`, the maximum by `c3 = is_less(c, a)`, `c4 = is_less(d, b)`. -/

/-- `is_less(v[3], v[2])`. -/
def c2 (r : Nat) : SBool := .cmp .ult .W64 (.load r 88 8) (.load r 64 8)

/-- `a`'s key. -/
def kA (r : Nat) : Sym := .loadx r 16 (x8 (t3 (c1 r))) 8

/-- `b`'s key. -/
def kB (r : Nat) : Sym := .loadx r 16 (x8 (t3 (.not (c1 r)))) 8

/-- `c`'s key. -/
def kC (r : Nat) : Sym := .ite (c2 r) (.load r 88 8) (.load r 64 8)

/-- `d`'s key. -/
def kD (r : Nat) : Sym := .ite (c2 r) (.load r 64 8) (.load r 88 8)

/-- `a`. -/
def pA (r : Nat) (b : Sym) : Sym := .bin .add .W64 b (x8 (t3 (c1 r)))

/-- `b`. -/
def pB (r : Nat) (b : Sym) : Sym := .bin .add .W64 b (x8 (t3 (.not (c1 r))))

/-- `c`. -/
def pC (r : Nat) (b : Sym) : Sym := .ite (c2 r) (addL b 72) (addL b 48)

/-- `d`. -/
def pD (r : Nat) (b : Sym) : Sym := .ite (c2 r) (addL b 48) (addL b 72)

/-- `is_less(c, a)`. -/
def c3 (r : Nat) : SBool := .cmp .ult .W64 (kC r) (kA r)

/-- `is_less(d, b)`. -/
def c4 (r : Nat) : SBool := .cmp .ult .W64 (kD r) (kB r)

def minS (r : Nat) (b : Sym) : Sym := .ite (c3 r) (pC r b) (pA r b)

def ulS (r : Nat) (b : Sym) : Sym := .ite (c3 r) (pA r b) (.ite (c4 r) (pC r b) (pB r b))

def urS (r : Nat) (b : Sym) : Sym := .ite (c4 r) (pD r b) (.ite (c3 r) (pB r b) (pC r b))

def maxS (r : Nat) (b : Sym) : Sym := .ite (.not (c4 r)) (pD r b) (pB r b)

/-- The fifth comparison, at `q1`: `is_less(unknown_right, unknown_left)` (regions 7, 6). -/
def c5q : SBool := .cmp .ult .W64 (.load 7 16 8) (.load 6 16 8)

/-- Into `q1`: the minimum, `unknown_left`, `unknown_right`, the maximum. -/
def σQ1 (S : SState) : List (Nat × Sym) := [(21, rg S .rsi), (22, rg S .r15), (23, rg S .rdx), (24, rg S .rcx)]

/-- Into `q2`: the second group's `unknown_right`, `unknown_left`, minimum, maximum; the first group's maximum's key,
which the leaf stored at the scratch's byte `88`. -/
def σQ2 (S : SState) : List (Nat × Sym) :=
  [(25, rg S .rdi), (26, rg S .r12), (27, rg S .r8), (28, rg S .rsi), (29, .load 8 16 8)]

/-- Into the left half's head: `p0`, `i`, `24 i`, `v[i]`, the scratch's `[i - 1]`. -/
def σLa (S : SState) : List (Nat × Sym) :=
  [(21, rg S .rdx), (22, rg S .r8), (29, rg S .rcx), (23, .bin .add .W64 (.var 5) (x24 (rg S .r8))),
    (24, subL (.bin .add .W64 spS (x24 (rg S .r8))) 24)]

/-- Into the left half's inner loop: the hole's `24 p`, `tmp`'s key, the scratch's `[p - 2]`. -/
def σLb (S : SState) : List (Nat × Sym) :=
  [(21, rg S .rdx), (22, rg S .r8), (29, rg S .rcx), (23, rg S .r10), (25, rg S .r11), (26, rg S .r9),
    (24, subL (.bin .add .W64 spS (rg S .r11)) 48)]

/-- Into the left half's hole at `0`. -/
def σLz (S : SState) : List (Nat × Sym) :=
  [(21, rg S .rdx), (22, rg S .r8), (29, rg S .rcx), (23, rg S .r10), (25, rg S .r11), (26, rg S .r9),
    (24, spS)]

/-- Into the right half's head: `i`, `v + 24 h`, the scratch's `[h..)`, `24 i`, the elements. -/
def σRa (S : SState) : List (Nat × Sym) :=
  [(22, rg S .rdx), (27, rg S .rdi), (28, rg S .rcx), (29, rg S .r8),
    (23, .bin .add .W64 (rg S .rdi) (x24 (rg S .rdx))), (24, subL (.bin .add .W64 (rg S .rcx) (x24 (rg S .rdx))) 24)]

/-- Into the right half's inner loop. -/
def σRb (S : SState) : List (Nat × Sym) :=
  [(22, rg S .rdx), (27, rg S .rdi), (28, rg S .rcx), (29, rg S .r8), (23, rg S .r10), (25, rg S .r11),
    (26, rg S .r9), (24, subL (.bin .add .W64 (rg S .rcx) (rg S .r11)) 48)]

/-- Into the right half's hole at `0`. -/
def σRz (S : SState) : List (Nat × Sym) :=
  [(22, rg S .rdx), (27, rg S .rdi), (28, rg S .rcx), (29, rg S .r8), (23, rg S .r10), (25, rg S .r11),
    (26, rg S .r9), (24, rg S .rcx)]

/-- Into the merge's loop: the runs' fronts and backs, the output's, the steps left. -/
def σMg (S : SState) : List (Nat × Sym) :=
  [(30, rg S .rcx), (31, rg S .rdi), (32, rg S .rsi), (33, rg S .rdx), (34, rg S .r8), (35, rg S .r9),
    (36, rg S .rax)]

/-- Out of the merge's loop. -/
def σOd (S : SState) : List (Nat × Sym) :=
  [(37, rg S .rcx), (38, rg S .rdi), (39, rg S .rsi), (40, rg S .rdx), (41, rg S .r8)]

/-! ## The leaves' registers, by the cut they go to -/

/-- The scratch's `[h]`. -/
def spH : Sym := .bin .add .W64 spS (x24 hS)

/-- `b + 24 n - 24`, an array's last element. -/
def endA (b : Sym) : Sym := .bin .add .W64 (.lit (2 ^ 64 - 24)) (.bin .add .W64 b (x8 (x3 (.var 4))))

/-- `24 p0`, from the presorted count's low 32 bits. -/
def p24 : Sym := x3 (.un .trunc .W32 (x8 (.var 21)))

/-- `24 (i + 1)`, from `24 i` (ghost 29). -/
def nx24 : Sym := .bin .add .W64 (.lit 24) (.var 29)

/-- Into the merge: the left half's front the scratch, the right half's `rf`, the left half's back `lb`, the right
half's back the scratch's end, the output's ends the slice's. -/
def toMg (S : SState) (rf lb : Sym) : Bool :=
  rg S .rcx == rf && rg S .rdi == spS && rg S .rsi == endA spS && rg S .rdx == lb && rg S .r8 == .var 5 &&
    rg S .r9 == endA (.var 5) && rg S .rax == hS

/-- Into the left half's head: the presorted count `p0`, `i`, `24 i`. -/
def toLa (S : SState) (p0 i i24 : Sym) : Bool := rg S .rdx == p0 && rg S .r8 == i && rg S .rcx == i24

/-- Into the right half's head: `i`, `v + 24 h`, the scratch's `[h]`, `24 i`. -/
def toRa (S : SState) (i vh sh i24 : Sym) : Bool :=
  rg S .rdx == i && rg S .rdi == vh && rg S .rcx == sh && rg S .r8 == i24

/-- Into the left half's inner loop or hole at `0`: `v[i]` (R10), the hole's `24 p` (R11), `tmp`'s key (R9). -/
def toLh (S : SState) (r10 r11 r9 : Sym) : Bool :=
  rg S .rdx == .var 21 && rg S .r8 == .var 22 && rg S .rcx == .var 29 && rg S .r10 == r10 && rg S .r11 == r11 &&
    rg S .r9 == r9

/-- The same for the right half. -/
def toRh (S : SState) (r10 r11 r9 : Sym) : Bool :=
  rg S .rdx == .var 22 && rg S .rdi == .var 27 && rg S .rcx == .var 28 && rg S .r8 == .var 29 &&
    rg S .r10 == r10 && rg S .r11 == r11 && rg S .r9 == r9

/-- The merge's front comparison: the right run's front below the left's. -/
def cF : SBool := .cmp .ult .W64 (.load 2 16 8) (.load 1 16 8)

/-- The merge's back comparison: the right run's back below the left's. -/
def cB : SBool := .cmp .ult .W64 (.load 4 16 8) (.load 3 16 8)

/-- `1` or `0`. -/
def bit1 (c : SBool) : Sym := .ite c (.lit 1) (.lit 0)

/-- The merge's step: the fronts and backs moved by the comparisons, the output's ends one element in. -/
def mgStep (S : SState) : Bool :=
  rg S .rcx == .ite (.not cF) (.var 30) (.bin .add .W64 (.lit 24) (.var 30)) &&
    rg S .rdi == .ite cF (.var 31) (addL (.var 31) 24) &&
    rg S .rsi == .bin .add .W64 (.var 32) (x8 (x3 (.bin .add .W64 (.lit (2 ^ 64 - 1)) (bit1 cB)))) &&
    rg S .rdx == .bin .add .W64 (.var 33) (x8 (x3 (.bin .sub .W64 (.lit 0) (bit1 cB)))) &&
    rg S .r8 == .bin .add .W64 (.lit 24) (.var 34)

/-- And the output's back, the steps left. -/
def mgStep2 (S : SState) : Bool :=
  rg S .r9 == .bin .add .W64 (.lit (2 ^ 64 - 24)) (.var 35) && rg S .rax == .bin .sub .W64 (.var 36) (.lit 1)

/-! ## The elements the leaves store -/

/-- An element's first `m` bytes stored at byte `o` of region `r`, word `w` the value `src w`. -/
def cpB (S : SState) (r o m : Nat) (src : Nat → Sym) : Bool :=
  (List.range m).all fun i => findWrite r (o + i) S.mem == some (src (i / 8), i % 8)

/-- An element's three words. -/
abbrev cpW (S : SState) (r o : Nat) (src : Nat → Sym) : Bool := cpB S r o 24 src

/-- Region `r`'s element at `0`, word by word. -/
def ldW (r : Nat) (w : Nat) : Sym := .load r (8 * w) 8

/-- Region `r1`'s or `r2`'s, by `c`. -/
def iteW (c : SBool) (r1 r2 : Nat) (w : Nat) : Sym := .ite c (ldW r1 w) (ldW r2 w)

/-- `tmp`: `v[i]`'s first two words, its key from R9 (ghost 26). -/
def tmpW (w : Nat) : Sym := if w = 2 then .var 26 else ldW 1 w

/-- `sort4_stable`'s fifth comparison in `q2`: `is_less(unknown_right, unknown_left)` (regions 6, 7). -/
def c5r : SBool := .cmp .ult .W64 (.load 6 16 8) (.load 7 16 8)

/-- The odd tail's: the left run not spent. -/
def cO : SBool := .cmp .ult .W64 (.var 38) (.bin .add .W64 (.lit 24) (.var 40))

/-! ## The bytes the leaves write -/

/-- The frame. -/
def limF : List (Nat × Nat × Nat) := frD

/-- The frame and region `r`'s bytes `[a, b)`. -/
def limR (r a b : Nat) : List (Nat × Nat × Nat) := frD ++ [(r, a, b)]

/-- The presort's: the frame, the scratch's groups of `k` elements. -/
def limS (k : Nat) : List (Nat × Nat × Nat) := frD ++ [(3, 0, 24 * k), (4, 0, 24 * k)]

/-- The second `sort4_stable`'s leaf: the first group's maximum's first two words, the second group. -/
def limQ2 : List (Nat × Nat × Nat) := frD ++ [(3, 72, 88), (4, 0, 96)]

/-- The merge's step: the output's front and back. -/
def limM : List (Nat × Nat × Nat) := frD ++ [(5, 0, 24), (6, 0, 24)]

end

end ProverAsm.Bus.X64.Sort.SmallP
