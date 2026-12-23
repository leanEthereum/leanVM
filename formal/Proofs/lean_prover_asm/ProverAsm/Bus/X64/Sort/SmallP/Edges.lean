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

/-- Into `q2`: the second group's `unknown_right`, `unknown_left`, minimum, maximum. -/
def σQ2 (S : SState) : List (Nat × Sym) := [(25, rg S .rdi), (26, rg S .r12), (27, rg S .r8), (28, rg S .rsi)]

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

/-! ## The bytes the leaves write -/

/-- The frame. -/
def limF : List (Nat × Nat × Nat) := frD

/-- The frame and region `r`'s bytes `[a, b)`. -/
def limR (r a b : Nat) : List (Nat × Nat × Nat) := frD ++ [(r, a, b)]

/-- The presort's: the frame, the scratch's groups of `k` elements. -/
def limS (k : Nat) : List (Nat × Nat × Nat) := frD ++ [(3, 0, 24 * k), (4, 0, 24 * k)]

/-- The merge's step: the output's front and back. -/
def limM : List (Nat × Nat × Nat) := frD ++ [(5, 0, 24), (6, 0, 24)]

end

end ProverAsm.Bus.X64.Sort.SmallP
