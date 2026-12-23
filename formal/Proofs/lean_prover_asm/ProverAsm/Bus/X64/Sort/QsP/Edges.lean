module

public import ProverAsm.Bus.X64.Sort.QsP.Cuts

/-!
# `quicksort<(usize, Placement)>`'s edges

The ghosts each edge sets (`σ...`), from the leaf's state `S`, and the bytes each leaf writes (`lim...`).
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A register of a leaf. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- `n / 8` of `n`. -/
def q8Of (n : Sym) : Sym := .bin .shr .W64 n (.lit 3)

/-- `v[4 (n / 8)]`'s address. -/
def vBOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .shl .W64 (x3 (q8Of n)) (.lit 5))

/-- `v[7 (n / 8)]`'s address. -/
def vCOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .mul .W64 (q8Of n) (.lit 168))

/-- Into the loop's head: `v`, `n`, the limit, the ancestor pivot, the candidates. -/
def σLp (v n lim anc : Sym) : List (Nat × Sym) :=
  [(20, v), (21, n), (22, lim), (23, anc), (25, vBOf v n), (26, vCOf v n)]

/-- From the entry. -/
def σE : List (Nat × Sym) := σLp (.var 5) (.var 4) (.un .trunc .W32 (.var 2)) (.var 3)

/-- The limit less one. -/
def limDec : Sym := .bin .sub .W32 (.var 22) (.lit 1)

/-- To the pivot's cuts: its offset (RAX), the limit less one, its address. -/
def σPv (S : SState) : List (Nat × Sym) :=
  [(22, limDec), (24, rg S .rax), (29, .bin .add .W64 (.var 20) (rg S .rax))]

/-- The word a leaf wrote at offset `o` of the frame. -/
def fw (S : SState) (o : Nat) : Sym :=
  match findWrite 0 o S.mem with
  | some (v, 0) => v
  | _ => .lit 0

/-- Into a partition's loop: `k = 0`, the gap `v + 24`, the next element, the end, the pivot's key, the counters, the
copy's words. -/
def σIn (S : SState) (gap nxt key : Reg64) : List (Nat × Sym) :=
  [(30, .lit 0), (31, rg S gap), (44, rg S nxt), (32, rg S .rdi), (33, rg S key), (34, rg S .r11),
    (35, rg S .r10), (45, fw S 8), (46, fw S 16), (47, fw S 24)]

/-- The element at the count `k`, `vb + 24 k`. -/
def leftOf (k : Sym) : Sym := .bin .add .W64 vb (.bin .mul .W64 (x3 k) (.lit 8))

/-- A turn to the next: the count, the gap, the next element, the counters, the element at the count. -/
def σTurn (S : SState) (cnt : Reg64) : List (Nat × Sym) :=
  [(30, rg S cnt), (31, .var 44), (44, .bin .add .W64 (.var 44) (.lit 24)), (34, rg S .r11), (35, rg S .r10),
    (36, leftOf (rg S cnt))]

/-- To the last turn: the copy's address, the counters. -/
def σLast (S : SState) (cnt : Reg64) : List (Nat × Sym) :=
  [(30, rg S cnt), (31, .var 44), (44, .bin .add .W64 (.var 44) (.lit 24)), (36, leftOf (rg S cnt)),
    (37, rg S .rdi), (38, rg S .r8), (39, rg S .r9)]

/-- The element at the count `k`, `v + 24 k`. -/
def cntOf (k : Sym) : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 (x3 k) (.lit 8))

/-- To the pivot's swap back: the count, the element at it. -/
def σFin (S : SState) (cnt : Reg64) : List (Nat × Sym) := [(30, rg S cnt), (40, cntOf (rg S cnt))]

/-- Across the call on the left part: the pivot, the right part, its length. -/
def σRq (S : SState) : List (Nat × Sym) := [(41, rg S .r13), (42, rg S .r15), (43, rg S .rbx)]

/-- From `rq` to the loop's head. -/
def σRqLp : List (Nat × Sym) := σLp (.var 42) (.var 43) (.var 22) (.var 41)

/-- From `fe` to the loop's head: no ancestor pivot. -/
def σFeLp (S : SState) : List (Nat × Sym) := σLp (rg S .r14) (rg S .rbx) (.var 22) (.lit 0)

/-- The pivot's offset as the loop's head computes it below `64` elements: `v[0]`, `v[7 (n / 8)]` or `v[4 (n / 8)]`
less `v`, by two `cmov`s. -/
def pick3 (s : Sym) : Bool :=
  match s with
  | .bin .sub .W64 (.ite _ a (.ite _ b c)) d =>
    decide (a = .var 20) && decide (b = vCOf (.var 20) (.var 21)) && decide (c = vBOf (.var 20) (.var 21)) &&
      decide (d = .var 20)
  | _ => false

/-! ## The bytes the leaves write -/

/-- The frame. -/
def limF : List (Nat × Nat × Nat) := frD

/-- The frame and the first `a` bytes of region 1. -/
def lim1 (a : Nat) : List (Nat × Nat × Nat) := frD ++ [(1, 0, a)]

/-- The frame, the first `a` bytes of region 1 and region 2's element. -/
def lim2 (a : Nat) : List (Nat × Nat × Nat) := frD ++ [(1, 0, a), (2, 0, 24)]

end

end ProverAsm.Bus.X64.Sort.QsP
