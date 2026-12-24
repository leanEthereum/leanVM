module

public import Elf.X64.Sym.Exec

/-!
# `gkr::prove_products_with`: an edge's ghosts read off its leaf

A ghost of the next cut is a term the leaf holds: a register's, a vector register's lane, a word
of the local area, or a fixed term (`Src`). `srcσ S gs` is the edge's substitution from the leaf's
state `S`; the walks' checks state it so, and the kernel evaluates it with the check.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- Where a ghost's term is in a leaf. -/
inductive Src
  | reg (r : Reg64)
  | vl (r : RegMm) (j : Nat)
  | word (off : Nat)
  | lit (s : Sym)
  deriving DecidableEq, Repr

/-- The term of `s` in the leaf `S` (a missing register or lane an impossible literal: the check
fails). -/
def Src.val (S : SState) : Src → Sym
  | .reg r => (S.reg r).getD (.lit 18446744073709551615)
  | .vl r j => ((S.vreg r).getD []).getD j (.lit 18446744073709551615)
  | .word o => loadSym (S.mem ++ S.known) 8 o 8
  | .lit s => s

/-- The edge's ghosts from the leaf `S`. -/
def srcσ (S : SState) (gs : List (Nat × Src)) : List (Nat × Sym) := gs.map fun q => (q.1, q.2.val S)

/-- A vector register's two lanes as ghosts `g`, `g + 1`, for each register from `g0` on. -/
def vσ (g0 : Nat) (rs : List RegMm) : List (Nat × Src) :=
  rs.zipIdx.flatMap fun (r, j) => [(g0 + 2 * j, .vl r 0), (g0 + 2 * j + 1, .vl r 1)]

end

end ProverAsm.Bus.X64.Products
