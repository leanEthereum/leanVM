/-
  Guest.Functions.Sig.Shapes

  The statement shapes the signature verifiers' templates are written in.
-/

module

public import Guest.Functions.Sig.Decide
public import Guest.BytecodeLevel.KernelList
public import Guest.Renumber

/-!
# Statement shapes

A template writes out the statements of a guest construct with its values `V.n k` numbered from a
base `b`, in the order of their first occurrence, as `Fn.renumber` numbers them. The `…Data`
modules prove the guest's core IR equal to the templates by kernel evaluation.
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Parameters Common.Parameters

@[expose] public section

/-! ## Joins by the recursor

The kernel evaluates a template once per check, and `++`, `List.flatMap` and `List.map` reduce
through their `brecOn` encodings, several steps per element where the recursor takes one: a
template's hot joins are `appR`, `flatR` and `BytecodeLevel.mapR`. Such a template states its `++` form
(`walkT_def`, `walksT_succ`, `armM_def`), which the proofs read, and compiled code runs the
structural functions (`@[csimp]`). -/

theorem flatR_mapR {α β : Type} (f : α → List β) (l : List α) : flatR (BytecodeLevel.mapR f l) = l.flatMap f := by
  rw [flatR_eq, BytecodeLevel.mapR_eq, List.flatMap_def]

/-! ## Statement shapes -/

def cst (b : Nat) (c : E) : Stmt := .atom (.const (.n b) c)
def hintW (s : String) (vs : List V) : Stmt := .atom (.hint (.witness s (.stack vs)))
def addS (d a b : V) : Stmt := .atom (.add d a b)
def mulS (d a b : V) : Stmt := .atom (.mul d a b)
def copyS (d s : V) : Stmt := .atom (.copy d s)
def loadS (d p : V) (off : Nat) : Stmt := .atom (.load d p off)
def kecS (ins outs : List V) (flags : LeanVM.Semantics.KeccakFlags) : Stmt :=
  .atom (.keccak ins outs flags)

/-- `n` consecutive values from `o`. -/
def runV (o n : Nat) : List V := (List.range n).map fun k => .n (o + k)

/-- The range check `log x < k` against the word `bound = g^(k-1)` at `b`, its witnesses from
`b + 1`. -/
def rangeS (x : V) (bound : E) (b : Nat) : List Stmt :=
  [cst b bound, .atom (.rangeCheck x (.n (b + 1)) (.n (b + 2)) (.n (b + 3)) (.n b))]

/-- Bits pinned Boolean: `x = x · x` for each. -/
def booleans (base n : Nat) : List Stmt :=
  (List.range n).map fun j => mulS (.n (base + j)) (.n (base + j)) (.n (base + j))

/-! ## Constants -/

/-- An address's type field, `tag · 2^56`. -/
def tw (tag : Nat) : Nat := tag * 2 ^ 56
def hiMul : Nat := 2 ^ 32
def stepMul : Nat := 2 ^ 61

/-- A 128-bit literal (`litField`). -/
def lit (c : Nat) : E := word (c % 2 ^ 64) (c / 2 ^ 64 % 2 ^ 64)

/-- The digit sum of `k`'s `n` low base-4 digits (`DIGIT_SUMS`). -/
def digitSum (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => k / 4 ^ n % 4 + digitSum k n

end
end LeanVM.Guest.Functions.Sig
