/-
  LeanVM.Dsl.Fold

  Constant folding in the builder: a scalar the builder knows while elaborating (a field constant) or a value, and field expressions whose constants fold and whose identities (`x + 0`, `x * 1`) vanish before anything is emitted.
-/

module

public import LeanVM.Dsl.Mem
public import LeanVM.Dsl.Keccak

/-!
# Constant folding

A guest computes with values (`Word`) and with field constants it knows while elaborating (`E`): indices, loop counters and `Const` arguments make many operands constants, and which ones depends on the arguments. The builder folds them, so an author writes the arithmetic once for every argument:

* `FW`: a scalar that is a constant (`.c`) or a value (`.w`). `FW.val` materializes it (a constant is one `SET`), `FW.msg` gives it as a Keccak message cell (a zero is the padding run's).
* `Ex`: a field expression over constants (`.c`; `.g k` is `g^k`), values (`.w`; a frame cell `.v`), pointers (`.sh p k` is `p · g^k`) and actions (`.act`, a heap read `.ld`), built with `.add`, `.mul`, `.pow`. `Ex.lower` gives its value, `Ex.into d` writes it into the cell `d`, `Ex.bind` gives it as an `FW`. All three fold: a constant subexpression is computed by Lean, a sum with a constant `0` or a product with a constant `1` is its other operand, and nothing else is rewritten, except that a product of one `.w` value and `g`-powers is that pointer (`B.shifted`); the operands' instructions are emitted left to right, each constant set where its operand is lowered (the order the zkDSL's lowering and the zkDSL's lowering use).

So `acc := ← (acc.ex.add t.ex).bind` in a loop from `acc := .c 0` emits nothing at the first iteration (the sum is `t`) and one `XOR` at each later one. The lemmas state the value each one gives for expressions without actions, by cases on the fold: what is emitted differs, the value does not.
-/

namespace LeanVM.Dsl

open LeanVM.Parameters LeanVM.Core

@[expose] public section

/-- A scalar while elaborating: a field constant the builder knows, or a value. -/
inductive FW where
  | c (e : E)
  | w (x : Word)
  deriving Inhabited

/-- A field expression, lowered with its constants folded (`Ex.lower`, `Ex.into`, `Ex.bind`). -/
inductive Ex where
  /-- A constant. -/
  | c (e : E)
  /-- A value, which a product with `g`-powers shifts as a pointer. -/
  | w (x : Word)
  /-- A value no product shifts as a pointer: a frame cell, which the zkDSL reads as no address (`g · cell` is a product, its operands in order). -/
  | v (x : Word)
  /-- The constant `g^k`, which also shifts a pointer: `p · g^k` is the pointer `B.shifted p k`. -/
  | g (k : Nat)
  /-- The pointer `p · g^k` (`B.shifted`). -/
  | sh (p : Word) (k : Nat)
  /-- A value an action computes when the expression is lowered there. -/
  | act (m : B Word)
  /-- The word at `p·g^off`, the pointer `p` and the offset `off` computed when the expression is lowered
  there (`a`); `p` may be an `addr` pointer (`B.deref`). -/
  | ld (a : B (Word × Nat))
  | add (a b : Ex)
  | mul (a b : Ex)
  /-- `a ^ k` by square-and-multiply. -/
  | pow (a : Ex) (k : Nat)

/-- An integer literal below `2^192` as the word the source reads it as: its three base-`2^64` digits are the word's
limbs, low first (`litField` below `2^128`, the expansion's `wide` literal above). -/
def natWord (n : Nat) : E := word (n % u64Bound) (n / u64Bound % u64Bound) (n / u128Bound % u64Bound)

namespace FW

/-- As a value: a constant is set (`B.const`). -/
def val : FW → B Word
  | .c e => B.const e
  | .w x => pure x

/-- As an expression. -/
def ex : FW → Ex
  | .c e => .c e
  | .w x => .w x

/-- As a Keccak message cell: a constant `0` is the padding run's zero, another constant is set. -/
def msg : FW → B Msg
  | .c e => if e == 0 then pure .zero else do return .cell (← B.const e).v
  | .w x => pure (.cell x.v)

end FW

namespace Ex

/-- Its value as a constant, when every leaf is one. -/
def const? : Ex → Option E
  | .c e => some e
  | .g k => some (gpowE k)
  | .add a b => match a.const?, b.const? with
    | some x, some y => some (x + y)
    | _, _ => none
  | .mul a b => match a.const?, b.const? with
    | some x, some y => some (x * y)
    | _, _ => none
  | .pow a k => a.const?.map (fieldPow · k)
  | _ => none

/-- A compile-time integer as the guest reads it in field arithmetic: its word (`natWord`), and when it is a power of two below `2^64` (the word `2^k` is `g^k`) also the `g`-power that shifts a pointer. -/
def nat (n : Nat) : Ex :=
  if n != 0 && n < 2 ^ 64 && n &&& (n - 1) == 0 then .g (Nat.log2 n) else .c (natWord n)

/-- The exponent of a product of `.g`s. -/
def gexp? : Ex → Option Nat
  | .g k => some k
  | .mul a b => match a.gexp?, b.gexp? with
    | some i, some j => some (i + j)
    | _, _ => none
  | _ => none

/-- The pointer a product of one value (or pointer) and `.g`s is. -/
def base? : Ex → Option (Word × Nat)
  | .w x => some (x, 0)
  | .sh p k => some (p, k)
  | .mul a b => match a.base?, b.gexp? with
    | some (p, k), some j => some (p, k + j)
    | _, _ => match a.gexp?, b.base? with
      | some j, some (p, k) => some (p, j + k)
      | _, _ => none
  | _ => none

/-- A factor's value beside a constant factor: a value `.w x` is read as the zkDSL's lowering reads a name, its `use` event recorded (`B.use`); any other factor is lowered. -/
def factor (e other : Ex) (lowered : B Word) : B Word :=
  match e with
  | .w x => if other.const?.isSome then B.use x else lowered
  | _ => lowered

/-- Its value: a constant is set; `0 + b` is `b`, `1 · b` is `b`; otherwise the operands left to right, then the operation; a product of a value and `.g`s is that pointer. -/
def lower (e : Ex) : B Word :=
  match e.const? with
  | some k => B.const k
  | none =>
    match e with
    | .c k => B.const k
    | .w x => pure x
    | .v x => pure x
    | .g k => B.const (gpowE k)
    | .sh p k => B.shifted p k
    | .act m => m
    | .ld a => do
        let (p, off) ← a
        B.loadVia p off
    | .add a b =>
        if a.const? == some 0 then b.lower
        else if b.const? == some 0 then a.lower
        else do B.add (← a.lower) (← b.lower)
    | .mul a b =>
        if a.const? == some 1 then b.lower
        else if b.const? == some 1 then a.lower
        else match (Ex.mul a b).base? with
          | some (p, k) => B.shifted p k
          | none => do B.mul (← factor a b a.lower) (← factor b a b.lower)
    | .pow a k =>
        if k = 0 then do
          let _ ← a.lower
          B.const 1
        else do B.pow (← a.lower) k

/-- Written into the cell `d`: a constant `SET`, a heap read a `DEREF` into `d`, a sum or product of two operands the operation into `d`, anything else a copy. -/
def into {ρ : Ty} (d : Var ρ) (e : Ex) : B Unit :=
  match e.const? with
  | some k => B.constInto d k
  | none =>
    match e with
    | .ld a => do
        let (p, off) ← a
        B.loadIntoVia d p off
    | .add a b =>
        if a.const? == some 0 then b.into d
        else if b.const? == some 0 then a.into d
        else do B.addInto d (← a.lower) (← b.lower)
    | .mul a b =>
        if a.const? == some 1 then b.into d
        else if b.const? == some 1 then a.into d
        else do B.mulInto d (← factor a b a.lower) (← factor b a b.lower)
    | e => do B.copy d (← e.lower)

/-- As an `FW`: a constant stays one, emitting nothing; anything else is lowered. -/
def bind (e : Ex) : B FW :=
  match e.const? with
  | some k => pure (.c k)
  | none => do return .w (← e.lower)

/-- As a returned value: written into its return cell (`into`), in order with the others. -/
def ret (e : Ex) : Ret := .into fun r => e.into (⟨r⟩ : Word)

end Ex

end
end LeanVM.Dsl
