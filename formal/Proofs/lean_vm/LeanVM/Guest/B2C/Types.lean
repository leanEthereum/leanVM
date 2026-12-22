/-
  LeanVM.Guest.B2C.Types

  The data of B2's completeness certificates: per compiled function, the frame cells its code
  holds beyond the core values (constants, frame pointers), its call sites and table jumps, and
  its range checks' temporaries and frame runs.
-/

module

public import Mathlib.Data.Nat.Notation
public import Spec.LeanIsa

/-!
# Completeness certificate data

The honest memory of a call instance holds, besides the words of its core values at their
certificate cells, what the compiled code reads from cells no core value occupies: constants a
`SET` writes once (`PC.k`), the frame pointer and its products (`PC.fpg`), the callee frame of
each call site and the target of each table jump. `Plumb` lists them for one compiled function.
-/

namespace LeanVM.Guest.B2C

@[expose] public section

/-- A cell's word, fixed for the function: a `SET` immediate's limbs, or `fp · g^e`. -/
inductive PC where
  | k (k0 k1 k2 : ℕ)
  | fpg (e : ℕ)
  deriving DecidableEq, Repr

/-- A call site: its argument and return values (by number), the cell holding the callee's
frame pointer, the return pc, and the cell a fused dispatch reads its target into (`0` if
none). -/
structure Site where
  args : List ℕ
  rets : List ℕ
  q : ℕ
  r : ℕ
  tgt : ℕ
  deriving DecidableEq, Repr

/-- What a function's frame holds beyond its core values: the fixed cells `stat`, the call sites,
the table jumps `(selector value, target cell, table base)`, the range checks' temporaries and
the frame runs' values with their cells `(value, cell)`, the most instructions of each opcode
(in `Opcode`'s order) a path through the function's code runs (`pmax`), and the chained `match`es `(p, x, ts, y, b)`: top-level statement `p` of the
body is a `match` on `V.n x` whose arm `k` ends in the table jump through cell `ts[k]`, from the
table at base `b`, into the arms of the next `match`, on `V.n y` (`chains`). -/
structure Plumb where
  stat : List (ℕ × PC) := []
  sites : List Site := []
  arms : List (ℕ × ℕ × ℕ) := []
  tmps : List (ℕ × ℕ) := []
  runs : List (ℕ × ℕ) := []
  pmax : List ℕ := []
  chains : List (ℕ × ℕ × List ℕ × ℕ × ℕ) := []
  /-- The cells past the frame holding the next frame's address `fp·g^fs`: its self cells, where a loop
  helper computes it. -/
  nxt : List ℕ := []
  deriving Repr

/-- The arms' counts of the `match` on `x`, if counted separately. -/
def armRaw (acs : List (ℕ × List (List ℕ))) (x : ℕ) : Option (List (List ℕ)) :=
  (acs.find? fun p ↦ Nat.beq p.1 x).map (·.2)

open LeanVM.Parameters in
/-- An opcode's position in `Opcode`'s order. -/
def opIdx : Opcode → ℕ
  | .xor => 0
  | .mulNative => 1
  | .setConstant => 2
  | .deref => 3
  | .jump => 4
  | .keccak => 5

end
end LeanVM.Guest.B2C
