/-
  LeanVM.Dsl.Placement

  A runtime `match` placed as the zkDSL's lowering placed it, without the guest saying how: a `match` right after another chains from it, and arms that hash share the Keccak constants set before them.
-/

module

public import LeanVM.Dsl.Control
public import LeanVM.Dsl.Keccak

/-!
# Placement of a `match`

Two records of the trace change where the back end places a `match`'s values, not what the program computes, and the zkDSL's lowering made both from the program's shape. `B.matchPlaced` makes them the same way, so a guest's `vm_match` (`LeanVM.Dsl.Notation`) writes neither:

* A `match` followed in its block by another one, nothing emitted between them, ends each arm in the dispatch of the next one: its `chain` event (`B.chain`) goes between its targets and its arms. It is recorded when the next `match` is elaborated (`B.placeChain`), at the place the first one noted (`St.lastMatch`); the line markers after it move with the events.
* The arms of a `match` that hash (a `KECCAK` among their statements, found by elaborating them once where the
  `match` is and dropping the state) read the padding run and a two-to-one hash's closing lane from cells set
  before the arms (`B.keccakConsts`), unless the `match` is chained from the one before, whose arms it
  continues.

-/

namespace LeanVM.Dsl

open LeanVM.Parameters LeanVM.Core LeanVM.Compiler

@[expose] public section

mutual
/-- Whether a statement hashes: a `KECCAK` at any depth. -/
def stmtHashes : Stmt → Bool
  | .atom (.keccak ..) => true
  | .ite _ z n => stmtsHash z || stmtsHash n
  | .match_ _ arms => armsHashStmts arms
  | _ => false

/-- Whether a block hashes. -/
def stmtsHash : List Stmt → Bool
  | [] => false
  | s :: ss => stmtHashes s || stmtsHash ss

/-- Whether some arm hashes. -/
def armsHashStmts : List (List Stmt) → Bool
  | [] => false
  | a :: as => stmtsHash a || armsHashStmts as
end

/-- The state after the previous `match` of the block is chained into the next one, if nothing was emitted since it: its `chain` event inserted where it noted, the later line markers moved with the events; and whether it was. -/
def placeChainSt (st : St) : Bool × St :=
  match st.lastMatch with
  | some (pos, n) =>
    if n == st.out.size then
      (true, { st with
        trace := (st.trace.toList.take pos ++ [Event.chain] ++ st.trace.toList.drop pos).toArray
        lines := st.lines.map fun (k, l) => (if pos ≤ k then k + 1 else k, l) })
    else (false, st)
  | none => (false, st)

namespace B

/-- Chain the previous `match` of the block into the next one, if nothing was emitted since it. -/
def placeChain : B Bool := modifyGet placeChainSt

/-- Whether the arms hash, elaborated where the `match` is: a dry run whose state is dropped. -/
def armsHash {α : Type} (arms : List (B α)) : B Bool := do
  let st ← get
  return ((blocks arms).run st).1.any fun r => stmtsHash r.2

/-- The padding run and a two-to-one hash's closing lane, set before arms that hash, when `set`. -/
def keccakConsts (set : Bool) : B Unit :=
  if set then do
    let _ ← Keccak.padRun
    let _ ← B.const Keccak.twoToOneClose
    pure ()
  else pure ()

/-- `targets = match(log(x), ...)` placed as the zkDSL's lowering placed it: chained from the `match` before it in the block if nothing was emitted between them, the Keccak constants set before arms that hash unless it is chained; then noted as the block's last `match`. Arm `j` runs at `x = g^j` on the target cells. -/
def matchPlaced {τ : Ty} {α : Type} (x : Var τ) (ts : List (Option V))
    (arms : List (List V → B α)) : B (List V) := do
  let chainedIn ← placeChain
  let cells ← targets ts
  let st ← get
  let bodies := arms.map (· cells)
  let hash ← armsHash bodies
  keccakConsts (!chainedIn && hash)
  let _ ← matchArms x bodies
  modify fun st' => { st' with lastMatch := some (st.trace.size, st'.out.size) }
  return cells

end B

/-! ## The logic -/

variable {C : CallRel} {rd : Reader}

end
end LeanVM.Dsl
