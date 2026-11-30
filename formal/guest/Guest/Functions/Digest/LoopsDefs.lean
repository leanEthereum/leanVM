/-
  Guest.Functions.Digest.LoopsDefs

  The shapes of loop helpers whose bodies call functions, and range checks found by evaluation,
  without their proofs.
-/

module

public import Guest.Functions.Digest.ChildListDefs
public import Guest.Functions.Digest.Steps
public import Guest.Functions.Digest.Chain

/-!
# Loops with calls; range checks by evaluation: the checks

The definitions of `Digest256/Loops.lean` (`rcBoundOk`, `rcConstOk`, `splitLoopF`, `loopShapeF`,
`loopPre`), apart from their proofs, which read the child claim lists' (`Digest256/ChildList`): `main`'s
proofs evaluate these checks, so they build beside the claim lists'.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `x` is range-checked against `b · g⁻¹` (`assert log x < log b`). -/
def rcBoundOk (atoms : List Atom) (x b : V) : Bool :=
  match rcOf atoms x with
  | some k => (match mulOf atoms k with
      | some (l, gi) => decide (l = b) && atoms.any (isConstAt gi 9223372036854775821 0)
      | none => false)
  | none => false

/-- `x` is range-checked against the constant `word lo 0`. -/
def rcConstOk (atoms : List Atom) (x : V) (lo : ℕ) : Bool :=
  match rcOf atoms x with
  | some k => atoms.any (isConstAt k lo 0)
  | none => false

/-- A `mul_range` helper's body: a flat block, the conditional call, `ret []`. -/
def splitLoopF : List Stmt → Option (List Stmt × V × FnId × List V)
  | [] => none
  | [_] => none
  | [s, t] => match s, t with
    | .callIf c f args, .ret [] => some ([], c, f, args)
    | _, _ => none
  | s :: t :: u :: rest =>
    if Stmt.flat s then (splitLoopF (t :: u :: rest)).map fun p => (s :: p.1, p.2) else none

/-- **The shape of a `mul_range` helper with calls** (`loopShape` for a flat block). -/
def loopShapeF (fn : Fn) (f : FnId) : Bool :=
  decide (2 ≤ fn.params.length) && decide (fn.params = (List.range fn.params.length).map V.n) &&
  match splitLoopF fn.body with
  | some (pre, c, g, args) =>
    g == f && decide (args.length = fn.params.length) && decide (args.tail = fn.params.tail) &&
      genMulOk (atomsIn pre) (args.headD default) (V.n 0) &&
      (match addOf (atomsIn pre) c with
       | some (p, q) => genMulOk (atomsIn pre) p (V.n 0) && decide (q = V.n 1)
       | none => false)
  | none => false

/-- The block of a loop helper's body. -/
def loopPre (fn : Fn) : List Stmt := ((splitLoopF fn.body).map (·.1)).getD []

theorem word_g1 : word 2 0 = gen ^ 1 := by rw [word_gen, pow_one]

end
end LeanVM.Guest.Functions.Digest
