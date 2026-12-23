/-
  LeanVM.Guest.CoreMode.Fam.PathDefs

  A block's path down nested branches: the branches it takes and the atoms it passes.
-/

module

public import LeanVM.Core.Memory.Static
public import LeanVM.Guest.CoreMode.Defs
public import LeanVM.Core.Memory.Atoms

/-!
# Paths down branches

A path `p` names, at each level, the first `ite` on a value `x` and the branch taken (`true`: `x ≠ 0`)
(`pathFind`). `pathAtoms ss p`: the top-level atoms before each step's `ite`, and at the last level
those before the first statement that may return (each an event on a path taking the branches `p` names,
`Res.pathAtoms_evs`, `CoreMode/Fam/Path.lean`). `CoreMode.condPath`: the path branch conditions name.
-/

namespace LeanVM.Guest.Res

open LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- A block's top-level atoms. -/
def blockAtoms (ss : List Stmt) : List Atom := ss.filterMap fun | .atom a => some a | _ => none

/-- An `ite` on `x`. -/
def isIteOn (x : V) : Stmt → Bool
  | .ite c _ _ => decide (c = x)
  | _ => false

/-- The `ite` at `i`, after statements that do not return. -/
def pathFindAt (ss : List Stmt) (i : ℕ) : Option (List Stmt × List Stmt × List Stmt × List Stmt) :=
  match ss[i]? with
  | some (.ite _ z n) => if Stmt.noRetListS (ss.take i) then some (ss.take i, z, n, ss.drop (i + 1)) else none
  | _ => none

/-- **The first `ite` on `x`**, after statements that do not return: those statements, its branches, and
the statements after it. -/
def pathFind (ss : List Stmt) (x : V) : Option (List Stmt × List Stmt × List Stmt × List Stmt) :=
  pathFindAt ss (ss.findIdx (isIteOn x))

/-- **The atoms a path passes**: before each step's `ite`, and at the last level before the first
statement that may return. -/
def pathAtoms : List Stmt → List (V × Bool) → List Atom
  | ss, [] => blockAtoms (ss.takeWhile Stmt.noRet)
  | ss, (x, br) :: p => match pathFind ss x with
    | some (pre, z, n, _) => blockAtoms pre ++ pathAtoms (if br then n else z) p
    | none => []

/-- The block a path ends in. -/
def pathEnd : List Stmt → List (V × Bool) → List Stmt
  | ss, [] => ss
  | ss, (x, br) :: p => match pathFind ss x with
    | some (_, z, n, _) => pathEnd (if br then n else z) p
    | none => []

/-- The branches a path names are taken: `x ≠ 0` exactly at `true`. -/
def Taken (σ : Val) (p : List (V × Bool)) : Prop := ∀ s ∈ p, (σ s.1 ≠ 0 ↔ s.2 = true)

end

end LeanVM.Guest.Res

namespace LeanVM.Guest.CoreMode

open LeanVM.Core

@[expose] public section

/-- **The path branch conditions name** (`Res.Taken`), in their order: `x = 0` the first branch of the `ite` on `x`. -/
def condPath : List CCond → Option (List (V × Bool))
  | [] => some []
  | .zero c :: g => (condPath g).map ((V.n c, false) :: ·)
  | .nonzero c :: g => (condPath g).map ((V.n c, true) :: ·)
  | .arm _ _ :: _ => none

end

end LeanVM.Guest.CoreMode
