/-
  LeanVM.Core.Memory.Callees

  The functions a block of the core IR can call.
-/

module

public import LeanVM.Core

/-!
# The callees of a block

`Stmt.blockCallees` lists the functions a block names, in order, every branch and arm: what
`Memory.CallsIn` follows from (`callsIn_of_callees`), and the walk the tools take over a program's calls
(a snippet's reach in `Frontend.Expand.reached`, the stable names of `guest-core`).
-/

namespace LeanVM.Core.Memory

open LeanVM.Core

@[expose] public section

mutual
/-- The functions a statement can call. -/
def Stmt.callees : Stmt → List FnId
  | .ite _ z n => Stmt.blockCallees z ++ Stmt.blockCallees n
  | .match_ _ arms => Stmt.armsCallees arms
  | .call f _ _ => [f]
  | .callIf _ f _ => [f]
  | .dispatch _ fs _ _ => fs
  | _ => []

/-- The functions a block can call. -/
def Stmt.blockCallees : List Stmt → List FnId
  | [] => []
  | s :: ss => Stmt.callees s ++ Stmt.blockCallees ss

/-- The functions any arm can call. -/
def Stmt.armsCallees : List (List Stmt) → List FnId
  | [] => []
  | a :: as => Stmt.blockCallees a ++ Stmt.armsCallees as
end

end
end LeanVM.Core.Memory
