/-
  LeanVM.Guest.Bridge.PairDefs

  The atoms every returning path of a body runs, and the heap pointers they pin.
-/

module

public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Core.Memory.Static

/-!
# A body's spine

`spine` is a body's top-level atoms before the first return, or branch or `match` that may return: every path that returns runs them. `armSpines` is the same of the arms of its top-level branches.

`ptrOk sp ag p`: the spine `sp` and the arms `ag` of its branches pin the heap pointer `p` (`ExecHeapCheck.lean`'s heap
runs read it).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- No `ret` in a block, nested ones included: by the recursor, for the kernel. -/
noncomputable def noRet : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- No `ret` in arms. -/
noncomputable def noRetArms : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- **A body's spine**: its top-level atoms before the first return, a branch or `match` that may
return included. -/
noncomputable def spine : List Stmt → List Atom
  | .atom a :: ss => a :: spine ss
  | .call .. :: ss => spine ss
  | .callIf .. :: ss => spine ss
  | .dispatch .. :: ss => spine ss
  | .ite _ z n :: ss => bif noRet z && noRet n then spine ss else []
  | .match_ _ arms :: ss => bif noRetArms arms then spine ss else []
  | _ => []

/-- **A body's top-level branches**: for each `if` and `match` on its spine (none of whose arms returns), the
spines of its arms. A returning path runs one arm of each whole (`armSpines_on_path`). -/
noncomputable def armSpines : List Stmt → List (List (List Atom))
  | .atom _ :: ss => armSpines ss
  | .call .. :: ss => armSpines ss
  | .callIf .. :: ss => armSpines ss
  | .dispatch .. :: ss => armSpines ss
  | .ite _ z n :: ss => bif noRet z && noRet n then [spine z, spine n] :: armSpines ss else []
  | .match_ _ arms :: ss => bif noRetArms arms then arms.map spine :: armSpines ss else []
  | _ => []

/-- An allocation atom's pointer. -/
def allocOf : Atom → Option V
  | .hint (.alloc d _) => some d
  | .hint (.allocDyn d _) => some d
  | _ => none

/-- A load's pointer. -/
def loadPtr : Atom → Option V
  | .load _ p _ => some p
  | _ => none

/-- A load's pointer, at offset `0`. -/
def loadPtr0 : Atom → Option V
  | .load _ p 0 => some p
  | _ => none

/-- A heap hint's pointer, writing from offset `0` at least one word. -/
def heapPtr0 (a : Atom) : Option V :=
  match atomHeapDest? a with
  | some (p, 0, _ + 1) => some p
  | _ => none

/-- An atom passing `t` on the spine `sp`, or in every arm of one of the branches `ag`. -/
def pins (sp : List Atom) (ag : List (List (List Atom))) (t : Atom → Bool) : Bool :=
  sp.any t || ag.any fun g ↦ g.all fun arm ↦ arm.any t

/-- **The spine pins a heap pointer**: in `K` by its allocation or a load through it, a word of
the memory by a load through it at offset `0` or a heap hint writing from offset `0`; a load on the
spine `sp` or in every arm of one of its branches `ag` (`pins`). -/
def ptrOk (sp : List Atom) (ag : List (List (List Atom))) (p : V) : Bool :=
  (sp.any (fun a ↦ allocOf a == some p) || pins sp ag (fun a ↦ loadPtr a == some p)) &&
    (pins sp ag (fun a ↦ loadPtr0 a == some p) || sp.any (fun a ↦ heapPtr0 a == some p))

/-- Every atom of a block, at any depth, passes `p`: by the recursor, for the kernel. -/
noncomputable def blockAll (p : Atom → Bool) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- Every atom of arms, at any depth, passes `p`. -/
noncomputable def armsAll (p : Atom → Bool) : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ p a) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ true) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

end

public section

theorem blockAll_cons (p : Atom → Bool) (s : Stmt) (ss : List Stmt) :
    blockAll p (s :: ss) = (blockAll p [s] && blockAll p ss) := by
  show (_ && _) = ((_ && true) && _)
  rw [Bool.and_true]
  rfl


end

end LeanVM.Guest.Bridge
