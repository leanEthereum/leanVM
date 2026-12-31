/-
  LeanVM.Compiler.Keys

  The checks that a function finds the jump tables it reads written.
-/

module

public import LeanVM.Compiler.Slots
public import LeanVM.Compiler.Place

/-!
# The checks of the jump tables' groups

`Keys` (`Slots.lean`) proposes which slots `__jump_tables` leaves to a branch of `main` and which functions read them. Two
checks of the placed functions make the proposal a fact, `keyCallsB` and `guardsB`:

* `keyCallsB K f body`: a function calls functions of no group or of its own, and `main` one of group `k` only by a call on
  the condition cell that is the guard of `k`;
* `guardsB S base none S.keys.groups body`: `main`'s body starts with instructions and one branch per group, on the
  group's guard, whose `nonzero` block writes the group's slots, each `SET` the slot's value to its cell past `base`.

So a function of group `k` runs only where the guard of `k` is not zero, and there the slots of `k` are written
(`Sound/Keys.lean`).
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

mutual
/-- Every call of a placed statement is one `ok` allows, of the callee's and, for a `.call`, its condition cell. -/
def PStmt.callsB (ok : Option Cell → FnId → Bool) : PStmt → Bool
  | .op _ _ => true
  | .ite _ _ _ z _ _ _ n => callsL ok z && callsL ok n
  | .chain _ _ _ _ _ _ stages => callsSg ok stages
  | .call _ c => ok (some c.oc) c.callee
  | .loopNext _ g _ _ _ _ _ _ => ok none g
  | .dispatch _ gs _ _ _ _ _ _ _ _ => gs.all (ok none)
  | .ret _ _ => true
  | .halt _ _ _ => true
def callsL (ok : Option Cell → FnId → Bool) : List PStmt → Bool
  | [] => true
  | s :: ss => s.callsB ok && callsL ok ss
def callsA (ok : Option Cell → FnId → Bool) : List (List PStmt) → Bool
  | [] => true
  | a :: as => callsL ok a && callsA ok as
def callsSg (ok : Option Cell → FnId → Bool) : List (List (List PStmt)) → Bool
  | [] => true
  | s :: ss => callsA ok s && callsSg ok ss
end

/-- The function `f` may call `g`, on the condition cell `oc`: `g` has no group or `f`'s, or `f` is `main` and `oc` the
guard of `g`'s group. -/
def Keys.callB (K : Keys) (f : FnId) (oc : Option Cell) (g : FnId) : Bool :=
  Nat.beq (K.fn g) 0 || (Nat.beq (K.fn g) (K.fn f) || (Nat.beq f 1 && match oc, K.group (K.fn g) with
    | some c, some (c', _, _) => Nat.beq c c'
    | _, _ => false))

/-- The calls of the placed function `f` keep to its group. -/
def keyCallsB (K : Keys) (f : FnId) (body : List PStmt) : Bool := callsL (K.callB f) body

/-- The same jump table entry: an instruction or a function's first. -/
def KVal.entryEq : KVal → KVal → Bool
  | .at f i, .at g j => Nat.beq f g && Nat.beq i j
  | .entry f, .entry g => Nat.beq f g
  | _, _ => false

theorem KVal.eq_of_entryEq {k v : KVal} (h : k.entryEq v = true) :
    k = v ∧ ((∃ f i, v = .at f i) ∨ ∃ f, v = .entry f) := by
  unfold KVal.entryEq at h
  split at h <;> simp_all [Nat.beq_eq]

/-- `ps` writes the jump table entries `vs` to the cells from `c` on, one `SET` each. -/
def setsB : Nat → List PStmt → List KVal → Bool
  | _, [], [] => true
  | c, .op _ (.set o k) :: ps, v :: vs => Nat.beq o c && (k.entryEq v && setsB (Nat.succ c) ps vs)
  | _, _, _ => false

/-- The body `ps` starts with instructions, none a jump, and a branch per group of `gs`, in order, each an `ite` on the
group's guard with an empty `zero` block and a `nonzero` block that writes the group's slots, to `main`'s cells past
`base`. `own`: an instruction before set cell `selfFp` to `1`, the frame's own frame pointer in `main`, which a
branch's `JUMP` reloads from that cell. -/
def guardsB (S : Slots) (base : Nat) : Bool → List (Cell × Nat × Nat) → List PStmt → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | own, (c, a, b) :: gs, s :: ss => match s with
    | .op _ (.set o (.const 1 0 0)) => guardsB S base (own || Nat.beq o selfFp) ((c, a, b) :: gs) ss
    | .op _ o => !o.isJump && guardsB S base own ((c, a, b) :: gs) ss
    | .ite _ c' _ [] true _ _ nz =>
        Nat.beq c' c && (own &&
          (setsB (base + a) nz ((S.vals.toList.drop a).take (b - a)) && guardsB S base own gs ss))
    | _ => false

/-- What is checked of a program's groups but for the calls, `main` the first function: `__jump_tables` writes no slot
past the last, and `main` has no group and writes every group's slots. -/
def keysMainB (S : Slots) (pfs : List Placed) : Bool :=
  Nat.ble S.early S.size && Nat.beq (S.keys.fn 1) 0 && match pfs with
    | [] => true
    | m :: _ => guardsB S m.fn.frameSize false S.keys.groups m.fn.body

/-- What is checked of a program's groups on its placed functions: `keysMainB`, and each function's calls keep to its
group. -/
def keysB (S : Slots) (pfs : List Placed) : Bool :=
  keysMainB S pfs && pfs.all fun pf => keyCallsB S.keys pf.fn.id pf.fn.body

end
end LeanVM.Compiler
