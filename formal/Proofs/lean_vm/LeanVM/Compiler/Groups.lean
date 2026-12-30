/-
  LeanVM.Compiler.Groups

  The jump tables that only some runs use, written only on them.
-/

module

public import LeanVM.Compiler.Place
public import LeanVM.Compiler.Assemble

/-!
# Jump tables written by a branch of `main`

A slot costs one `SET` a run, whether or not the run reads it, and most tables serve one kind of input: raw signatures of
one scheme, or children. `main` marks such a kind at its start: an `ite` with no core statement in either block, on a
condition a later `callIf` of `main` tests (`Dsl.B.guardLoops`). The functions reached from `main` by those calls alone are
the marker's group (`Keys`), and the tables that they alone read are written in the marker's `nonzero` block, not by
`__jump_tables`.

`groupSlots` finds the groups, renumbers the slots (those `__jump_tables` writes first, then each group's) and writes the
markers' blocks. Nothing here is trusted: the checks of a placed function and of the keys (`keysB`) are of its output.
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

mutual
/-- The functions a placed statement calls. -/
def PStmt.callees : PStmt → List FnId
  | .op _ _ => []
  | .ite _ _ _ _ z _ _ _ n => calleesL z ++ calleesL n
  | .chain _ _ _ _ _ _ _ stages => calleesSg stages
  | .call _ c => [c.callee]
  | .loopNext _ g _ _ _ _ _ _ => [g]
  | .dispatch _ gs _ _ _ _ _ _ _ _ _ => gs
  | .ret _ _ => []
  | .halt _ _ _ => []
def calleesL : List PStmt → List FnId
  | [] => []
  | s :: ss => s.callees ++ calleesL ss
def calleesA : List (List PStmt) → List FnId
  | [] => []
  | a :: as => calleesL a ++ calleesA as
def calleesSg : List (List (List PStmt)) → List FnId
  | [] => []
  | s :: ss => calleesA s ++ calleesSg ss
end

/-- The first slots of a chain's stages with their lengths. -/
def stageTables : List Nat → List (List (List PStmt)) → List (Nat × Nat)
  | f :: fs, s :: ss => (f, s.length) :: stageTables fs ss
  | _, _ => []

mutual
/-- The jump tables a placed statement reads: first slot and length. -/
def PStmt.tables : PStmt → List (Nat × Nat)
  | .ite _ _ _ _ z _ _ _ n => tablesL z ++ tablesL n
  | .chain _ _ _ _ _ _ firsts stages => stageTables firsts stages ++ tablesSg stages
  | .dispatch _ gs _ _ _ _ _ _ first _ _ => [(first, gs.length)]
  | _ => []
def tablesL : List PStmt → List (Nat × Nat)
  | [] => []
  | s :: ss => s.tables ++ tablesL ss
def tablesA : List (List PStmt) → List (Nat × Nat)
  | [] => []
  | a :: as => tablesL a ++ tablesA as
def tablesSg : List (List (List PStmt)) → List (Nat × Nat)
  | [] => []
  | s :: ss => tablesA s ++ tablesSg ss
end

mutual
/-- The statement with its jump tables renumbered: the one at `f` to `r f`. -/
def PStmt.renumber (r : Nat → Nat) : PStmt → PStmt
  | .op h (.slot x f d) => .op h (.slot x (r f) d)
  | .ite h c b s z e d o n => .ite h c b s (renumberL r z) e d o (renumberL r n)
  | .chain h j x e o s firsts stages => .chain h j x e o s (firsts.map r) (renumberSg r stages)
  | .dispatch h gs p j x e o s first as rs => .dispatch h gs p j x e o s (r first) as rs
  | s => s
def renumberL (r : Nat → Nat) : List PStmt → List PStmt
  | [] => []
  | s :: ss => s.renumber r :: renumberL r ss
def renumberA (r : Nat → Nat) : List (List PStmt) → List (List PStmt)
  | [] => []
  | a :: as => renumberL r a :: renumberA r as
def renumberSg (r : Nat → Nat) : List (List (List PStmt)) → List (List (List PStmt))
  | [] => []
  | s :: ss => renumberA r s :: renumberSg r ss
end

/-- The cells of the markers of `main`'s body: its `ite`s with two empty blocks. -/
def markerCells (body : List PStmt) : List Cell :=
  body.filterMap fun
    | .ite _ c _ _ [] true _ _ [] => some c
    | _ => none

/-- `main`'s body with the block `blk k` in its `k`-th marker, from the `k`-th on. -/
def fillMarkers (blk : Nat → List PStmt) : Nat → List PStmt → List PStmt
  | _, [] => []
  | k, s :: ss => match s with
    | .ite h c b sf [] true d o [] => .ite h c b sf [] true d o (blk k) :: fillMarkers blk (k + 1) ss
    | s => s :: fillMarkers blk k ss

/-- The functions reached from `todo`. -/
def reachFrom (callees : FMap (List FnId)) : Nat → List FnId → FMap Unit → FMap Unit
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, f :: todo, seen =>
      if seen.contains f then reachFrom callees fuel todo seen
      else reachFrom callees fuel ((callees[f]?).getD [] ++ todo) (seen.insert f ())

/-- The jump table slots the placed functions fill, in order. -/
def fillsOf (fns : List Placed) : List Fill := fns.flatMap fun pf => (emitFn pf.fn).2.toList

/-- The program's placed functions, each marker of `main` with its group's `SET`s, the shared tables, and the slots. -/
def groupSlots (pfs : List Placed) (tables : Tables) : List Placed × Tables × Slots :=
  match pfs with
  | [] => ([], tables, .ofArray #[])
  | main :: _ =>
    let marks := markerCells main.fn.body
    let calls : FMap (List FnId) := pfs.foldl (fun m pf => m.insert pf.fn.id (calleesL pf.fn.body)) {}
    let fuel := (pfs.map fun pf => (calleesL pf.fn.body).length + 1).sum + 1
    -- the callees of `main` entered on each marker's condition alone, and the others
    let guarded (k : Nat) : List FnId := main.fn.body.filterMap fun
      | .call _ c => if marks[k]? = some c.oc then some c.callee else none
      | _ => none
    let roots := (List.range marks.length).map guarded
    let free := main.fn.body.flatMap fun
      | .call _ c => if marks.contains c.oc then [] else [c.callee]
      | s => s.callees
    let reach := (free :: roots).map fun fs => reachFrom calls fuel fs {}
    let key (f : FnId) : Nat :=
      if f = main.fn.id then 0
      else match (reach.zipIdx.filter fun r => r.1.contains f).map (·.2) with
        | [k] => k
        | _ => 0
    -- each table's group: its readers', if one
    let uses : List (Nat × Nat × Nat) :=
      pfs.flatMap fun pf => let k := key pf.fn.id; (tablesL pf.fn.body).map fun t => (t.1, t.2, k)
    let group : NMap (Nat × Nat) := uses.foldl (init := {}) fun m (f, n, k) => match m.get? f with
      | none => m.insert f (n, k)
      | some (_, k') => if k = k' then m else m.insert f (n, 0)
    let all : List (Nat × Nat × Nat) :=
      (List.range tables.len).filterMap fun f => (group.get? f).map fun (n, k) => (f, n, k)
    let order := (List.range (marks.length + 1)).map fun k => all.filter (·.2.2 = k)
    let place := order.flatten.foldl (init := (({} : NMap Nat), 0)) fun (m, at_) (f, n, _) => (m.insert f at_, at_ + n)
    let r (f : Nat) : Nat := (place.1.get? f).getD f
    let sizes := order.map fun ts => (ts.map (·.2.1)).sum
    let starts := (List.range (sizes.length + 1)).map fun k => (sizes.take k).sum
    let pfs := pfs.map fun pf => { pf with fn := { pf.fn with body := renumberL r pf.fn.body } }
    let tables : Tables := { len := place.2, shared := tables.shared.map fun (cs, f) => (cs, r f) }
    let vals := tableSlots tables.len (fillsOf pfs).toArray tables.entries
    let sets (k : Nat) : List PStmt := (List.range' (starts.getD (k + 1) 0) (sizes.getD (k + 1) 0)).map fun s =>
      .op [] (.set (main.fn.frameSize + s) (vals.getD s (.const 0 0 0)))
    let fns := pfs.foldl (init := 0) fun n pf => Nat.lor n (Nat.shiftLeft (key pf.fn.id) (4 * pf.fn.id))
    let groups := marks.zipIdx.map fun (c, k) => (c, starts.getD (k + 1) 0, starts.getD (k + 2) 0)
    let pfs := match pfs with
      | m :: rest => { m with fn := { m.fn with body := fillMarkers sets 0 m.fn.body } } :: rest
      | [] => []
    (pfs, tables, { vals, early := starts.getD 1 0, keys := { fns, groups } })

/-- A program placed (`placeProgram`), its jump tables grouped (`groupSlots`). -/
def placeGrouped (p : List TracedFn) : Except String (List Placed × Tables × Slots) :=
  (placeProgram p).map fun r => groupSlots r.1 r.2

end
end LeanVM.Compiler
