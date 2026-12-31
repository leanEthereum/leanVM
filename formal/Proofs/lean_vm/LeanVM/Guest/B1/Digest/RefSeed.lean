/-
  LeanVM.Guest.B1.Digest.RefSeed

  The link's map inference for a body that reads a hinted buffer in a product before any command
  names it.
-/

module

public import LeanVM.Guest.Ref.Link

/-!
# Inference with a seeded prefix

`infer` names a hinted value where a command first reads it; a product reading it before (a heap
buffer's offsets, `chain · bigs^5`) gets the term `0` for it. `inferSeeded f r k` walks twice: the
second walk starts from the first's entries of the values below `k` (the hint's and those before it,
which no later naming changes), the names they own marked, so every product after them reads the
hint's name. Unverified, as `infer`: a wrong entry can only make the check fail. `inferOwned` also
names a hinted value no command reads.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Core

@[expose] public section

variable {X : Type} [DecidableEq X] [Coded X]

/-- The walk's state of `a` on the values below `k`, the names they own marked. -/
def Acc.seed (a : Acc X) (k : Nat) : Acc X :=
  let es := (List.range k).map a.entry
  ⟨es.reverse, k, es.foldl (fun u e => match e with
    | some (.v x, true) => u ||| 1 <<< Coded.code x
    | _ => u) 0⟩

/-- **`infer`, its second walk seeded** with the first's entries below `k`. -/
def inferSeeded (f : Fn) (r : Func X) (k : Nat) : Map X :=
  let a0 := (⟨[], 0, 0⟩ : Acc X).names f.params (r.params.map .v)
  match ((a0.stmts f.body r.body).1.seed k).stmts f.body r.body with
  | (⟨rev, _, _⟩, _) => Map.ofList (rev.reverse.map (·.getD (.const 0, false)))

/-- **`infer`, the hinted value `d` owning the name `x`**: a value only arithmetic reads (a hint a
branch tests) is named by no command; the second walk starts from the first's entries below `d + 1`,
`d`'s the owner of `x`. Unverified, as `infer`. -/
def inferOwned (f : Fn) (r : Func X) (d : Nat) (x : X) : Map X :=
  let a0 := (⟨[], 0, 0⟩ : Acc X).names f.params (r.params.map .v)
  let s := (a0.stmts f.body r.body).1.seed (d + 1)
  let s' : Acc X := ⟨s.rev.set (s.n - 1 - d) (some (.v x, true)), s.n, s.used ||| 1 <<< Coded.code x⟩
  match s'.stmts f.body r.body with
  | (⟨rev, _, _⟩, _) => Map.ofList (rev.reverse.map (·.getD (.const 0, false)))


/-- **`inferOwned`, then a walk seeded** with its entries below `k`: a value only arithmetic reads, and a later
one the body reads before any command names it. Unverified, as `infer`. -/
def inferOwnedSeeded (f : Fn) (r : Func X) (d : Nat) (x : X) (k : Nat) : Map X :=
  let a0 := (⟨[], 0, 0⟩ : Acc X).names f.params (r.params.map .v)
  let s := (a0.stmts f.body r.body).1.seed (d + 1)
  let s' : Acc X := ⟨s.rev.set (s.n - 1 - d) (some (.v x, true)), s.n, s.used ||| 1 <<< Coded.code x⟩
  match ((s'.stmts f.body r.body).1.seed k).stmts f.body r.body with
  | (⟨rev, _, _⟩, _) => Map.ofList (rev.reverse.map (·.getD (.const 0, false)))

/-! ## Owners seeded throughout a straight-line body

`inferSparse f r` seeds the second walk with every owner the first found, at its place, and no
other entry: a product reading a hinted value before the command that names it (`pack_pair`'s
`Y_SQ · s₂` before `assert_in_k`) reads its name. A value is seen in the second walk when it has an
entry (`Acc.assignS`), not when it lies below the count. Straight-line bodies only. Unverified, as
`infer`. -/

/-- `Acc.assign`, a value seen when it has an entry. -/
def Acc.assignS (a : Acc X) (d : V) (t : Tm X) (rs : List (Cmd X)) : Acc X × List (Cmd X) :=
  bif (a.entry d.idx).isSome then
    match rs with
    | .eq _ _ :: rs' => bif (a.h d).eqb t then (a, rs) else (a, rs')
    | rs => (a, rs)
  else
    match rs with
    | .eq (.v x) t' :: rs' =>
        bif t'.eqb t && !a.used.testBit (Coded.code x) then
          (a.give d (.v x, true) (a.used ||| 1 <<< Coded.code x), rs')
        else (a.give d (t, false) a.used, rs)
    | rs => (a.give d (t, false) a.used, rs)

/-- `Acc.atom` by `Acc.assignS`. -/
def Acc.atomS (a : Acc X) : Atom → List (Cmd X) → Acc X × List (Cmd X)
  | .const d c, rs => a.assignS d (.const c) rs
  | .copy d s, rs => a.assignS d (a.h s) rs
  | .add d x y, rs => a.assignS d (.add (a.h x) (a.h y)) rs
  | .mul d x y, rs => a.assignS d (.mul (a.h x) (a.h y)) rs
  | x, rs => a.atom x rs

/-- `Acc.stmts` on a straight-line body, by `Acc.atomS`. -/
def Acc.stmtsS (a : Acc X) : List Stmt → List (Cmd X) → Acc X × List (Cmd X)
  | [], rs => (a, rs)
  | .atom x :: ss, rs =>
      match a.atomS x rs with
      | (⟨rev, n, used⟩, rs) => Acc.stmtsS ⟨rev, n, used⟩ ss rs
  | s :: ss, rs =>
      match a.stmt s rs with
      | (⟨rev, n, used⟩, rs) => Acc.stmtsS ⟨rev, n, used⟩ ss rs

/-- **`infer`, its second walk seeded with every owner of the first.** -/
def inferSparse (f : Fn) (r : Func X) : Map X :=
  let a0 := (⟨[], 0, 0⟩ : Acc X).names f.params (r.params.map .v)
  match (a0.stmts f.body r.body).1 with
  | ⟨rev1, n1, used1⟩ =>
    let seed : Acc X := ⟨rev1.map (fun e => match e with
      | some (.v x, true) => some (.v x, true)
      | _ => none), n1, used1⟩
    match seed.stmtsS f.body r.body with
    | (⟨rev, _, _⟩, _) => Map.ofList (rev.reverse.map (·.getD (.const 0, false)))

end
end LeanVM.Guest.Ref
