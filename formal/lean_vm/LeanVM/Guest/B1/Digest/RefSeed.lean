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

open LeanVM.Guest.Core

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

end
end LeanVM.Guest.Ref
