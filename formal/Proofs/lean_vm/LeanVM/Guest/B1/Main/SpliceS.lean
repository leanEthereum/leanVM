/-
  LeanVM.Guest.B1.Main.SpliceS

  A straight block's skeleton of entries, and its entries with its callees' spliced in.
-/

module

public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.Pops

/-!
# A straight block's entries

* `Stmt.popS`, `spliceS`: a straight block's skeleton of entries, a witness hint's or a frame's callee's, and its
  entries with the callees' spliced in;
* `splice_straight`: a straight block's events splice as its skeleton.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- What a straight statement pops: a witness hint's stream and destination, or (`none`) its frame's callee's
entries. -/
def Stmt.popS : Stmt → Option (Option (String × Dest))
  | .atom (.hint (.witness s d)) => some (some (s, d))
  | .call .. => some none
  | .callIf .. => some none
  | _ => none

/-- A skeleton's entries, each frame's callee's taken from `ks` in turn. -/
def spliceS (rd : Reader) (σ : Val) : List (Option (String × Dest)) → List (List Pop) → List Pop
  | [], _ => []
  | some (s, d) :: xs, ks => (s, d.words rd σ) :: spliceS rd σ xs ks
  | none :: xs, ks => ks.headD [] ++ spliceS rd σ xs ks.tail

variable {rd : Reader} {σ : Val}

/-- **A straight block's events splice as its skeleton.** -/
theorem splice_straight : ∀ (pre : List Stmt), pre.all Main.Stmt.straight = true → ∀ ks : List (List Pop),
    splice rd σ (pre.flatMap (Main.slEvs σ)) ks = spliceS rd σ (pre.filterMap Stmt.popS) ks
  | [], _, _ => rfl
  | s :: pre, h, ks => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons]
    match s, h.1 with
    | .atom a, _ =>
      rw [show Main.slEvs σ (.atom a) = [.atom a] from rfl, List.singleton_append, splice,
        splice_straight pre h.2]
      cases a with
      | hint x =>
        cases x with
        | witness s d => rfl
        | _ => rfl
      | _ => rfl
    | .call f args rets, _ =>
      show ks.headD [] ++ splice rd σ (pre.flatMap (Main.slEvs σ)) ks.tail = _
      rw [splice_straight pre h.2]
      rfl
    | .ite c [] [], _ =>
      show splice rd σ (.inK c :: pre.flatMap (Main.slEvs σ)) ks = _
      rw [splice, splice_straight pre h.2]
      rfl
    | .callIf c f args, _ =>
      have e : ∀ es, splice rd σ ((if σ c = 0 then Ev.skip f args else .call f args []) :: es) ks =
          ks.headD [] ++ splice rd σ es ks.tail := fun es => by split <;> rfl
      show splice rd σ ((if σ c = 0 then Ev.skip f args else .call f args []) :: pre.flatMap (Main.slEvs σ)) ks = _
      rw [e, splice_straight pre h.2]
      rfl

end
end LeanVM.Guest.B1.Main
