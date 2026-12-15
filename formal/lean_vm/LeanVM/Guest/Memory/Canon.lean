/-
  LeanVM.Guest.Memory.Canon

  Re-choosing the dead outputs of a call tree: a `KECCAK`'s unread second output cell, set to its canonical word.
-/

module

public import LeanVM.Guest.Memory.Retemp
public import LeanVM.Guest.Value.KeccakLayout

/-!
# Dead outputs

A range row writes `20` bytes at byte `0` into a two-cell buffer it never reads. A valid tree constrains only those
bytes (`KeccakWrites`), so the second cell may hold anything past byte `4`, while the executor writes zero there.
`D f` lists the values of `f` that no statement names but as such a `KECCAK`'s second output (`DeadOk`, a decidable
check of the program), `canonE` is the word with the bytes the write constrains and zero elsewhere, and
`Tree.canon D` takes it at every dead value of every instance. The tree keeps its path, its callees, its `HeapBuf`s and
its placement, and stays valid on the same reader (`valid_canon`), because no atom but the `KECCAK` reads a dead value
(`atom_holds_canon` for the `KECCAK`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open LeanVM.Guest.Value.Keccak (SlotTail)

@[expose] public section

/-- **The canonical second cell**: the low `32` bits of limb `0`, zero elsewhere. -/
def canonE (w : E) : E := ⟨⟨w.c0.lane &&& 0xFFFFFFFF⟩, 0, 0⟩

theorem slotTail_canonE (w : E) : SlotTail (canonE w) := by
  sorry

/-- An atom names no dead value, but a `KECCAK` that writes `20` bytes at byte `0` into two cells names it as its
second output. -/
def atomDeadOk (D : List V) : Atom → Bool
  | .keccak ins outs fl =>
      D.all fun v ↦ !ins.contains v &&
        (!outs.contains v || (fl.place == some 0 && outs.length == 2 && outs[1]? == some v))
  | a => D.all fun v ↦ !(atomUses a ++ atomTmps a).contains v

mutual
/-- A statement names no dead value but in such a `KECCAK`. -/
def stmtDeadOk (D : List V) : Stmt → Bool
  | .atom a => atomDeadOk D a
  | .ite c z n => !D.contains c && listDeadOk D z && listDeadOk D n
  | .match_ x arms => !D.contains x && armsDeadOk D arms
  | .call _ args rets => D.all fun v ↦ !args.contains v && !rets.contains v
  | .callIf c _ args => !D.contains c && D.all fun v ↦ !args.contains v
  | .dispatch x _ args rets => !D.contains x && D.all fun v ↦ !args.contains v && !rets.contains v
  | .ret vs => D.all fun v ↦ !vs.contains v

/-- `stmtDeadOk` of a block. -/
def listDeadOk (D : List V) : List Stmt → Bool
  | [] => true
  | s :: ss => stmtDeadOk D s && listDeadOk D ss

/-- `stmtDeadOk` of arms. -/
def armsDeadOk (D : List V) : List (List Stmt) → Bool
  | [] => true
  | a :: as => listDeadOk D a && armsDeadOk D as
end

/-- **A function's dead values** `D`: named by no parameter and only as `atomDeadOk` describes. -/
def fnDeadOk (D : List V) (fn : Fn) : Bool :=
  listDeadOk D fn.body && D.all fun v ↦ !fn.params.contains v

/-- **Every function of the program has dead values `D fn.id` (`fnDeadOk`).** -/
def ProgDeadOk (P : Core.Program) (D : FnId → List V) : Prop := ∀ fn ∈ P, fnDeadOk (D fn.id) fn = true

variable (D : FnId → List V)

/-- The valuation of an instance of `f` with its dead values canonical. -/
def canonVal (f : FnId) (σ : Val) : Val := fun v ↦ if v ∈ D f then canonE (σ v) else σ v

mutual
/-- **The canonical tree**: every instance's dead values canonical. -/
def Tree.canon : Tree → Tree
  | .node f σ bufs kids => .node f (canonVal D f σ) bufs (Tree.canonKids kids)
  | .phantom f σ => .phantom f σ

/-- The canonical callees. -/
def Tree.canonKids : List Tree → List Tree
  | [] => []
  | k :: ks => k.canon :: Tree.canonKids ks
end

variable {D}

theorem canon_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} :
    (Tree.node f σ bufs kids).canon D = .node f (canonVal D f σ) bufs (Tree.canonKids D kids) := by
  rw [Tree.canon]

theorem canon_phantom {f : FnId} {σ : Val} : (Tree.phantom f σ).canon D = .phantom f σ := by
  rw [Tree.canon]

theorem canonKids_cons {k : Tree} {ks : List Tree} :
    Tree.canonKids D (k :: ks) = k.canon D :: Tree.canonKids D ks := by
  rw [Tree.canonKids]

theorem canonKids_nil : Tree.canonKids D [] = [] := by
  rw [Tree.canonKids]

/-! ## The core facts: what canonical dead values leave unchanged -/

section Core

variable {P : Core.Program} (hD : ProgDeadOk P D) {f : FnId} {fn : Fn} (hf : P.find? f = some fn) {σ : Val}
include hD hf

/-- The canonical valuation takes the same path. -/
theorem walk_canon : walk (canonVal D f σ) fn.body = walk σ fn.body := by
  sorry

theorem canon_params : fn.params.map (canonVal D f σ) = fn.params.map σ := by
  sorry

/-- On a path that returns, the returned values are not dead. -/
theorem canon_rets {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    vs.map (canonVal D f σ) = vs.map σ := by
  sorry

/-- On a path that returns, every event but a `KECCAK` names only values the canonical valuation keeps. -/
theorem evAgreeK_canon {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    ∀ e ∈ es, (∀ ins outs fl, e ≠ .atom (.keccak ins outs fl)) → ∀ v ∈ e.uses, canonVal D f σ v = σ v := by
  sorry

/-- On a path that returns, every atom is `atomDeadOk`. -/
theorem atomDeadOk_of_walk {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) {a : Atom}
    (ha : Ev.atom a ∈ es) : atomDeadOk (D f) a = true := by
  sorry

/-- **The events of a canonical path hold** on the same reader. -/
theorem events_holds_canon {rd : Reader} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) : ∀ e ∈ es, e.Holds rd (canonVal D f σ) := by
  sorry

theorem events_canon {bufs bufs' : List ℕ} {ks ks' : List Tree} :
    (Tree.node f (canonVal D f σ) bufs ks).events P = (Tree.node f σ bufs' ks').events P := by
  sorry

end Core

end

end LeanVM.Guest.Memory
