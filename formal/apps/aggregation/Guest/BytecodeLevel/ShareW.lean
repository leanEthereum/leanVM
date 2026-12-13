/-
  Guest.BytecodeLevel.ShareW

  What the sharing check reads of a function, and its tests of a value: the pieces the verified
  emitter's sharing companion (`Emit/ShareK.lean`) is built from.
-/

module

public import Guest.BytecodeLevel.ShareDefs
public import Guest.BytecodeLevel.Tail
import Mathlib.Util.CompileInductive

/-!
# The sharing check's pieces

The compiler puts several values in one frame cell; on the honest memory a cell holds one word,
so the values a path names in one cell must be equal (`ShareOk.path`). The verified emitter's
sharing companion (`Emit.ShareK`) checks it on the emitter's walk, from the pieces here: what it
reads of the function (`Fx`, `fx`), an occurrence's static facts (`valOk`), a range check's
temporaries and a frame run listed (`listedA`), and the tagged bit sets of the values named and
the cells claimed (`bitT`, `setT`).
-/

namespace LeanVM.Guest.BytecodeLevel.ShareW

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec
open LeanVM.Guest.Check

@[expose] public section

/-! ## Values -/

/-- `v` is `V.n v.idx`. -/
def vnOk (v : V) : Bool := List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) v.path && Nat.beq v.tag 0

/-- `c` is among `l`. -/
def memN (c : ℕ) (l : List ℕ) : Bool := List.rec (motive := fun _ ↦ Bool) false (fun d _ r ↦ Nat.beq c d || r) l

/-! ## Tagged bit sets -/

/-- Bit `i` of a tagged set: bit `i + 64`, the low 64 bits a tag. The kernel hashes a literal by its
low 64 bits, so a set that grows keeps them varying (the last number set), or every version of it
would hash alike. -/
def bitT (s i : ℕ) : Bool := bitN s (Nat.add i 64)

/-- `s` with bit `i` set, tagged `i`. -/
def setT (s i : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.shiftLeft (Nat.shiftRight s 64) 64) (Nat.shiftLeft 1 (Nat.add i 64)))
    (Nat.land i 18446744073709551615)

/-! ## The function -/

/-- What the sharing check reads of the function: each value's cell by number, the frame size, the next
frame's cells of a tail call's arguments, the fixed frame pointer cells and the temporaries' cells
(bit sets), the temporaries by cell, the frame runs. -/
structure Fx where
  cl : ℕ → ℕ
  fs : ℕ
  nx : List ℕ
  fpg : ℕ
  tc : ℕ
  tt : Trie ℕ
  runs : List (ℕ × ℕ)

/-- A cell a trie can key: at least `2`, within the trie's depth. -/
def keyable (c : ℕ) : Bool := Nat.ble 2 c && Nat.blt (c + 1) 1048576

section Fx

variable (F : Fx)

/-- **An occurrence's static facts** (`ShareOk.vals`): value `u` in cell `c`, `V.n` of its number,
the cell in the frame or the next frame's, no fixed frame pointer's, a temporary's only if `u` is
that temporary. -/
noncomputable def valOk (u : V) (c : ℕ) : Bool :=
  vnOk u && (Nat.blt c F.fs || memN c F.nx) && !bitN F.fpg c && (!bitN F.tc c || listedT F.tt u c)

/-- A frame run's values in consecutive cells from `base`, listed. -/
noncomputable def runOk (base : ℕ) : ℕ → List V → Bool
  | _, [] => true
  | k, v :: vs => Nat.beq (F.cl v.idx) (base + k) && listed F.runs v (base + k) && runOk base (k + 1) vs

/-- A range check's temporaries and a touch's cell are listed temporaries, a frame run listed. -/
noncomputable def listedA : Core.Atom → Bool
  | .rangeCheck _ _ t1 t2 _ => listedT F.tt t1 (F.cl t1.idx) && listedT F.tt t2 (F.cl t2.idx)
  | .touch t _ => listedT F.tt t (F.cl t.idx)
  | .frameAddr _ (r :: rs) => runOk F (F.cl r.idx) 0 (r :: rs)
  | _ => true

end Fx

/-- What the sharing check reads of function `cf` with certificate cells `locs`, completeness data `P` and
frame size `fs`, its cells read through `cl`. -/
noncomputable def fx (cf : Core.Fn) (P : Plumb) (fs : ℕ) (cl : ℕ → ℕ) : Fx :=
  ⟨cl, fs, (tailArgsL cf).zipIdx.filterMap (fun p ↦
      bif Nat.beq (cl p.1.idx) (fs + (2 + p.2)) then some (fs + (2 + p.2)) else none),
    fpgCells P, tmpCells P, byCell P.tmps, P.runs⟩

end
end LeanVM.Guest.BytecodeLevel.ShareW
