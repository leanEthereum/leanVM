/-
  LeanVM.Guest.B1.Sig.BlockPops

  The witness-stream entries blocks of atoms pop: their hints', none for a block without witness hints.
-/

module

public import LeanVM.Guest.Pops
public import LeanVM.Guest.CoreLemmas

/-!
# The templates' pops

* `atomsOnly`: a block of atoms;
* `atomsPops`, `fallPops_atoms`: a block of atoms pops its hints' entries;
* `quiet`: a block of atoms without witness hints.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

variable {rd : Reader}

/-! ## Blocks of atoms -/

/-- All statements are atoms. -/
def atomsOnly : List Stmt → Bool
  | [] => true
  | .atom _ :: ss => atomsOnly ss
  | _ :: _ => false

/-- The entries a block's atoms pop. -/
def atomsPops (rd : Reader) (σ : Val) (ss : List Stmt) : List Pop :=
  ss.flatMap fun | .atom a => a.pops rd σ | _ => []

theorem fallPops_atoms (σ : Val) : ∀ {ss : List Stmt}, atomsOnly ss = true → FallPops rd σ ss (atomsPops rd σ ss)
  | [], _ => FallPops.nil
  | .atom a :: ss, h => by
      simp only [atomsOnly] at h
      have := (fallPops_atoms σ h).cons_atom (a := a)
      simpa [atomsPops] using this
  | .ite .. :: _, h | .match_ .. :: _, h | .call .. :: _, h | .callIf .. :: _, h
  | .dispatch .. :: _, h | .ret _ :: _, h => by simp [atomsOnly] at h

theorem FallPops.congr_pops {σ : Val} {ss : List Stmt} {p q : List Pop} (h : FallPops rd σ ss p) (e : p = q) :
    FallPops rd σ ss q := e ▸ h

/-! ## Blocks without witness hints -/

/-- An atom that pops nothing: no witness hint. -/
def atomQuiet : Atom → Bool
  | .hint (.witness ..) => false
  | _ => true

/-- All statements are atoms, none a witness hint. -/
def quiet : List Stmt → Bool
  | [] => true
  | .atom a :: ss => atomQuiet a && quiet ss
  | _ :: _ => false

theorem quiet_append : ∀ (xs ys : List Stmt), quiet (xs ++ ys) = (quiet xs && quiet ys)
  | [], _ => by simp [quiet]
  | .atom _ :: xs, ys => by simp only [List.cons_append, quiet, quiet_append xs ys, Bool.and_assoc]
  | .ite .. :: _, _ | .match_ .. :: _, _ | .call .. :: _, _ | .callIf .. :: _, _
  | .dispatch .. :: _, _ | .ret _ :: _, _ => by simp [quiet]

end
end LeanVM.Guest.B1.Sig
