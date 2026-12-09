/-
  LeanVM.Guest.B1.Sig.BlockPops

  The witness-stream entries blocks of atoms pop: their hints', none for a block without witness hints or `KECCAK` hinted values.
-/

module

public import LeanVM.Guest.Pops
public import LeanVM.Guest.CoreLemmas

/-!
# The templates' pops

* `atomsOnly`: a block of atoms;
* `atomsPops`, `fallPops_atoms`: a block of atoms pops its hints' entries;
* `quiet`, `fallPops_quiet`: a block of atoms without witness hints or `KECCAK` hinted values pops nothing;
* `fallPops_map`: statements in turn pop their entries in turn.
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

theorem noRetList_of_atomsOnly : ∀ {ss : List Stmt}, atomsOnly ss = true → Stmt.noRetList ss = true
  | [], _ => rfl
  | .atom _ :: ss, h => by
      simp only [atomsOnly] at h
      simp only [Stmt.noRetList, Stmt.noRet, noRetList_of_atomsOnly h, Bool.and_self]
  | .ite .. :: _, h | .match_ .. :: _, h | .call .. :: _, h | .callIf .. :: _, h
  | .dispatch .. :: _, h | .ret _ :: _, h => by simp [atomsOnly] at h

theorem atomsOnly_append : ∀ (xs ys : List Stmt), atomsOnly (xs ++ ys) = (atomsOnly xs && atomsOnly ys)
  | [], _ => by simp [atomsOnly]
  | .atom _ :: xs, ys => by simp only [List.cons_append, atomsOnly, atomsOnly_append xs ys]
  | .ite .. :: _, _ | .match_ .. :: _, _ | .call .. :: _, _ | .callIf .. :: _, _
  | .dispatch .. :: _, _ | .ret _ :: _, _ => by simp [atomsOnly]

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

/-- Statements in turn pop their entries in turn. -/
theorem fallPops_map {α : Type} {σ : Val} (f : α → Stmt) (g : α → List Pop) :
    ∀ l : List α, (∀ a ∈ l, FallPops rd σ [f a] (g a)) → FallPops rd σ (l.map f) (l.flatMap g)
  | [], _ => FallPops.nil
  | a :: l, h => by
      rw [List.map_cons, List.flatMap_cons, ← List.singleton_append]
      exact (h a (by simp)).append (fallPops_map f g l fun b hb => h b (by simp [hb]))

theorem FallPops.congr_pops {σ : Val} {ss : List Stmt} {p q : List Pop} (h : FallPops rd σ ss p) (e : p = q) :
    FallPops rd σ ss q := e ▸ h

/-! ## Blocks without witness hints -/

/-- An atom that pops nothing: no witness hint, no `KECCAK`'s hinted value. -/
def atomQuiet : Atom → Bool
  | .hint (.witness ..) | .hint (.keccakFree ..) => false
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

theorem quiet_flatMap {α : Type} (f : α → List Stmt) (hf : ∀ a, quiet (f a) = true) :
    ∀ l : List α, quiet (l.flatMap f) = true
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, quiet_append, hf a, quiet_flatMap f hf l]; rfl

/-- **A block without witness hints pops nothing.** -/
theorem fallPops_quiet (σ : Val) : ∀ {ss : List Stmt}, quiet ss = true → FallPops rd σ ss []
  | [], _ => FallPops.nil
  | .atom a :: ss, h => by
      simp only [quiet, Bool.and_eq_true] at h
      have hp : a.pops rd σ = [] := by
        cases a with
        | hint x => cases x <;> simp_all [atomQuiet, Atom.pops, Hint.pops]
        | _ => rfl
      simpa [hp] using (fallPops_quiet σ h.2).cons_atom (a := a)
  | .ite .. :: _, h | .match_ .. :: _, h | .call .. :: _, h | .callIf .. :: _, h
  | .dispatch .. :: _, h | .ret _ :: _, h => by simp [quiet] at h

end
end LeanVM.Guest.B1.Sig
