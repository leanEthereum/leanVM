/-
  LeanVM.Guest.B1.Opening.LeafPops

  Blocks that pop nothing, and a row's entry: what the placed rows and walks share.
-/

module

public import LeanVM.Guest.B1.Sig.PopsKit
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Opening.Interface
import Mathlib.Data.List.GetD

/-!
# Pops of the rows' blocks

* `noWit`, `fallPops_noWit`: a block of atoms none a witness hint pops nothing;
* `oqLeafT_noWit`, `oqFoldT_noWit`: the leaf hash and the fold hint nothing;
* `rowPop`: a row's cells, one `merkle_leaf_rows` entry;
* `roundsAt_unique`: rounds read at one pointer are the same rounds.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {σ : Val}

/-- Every statement an atom popping nothing (no witness hint, no `KECCAK` hinted value). -/
def noWit (ss : List Stmt) : Bool := ss.all fun s => match s with
  | .atom (.hint (.witness ..)) | .atom (.hint (.keccakFree ..)) => false
  | .atom _ => true
  | _ => false

theorem noWit_append (xs ys : List Stmt) : noWit (xs ++ ys) = (noWit xs && noWit ys) := List.all_append

theorem noWit_iff {ss : List Stmt} : noWit ss = true ↔ ∀ s ∈ ss, (match s with
    | .atom (.hint (.witness ..)) | .atom (.hint (.keccakFree ..)) => false
    | .atom _ => true
    | _ => false) = true := List.all_eq_true

/-- **A block of atoms none a witness hint pops nothing.** -/
theorem fallPops_noWit (σ : Val) : ∀ {ss : List Stmt}, noWit ss = true → FallPops rd σ ss []
  | [], _ => FallPops.nil
  | s :: ss, h => by
    simp only [noWit, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := fallPops_noWit σ (ss := ss) h2
    match s, h1 with
    | .atom a, h1 =>
      have hp : a.pops rd σ = [] := by
        cases a with
        | hint x => cases x <;> simp_all [Atom.pops, Hint.pops]
        | _ => rfl
      simpa [hp] using ih.cons_atom (a := a)

theorem fallPops_eq {ss : List Stmt} {p q : List Pop} (h : FallPops rd σ ss p) (e : p = q) : FallPops rd σ ss q :=
  e ▸ h

/-! ## Blocks and calls -/

theorem noWit_flatten_map {α : Type} {f : α → List Stmt} : ∀ {l : List α}, (∀ a ∈ l, noWit (f a) = true) →
    noWit (l.map f).flatten = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.flatten_cons, noWit_append, h a (by simp),
      noWit_flatten_map fun b hb => h b (by simp [hb])]
    rfl

theorem SplicePops.congr_ks {ss : List Stmt} {ks ks' : List (List Pop)} {p : List Pop}
    (h : SplicePops rd σ ss ks p) (e : ks = ks') : SplicePops rd σ ss ks' p := e ▸ h

/-! ## The leaf hash and the fold -/

theorem oqXorT_noWit (s : Oq) (pk : ℕ → ℕ) (pr kL k c : ℕ) :
    noWit (oqXorT s pk pr kL k c) = true := by
  unfold oqXorT; dsimp only; split_ifs <;> rfl

theorem oqBlockT_noWit (s : Oq) (pk : ℕ → ℕ) (pr kL k : ℕ) :
    noWit (oqBlockT s pk pr kL k) = true := by
  unfold oqBlockT
  split_ifs
  · rfl
  · rw [noWit_append, noWit_flatten_map fun c _ => oqXorT_noWit s pk pr kL k c]; rfl

theorem oqLeafT_noWit (s : Oq) (pk : ℕ → ℕ) (pr kL : ℕ) : noWit (oqLeafT s pk pr kL) = true :=
  noWit_flatten_map fun _ _ => oqBlockT_noWit _ _ _ _ _

theorem oqRoundT_noWit (s : Oq) (coefs x : V) (b F j : ℕ) : noWit (oqRoundT s coefs x b F j) = true := by
  unfold oqRoundT; dsimp only
  rw [noWit_append, noWit_flatten_map fun _ _ => rfl]; rfl

theorem oqFoldT_noWit (s : Oq) (coefs x : V) (b F : ℕ) : noWit (oqFoldT s coefs x b F) = true :=
  noWit_flatten_map fun _ _ => oqRoundT_noWit _ _ _ _ _ _

/-- **A row's entry**: its `I` cells from `b`, one `merkle_leaf_rows` entry. -/
def rowPop (σ : Val) (b I : ℕ) : Pop := ("merkle_leaf_rows", (List.range I).map fun j => σ (.n (b + j)))

/-! ## Words read once -/

theorem roundsAt_unique {c : E} {r1 r2 : List FoldRound} (h1 : RoundsAt rd c r1)
    (h2 : RoundsAt rd c r2) (hl : r1.length = r2.length) : r1 = r2 := by
  apply List.ext_getElem hl
  intro j hj1 hj2
  obtain ⟨a1, b1⟩ := h1 j hj1
  obtain ⟨a2, b2⟩ := h2 j hj2
  rw [List.getD_eq_getElem _ _ hj1] at a1 b1
  rw [List.getD_eq_getElem _ _ hj2] at a2 b2
  have e1 := loadHolds_unique a1 a2
  have e2 := loadHolds_unique b1 b2
  generalize r1[j] = x at *
  generalize r2[j] = y at *
  cases x; cases y
  simp_all

end
end LeanVM.Guest.B1
