/-
  LeanVM.Guest.B1.Opening.LeafPops

  Blocks that pop nothing, and a row's entry: what the placed rows and walks share.
-/

module

public import LeanVM.Guest.B1.Sig.PopsKit
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Opening.Interface
import Mathlib.Data.List.GetD

/-!
# Pops of the rows' blocks

* `noWit`, `fallPops_noWit`: a block of atoms none a witness hint pops nothing;
* `oqLeafT_noWit`, `oqSplitsT_noWit`, `dotT_noWit`: the leaf hash, the lanes and the fold hint
  no witness;
* `rowPop`: a row's cells, one `merkle_leaf_rows` entry.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {σ : Val}

/-- Every statement an atom popping nothing (no witness hint). -/
def noWit (ss : List Stmt) : Bool := ss.all fun s => match s with
  | .atom (.hint (.witness ..)) => false
  | .atom _ => true
  | _ => false

theorem noWit_append (xs ys : List Stmt) : noWit (xs ++ ys) = (noWit xs && noWit ys) := List.all_append

theorem noWit_iff {ss : List Stmt} : noWit ss = true ↔ ∀ s ∈ ss, (match s with
    | .atom (.hint (.witness ..)) => false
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

/-! ## Blocks and calls -/

theorem noWit_flatten_map {α : Type} {f : α → List Stmt} : ∀ {l : List α}, (∀ a ∈ l, noWit (f a) = true) →
    noWit (l.map f).flatten = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.flatten_cons, noWit_append, h a (by simp),
      noWit_flatten_map fun b hb => h b (by simp [hb])]
    rfl

/-- A mapped list of statements has no witness hint when no image has one. -/
theorem noWit_map {α : Type} {l : List α} {f : α → Stmt} (h : ∀ a, noWit [f a] = true) :
    noWit (l.map f) = true :=
  noWit_iff.mpr fun s hs ↦ by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
    simpa [noWit] using h a

theorem SplicePops.congr_ks {ss : List Stmt} {ks ks' : List (List Pop)} {p : List Pop}
    (h : SplicePops rd σ ss ks p) (e : ks = ks') : SplicePops rd σ ss ks' p := e ▸ h

/-! ## The leaf hash and the fold -/

theorem oqXorT_noWit (s : Oq) (pk : ℕ → ℕ) (h pr kL k c : ℕ) :
    noWit (oqXorT s pk h pr kL k c) = true := by
  unfold oqXorT; dsimp only; split_ifs <;> rfl

theorem oqBlockT_noWit (s : Oq) (pk : ℕ → ℕ) (h pr kL k : ℕ) :
    noWit (oqBlockT s pk h pr kL k) = true := by
  unfold oqBlockT
  split_ifs
  · rfl
  · rw [noWit_append, noWit_flatten_map fun c _ => oqXorT_noWit s pk h pr kL k c]; rfl

theorem oqLeafT_noWit (s : Oq) (pk : ℕ → ℕ) (h pr kL : ℕ) : noWit (oqLeafT s pk h pr kL) = true :=
  noWit_flatten_map fun _ _ => oqBlockT_noWit _ _ _ _ _ _

theorem halvesT_noWit (n : ℕ) (pk : ℕ → ℕ) (h : ℕ) : noWit (halvesT n pk h) = true :=
  noWit_flatten_map fun _ _ => rfl

theorem oqSplitsT_noWit (s : Oq) (b S : ℕ) : noWit (oqSplitsT s b S) = true :=
  noWit_flatten_map fun _ _ => rfl

theorem dotT_noWit (eqw : V) (D : ℕ) (v : ℕ → ℕ) (n : ℕ) : noWit (dotT eqw D v n) = true :=
  noWit_flatten_map fun l _ => by unfold dotStepT; split <;> rfl

/-- **A row's entry**: its `I` cells from `b`, one `merkle_leaf_rows` entry. -/
def rowPop (σ : Val) (b I : ℕ) : Pop := ("merkle_leaf_rows", (List.range I).map fun j => σ (.n (b + j)))

end
end LeanVM.Guest.B1
