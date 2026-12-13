module

public import Guest.Ref.Link
public import Guest.Fast.LogG

/-!
# Owner tables

A decoder reads a name of a check's reference (`LeanVM.Guest.Ref`) off a frame `σ` at the value
that owns it in the link's map (`OwnsIn`): `owns_rho`, and a dispatch's arm off a word's lanes
(`logGTWith_owns`); a term reads only its names (`tmEval_congr`). A table of owners is checked by
one pass (`ownsFrom`, `ownsFrom_array`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Functions.Sig
open Common.Parameters

@[expose] public section

variable {X : Type}

/-- Value `k` owns the name `x` in the map `m`. -/
def OwnsIn (m : Map X) (k : ℕ) (x : X) : Prop := m.e k = (.v x, true)

section Eq

variable [DecidableEq X] [Coded X] {m : Map X} (hd : distinct m.ent 0 = true) (σ : Val)

include hd

theorem owns_rho {k : ℕ} {x : X} (h : OwnsIn m k x) : m.rho σ x = σ (.n k) :=
  Map.rho_owner hd σ h

/-- A word's arm off the lanes is `logG` of its owner's name. -/
theorem logGTWith_owns {k : ℕ} {x : X} (h : OwnsIn m k x) :
    logGTWith gLanes (σ (.n k)) 256 = logG (m.rho σ x) 256 := by
  rw [owns_rho hd σ h, logG_eq_logGT _ le_rfl]
  rfl

end Eq

/-! ## Terms -/

/-- A term's names. -/
def tmNames {X : Type} : Tm X → List X
  | .v x => [x]
  | .const _ => []
  | .add a b => tmNames a ++ tmNames b
  | .mul a b => tmNames a ++ tmNames b

/-- `Tm.eval` reads only a term's names. -/
theorem tmEval_congr {X : Type} {ρ ρ' : X → E} :
    ∀ t : Tm X, (∀ x ∈ tmNames t, ρ x = ρ' x) → t.eval ρ = t.eval ρ'
  | .v x, h => h x (by simp [tmNames])
  | .const _, _ => rfl
  | .add a b, h => by
    simp only [Tm.eval]
    rw [tmEval_congr a fun x hx ↦ h x (by simp [tmNames, hx]),
      tmEval_congr b fun x hx ↦ h x (by simp [tmNames, hx])]
  | .mul a b, h => by
    simp only [Tm.eval]
    rw [tmEval_congr a fun x hx ↦ h x (by simp [tmNames, hx]),
      tmEval_congr b fun x hx ↦ h x (by simp [tmNames, hx])]

section Check

variable [DecidableEq X]

/-- `OwnsIn`, decided. -/
def ownsB (m : Map X) (k : ℕ) (x : X) : Bool :=
  match m.e k with
  | (.v y, true) => decide (y = x)
  | _ => false

theorem ownsB_spec {m : Map X} {k : ℕ} {x : X} (h : ownsB m k x = true) : OwnsIn m k x := by
  unfold ownsB at h
  unfold OwnsIn
  split at h
  next y hy => rw [hy, of_decide_eq_true h]
  next => exact absurd h Bool.false_ne_true

/-- Each entry `j` of `L` from `j0` on owns the name `name j`, if any: one pass over the list. -/
def ownsFrom (m : Map X) (name : ℕ → Option X) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, k :: L => (match name j with | some x => ownsB m k x | none => true) && ownsFrom m name (j + 1) L

theorem ownsFrom_spec {m : Map X} {name : ℕ → Option X} :
    ∀ {j : ℕ} {L : List ℕ}, ownsFrom m name j L = true → ∀ {i : ℕ} {x : X}, i < L.length →
      name (j + i) = some x → OwnsIn m (L.getD i 0) x
  | _, [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | j, k :: L, h, i, x, hi, hx => by
    simp only [ownsFrom, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hx
      simp only [hx] at h
      exact ownsB_spec h.1
    | succ i =>
      exact ownsFrom_spec h.2 (Nat.lt_of_succ_lt_succ hi) (by rw [← hx]; congr 1; omega)

/-- **A table owns its names**: entry `i` of `A` owns `name i`, where some. -/
theorem ownsFrom_array {m : Map X} {name : ℕ → Option X} {A : Array ℕ}
    (h : ownsFrom m name 0 A.toList = true) {i : ℕ} {x : X} (hi : i < A.size)
    (hx : name i = some x) : OwnsIn m (A.getD i 0) x := by
  have := ownsFrom_spec h (by simpa using hi) (by rw [Nat.zero_add]; exact hx)
  simpa [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using this

end Check

end
end LeanVM.Guest.Fast
