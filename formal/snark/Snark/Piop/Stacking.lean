/-
  Snark.Piop.Stacking

  Stacking as a claim reduction: claims on columns, read off the one committed stack, lifted to
  claims on the stack with no interaction.
-/

module

public import Iop.Interface.ClaimReduction.Basic
public import Iop.Stack
public import Snark.Gadgets.LayoutArith
public import Snark.Compiler.Sound

/-!
# Stacking as a claim reduction

A polynomial IOP on one committed stack makes its claims on columns; the stack is what the commitment holds. Stacking turns each column claim into a claim on the stack (`StackClaim`), with no interaction: a pure claim reduction (`ClaimReduction.pure`) to stack claims, a linear Σ-IOP (`LinearSigmaIop`, WHIR §7.2).

* `stackBy lift`: the claims lifted one by one by `lift`. Sound (`stackBy_sound`) from the claims read on the stack by any reading `Rd` that a true lifted claim implies, to `StackClaims`, with no error but the follower's allowance on its one round (`sound_pure`); complete (`stackBy_complete`) for a reading that implies the lifted claim.
* `stackBeside liftY lift`: a statement's own stack claims (`liftY`), then the claims beside it lifted one by one. Sound (`stackBeside_sound`) and complete (`stackBeside_complete`) likewise, the statement read by a reading of its own.
* `ColClaim ι κ`: a claim on column `c` of a family of columns of heights `2 ^ κ c`: its extension at a point `z` is `v` (`point`), or its cube values weighted by `w` sum to `t` (`weight`, the column read as a stack of its own, `StackClaim.Holds`).
* `ColClaim.lift L`: through a layout `L` (`Iop.Layout`), a point claim is the equality claim at the lifted point `L.extend c z`; a weight claim puts on the stack, at each cube point `u` of the column, the weight `w u` times the equality weight of the lifted point `L.extend c u`. `ColClaim.holds_lift_iff`: the lifted claim holds of a stack `q` exactly when the claim holds of the columns read off `q` (`Layout.read`), by the layout's reading law (`Layout.read_eval`). `ColClaim.isMultiaffine_lift`: the lifted weight is multiaffine, the shape the compiler's opening takes.
* `stacking L`: stacking through a layout, sound (`stacking_sound`) and complete (`stacking_complete`) between the column claims on `L.read q` and the stack claims on `q`, for every stack, honest or not.
-/

namespace Snark.Piop

open LeanVM.Parameters Iop Iop.EndToEnd CompPoly CMlPolynomialEval
open Snark.EndToEnd.Front (stackClaim_holds_eqEval_iff)
open Iop.Prover (Script)
open scoped ENNReal

@[expose] public section

variable {X : Type} {μ : ℕ}

/-! ## Stacking by a lift of claims -/

/-- **Stacking by a lift**: each claim lifted to a stack claim, with no interaction. -/
def stackBy (lift : X → StackClaim) : LinearSigmaIop (List X) :=
  ClaimReduction.pure (List.map lift)

/-- **Stacking by a lift is sound** from the claims read on the stack by `Rd`, when a true lifted
claim implies the reading, to the stack claims: no error but the follower's allowance `τ` on its
one round. -/
theorem stackBy_sound (lift : X → StackClaim) (Rd : ClaimRel (Column μ) X)
    (h : ∀ x q, StackClaim.Holds μ (lift x) q → Rd x q) (τ : ℝ≥0∞) :
    (stackBy lift).Sound (fun _ ↦ True) (fun xs q ↦ ∀ x ∈ xs, Rd x q) (StackClaims μ) τ 0 τ :=
  (ClaimReduction.sound_pure _ _ (StackClaims μ) τ).mono (fun _ h ↦ h)
    (fun _ q hs x hx ↦ h x q (hs _ (List.mem_map_of_mem hx))) (fun _ _ h ↦ h) le_rfl le_rfl
    le_rfl

/-- **Stacking by a lift is complete** from the claims read on the stack by `Rd`, when the
reading implies the lifted claim, to the stack claims, for any script. -/
theorem stackBy_complete (lift : X → StackClaim) (Rd : ClaimRel (Column μ) X)
    (h : ∀ x q, Rd x q → StackClaim.Holds μ (lift x) q) (P : List X → Column μ → Script Unit) :
    (stackBy lift).Complete (fun xs q ↦ ∀ x ∈ xs, Rd x q) (StackClaims μ) P :=
  fun _ q hx _ _ ↦ ⟨_, rfl,
    fun _ hc ↦ by
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hc
      exact h x q (hx x hx')⟩

/-! ## Stacking beside a statement -/

/-- **Stacking beside a statement**: the statement's own stack claims, then each claim beside it
lifted to a stack claim, with no interaction. -/
def stackBeside {Y : Type} (liftY : Y → List StackClaim) (lift : X → StackClaim) :
    LinearSigmaIop (Y × List X) :=
  ClaimReduction.pure fun yx ↦ liftY yx.1 ++ yx.2.map lift

/-- **Stacking beside a statement is sound** from the statement read on the stack by `RdY`, when
its true stack claims imply the reading, and the claims read by `Rd`, when a true lifted claim
implies it, to the stack claims: no error but the follower's allowance `τ` on its one round. -/
theorem stackBeside_sound {Y : Type} (liftY : Y → List StackClaim) (lift : X → StackClaim)
    (RdY : ClaimRel (Column μ) Y) (Rd : ClaimRel (Column μ) X)
    (hY : ∀ y q, StackClaims μ (liftY y) q → RdY y q)
    (h : ∀ x q, StackClaim.Holds μ (lift x) q → Rd x q) (τ : ℝ≥0∞) :
    (stackBeside liftY lift).Sound (fun _ ↦ True) (fun yx q ↦ RdY yx.1 q ∧ ∀ x ∈ yx.2, Rd x q)
      (StackClaims μ) τ 0 τ :=
  (ClaimReduction.sound_pure _ _ (StackClaims μ) τ).mono (fun _ h ↦ h)
    (fun _ q hs ↦ ⟨hY _ q fun c hc ↦ hs c (List.mem_append_left _ hc),
      fun x hx ↦ h x q (hs _ (List.mem_append_right _ (List.mem_map_of_mem hx)))⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **Stacking beside a statement is complete** from the statement read by `RdY`, when the reading
implies its stack claims, and the claims read by `Rd`, when the reading implies the lifted claim,
to the stack claims, for any script. -/
theorem stackBeside_complete {Y : Type} (liftY : Y → List StackClaim) (lift : X → StackClaim)
    (RdY : ClaimRel (Column μ) Y) (Rd : ClaimRel (Column μ) X)
    (hY : ∀ y q, RdY y q → StackClaims μ (liftY y) q)
    (h : ∀ x q, Rd x q → StackClaim.Holds μ (lift x) q)
    (P : Y × List X → Column μ → Script Unit) :
    (stackBeside liftY lift).Complete (fun yx q ↦ RdY yx.1 q ∧ ∀ x ∈ yx.2, Rd x q)
      (StackClaims μ) P :=
  fun _ q hx _ _ ↦ ⟨_, rfl, fun c hc ↦ by
    rcases List.mem_append.1 hc with hc | hc
    · exact hY _ q hx.1 c hc
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hc
      exact h x q (hx.2 x hx')⟩

/-! ## Claims on columns -/

variable {ι : Type} {κ : ι → ℕ}

/-- **A claim on a column** of a family of columns of heights `2 ^ κ c`. -/
inductive ColClaim (ι : Type) (κ : ι → ℕ) : Type where
  /-- The extension of column `c` at the point `z` is `v`. -/
  | point (c : ι) (z : Vector E (κ c)) (v : E)
  /-- The cube values of column `c`, weighted by `w`, sum to `t`. -/
  | weight (c : ι) (w : List E → E) (t : E)

namespace ColClaim

/-- **The meaning of a column claim** on a family of columns. -/
def Holds (cols : (c : ι) → Column (κ c)) : ColClaim ι κ → Prop
  | point c z v => eval₂Mle (cols c).values (algebraMap K E) z = v
  | weight c w t => StackClaim.Holds (κ c) (w, t) (cols c)

/-- **A column claim lifted to the stack through the layout `L`**: a point claim at the lifted
point; a weight claim with, at each cube point of the column, its weight times the equality
weight of the lifted cube point. -/
def lift (L : Layout μ ι κ) : ColClaim ι κ → StackClaim
  | point c z v => (fun x ↦ eqEval (L.extend c z).toList x, v)
  | weight c w t => (fun x ↦ ∑ u : Fin (2 ^ κ c),
      w (boolPoint (κ c) u) * eqEval (L.extend c (boolVec u)).toList x, t)

/-- The stack's cube values against the equality weight of a point are its extension there. -/
theorem sum_eqEval_mul (z : Vector E μ) (q : Column μ) :
    ∑ x : Fin (2 ^ μ), eqEval z.toList (boolPoint μ x) * ofK (q.values.getD x 0) =
      eval₂Mle q.values (algebraMap K E) z :=
  (stackClaim_holds_eqEval_iff z _ q).2 rfl

/-- A column's extension at a cube point is its value there. -/
theorem eval₂Mle_boolVec {n : ℕ} (col : Column n) (u : Fin (2 ^ n)) :
    eval₂Mle col.values (algebraMap K E) (boolVec u) = ofK (col.values.getD u 0) := by
  rw [eval₂Mle, evalMle_boolVec]
  simp [CMlPolynomialEval.map, Vector.getD, u.isLt]

/-- **A lifted claim holds of a stack exactly when the claim holds of the columns read off it**,
for every stack, by the layout's reading law. -/
theorem holds_lift_iff (L : Layout μ ι κ) (cl : ColClaim ι κ) (q : Column μ) :
    StackClaim.Holds μ (cl.lift L) q ↔ cl.Holds (L.read q) := by
  cases cl with
  | point c z v =>
    rw [lift, stackClaim_holds_eqEval_iff, ← L.read_eval]
    rfl
  | weight c w t =>
    simp only [lift, Holds, StackClaim.Holds]
    refine Eq.congr_left ?_
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, sum_eqEval_mul, ← L.read_eval, eval₂Mle_boolVec]

/-- **A lifted claim's weight is multiaffine** on the stack's coordinates. -/
theorem isMultiaffine_lift (L : Layout μ ι κ) (cl : ColClaim ι κ) :
    IsMultiaffine μ (cl.lift L).1 := by
  cases cl with
  | point => exact Snark.EndToEnd.Sound.isMultiaffine_eqEval_any _ μ
  | weight =>
    intro l hl k hk X
    simp only [lift, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Snark.EndToEnd.Sound.isMultiaffine_eqEval_any _ μ l hl k hk X]
    ring

end ColClaim

/-! ## Stacking through a layout -/

/-- **Stacking through the layout `L`**: each column claim lifted to the stack. -/
def stacking (L : Layout μ ι κ) : LinearSigmaIop (List (ColClaim ι κ)) :=
  stackBy (ColClaim.lift L)

/-- **Stacking is sound**: from the column claims, read on the columns `L.read q` of the stack,
to the stack claims, for every stack; no error but the follower's allowance `τ` on its one
round. -/
theorem stacking_sound (L : Layout μ ι κ) (τ : ℝ≥0∞) :
    (stacking L).Sound (fun _ ↦ True) (fun cs q ↦ ∀ c ∈ cs, c.Holds (L.read q)) (StackClaims μ)
      τ 0 τ :=
  stackBy_sound _ _ (fun cl q ↦ (ColClaim.holds_lift_iff L cl q).1) τ

/-- **Stacking is complete**: from the column claims, read on the columns `L.read q`, to the
stack claims, for any script. -/
theorem stacking_complete (L : Layout μ ι κ)
    (P : List (ColClaim ι κ) → Column μ → Script Unit) :
    (stacking L).Complete (fun cs q ↦ ∀ c ∈ cs, c.Holds (L.read q)) (StackClaims μ) P :=
  stackBy_complete _ _ (fun cl q ↦ (ColClaim.holds_lift_iff L cl q).2) P

end

end Snark.Piop
