module

public import LeanVM.Pcs.Zk.Alg.Steer
public import LeanVM.Protocol.Whir.NovelBasis
public import Spec.Schemes.LeanPcsVerifier

/-!
# The conditions of the cancelling mask, and the bad challenges

A table of the layout has `e + 7` coordinates: `e` cell coordinates (`lo`), the top cell
coordinate (`hC`), and six lane coordinates (`laneC`), the first of which separates the data
lanes from the partner lanes. The data has the `e` cell coordinates and the last five lane
coordinates.

* `Conds α z Y p` are the conditions under which a mask cancels a data difference, as rank
  conditions on the fold challenges `α` of level `0`, the out-of-domain point `z`, the points `Y`
  of `K` at which rows are opened, and the data's point `p`.
* `Bad p αs z Q` are the challenges for which the conditions are not proved, as conditions on
  single coordinates, for a point that hides the data and challenges with no coordinate in `K`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Whir LeanPcs.ZkAlg

/-! ## The coordinates -/

variable {e : ℕ}

/-- Cell coordinate `b` of a table of `e + 7` coordinates. -/
def lo (b : Fin e) : Fin (e + 7) := ⟨b, by omega⟩

/-- The top cell coordinate: `1` on the half of a lane that holds the data. -/
def hC : Fin (e + 7) := ⟨e, by omega⟩

/-- Lane coordinate `b`. -/
def laneC (b : Fin 6) : Fin (e + 7) := ⟨e + 1 + b, by omega⟩

/-- The last five fold challenges, which fold the lane coordinates that the data has. -/
def αB (α : Fin 6 → E) : Fin 5 → E := fun b ↦ α b.succ

/-- The cell coordinates of the data's point. -/
def pLo (p : Fin (e + 5) → E) : Fin e → E := fun b ↦ p ⟨b, by omega⟩

/-- The lane coordinates of the data's point. -/
def pB (p : Fin (e + 5) → E) : Fin 5 → E := fun b ↦ p ⟨e + b, by omega⟩

/-- The cell coordinates of a point of the table below the top one. -/
def zLo (w : Fin (e + 7) → E) : Fin e → E := fun b ↦ w (lo b)

/-- The lane coordinates of the data's point with the first `i` replaced by the fold challenges
that fold them. -/
def R'pt (α : Fin 6 → E) (p : Fin (e + 5) → E) (i : Fin 5) : Fin 5 → E := fun b ↦
  if b.val < i.val then α b.succ else pB p b

/-- The lane coordinates of the point `w` of the table with the first `j` replaced by the fold
challenges. -/
def Rpt (α : Fin 6 → E) (w : Fin (e + 7) → E) (j : ℕ) : Fin 6 → E := fun b ↦
  if b.val < j then α b else w (laneC b)

/-- The normalized subspace polynomials `Ŵ_b`, `b < m`, as functions on `K`: the values a lane of
`2^m` cells reads its coefficients with. -/
def hatW (m : ℕ) : Fin m → K → K := fun b y ↦ normVanishingAt b y

/-! ## The conditions -/

/-- **The conditions of the cancelling mask** at the fold challenges `α` of level `0`, the
out-of-domain point `z`, the points `Y` of the opened rows and the data's point `p`. -/
structure Conds (α : Fin 6 → E) (z : Fin (e + 7) → E) (Y : Set K) (p : Fin (e + 5) → E) :
    Prop where
  /-- Half a lane takes any values on `Y`. -/
  interp : ∀ t : K → K, ∃ A : (Fin e → Bool) → K, ∀ y ∈ Y, laneEval (hatW e) A y = t y
  /-- The weights `eq(α_B, ·)` of the partner lanes span `E` over `K`. -/
  span : Function.Surjective fun V : (Fin 5 → Bool) → K ↦ mleK V (αB α)
  /-- The values at the cell coordinates of the data's point reach `E`. -/
  claim : Function.Surjective fun H : (Fin e → Bool) → K ↦ mleK H (pLo p)
  /-- The lines of the data's point against the conjugates of `α_B`. -/
  sepP : LinearIndependent E (Sum.elim (fun i : Fin 5 ↦ cubeEq (R'pt α p i))
    (fun t : Fin 3 ↦ cubeEq fun b ↦ frob^[t] (αB α b)))
  /-- The half lanes that vanish on `Y` reach every value at the cell coordinates of `z`. -/
  odd : ∀ v : E, ∃ G ∈ GQ (hatW e) Y, mleK G (zLo z) = v
  /-- The lines of the out-of-domain point against the conjugates of `α`. -/
  sepZ : LinearIndependent E (Sum.elim (fun j : Fin 6 ↦ cubeEq (Rpt α z j))
    (fun t : Fin 3 ↦ cubeEq fun b ↦ frob^[t] (α b)))
  /-- The out-of-domain point reads the half of a lane that holds no data. -/
  zh : z hC ≠ 1
  /-- The first line of the data's point has two points. -/
  lineP0 : α 0 ≠ 0
  /-- The other lines of the data's point have two points. -/
  lineP : ∀ b : Fin 5, α b.succ ≠ pB p b
  /-- The lines of the out-of-domain point have two points. -/
  lineZ : ∀ b, α b ≠ z (laneC b)
  /-- The weights `eq(α, ·)` of the lanes `0` to `46`, outside the first `17` words of a row, span
  `E` over `K`. -/
  blockSpan : ∀ x : E, ∃ lam : (Fin 6 → Bool) → K, (∀ u, 47 ≤ bitsToNat u → lam u = 0) ∧
    ∑ u, algebraMap K E (lam u) * cubeEq α u = x

/-! ## The bad challenges -/

/-- `x` is a conjugate of `y` over `K`: `y`, its Frobenius or the Frobenius of that. -/
def IsConjugate (x y : E) : Prop := ∃ t : Fin 3, x = frob^[t] y

/-- The points of `K` at which the rows at the positions `Q` read the lanes. -/
def rowPoints (Q : List ℕ) : Set K := {y | ∃ q ∈ Q, y = K.ofBits q}

/-- The number of low cell coordinates of the out-of-domain point that the last stage of the
construction reads apart from the others. Lanes of `2^lowBits` cells can vanish on every opened
point. -/
def lowBits : ℕ := 9

open Classical in
/-- A lane of `2^lowBits` cells that vanishes on the points `Y` and is not zero, if there is one,
and the zero lane otherwise. There is one when `Y` has fewer than `2^lowBits` points. -/
noncomputable def vanishingLane (Y : Set K) : (Fin lowBits → Bool) → K :=
  if h : ∃ U ∈ GQ (hatW lowBits) Y, U ≠ 0 then h.choose else 0

/-- **The bad challenges** for data of `2^(e+5)` words at the point `p`, the fold challenges `αs`
of level `0`, the out-of-domain point `z` and the query positions `Q`:

* one of the last five fold challenges is a conjugate of the matching lane coordinate of `p`; or
* a lane coordinate of `z` is a conjugate of the matching fold challenge; or
* the extension of `vanishingLane` is zero at the first `lowBits` coordinates of `z`. -/
def Bad (p : Vector E (e + 5)) (αs z : List E) (Q : List ℕ) : Prop :=
  (∃ b : Fin 5, IsConjugate (αs.getD (b + 1) 0) (p.toList.getD (e + b) 0)) ∨
    (∃ b : Fin 6, IsConjugate (z.getD (e + 1 + b) 0) (αs.getD b 0)) ∨
    mleK (vanishingLane (rowPoints Q)) (fun b : Fin lowBits ↦ z.getD b 0) = 0

end LeanPcs.Zk

end
