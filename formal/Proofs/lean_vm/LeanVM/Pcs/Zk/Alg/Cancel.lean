module

public import LeanVM.Pcs.Zk.Alg.Lines
public import LeanVM.Pcs.Zk.Alg.Layout
import LeanVM.Parameters.Field

/-!
# A mask cancels a data difference

Under the conditions `Conds`, every data difference `δ` that is zero at the data's point is
cancelled by masks: the view of the table of `δ` and the masks vanishes (`exists_masks_of_conds`).
The masks are built by cells, in three stages.

* `stage1`: the halves `h = 1` of the partner lanes, so that the half `h = 1` of the folded table
  is zero and the table is zero on the lines of the data's point.
* `exists_lanes` (stage 2): the halves `h = 0`, so that every opened row is zero and the half
  `h = 0` of the folded table is zero.
* `stage3`: a correction of the halves `h = 0` that the rows and the folded table do not see, so
  that the table is zero on the lines of the out-of-domain point.

The same construction with no data difference, and one more opened point at which the second stage
asks any values instead of zero, moves the first `17` words of a row that is not opened
(`exists_masks_moving_row_of_conds`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanPcs.ZkAlg

noncomputable section

variable {e : ℕ}

/-! ## Extensions of tables over `K` -/

/-- The extension of a table over `K` as a sum over the cube. -/
theorem mleK_eq {r : ℕ} (V : (Fin r → Bool) → K) (p : Fin r → E) :
    mleK V p = ∑ x, algebraMap K E (V x) * cubeEq p x := rfl

/-- The extension of a table over `K` is additive in the table. -/
theorem mleK_add {r : ℕ} (V W : (Fin r → Bool) → K) (p : Fin r → E) :
    mleK (V + W) p = mleK V p + mleK W p := by
  rw [mleK_eq, mleK_eq, mleK_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Pi.add_apply, map_add, add_mul]

/-- The extension of the zero table is zero. -/
theorem mleK_zero {r : ℕ} (p : Fin r → E) : mleK (fun _ : Fin r → Bool ↦ (0 : K)) p = 0 := by
  rw [mleK_eq]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [map_zero, zero_mul]

/-- `V ↦ V(p)`, a `K`-linear map. -/
def mleKLin {r : ℕ} (p : Fin r → E) : ((Fin r → Bool) → K) →ₗ[K] E where
  toFun V := mleK V p
  map_add' V W := mleK_add V W p
  map_smul' a V := by
    show mleK (a • V) p = a • mleK V p
    rw [mleK_eq, mleK_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]; ring

/-- A lane at a point is additive in its coefficients. -/
theorem laneEval_add (Wh : Fin e → K → K) (g h : (Fin e → Bool) → K) (y : K) :
    laneEval Wh (g + h) y = laneEval Wh g y + laneEval Wh h y := novel_add _ g h

/-- The zero lane is zero at every point. -/
theorem laneEval_zero (Wh : Fin e → K → K) (y : K) :
    laneEval Wh (fun _ : Fin e → Bool ↦ (0 : K)) y = 0 := by
  simp [laneEval, ZkAlg.novel]

/-- The conjugates of the vector `eq(ρ, ·)` are the vectors `eq` of the conjugates of `ρ`. -/
theorem frob_family {r : ℕ} {J : Type*} (R : J → (Fin r → Bool) → E) (ρ : Fin r → E) :
    Sum.elim R (fun t : Fin 3 ↦ fun u ↦ frob^[t] (cubeEq ρ u)) =
      Sum.elim R (fun t : Fin 3 ↦ cubeEq (fun b ↦ frob^[t] (ρ b))) := by
  funext s
  cases s with
  | inl j => rfl
  | inr t => funext u; exact frob_iter_cubeEq t ρ u

/-! ## The line points by cells -/

/-- A line point has the cell coordinates of its point. -/
theorem linePoint_lo (α : Fin 6 → E) (w : Fin (e + 7) → E) (j : ℕ) (b : Fin e) :
    linePoint α w j (lo b) = w (lo b) := by
  unfold linePoint lo
  split_ifs with h
  · exfalso; dsimp only at h; omega
  · rfl

/-- A line point has the top cell coordinate of its point. -/
theorem linePoint_hC (α : Fin 6 → E) (w : Fin (e + 7) → E) (j : ℕ) :
    linePoint α w j hC = w hC := by
  unfold linePoint hC
  split_ifs with h
  · exfalso; dsimp only at h; omega
  · rfl

/-- The lane coordinates of a line point. -/
theorem linePoint_lane (α : Fin 6 → E) (w : Fin (e + 7) → E) (j : ℕ) (b : Fin 6) :
    linePoint α w j (laneC b) = Rpt α w j b := by
  unfold linePoint Rpt
  split_ifs with h h'
  · congr 1; apply Fin.ext; simp only [laneC, Fin.val_mk]; omega
  · exfalso; simp only [laneC, Fin.val_mk] at h; omega
  · exfalso; simp only [laneC, Fin.val_mk] at h; omega
  · rfl

/-- The lane `u` of a table at the cell coordinates of the point `w`. -/
def φ (Δ : Vector K (2 ^ (e + 7))) (w : Fin (e + 7) → E) (u : Fin 6 → Bool) : E :=
  ∑ hb, eqb (w hC) hb * mleK (fun x ↦ cell Δ x hb u) (zLo w)

/-- **The table at a line point**: the lanes at the cell coordinates of the point, weighed by
`eq` of the line point's lane coordinates. -/
theorem eval_linePoint (α : Fin 6 → E) (Δ : Vector K (2 ^ (e + 7))) (w : Fin (e + 7) → E)
    (j : ℕ) : tableEval Δ (linePoint α w j) = ∑ u, cubeEq (Rpt α w j) u * φ Δ w u := by
  rw [eval_cells']
  simp only [linePoint_lo, linePoint_hC, linePoint_lane, φ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun h _ ↦ by unfold zLo; ring

/-- The lane of a table at a point, by its two halves. -/
theorem φ_cells (Δ : Vector K (2 ^ (e + 7))) (w : Fin (e + 7) → E) (u : Fin 6 → Bool) :
    φ Δ w u = eqb (w hC) false * mleK (fun x ↦ cell Δ x false u) (zLo w) +
      eqb (w hC) true * mleK (fun x ↦ cell Δ x true u) (zLo w) := by
  rw [φ, sum_bool]

/-- At the layout's point a lane is read in its half `h = 1` alone. -/
theorem φ_pointFn (Δ : Vector K (2 ^ (e + 7))) (p : Vector E (e + 5)) (u : Fin 6 → Bool) :
    φ Δ (pointFn p) u = mleK (fun x ↦ cell Δ x true u) (pLo (dataFn p)) := by
  have hz : zLo (pointFn p) = pLo (dataFn p) := funext fun b ↦ pointFn_lo p b
  rw [φ, sum_bool, pointFn_hC, hz]
  simp

/-! ## Stage 1: the halves `h = 1` of the partner lanes -/

/-- The half `h = 1` of the lane `u`: the data where `u_0 = 0`, `S` where `u_0 = 1`. -/
def Bt (δ : Vector K (2 ^ (e + 5))) (S : (Fin 5 → Bool) → (Fin e → Bool) → K)
    (u : Fin 6 → Bool) : (Fin e → Bool) → K :=
  fun x ↦ if u 0 = false then dcell δ x (Fin.tail u) else S (Fin.tail u) x

/-- The half `h = 1` of a data lane is the data. -/
theorem Bt_cons_false (δ : Vector K (2 ^ (e + 5))) (S) (v : Fin 5 → Bool) :
    Bt δ S (Fin.cons false v) = fun x ↦ dcell δ x v := by
  funext x; simp [Bt]

/-- The half `h = 1` of a partner lane is `S`. -/
theorem Bt_cons_true (δ : Vector K (2 ^ (e + 5))) (S) (v : Fin 5 → Bool) :
    Bt δ S (Fin.cons true v) = S v := by
  funext x; simp [Bt]

/-- `eq(α, ·)` spans `E` over `K` when `eq(α_B, ·)` does. -/
theorem span6 {α : Fin 6 → E}
    (hs : Function.Surjective (fun V : (Fin 5 → Bool) → K ↦ mleK V (αB α))) :
    ∀ x : E, ∃ lam : (Fin 6 → Bool) → K, ∑ u, algebraMap K E (lam u) * cubeEq α u = x := by
  intro x
  obtain ⟨V, hV⟩ := hs x
  refine ⟨fun u ↦ V (Fin.tail u), ?_⟩
  rw [sum_cons, sum_bool]
  simp only [cubeEq_cons, Fin.tail_cons, eqb_false, eqb_true]
  have : ∀ a : E, ∑ v : Fin 5 → Bool, algebraMap K E (V v) * (a * cubeEq (αB α) v) =
      a * mleK V (αB α) := fun a ↦ by
    rw [mleK_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hV' : mleK V (αB α) = x := hV
  rw [this, this, hV', ← add_mul, sub_add_cancel, one_mul]

/-- **Stage 1.** Halves `S` of the partner lanes such that the lanes' halves `h = 1`, weighed by
`eq(α, ·)`, sum to zero cell by cell, and the table is zero on the lines `1` to `5` of the data's
point. -/
theorem stage1 {α : Fin 6 → E} {z : Fin (e + 7) → E} {Y : Set K} {p : Vector E (e + 5)}
    (hN : Conds α z Y (dataFn p)) (δ : Vector K (2 ^ (e + 5))) :
    ∃ S : (Fin 5 → Bool) → (Fin e → Bool) → K,
      (∀ x, ∑ u, cubeEq α u * algebraMap K E (Bt δ S u x) = 0) ∧
      ∀ j, 1 ≤ j → j < 6 →
        ∑ u, cubeEq (Rpt α (pointFn p) j) u * mleK (Bt δ S u) (pLo (dataFn p)) = 0 := by
  classical
  have hα0 : α 0 ≠ 0 := hN.lineP0
  set eB : (Fin 5 → Bool) → E := cubeEq (αB α)
  let D : (Fin e → Bool) → E := fun x ↦ ∑ v, eB v * algebraMap K E (dcell δ x v)
  choose S0 hS0 using fun x ↦ hN.span (-((1 - α 0) * D x) / α 0)
  let dP : (Fin 5 → Bool) → E := fun v ↦ mleK (fun x ↦ dcell δ x v) (pLo (dataFn p))
  let σ0 : (Fin 5 → Bool) → E := fun v ↦ mleK (fun x ↦ S0 x v) (pLo (dataFn p))
  let ev : ((Fin e → Bool) → K) →ₗ[K] (Unit → E) :=
    LinearMap.pi fun _ ↦ mleKLin (pLo (dataFn p))
  have hev : Function.Surjective ev := fun f ↦ by
    obtain ⟨H, hH⟩ := hN.claim (f ())
    exact ⟨H, funext fun _ ↦ hH⟩
  let τ : Unit → Fin 5 → E := fun _ i ↦
    -(∑ v, cubeEq (R'pt α (dataFn p) i) v * ((1 - α 0) * dP v + α 0 * σ0 v)) / α 0
  obtain ⟨X, hXrel, hXτ⟩ := steer_pairing (U := Fin 5 → Bool) eB ev hev
    (fun _ i v ↦ cubeEq (R'pt α (dataFn p) i) v)
    (fun _ ↦ by rw [frob_family]; exact hN.sepP) τ
  let S : (Fin 5 → Bool) → (Fin e → Bool) → K := fun v x ↦ S0 x v + X v x
  refine ⟨S, fun x ↦ ?_, fun j hj1 hj6 ↦ ?_⟩
  · rw [sum_cons, sum_bool]
    simp only [cubeEq_cons, Bt_cons_false, Bt_cons_true, eqb_false, eqb_true]
    have h1 : ∑ v, (1 - α 0) * eB v * algebraMap K E (dcell δ x v) = (1 - α 0) * D x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hX0 : ∑ v, algebraMap K E (X v x) * eB v = 0 := hXrel (LinearMap.proj x)
    have hS : ∑ v, algebraMap K E (S0 x v) * eB v = -((1 - α 0) * D x) / α 0 := hS0 x
    have h2 : ∑ v, α 0 * eB v * algebraMap K E (S v x) = -((1 - α 0) * D x) := by
      calc ∑ v, α 0 * eB v * algebraMap K E (S v x)
          = ∑ v, (α 0 * (algebraMap K E (S0 x v) * eB v) +
              α 0 * (algebraMap K E (X v x) * eB v)) :=
            Finset.sum_congr rfl fun v _ ↦ by simp only [S, map_add]; ring
        _ = α 0 * ∑ v, algebraMap K E (S0 x v) * eB v +
              α 0 * ∑ v, algebraMap K E (X v x) * eB v := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = -((1 - α 0) * D x) := by
            rw [hS, hX0, mul_zero, add_zero, mul_div_assoc', mul_div_cancel_left₀ _ hα0]
    rw [h1, h2]
    ring
  · rw [sum_cons, sum_bool]
    have hR0 : Rpt α (pointFn p) j 0 = α 0 := by
      have : (0 : Fin 6).val < j := by simp only [Fin.val_zero]; omega
      simp only [Rpt, this, ↓reduceIte]
    have hRS : αB (Rpt α (pointFn p) j) = R'pt α (dataFn p) ⟨j - 1, by omega⟩ := by
      funext b
      simp only [αB, Rpt, R'pt, Fin.val_succ]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · exact pointFn_laneC_succ p b
    simp only [cubeEq_cons, hR0, hRS, Bt_cons_false, Bt_cons_true, eqb_false, eqb_true]
    set R' := R'pt α (dataFn p) ⟨j - 1, by omega⟩ with hR'
    have hτ : ∑ v, cubeEq R' v * ev (X v) () = τ () ⟨j - 1, by omega⟩ := hXτ () ⟨j - 1, by omega⟩
    have hmS : ∀ v, mleK (S v) (pLo (dataFn p)) = σ0 v + ev (X v) () := fun v ↦ by
      show mleK ((fun x ↦ S0 x v) + X v) (pLo (dataFn p)) = _
      rw [mleK_add]; rfl
    simp only [hmS]
    calc _ = ∑ v, cubeEq R' v * ((1 - α 0) * dP v + α 0 * σ0 v) +
          α 0 * ∑ v, cubeEq R' v * ev (X v) () := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by simp only [dP]; ring
      _ = 0 := by
          rw [hτ]
          simp only [τ]
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hα0]
          ring

/-! ## Stage 3: the lines of the out-of-domain point -/

/-- **Stage 3.** Halves `h = 0` with the same values on `Y` as `A₂` and the same zero combination,
such that the table is zero on the lines `0` to `5` of the out-of-domain point. -/
theorem stage3 {α : Fin 6 → E} {z : Fin (e + 7) → E} {Y : Set K} {p : Fin (e + 5) → E}
    (hN : Conds α z Y p) (B A₂ : (Fin 6 → Bool) → (Fin e → Bool) → K)
    (hA₂ : ∀ x, ∑ u, cubeEq α u * algebraMap K E (A₂ u x) = 0) :
    ∃ A : (Fin 6 → Bool) → (Fin e → Bool) → K,
      (∀ x, ∑ u, cubeEq α u * algebraMap K E (A u x) = 0) ∧
      (∀ u, ∀ y ∈ Y, laneEval (hatW e) (A u) y = laneEval (hatW e) (A₂ u) y) ∧
      ∀ j < 6, ∑ u, cubeEq (Rpt α z j) u *
        (eqb (z hC) false * mleK (A u) (zLo z) + eqb (z hC) true * mleK (B u) (zLo z)) = 0 := by
  classical
  let G := GQ (hatW e) Y
  let ev : G →ₗ[K] (Unit → E) := LinearMap.pi fun _ ↦ (mleKLin (zLo z)).comp G.subtype
  have hev : Function.Surjective ev := fun v ↦ by
    obtain ⟨g, hg, hgv⟩ := hN.odd (v ())
    exact ⟨⟨g, hg⟩, funext fun _ ↦ hgv⟩
  let φ0 : (Fin 6 → Bool) → E := fun u ↦
    eqb (z hC) false * mleK (A₂ u) (zLo z) + eqb (z hC) true * mleK (B u) (zLo z)
  let τ : Unit → Fin 6 → E := fun _ j ↦
    -(∑ u, cubeEq (Rpt α z j) u * φ0 u) / eqb (z hC) false
  obtain ⟨X, hXrel, hXτ⟩ := steer_pairing (U := Fin 6 → Bool) (J := Fin 6) (cubeEq α) ev hev
    (fun _ (j : Fin 6) u ↦ cubeEq (Rpt α z j) u) (fun _ ↦ by rw [frob_family]; exact hN.sepZ) τ
  refine ⟨fun u ↦ A₂ u + (X u : (Fin e → Bool) → K), fun x ↦ ?_, fun u y hy ↦ ?_,
    fun j hj ↦ ?_⟩
  · have h0 : ∑ u, algebraMap K E ((X u : (Fin e → Bool) → K) x) * cubeEq α u = 0 :=
      hXrel ((LinearMap.proj x).comp G.subtype)
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hA₂, zero_add]
    exact (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans h0
  · rw [laneEval_add, mem_GQ.1 (X u).2 y hy, add_zero]
  · have hne : eqb (z hC) false ≠ 0 := by
      simp only [eqb_false]; exact sub_ne_zero.2 hN.zh.symm
    have hτ : ∑ u, cubeEq (Rpt α z j) u * ev (X u) () = τ () ⟨j, hj⟩ := hXτ () ⟨j, hj⟩
    have hm : ∀ u, mleK (A₂ u + (X u : (Fin e → Bool) → K)) (zLo z) =
        mleK (A₂ u) (zLo z) + ev (X u) () := fun u ↦ by rw [mleK_add]; rfl
    calc _ = ∑ u, cubeEq (Rpt α z j) u * φ0 u +
          eqb (z hC) false * ∑ u, cubeEq (Rpt α z j) u * ev (X u) () := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [hm u]; simp only [φ0]; ring
      _ = 0 := by
          rw [hτ]
          simp only [τ]
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hne]
          ring

/-! ## The cancelling masks -/

/-- The cells of the constructed table: `B` in the halves `h = 1`, `A` in the halves `h = 0`. -/
def cellsOf (B A : (Fin 6 → Bool) → (Fin e → Bool) → K) :
    (Fin e → Bool) → Bool → (Fin 6 → Bool) → K :=
  fun x h u ↦ if h then B u x else A u x

/-- A row whose lanes are zero at its point is zero. -/
theorem stackWordFast_eq_zero (he : e + 7 ≤ 64) (R : ℕ) (t : Vector K (2 ^ (e + 7))) (π : ℕ)
    (h : ∀ u, laneAt t u (K.ofBits π) = 0) :
    LeanVM.Prover.stackWordFast (e + 7) R t.toArray π = List.replicate 64 0 := by
  rw [stackWordFast_eq_laneAt he]
  simp only [h, ite_self, List.map_const', List.length_range, List.reverse_replicate]

/-- **The view vanishes for a table given by cells**: the halves `h = 1` are `B` and the halves
`h = 0` are `A`, both with a zero combination, the rows are zero on `Q`, and the table is zero on
the lines of the layout's point and of the out-of-domain point. -/
theorem viewVanishes_of_cells {R : ℕ} (he : e + 7 ≤ 64) (p : Vector E (e + 5)) {α : Fin 6 → E}
    {z : Fin (e + 7) → E} {Y : Set K} (Q : List ℕ) (hN : Conds α z Y (dataFn p))
    (Δ : Vector K (2 ^ (e + 7))) (B A : (Fin 6 → Bool) → (Fin e → Bool) → K)
    (hcell : ∀ x h u, cell Δ x h u = cellsOf B A x h u)
    (hP : tableEval Δ (pointFn p) = 0)
    (hB : ∀ x, ∑ u, cubeEq α u * algebraMap K E (B u x) = 0)
    (hA : ∀ x, ∑ u, cubeEq α u * algebraMap K E (A u x) = 0)
    (hRow : ∀ u, ∀ y ∈ rowPoints Q,
      laneEval (hatW e) (A u) y + normVanishingAt e y * laneEval (hatW e) (B u) y = 0)
    (hLP : ∀ j, 1 ≤ j → j < 6 →
      ∑ u, cubeEq (Rpt α (pointFn p) j) u * mleK (B u) (pLo (dataFn p)) = 0)
    (hLZ : ∀ j < 6, ∑ u, cubeEq (Rpt α z j) u *
      (eqb (z hC) false * mleK (A u) (zLo z) + eqb (z hC) true * mleK (B u) (zLo z)) = 0) :
    ViewVanishes (e + 7) R (List.ofFn (pointFn p)) (List.ofFn z) (List.ofFn α) Q Δ := by
  have hk : ∀ b : Fin 6, (⟨e + 7 - 6 + b, by omega⟩ : Fin (e + 7)) = laneC b := fun b ↦
    Fin.ext (by simp only [laneC]; omega)
  have hA' : ∀ u, (fun x ↦ cell Δ x false u) = A u := fun u ↦ funext fun x ↦ by
    rw [hcell]; rfl
  have hB' : ∀ u, (fun x ↦ cell Δ x true u) = B u := fun u ↦ funext fun x ↦ by
    rw [hcell]; rfl
  refine viewVanishes_of_lines (by omega) α (pointFn p) z Q Δ ?_ ?_ ?_ ?_
  · intro w hw j hj
    rcases List.mem_pair.mp hw with rfl | rfl
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [linePoint_zero]; exact hP
      · rw [eval_linePoint]
        simp only [φ_pointFn, hB']
        exact hLP j hj1 hj
    · rw [eval_linePoint]
      simp only [φ_cells, hA', hB']
      exact hLZ j hj
  · refine foldAll_stack₀_getD_eq_zero α Δ fun x hb ↦ ?_
    simp only [hcell]
    cases hb
    · exact hA x
    · exact hB x
  · intro w hw b
    rw [hk]
    rcases List.mem_pair.mp hw with rfl | rfl
    · refine Fin.cases ?_ (fun b' ↦ ?_) b
      · rw [pointFn_laneC_zero]; exact hN.lineP0
      · rw [pointFn_laneC_succ]; exact hN.lineP b'
    · exact hN.lineZ b
  · intro q hq
    refine stackWordFast_eq_zero he R Δ q fun u ↦ ?_
    rw [laneAt, hA', hB']
    exact hRow u _ ⟨q, hq, rfl⟩

/-- **A mask cancels a data difference.** Under the conditions `Conds` at the points of the rows
at `Q`, for every data difference `δ` that is zero at the data's point there are masks `ρ`, zero
where the layout holds the data, such that the view of the table of `δ` and `ρ` vanishes. -/
theorem exists_masks_of_conds {R : ℕ} (he : e + 7 ≤ 64) (p : Vector E (e + 5)) {α : Fin 6 → E}
    {z : Fin (e + 7) → E} (Q : List ℕ) (hN : Conds α z (rowPoints Q) (dataFn p))
    (δ : Vector K (2 ^ (e + 5))) (hδ : multilinearEval (δ.toList.map ofK) p.toList = 0) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (∀ i : Fin (2 ^ (e + 5 + 2)), (dataWord (e + 5) i).isSome → ρ[i] = 0) ∧
        ViewVanishes (e + 5 + 2) R (point p).toList (List.ofFn z) (List.ofFn α) Q
          (table δ ρ) := by
  classical
  obtain ⟨S, hC1, hC4⟩ := stage1 hN δ
  let T : (Fin 6 → Bool) → K → K := fun u y ↦
    -(normVanishingAt e y * laneEval (hatW e) (Bt δ S u) y)
  have hT : ∀ y ∈ rowPoints Q, ∑ u, algebraMap K E (T u y) * cubeEq α u = 0 := fun y _ ↦ by
    have hsum : ∑ u, algebraMap K E (laneEval (hatW e) (Bt δ S u) y) * cubeEq α u = 0 := by
      simp only [laneEval, ZkAlg.novel, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      calc ∑ u, algebraMap K E (Bt δ S u x) *
              algebraMap K E (prodW (fun b ↦ hatW e b y) 1 x) * cubeEq α u
          = algebraMap K E (prodW (fun b ↦ hatW e b y) 1 x) *
              ∑ u, cubeEq α u * algebraMap K E (Bt δ S u x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
        _ = 0 := by rw [hC1 x, mul_zero]
    simp only [T, map_neg, map_mul, neg_mul, Finset.sum_neg_distrib, mul_assoc,
      ← Finset.mul_sum, hsum, mul_zero, neg_zero]
  obtain ⟨A₂, hA₂row, hA₂F⟩ :=
    exists_lanes (hatW e) (rowPoints Q) hN.interp (cubeEq α) (span6 hN.span) T hT
  obtain ⟨A, hAF, hArow, hAz⟩ := stage3 hN (Bt δ S) A₂ (fun x ↦
    (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans (hA₂F x))
  obtain ⟨ρ, hρ0, hρ⟩ := exists_masks (cellsOf (Bt δ S) A)
  have hcell : ∀ x h u, cell (table δ ρ) x h u = cellsOf (Bt δ S) A x h u := fun x h u ↦ by
    rw [cell_table]
    split_ifs with hc
    · simp [cellsOf, Bt, hc.1, hc.2]
    · exact hρ x h u hc
  refine ⟨ρ, hρ0, ?_⟩
  rw [toList_point]
  refine viewVanishes_of_cells he p Q hN (table δ ρ) (Bt δ S) A hcell ?_ hC1 hAF
    (fun u y hy ↦ ?_) hC4 hAz
  · rw [tableEval_table_pointFn, hδ]
  · rw [hArow u y hy, hA₂row u y hy]
    simp only [T]; ring

/-! ## Moving a row that is not opened -/

/-- The cells of zero data are zero. -/
theorem dcell_replicate_zero (x : Fin e → Bool) (v : Fin 5 → Bool) :
    dcell (Vector.replicate (2 ^ (e + 5)) (0 : K)) x v = 0 := by
  rw [dcell, Vector.toArray_replicate, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- **A mask moves a row that is not opened.** Under the conditions `Conds` at the points of the
rows at `Q` and at a position `π` that is not in `Q`, for every `τ` there are masks `ρ`, zero where
the layout holds the data, such that the view of the table of zero data and `ρ` vanishes and the
first `17` words of its row at `π` are `τ`. -/
theorem exists_masks_moving_row_of_conds {R : ℕ} (he : e + 7 ≤ 64) (hR : e + 1 + R ≤ 64)
    (p : Vector E (e + 5)) {α : Fin 6 → E} {z : Fin (e + 7) → E} (Q : List ℕ) (π : ℕ)
    (hπ : π < 2 ^ (e + 1 + R)) (hQπ : ∀ q ∈ Q, q < 2 ^ (e + 1 + R) ∧ q ≠ π)
    (hN : Conds α z (rowPoints (π :: Q)) (dataFn p)) (τ : Fin 17 → K) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (∀ i : Fin (2 ^ (e + 5 + 2)), (dataWord (e + 5) i).isSome → ρ[i] = 0) ∧
        ViewVanishes (e + 5 + 2) R (point p).toList (List.ofFn z) (List.ofFn α) Q
          (table (Vector.replicate _ 0) ρ) ∧
        (LeanVM.Prover.stackWordFast (e + 5 + 2) R
          (table (Vector.replicate _ 0) ρ).toArray π).take 17 = List.ofFn τ := by
  classical
  have h64 : (2 : ℕ) ^ (e + 1 + R) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hR
  have hyπ : ∀ q ∈ Q, K.ofBits q ≠ K.ofBits π := fun q hq h ↦
    (hQπ q hq).2 (K.ofBits_injOn (lt_of_lt_of_le (hQπ q hq).1 h64) (lt_of_lt_of_le hπ h64) h)
  have hmemQ : ∀ y ∈ rowPoints Q, y ∈ rowPoints (π :: Q) := fun y ⟨q, hq, hy⟩ ↦
    ⟨q, List.mem_cons_of_mem _ hq, hy⟩
  have hmemπ : K.ofBits π ∈ rowPoints (π :: Q) := ⟨π, List.mem_cons_self, rfl⟩
  have hneQ : ∀ y ∈ rowPoints Q, y ≠ K.ofBits π := fun y ⟨q, hq, hy⟩ ↦ hy ▸ hyπ q hq
  let tv : (Fin 6 → Bool) → K := fun u ↦
    if h : 47 ≤ bitsToNat u then τ ⟨63 - bitsToNat u, by have := bitsToNat_lt u; omega⟩ else 0
  obtain ⟨lam, hlam0, hlam⟩ := hN.blockSpan (-(∑ u, algebraMap K E (tv u) * cubeEq α u))
  let T : (Fin 6 → Bool) → K → K := fun u y ↦ if y = K.ofBits π then tv u + lam u else 0
  have hT : ∀ y ∈ rowPoints (π :: Q), ∑ u, algebraMap K E (T u y) * cubeEq α u = 0 := fun y _ ↦ by
    by_cases hy : y = K.ofBits π
    · simp only [T, hy, ↓reduceIte, map_add, add_mul, Finset.sum_add_distrib, hlam,
        add_neg_cancel]
    · simp [T, hy]
  obtain ⟨A₂, hA₂row, hA₂F⟩ :=
    exists_lanes (hatW e) (rowPoints (π :: Q)) hN.interp (cubeEq α) (span6 hN.span) T hT
  obtain ⟨B, hBdef⟩ : ∃ B : (Fin 6 → Bool) → (Fin e → Bool) → K, B = fun _ _ ↦ 0 := ⟨_, rfl⟩
  obtain ⟨A, hAF, hArow, hAz⟩ := stage3 hN B A₂ (fun x ↦
    (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans (hA₂F x))
  obtain ⟨ρ, hρ0, hρ⟩ := exists_masks (cellsOf B A)
  set Δ : Vector K (2 ^ (e + 7)) := table (Vector.replicate (2 ^ (e + 5)) 0) ρ with hΔ
  have hcell : ∀ x h u, cell Δ x h u = cellsOf B A x h u := fun x h u ↦ by
    rw [hΔ, cell_table]
    split_ifs with hc
    · simp [cellsOf, hBdef, hc.1, dcell_replicate_zero]
    · exact hρ x h u hc
  have hA' : ∀ u, (fun x ↦ cell Δ x false u) = A u := fun u ↦ funext fun x ↦ by
    rw [hcell]; rfl
  have hB' : ∀ u, (fun x ↦ cell Δ x true u) = B u := fun u ↦ funext fun x ↦ by
    rw [hcell]; rfl
  have hBz : ∀ u y, laneEval (hatW e) (B u) y = 0 := fun u y ↦ by
    rw [hBdef]; exact laneEval_zero _ y
  refine ⟨ρ, hρ0, ?_, ?_⟩
  · rw [toList_point]
    refine viewVanishes_of_cells he p Q hN Δ B A hcell ?_ (fun x ↦ by simp [hBdef]) hAF
      (fun u y hy ↦ ?_) (fun j _ _ ↦ ?_) hAz
    · rw [eval_cells', sum_bool, pointFn_hC]
      simp only [eqb_true, eqb_false, sub_self, zero_mul, zero_add, hB', hBdef, mleK_zero,
        mul_zero, Finset.sum_const_zero]
    · rw [hArow u y (hmemQ y hy), hA₂row u y (hmemQ y hy), hBz, mul_zero, add_zero]
      simp only [T, hneQ y hy, ↓reduceIte]
    · simp only [hBdef, mleK_zero, mul_zero, Finset.sum_const_zero]
  · show (LeanVM.Prover.stackWordFast (e + 7) R Δ.toArray π).take 17 = List.ofFn τ
    rw [stackWordFast_eq_laneAt he]
    refine List.ext_getElem (by simp) fun j h₁ h₂ ↦ ?_
    have hj : j < 17 := by simpa using h₂
    rw [List.getElem_take, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.getElem_ofFn]
    simp only [List.length_map, List.length_range, hπ, ↓reduceIte]
    have hnat : bitsToNat (fun b : Fin 6 ↦ (64 - 1 - j).testBit b) = 63 - j :=
      nat_bits_lt64 _ (by omega)
    have h47 : 47 ≤ bitsToNat (fun b : Fin 6 ↦ (64 - 1 - j).testBit b) := by rw [hnat]; omega
    rw [laneAt, hA', hB', hBz, mul_zero, add_zero, hArow _ _ hmemπ, hA₂row _ _ hmemπ]
    simp only [T, ↓reduceIte, tv, h47, ↓reduceDIte, hlam0 _ h47, add_zero]
    congr 1
    apply Fin.ext
    simp only [hnat]
    omega

end

end LeanPcs.Zk

end
