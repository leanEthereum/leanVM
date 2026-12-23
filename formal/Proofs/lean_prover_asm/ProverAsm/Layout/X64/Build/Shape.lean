module

public import ProverAsm.Contract.Layout.X64
public import ProverAsm.Model.Layout.LayoutOf
public import ProverAsm.Model.Witness.Columns.Placed
public import ProverAsm.Model.Witness.Columns.Equiv
import Common.Log2Ceil

/-!
# The stack's shape `BuildPre` bounds, from `layout_of`

`BuildPre` asks `mu < 70` and `n_lanes · 2^(mu - 6) < 2^64` (`split_stack`'s 64-bit `n_lanes << (mu - LOG_BATCH)`).
A producer takes them from `layout_of`'s `Ok` exit (`LayoutOfFragOk`: the layout is the model's `layoutOf`, its `mu`
at most `MAX_STACKED_LOG`): the committed lanes cover the placed columns within the stack, so
`n_lanes · 2^(mu - 6) ≤ 2^mu` (`committed_bounds`).

- `placedTotal_le_stackLog`: the placed columns fit in the stack `placementsOf` gives;
- `layoutOf_shape`: `layoutOf`'s shape is `placementsOf`'s stack log-size and committed lanes;
- `shape_of_layoutOf`, `buildPre_shape_of_layoutOf`: the clause, from `mu ≤ MAX_STACKED_LOG`.
-/

namespace ProverAsm.Layout.X64.Build

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Witness.Columns (placedTotal placementsOf_eq committed_bounds)
open ProverAsm.Contract.Layout NativeRustcX64

@[expose] public section

/-- **The placed columns fit in the stack** `placementsOf` gives. -/
theorem placedTotal_le_stackLog (ks : List Nat) : placedTotal ks ≤ 2 ^ (placementsOf ks).2.1 := by
  rw [placementsOf_eq]
  refine (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) ?_)
  rw [← log2Ceil_eq_clog]
  exact Nat.le_max_right _ _

/-- **`layoutOf`'s stack shape**: `placementsOf`'s log-size and committed lanes over the columns' log-sizes. -/
theorem layoutOf_shape (logBc logMem : Nat) (rows : Vector Nat 6) :
    ∃ ks, (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu = (placementsOf ks).2.1 ∧
      (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes = (placementsOf ks).2.2 := by
  unfold ProverAsm.Model.Layout.layoutOf
  simp only [ProverAsm.Model.Layout.stackedPlacementsRs_eq]
  exact ⟨_, rfl, rfl⟩

/-- **The shape's bounds** of a stack of log-size `mu ≤ MAX_STACKED_LOG` and its committed lanes. -/
theorem shape_of_placements (ks : List Nat) (hmu : (placementsOf ks).2.1 ≤ Whir.maxLogStack) :
    (placementsOf ks).2.1 < 70 ∧ (placementsOf ks).2.2 * 2 ^ ((placementsOf ks).2.1 - 6) < 2 ^ 64 := by
  have hP := placedTotal_le_stackLog ks
  have hm : Whir.maxLogStack = 30 := rfl
  rw [placementsOf_eq] at hP hmu ⊢
  simp only at hP hmu ⊢
  have h16 : Whir.minLogStack ≤ max Whir.minLogStack (log2Ceil (placedTotal ks)) := Nat.le_max_left _ _
  have hmin : Whir.minLogStack = 16 := rfl
  obtain ⟨-, h2⟩ := committed_bounds (placedTotal ks) _ (by omega) hP
  rw [Nat.shiftLeft_eq] at h2
  refine ⟨by omega, lt_of_le_of_lt h2 ?_⟩
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- **The stack's shape `BuildPre` bounds** of `layoutOf`'s layout at `mu ≤ MAX_STACKED_LOG`. -/
theorem shape_of_layoutOf {logBc logMem : Nat} {rows : Vector Nat 6}
    (hmu : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu ≤ Whir.maxLogStack) :
    (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu < 70 ∧
      (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes *
        2 ^ ((ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu - 6) < 2 ^ 64 := by
  obtain ⟨ks, h1, h2⟩ := layoutOf_shape logBc logMem rows
  have := shape_of_placements ks (h1 ▸ hmu)
  rw [h1, h2]
  exact this

/-- **`BuildPre`'s shape clause from `layout_of`'s `Ok` exit**: the layout `layout_of` leaves (`loc.layoutRs m`). -/
theorem buildPre_shape_of_layoutOf [Kraken.Labels] {rt : ProverAsm.Runtime.Runtime} {S : Nat}
    {σ : ProverAsm.Runtime.RtState} {loc : LayoutOfLoc} {m m' : MachineData}
    (h : LayoutOfFragOk rt S σ loc m m') :
    (loc.layoutRs m).shape.mu < 70 ∧ (loc.layoutRs m).shape.nLanes * 2 ^ ((loc.layoutRs m).shape.mu - 6) < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmu⟩ := h
  exact shape_of_layoutOf hmu

end

end ProverAsm.Layout.X64.Build
