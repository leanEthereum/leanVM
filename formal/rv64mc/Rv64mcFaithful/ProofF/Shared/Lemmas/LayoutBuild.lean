/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.LayoutBuild

  **A built layout's Keccak shape**: `build_layout` (`Model.buildLayoutRust`) sets `keccak` to
  `keccak_shape(table_log_heights)`, whose depth is `KECCAK_DEPTH = 12`. With `LayoutAtH.keccak`, a caller holding a
  built layout's `LayoutAtH` reads `KECCAK_DEPTH` at the layout's `keccak.depth` word.

  ## Main results

  * `buildLayoutRust_keccak`, `buildLayoutRust_depth`
-/

import Rv64mc.Model.Layout

namespace Rv64mc.ProofF.Layout

/-- **A built layout's `keccak`** is `keccak_shape` of its table heights. -/
theorem buildLayoutRust_keccak {n : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust n lm rows = some l) : l.keccak = Model.keccakShapeOf l.tableLogHeights := by
  unfold Model.buildLayoutRust at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, rfl⟩ := h
    rfl
  · cases h

/-- **A built layout's Keccak depth is `KECCAK_DEPTH`** (`12`). -/
theorem buildLayoutRust_depth {n : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust n lm rows = some l) : l.keccak.depth = Model.keccakDepthRust := by
  rw [buildLayoutRust_keccak h]; rfl

end Rv64mc.ProofF.Layout

/--
info: 'Rv64mc.ProofF.Layout.buildLayoutRust_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.buildLayoutRust_depth
