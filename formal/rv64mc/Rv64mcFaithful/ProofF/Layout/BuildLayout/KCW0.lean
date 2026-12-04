/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.KCW0

  **The Model's `build_layout` at the values the cuts carry** (for `GCW`): under the guards, with the placements of
  all `158` columns, `buildLayoutRust` returns the layout of `log_memory`, `lgb`, `tablesRust`, the blocks of all six
  tables (`blk … 6`), the placements, `stack`'s log of the kappas (`kap … 6`), the heights `hts` and `keccak_shape`
  of them, which is table `5`'s height and depth `12`.

  ## Main results

  * `bl_some`, `keccak_eq`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.Lemmas

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Rv64mc.Model

/-- **`buildLayoutRust` under the guards** is the layout of the cuts' values. -/
theorem bl_some {n : Nat} {lm : Word} {rows : List Word} (hG : Guards n lm rows)
    {ps : List (Option PlacementRust)} (hps : pls (kap lm.toNat (lgb n) rows 6) 158 = some ps) :
    buildLayoutRust n lm rows = some ⟨lm.toNat, lgb n, tablesRust, (blk rows 6).1, (blk rows 6).2.1,
      (blk rows 6).2.2, ps, (stackRust (kap lm.toNat (lgb n) rows 6)).2, hts rows, keccakShapeOf (hts rows)⟩ := by
  obtain ⟨L, hL, h1, h2, h3, h4, h5⟩ := hG
  have h6 : tablesRust.take 6 = tablesRust := List.take_of_length_le (by decide +kernel)
  have hl := kap_length_six lm.toNat (lgb n) rows
  have hps' : (kap lm.toNat (lgb n) rows 6).zipIdx.mapM
      (placementRust (stackRust (kap lm.toNat (lgb n) rows 6)).1) = some ps := by
    rw [← hps]; unfold pls; rw [List.take_of_length_le (by simp [hl])]
  have hlb : lgb n = L - 4 := by simp only [lgb, hL, Option.getD_some]
  unfold blk kap at *
  rw [h6] at hps' ⊢
  unfold buildLayoutRust
  simp only [hL, Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2, h3, h4, h5⟩)]
  simp only [← hlb]
  unfold hts at hps' ⊢
  rw [hps']
  rfl

/-- **`keccak_shape` of the heights**: table `5`'s height and depth `12`. -/
theorem keccak_eq (hs : List Nat) : keccakShapeOf hs = ⟨hs.getD 5 0, 12⟩ := rfl

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.bl_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.bl_some
