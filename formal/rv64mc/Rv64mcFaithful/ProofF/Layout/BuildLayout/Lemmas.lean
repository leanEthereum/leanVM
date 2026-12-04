/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.Lemmas

  **Closed facts the back half of `build_layout`'s parts read**: `TABLE_WIDTHS` in the image's static data (the
  kappas' loop, `KT`'s widths from `s1`), and the kappas' bound under the guards (`wl5-defence.md`, "N3"), the premise
  of `Model.stackRust_spec`, so that every column has its placement and the placements' `Err` exits are closed by
  contradiction.

  ## Main results

  * `widths_data`: `TABLE_WIDTHS` read through `Fx`'s data is `tableWidthsRust`
  * `widths_mem`: the same as static data at the image's address (`KT`'s form)
  * `kap_le`: under `Guards`, every kappa is at most `40`
  * `pls_some`: under `Guards`, all `158` placements exist
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.Parts

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link)

open Rv64mc.GenF.Verifier.Layout.BuildLayout in
/-- **`TABLE_WIDTHS` in the image** (the kappas' loop): where the static data hold, the word at
`d_c48_a47cc263 + 8 i` is `tableWidthsRust`'s entry `i`, for `i < 6`. -/
theorem widths_data {V : Ent} {L : Link} {need : Nat} (F : Fx V L need) {M : MachineState}
    (hM : V.env.Static M) : ∀ i, i < 6 →
      M.getMem (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (tableWidthsRust.getD i 0) := by
  intro i hi
  have hl : d_c48_a47cc263_words.length = 6 := rfl
  rw [V.env.static_data M hM _ (F.dW i (hl ▸ hi))]
  interval_cases i <;> rfl

open Rv64mc.GenF.Verifier.Layout.BuildLayout in
/-- **`TABLE_WIDTHS` as static data** at the image's address (`KT`'s form): `tableWidthsRust`'s entry `i` is the
data word at `0xa0001258 + 8 i`, for `i < 6`. -/
theorem widths_mem {V : Ent} {L : Link} {need : Nat} (F : Fx V L need) : ∀ i, i < 6 →
    (0xa0001258#64 + BitVec.ofNat 64 (8 * i), BitVec.ofNat 64 (tableWidthsRust.getD i 0)) ∈ V.env.data := by
  intro i hi
  have hl : d_c48_a47cc263_words.length = 6 := rfl
  have h := F.dW i (hl ▸ hi)
  rw [F.hWa] at h
  interval_cases i <;> exact h

/-- **The kappas' bound** (N3): under the guards, every one of the `158` kappas is at most `40`
(`log_memory`, `log_bytecode` and the heights at most `30`, the Keccak column's at most `36`). -/
theorem kap_le {n : Nat} {lm : Word} {rows : List Word} (hG : Guards n lm rows) :
    ∀ k ∈ kap lm.toNat (lgb n) rows 6, k ≤ 40 := by
  obtain ⟨L, hL, h1, h2, hall, h4, h5⟩ := hG
  have h6 : tablesRust.take 6 = tablesRust := List.take_of_length_le (by decide +kernel)
  have hm : lm.toNat ≤ 30 := by rw [BitVec.le_def] at h2; simpa using h2
  have hb : lgb n ≤ 30 := by simp only [lgb, hL, Option.getD_some]; omega
  have hrows : ∀ r ∈ rows.map BitVec.toNat, r ≤ 2 ^ 30 := by
    have hs : (1#64 <<< 30).toNat = 2 ^ 30 := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at hall
    intro r hr'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr'
    have := hall w hw
    rw [BitVec.le_def, hs] at this
    exact this
  unfold kap
  rw [h6, columnKappasRust_eq, hts, tableLogHeightsRust_eq]
  exact columnKappas_le _ _ _ hm hb (tableLogHeights_le _ hrows)

/-- **Every placement exists** under the guards: `stackRust_spec` at the kappas' bound. -/
theorem pls_some {n : Nat} {lm : Word} {rows : List Word} (hG : Guards n lm rows) :
    ∃ ps, pls (kap lm.toNat (lgb n) rows 6) 158 = some ps := by
  have hl := kap_length_six lm.toNat (lgb n) rows
  obtain ⟨⟨ps, hps, -⟩, -⟩ := stackRust_spec _ (kap_le hG) (by omega)
  refine ⟨ps, ?_⟩
  unfold pls
  rw [List.take_of_length_le (by simp [hl])]
  exact hps

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.widths_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.widths_data

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.kap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.kap_le

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.pls_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.pls_some
