module

public import X86Bridge.PinChildTailWhir

/-!
# C7: the levels and `replay_whir`

`levels_agr`: from level `l` (`folded` variables folded before it), the model's `RV2.levels` and `formal/`'s loop
over the ladder's remaining levels agree; `whir_agr`: C7's statement `WhirAgr` from `TabRel` and `ORel`.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (CP skS gr ns rs opt wpC)
open X86.Pilot.WdcModel (rounds foldAt rateAt)

section
variable {hV : X86.XHostV} {P : CP} {S : List E} {O : List (List Opening)}

theorem lw_lt (l : ℕ) : X86.Pilot.RV2.lw l < 2 ^ 64 := by
  unfold X86.Pilot.RV2.lw foldAt
  by_cases h : l = 0 <;> simp [h]

/-- **The levels from `l`**, `t` of them left. -/
theorem levels_agr (hz : ZRel P.z S) (hO : ORel P O) (htab : TabRel hV P.z.d) {n r : ℕ} (hn1 : 16 ≤ n)
    (hn2 : n ≤ 30) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    ∀ (t l : ℕ) (x : WS) (tr : Transcript) (folded : ℕ), l + t = rounds n + 1 → folded + foldAt l = 6 + 4 * l →
      RRel S O x tr → x.1.ground = none →
      Agr (fun y q => RRel S O y q.2) (opt (X86.Pilot.RV2.levels (wpC P n r) t l x))
        ((forIn ((List.range' l t).map fun l => (lvOf r n l, l)) folded (wB n (rounds n + 1))).run tr)
  | 0, l, x, tr, folded, _, _, h, _ => h
  | t + 1, l, x, tr, folded, hlt, hf, h, hg => by
    obtain ⟨hlen, hpos⟩ := qt_facts n hn1 hn2 r hr1 hr4
    obtain ⟨_, hq⟩ := htab r n hr1 hr4 hn1 hn2
    have hR : rounds n = (n - 8) / 4 := rfl
    have hqc : (wpC P n r).qc l = (qt r n).getD l 0 := hq l (by omega)
    have hc0 : 0 < (wpC P n r).qc l := by rw [hqc]; exact hpos l (by omega)
    have hk64 : (wpC P n r).k l ≤ 64 := by
      show n - (6 + 4 * l) + (r + 3 * l) ≤ 64
      omega
    have hk : (wpC P n r).k l = n - (folded + foldAt l) + rateAt r l := by
      rw [hf]
      rfl
    have hmu : (wpC P n r).mu l = n - (folded + foldAt l) := by
      rw [hf]
      rfl
    rw [List.range'_succ, List.map_cons, List.forIn_cons, X86.Pilot.RV2.levels, folds_eq]
    simp only [wB, lvOf, StateT.run_bind, bind_assoc, foldLoop_eq]
    refine (foO_agr hz (foldAt l) x tr h hg).bind fun y q ⟨hy, hgy⟩ => ?_
    unfold X86.Pilot.RV2.aft
    rw [← hk, ← hmu, ← hqc, show Whir.queryGrindingBits = 17 from rfl]
    by_cases hl : l = rounds n
    · rw [ite_eq_left (show l = (wpC P n r).R from hl), fin_eq]
      have hc : (l = rounds n + 1 - 1) = True := eq_true (by omega)
      simp only [hc, ↓reduceIte, StateT.run_bind, bind_assoc, discard_run, StateT.run_pure, pure_bind]
      refine (skS_agr hz (2 ^ (wpC P n r).mu l + foldAt l) hy hgy).bind fun y1 q1 ⟨r1, g1, _⟩ => ?_
      refine (gr_agr hz r1 g1 17).bind fun y2 q2 ⟨r2, _⟩ => ?_
      obtain ⟨q3, hq3, e3, r3, g3⟩ := agr_some_inv (sq_agr (S := S) (O := O) hk64 hc0 r2)
      rw [hq3, ok_bind, e3]
      refine (merk_agr hO (wpC P n r) rfl rfl l _ r3 (lw_lt l) (by omega)).bind fun y4 q4 ⟨r4, e4⟩ => ?_
      have g4 : y4.1.ground = none := by rw [e4]; exact g3
      have f2 : grindingBits (3 - 1 + if false = true then 1 else 0) = 0 := gb_small _ (by decide)
      exact (rs_agr hz r4 g4 f2 _ []).map_right fun _ _ ⟨a, _⟩ => a
    · have hlR : l < rounds n := by omega
      rw [ite_eq_right (show ¬ l = (wpC P n r).R from hl), mid_eq]
      have hc : (l = rounds n + 1 - 1) = False := eq_false (by omega)
      simp only [hc, ↓reduceIte, show Whir.oodGrindingBits = 15 from rfl, StateT.run_bind, bind_assoc, discard_run,
        StateT.run_pure, pure_bind]
      have hmu0 : 0 < (wpC P n r).mu l := by
        show 0 < n - (6 + 4 * l)
        omega
      refine (skS_agr hz (2 + foldAt l) hy hgy).bind fun y1 q1 ⟨r1, g1, _⟩ => ?_
      refine (gr_agr hz r1 g1 15).bind fun y2 q2 ⟨r2, _⟩ => ?_
      obtain ⟨q3, hq3, r3, -⟩ := agr_some_inv (skip_agr (S := S) (O := O) ((wpC P n r).mu l) r2)
      rw [hq3, ok_bind]
      refine (ns_agr hz r3 (ground_skip _ _ hmu0)).bind fun y4 q4 ⟨_, r4, g4, _⟩ => ?_
      refine (gr_agr hz r4 g4 17).bind fun y5 q5 ⟨r5, _⟩ => ?_
      obtain ⟨q6, hq6, e6, r6, -⟩ := agr_some_inv (sq_agr (S := S) (O := O) hk64 hc0 r5)
      rw [hq6, ok_bind, e6]
      obtain ⟨q7, hq7, -, r7, g7, -⟩ := agr_some_inv (smp_agr r6)
      rw [hq7, ok_bind]
      refine (merk_agr hO (wpC P n r) rfl rfl l _ r7 (lw_lt l) (by omega)).bind fun y8 q8 ⟨r8, e8⟩ => ?_
      have g8 : y8.1.ground = none := by rw [e8]; exact g7
      exact levels_agr hz hO htab hn1 hn2 hr1 hr4 t (l + 1) y8 q8.2 (folded + foldAt l) (by omega)
        (by rw [hf]; simp [foldAt]; omega) r8 g8

theorem zipIdx_map_range {α : Type} (f : ℕ → α) (m : ℕ) :
    ((List.range m).map f).zipIdx = (List.range' 0 m).map fun l => (f l, l) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_zipIdx]

/-- **C7, `replay_whir`**: `WhirAgr` where the query table in memory is `WHIR_QUERIES` and the openings are `O`. -/
theorem whir_agr (hz : ZRel P.z S) (hO : ORel P O) (htab : TabRel hV P.z.d) : WhirAgr hV P S O := by
  intro n rate x t hn1 hn2 hr1 hr4 h hg
  obtain ⟨hlen, _⟩ := qt_facts n hn1 hn2 rate hr1 hr4
  obtain ⟨hql, _⟩ := htab rate n hr1 hr4 hn1 hn2
  unfold X86.Pilot.RV2.replayWhir LeanVM.FvEntry.Replay.replayWhir
  rw [ite_eq_right (not_not_intro ⟨hr1, hr4, hn1, hn2⟩),
    ite_eq_right (show ¬ (wpC P n rate).ql ≠ (wpC P n rate).R + 1 from fun h' => h' (hql.trans hlen)),
    ladder_all n hn1 hn2 rate hr1 hr4]
  simp only [zipIdx_map_range, List.length_map, List.length_range, StateT.run_bind, StateT.run_pure]
  exact (levels_agr hz hO htab hn1 hn2 hr1 hr4 (rounds n + 1) 0 x t 0 (by omega) rfl h hg).map_right
    fun _ _ a => a

/-- **C5 to C7, the tail up to the opening**, where the query table in memory is `WHIR_QUERIES` and the openings
are `O`. -/
theorem tailAgr_of (hz : ZRel P.z S) (hO : ORel P O) (htab : TabRel hV P.z.d) : TailAgr hV P S O :=
  tail_agr hz (kec_agr hz) (whir_agr hz hO htab)

end

end X86Bridge.Pin

end
