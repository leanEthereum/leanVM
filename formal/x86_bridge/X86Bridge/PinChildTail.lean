module

public import X86Bridge.PinChildBus

/-!
# C5: the tail up to the opening

`PinChildReplaySpine`'s `tailPreX` and `tailPreF` cut further at `replay_keccak` (C6, `KecAgr`) and `replay_whir`
(C7, `WhirAgr`). `tail_agr`: given those two, the rest agrees (C5): the table sumcheck's grind (zero bits), its sample
and `replay_sumcheck(4, max height)`, each table's columns (`widths_agr`), the public input's sample, the ring
switch's grind and samples, the batching sample.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (CP Sz skS gr opt)

/-- **C6's statement, `replay_keccak`**: at a KECCAK height at most 30 and depth 12, on related states with no
challenge waiting, both fail, or both return related states with no challenge waiting. -/
def KecAgr (z : X86.Pilot.RVKc.Strm) (S : List E) (O : List (List Opening)) : Prop :=
  ∀ (ls : ℕ) (x : WS) (t : Transcript), ls ≤ 30 → RRel S O x t → x.1.ground = none →
    Agr (fun y q => RRel S O y q.2 ∧ y.1.ground = none)
      (opt (X86.Pilot.RV2.lift (X86.Pilot.RVKc.replayKeccak z ls 12 ls) x)) ((replayKeccak ls ls).run t)

/-- **C7's statement, `replay_whir`**: at `stack_log` 16 to 30 and a rate 1 to 4, on related states with no
challenge waiting, both fail, or both return related states. -/
def WhirAgr (hV : X86.XHostV) (P : CP) (S : List E) (O : List (List Opening)) : Prop :=
  ∀ (n rate : ℕ) (x : WS) (t : Transcript), 16 ≤ n → n ≤ 30 → 1 ≤ rate → rate ≤ 4 → RRel S O x t →
    x.1.ground = none →
    Agr (fun y q => RRel S O y q.2) (opt (X86.Pilot.RV2.replayWhir (X86.Pilot.NewCall0CModel.wpC P n rate) x))
      ((replayWhir n rate).run t)

/-- **Each table's columns**: `skip_scalars(width)` per width. -/
theorem widths_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) :
    ∀ (l : List ℕ) (x : WS) (t : Transcript), RRel S O x t → x.1.ground = none →
      Agr (fun y q => RRel S O y q.2 ∧ y.1.ground = none) (l.foldlM (fun x w => skS z w x) x)
        ((forIn l PUnit.unit fun w _ => do
          skipScalars w
          pure (ForInStep.yield PUnit.unit) : ReplayM PUnit).run t)
  | [], x, t, h, hg => ⟨h, hg⟩
  | w :: l, x, t, h, hg => by
    rw [List.foldlM_cons, List.forIn_cons]
    simp only [StateT.run_bind, bind_assoc, pure_bind, Option.bind_eq_bind]
    exact (skS_agr hz w h hg).bind fun y q ⟨hy, hgy, _⟩ => widths_agr hz l y q.2 hy hgy

theorem tableW_eq : X86.Pilot.NewCall0CModel.tableW = tableWidths := by decide

/-- **C5, the tail up to the opening**, given C6 and C7. -/
theorem tail_agr {hV : X86.XHostV} {P : CP} {S : List E} {O : List (List Opening)} (hz : ZRel P.z S)
    (hk : KecAgr P.z S O) (hw : WhirAgr hV P S O) : TailAgr hV P S O := by
  intro s sz rate x t hr hok h1 h4 h hg
  obtain ⟨hlm, hlb, hlen, hhv⟩ := szOk_bounds hok
  unfold tailPreX tailPreF
  simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, Option.bind_eq_bind]
  rw [show X86.Pilot.RVKc.grindingBits 4 = 0 from gbX_small 4 (by decide), gr_zero_eq hz.chk, Option.bind_some,
    show grindingBits (nConstraints + nTrees - 1) = 0 from gb_small _ (by decide), grindCheck_zero_run, ok_bind]
  obtain ⟨q, hq, -, hy, hgy, -⟩ := agr_some_inv (smp_agr h)
  rw [hq, ok_bind, hr.hs]
  have f3 : grindingBits (4 - 1 + if false = true then 1 else 0) = 0 := gb_small _ (by decide)
  refine (rs_agr hz hy hgy f3 _ []).bind fun y1 q1 ⟨r1, g1, _⟩ => ?_
  rw [tableW_eq]
  refine (widths_agr hz tableWidths y1 q1.2 r1 g1).bind fun y2 q2 ⟨r2, _⟩ => ?_
  obtain ⟨q3, hq3, -, r3, g3, -⟩ := agr_some_inv (smp_agr r2)
  rw [hq3, ok_bind]
  have hks : (sz.tableLogHeights.getD 5 0) ≤ 30 := by
    rw [← hr.hs]
    rcases Nat.lt_or_ge 5 s.hs.length with h5 | h5
    · rw [List.getD_eq_getElem _ _ h5]
      exact hhv _ (List.getElem_mem h5)
    · rw [List.getD_eq_default _ _ h5]
      omega
  rw [hr.ks, hr.hs, show opKeccak = 5 from rfl]
  refine (hk _ _ q3.2 hks r3 g3).bind fun y4 q4 ⟨r4, g4⟩ => ?_
  rw [show Whir.batchGrindingBits = 13 from rfl]
  refine (gr_agr hz r4 g4 13).bind fun y5 q5 ⟨r5, _⟩ => ?_
  obtain ⟨q6, hq6, r6, -⟩ := agr_some_inv (skip_agr (S := S) (O := O) 16 r5)
  rw [show 2 * ringMapWidth = 16 from rfl, hq6, ok_bind]
  obtain ⟨q7, hq7, -, r7, g7, -⟩ := agr_some_inv (smp_agr r6)
  rw [hq7, ok_bind, ← hr.sl]
  obtain ⟨-, hsl1, hsl2⟩ := hok
  exact (hw s.sl rate _ q7.2 hsl1 hsl2 h1 h4 r7 g7).map_right fun _ _ r8 => r8

end X86Bridge.Pin

end
