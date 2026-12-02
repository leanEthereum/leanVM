module

public import X86Bridge.PinChildTail

/-!
# C6: `keccak::replay_keccak`

`RVKc.replayKeccak` (a chain of `Except` steps on the sponge and the stream offset) lifted to `WS` and
`Replay.replayKeccak` agree at depth 12 (`kec_agr : KecAgr z S O`): the shape check, the grind (zero bits) and `skip_samples(6)`, the
segments' scalar, the twelve layers (`klayers_agr`, a layer `klayer_agr`; `formal/`'s loop as `repU`), the segments'
sumcheck and scalar, the pack and slot sumchecks, `skip_scalars(K_BITS)`. `oL f` is a step `f` on `WS`, the opening
offset kept; a chain of steps lifts to a chain of `oL`s (`oL_bind`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (skS gr ns rs opt)
open X86.Pilot.RVKc (TS kpOf)

/-- A step on the sponge and the stream offset, on `WS`. -/
def oL (f : TS → X86.Pilot.RVKc.Res) (x : WS) : Option WS := opt (X86.Pilot.RV2.lift f x)

theorem oL_bind {F f g : TS → X86.Pilot.RVKc.Res} (h : ∀ y, F y = (f y).bind g) (x : WS) :
    oL F x = (oL f x).bind (oL g) := by
  unfold oL opt X86.Pilot.RV2.lift
  rw [h]
  cases f (x.1, x.2.1) <;> rfl

/-! ## A layer -/

/-- A layer of `keccak_layers` in `formal/`. -/
def kLayF (ls : ℕ) : ReplayM Unit := do
  skipScalars productBits
  grindCheck (grindingBits (productBits - 1))
  discard sample
  discard (replaySumcheck 3 true (ls - keccakPackBits + keccakSegmentBits) [])
  discard (replaySumcheck 4 false keccakLocalBits [])
  skipScalars 3
  grindCheck (grindingBits 2)
  discard sample

theorem discard_run {α : Type} (b : ReplayM α) (t : Transcript) :
    (discard b).run t = b.run t >>= fun p => pure ((), p.2) := by
  simp only [discard, LawfulFunctor.map_const, Function.comp_apply, map_eq_pure_bind, StateT.run_bind,
    StateT.run_pure]

theorem forIn_repU (b : ReplayM Unit) : ∀ l : List ℕ,
    forIn l PUnit.unit (fun _ _ => b >>= fun _ => pure (ForInStep.yield PUnit.unit)) = repU b l.length
  | [] => rfl
  | a :: l => by
    rw [List.forIn_cons, List.length_cons, repU, ← forIn_repU b l]
    simp only [bind_assoc, pure_bind]

theorem keccakLayers_eq (ls d : ℕ) : LeanVM.FvEntry.Replay.keccakLayers ls d = repU (kLayF ls) d := by
  have e := forIn_repU (kLayF ls) (List.range' 0 d)
  simp only [kLayF, bind_assoc] at e
  unfold LeanVM.FvEntry.Replay.keccakLayers
  rw [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_unit]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e ⊢
  rw [e, List.length_range']
  rfl

theorem log2Ceil2 : X86.Pilot.RVKc.log2Ceil (24 / 12) = 1 := by decide

theorem log2Ceil50 : X86.Pilot.RVKc.log2Ceil (25 * (24 / 12)) = 6 := by decide

theorem kpOf_r1 {z : X86.Pilot.RVKc.Strm} {ls : ℕ} (h : ls ≤ 30) : (kpOf z ls 12).r1 = ls - 4 + 1 := by
  show (ls - 4 + X86.Pilot.RVKc.log2Ceil (24 / 12)) % 2 ^ 64 = _
  rw [log2Ceil2]
  exact Nat.mod_eq_of_lt (by omega)

theorem layerK_eq (p : X86.Pilot.RVKc.KP) (x : WS) : oL (X86.Pilot.RVKc.layer p) x =
    (skS p.z 47 x).bind fun y => (gr p.z (X86.Pilot.RVKc.grindingBits 46) y).bind fun y =>
      (rs p.z 3 p.r1 ((X86.Model.Sponge.sample y.1).1, y.2)).bind fun y => (rs p.z 4 11 y).bind fun y =>
        (skS p.z 3 y).bind fun y => (gr p.z (X86.Pilot.RVKc.grindingBits 2) y).bind fun y =>
          some ((X86.Model.Sponge.sample y.1).1, y.2) := by
  rw [oL_bind (F := X86.Pilot.RVKc.layer p) (fun _ => rfl)]
  refine congrArg _ (funext fun y => ?_)
  rw [oL_bind (F := X86.Pilot.RVKc.ly2 p) (fun _ => rfl)]
  refine congrArg _ (funext fun y => ?_)
  rw [oL_bind (F := X86.Pilot.RVKc.ly3 p) (fun _ => rfl)]
  refine congrArg _ (funext fun y => ?_)
  rw [oL_bind (F := X86.Pilot.RVKc.ly4 p) (fun _ => rfl)]
  refine congrArg _ (funext fun y => ?_)
  rw [oL_bind (F := X86.Pilot.RVKc.ly5 p) (fun _ => rfl)]
  refine congrArg _ (funext fun y => ?_)
  rw [oL_bind (F := X86.Pilot.RVKc.ly6 p) (fun _ => rfl)]
  rfl

/-- **A Keccak layer**, at a height 4 to 30. -/
theorem klayer_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) {ls : ℕ}
    (hls : ls ≤ 30) {x : WS} {t : Transcript} (h : RRel S O x t) (hg : x.1.ground = none) :
    Agr (fun y q => RRel S O y q.2 ∧ y.1.ground = none) (oL (X86.Pilot.RVKc.layer (kpOf z ls 12)) x)
      ((kLayF ls).run t) := by
  rw [layerK_eq, kpOf_r1 hls]
  have g46 : X86.Pilot.RVKc.grindingBits 46 = grindingBits (productBits - 1) := by
    rw [gbX_eq (by decide)]
    rfl
  have f3 : grindingBits (3 - 1 + if true = true then 1 else 0) = 0 := gb_small _ (by decide)
  have f4 : grindingBits (4 - 1 + if false = true then 1 else 0) = 0 := gb_small _ (by decide)
  simp only [kLayF, StateT.run_bind, discard_run, bind_assoc, pure_bind, g46,
    show X86.Pilot.RVKc.grindingBits 2 = 0 from gbX_small 2 (by decide),
    show grindingBits 2 = 0 from gb_small 2 (by decide), grindCheck_zero_run, ok_bind]
  refine (skS_agr hz 47 h hg).bind fun y1 q1 ⟨r1, g1, _⟩ => ?_
  refine (gr_agr hz r1 g1 _).bind fun y2 q2 ⟨r2, _⟩ => ?_
  obtain ⟨q3, hq3, -, r3, g3, -⟩ := agr_some_inv (smp_agr r2)
  rw [hq3, ok_bind]
  refine (rs_agr hz r3 g3 f3 _ []).bind fun y4 q4 ⟨r4, g4, _⟩ => ?_
  refine (rs_agr hz r4 g4 f4 _ []).bind fun y5 q5 ⟨r5, g5, _⟩ => ?_
  refine (skS_agr hz 3 r5 g5).bind fun y6 q6 ⟨r6, _⟩ => ?_
  obtain ⟨q7, hq7, -, r7, g7, -⟩ := agr_some_inv (smp_agr r6)
  rw [hq7]
  exact ⟨r7, g7⟩

theorem oL_bindF {F f g : TS → X86.Pilot.RVKc.Res} (h : ∀ y, F y = (f y).bind g) :
    oL F = fun x => (oL f x).bind (oL g) :=
  funext (oL_bind h)

/-- **The Keccak layers**: `n` of them. -/
theorem klayers_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) {ls : ℕ}
    (hls : ls ≤ 30) : ∀ (n : ℕ) (x : WS) (t : Transcript), RRel S O x t → x.1.ground = none →
      Agr (fun y q => RRel S O y q.2 ∧ y.1.ground = none) (oL (X86.Pilot.RVKc.layers (kpOf z ls 12) n) x)
        ((repU (kLayF ls) n).run t)
  | 0, x, t, h, hg => ⟨h, hg⟩
  | n + 1, x, t, h, hg => by
    rw [oL_bind (F := X86.Pilot.RVKc.layers (kpOf z ls 12) (n + 1)) (fun _ => rfl), repU_succ_run]
    exact (klayer_agr hz hls h hg).bind fun y q ⟨hy, hgy⟩ => klayers_agr hz hls n y q.2 hy hgy

theorem kslot {z : X86.Pilot.RVKc.Strm} {ls : ℕ} : (kpOf z ls 12).slot = 6 := log2Ceil50

/-- The model's `replay_keccak` at depth 12 on `WS`, a height at least 4. -/
theorem kecX_eq (z : X86.Pilot.RVKc.Strm) {ls : ℕ} (h4 : 4 ≤ ls) :
    oL (X86.Pilot.RVKc.replayKeccak z ls 12 ls) = fun x =>
      (ns z (X86.Model.Sponge.skip 6 x.1, x.2)).bind fun y =>
        (oL (X86.Pilot.RVKc.layers (kpOf z ls 12) 12) y).bind fun y => (rs z 3 6 y).bind fun y =>
          (ns z y).bind fun y => (rs z 3 4 y).bind fun y => (rs z 3 6 y).bind fun y => skS z 64 y := by
  have e1 : ∀ y, X86.Pilot.RVKc.replayKeccak z ls 12 ls y =
      (X86.Pilot.RVKc.grindCheck z 0 y).bind (X86.Pilot.RVKc.hd1 (kpOf z ls 12) 1 12) := fun y => by
    unfold X86.Pilot.RVKc.replayKeccak
    rw [ite_eq_right (by omega), log2Ceil2, show X86.Pilot.RVKc.grindingBits (1 + 5) = 0 from gbX_small 6 (by decide)]
  have e2 : ∀ y, X86.Pilot.RVKc.hd1 (kpOf z ls 12) 1 12 y =
      (X86.Pilot.RVKc.nextScalar z (X86.Model.Sponge.skip 6 y.1, y.2)).bind (X86.Pilot.RVKc.body (kpOf z ls 12) 12) :=
    fun y => by
      unfold X86.Pilot.RVKc.hd1
      rw [ite_eq_left (show 1 < (kpOf z ls 12).segs from (by decide : 1 < 24 / 12))]
      rfl
  have e3 : ∀ y, X86.Pilot.RVKc.tl0 (kpOf z ls 12) y =
      (X86.Pilot.RVKc.replaySumcheck z 3 6 y).bind (X86.Pilot.RVKc.tl1 (kpOf z ls 12)) := fun y => by
    unfold X86.Pilot.RVKc.tl0
    rw [ite_eq_left (show 1 < (kpOf z ls 12).segs from (by decide : 1 < 24 / 12)), kslot]
    rfl
  have e4 : ∀ y, X86.Pilot.RVKc.tl3 (kpOf z ls 12) y =
      (X86.Pilot.RVKc.replaySumcheck z 3 6 y).bind (X86.Pilot.RVKc.skipScalars z 64) := fun y => by
    unfold X86.Pilot.RVKc.tl3
    rw [kslot]
    rfl
  rw [oL_bindF e1, oL_bindF e2, oL_bindF (F := X86.Pilot.RVKc.body (kpOf z ls 12) 12) (fun _ => rfl), oL_bindF e3,
    oL_bindF (F := X86.Pilot.RVKc.tl1 (kpOf z ls 12)) (fun _ => rfl),
    oL_bindF (F := X86.Pilot.RVKc.tl2 (kpOf z ls 12)) (fun _ => rfl), oL_bindF e4]
  funext x
  rw [show oL (X86.Pilot.RVKc.grindCheck z 0) x = some x from rfl, Option.bind_some]
  rfl

/-- **C6, `replay_keccak`**: `KecAgr` for a stream the model reads as `S`. -/
theorem kec_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) : KecAgr z S O := by
  intro ls x t hls h hg
  show Agr _ (oL (X86.Pilot.RVKc.replayKeccak z ls 12 ls) x) _
  unfold LeanVM.FvEntry.Replay.replayKeccak
  by_cases h4 : 4 ≤ ls
  · rw [kecX_eq z h4]
    have hs : (1 < keccakSegments) = True := eq_true (by decide)
    simp only [StateT.run_bind, require_run, beq_self_eq_true, show keccakPackBits = 4 from rfl, h4, decide_true,
      Bool.and_self, ↓reduceIte, ok_bind, hs, discard_run, bind_assoc, pure_bind,
      show keccakSegmentBits + keccakLaneBits = 6 by decide, show grindingBits 6 = 0 from gb_small _ (by decide),
      grindCheck_zero_run, keccakLayers_eq, qkeccakSlotBits_eq]
    have f2 : grindingBits (3 - 1 + if false = true then 1 else 0) = 0 := gb_small _ (by decide)
    obtain ⟨q1, hq1, r1, e1⟩ := agr_some_inv (skip_agr (S := S) (O := O) 6 h)
    have g1 : (X86.Model.Sponge.skip 6 x.1).ground = none := ground_skip _ _ (by decide)
    rw [hq1, ok_bind, show keccakDepth = 12 from rfl, show kBits = 64 from rfl]
    refine (ns_agr hz r1 g1).bind fun y2 q2 ⟨_, r2, g2, _⟩ => ?_
    refine (klayers_agr hz hls 12 y2 q2.2 r2 g2).bind fun y3 q3 ⟨r3, g3⟩ => ?_
    refine (rs_agr hz r3 g3 f2 _ []).bind fun y4 q4 ⟨r4, g4, _⟩ => ?_
    refine (ns_agr hz r4 g4).bind fun y5 q5 ⟨_, r5, g5, _⟩ => ?_
    refine (rs_agr hz r5 g5 f2 _ []).bind fun y6 q6 ⟨r6, g6, _⟩ => ?_
    refine (rs_agr hz r6 g6 f2 _ []).bind fun y7 q7 ⟨r7, g7, _⟩ => ?_
    exact (skS_agr hz 64 r7 g7).mono fun _ _ ⟨a, b, _⟩ => ⟨a, b⟩
  · have e : oL (X86.Pilot.RVKc.replayKeccak z ls 12 ls) x = none := by
      unfold oL X86.Pilot.RV2.lift X86.Pilot.RVKc.replayKeccak
      rw [ite_eq_left (by omega)]
      rfl
    rw [e]
    simp only [StateT.run_bind, require_run, show keccakPackBits = 4 from rfl, h4, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, error_bind]
    trivial

end X86Bridge.Pin

end
