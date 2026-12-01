module

public import X86.Pilot.LiftSteps1d

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a vector turn's `reduce` and add-in

Back from `mul_unreduced`, `Acc8::reduce` to frame 352 (`v2Step`: `wV2`, `reduce`'s contract through
`CallFrame.step`); back from it, `out`'s chunk the copy XOR the products, then the next turn, or past the last the
next pattern or the rings (`v3Step`: `wV3 k`, one walk of a decided family by `walk_cases`). This ends the patterns:
`AtR0` (directive 158) is where the rings start.
-/

namespace X86.Pilot.LiftSteps1e

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1d

@[expose] public section

theorem lw_turn : ∀ t < 8, lwOk [(0, 736 + 128 * t, 864 + 128 * t)] = true := by decide

theorem av_turn : ∀ t < 8, avOk [(0, 736 + 128 * t, 864 + 128 * t)] 0 736 = true := by decide

/-- A frame word a walk writing one range `[a, b)` misses. -/
theorem walk_one [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {a b : Nat} (hw : writesWithin S [(0, a, b)] = true)
    (hR : R[0]? = some (G m, 2816)) (hab : a ≤ b) (hb : b ≤ 2816) {o : Nat} (ho : o + 8 ≤ a ∨ b ≤ o)
    (ho' : o + 8 ≤ 2816) : fwd m st'.data.dmem o = fwd m d.dmem o := by
  rcases ho with ho | ho
  · exact walk_avoid hm hwf hw hR (lo := 0) (hi := a) (by simp [avOk]) (Nat.zero_le _) ho (by omega)
  · exact walk_avoid hm hwf hw hR (lo := b) (hi := 2816) (by simp [avOk]) ho ho' (Nat.le_refl _)

section
variable [XHostV]

/-- `reduce`'s precondition: the accumulator at 1760, the result at 352. -/
theorem redPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {h : Nat}
    (hh : h ≤ eOf m) (hf : SameOutside m.dmem d.dmem (Fr m h))
    (ha : AccReduce.accOf d = G m + BitVec.ofNat 64 1760) (ho : AccReduce.outOf d = G m + BitVec.ofNat 64 352)
    (hsp : rspOf d = G m + BitVec.ofNat 64 24) : AccReduce.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := sep hpre
  have eA := g_add hpre (o := 1760) (by decide)
  have eO := g_add hpre (o := 352) (by decide)
  have eK := g_add hpre (o := 24) (by decide)
  have kG := hs.kG
  have t0 := (fxG hpre).2
  unfold Apart at kG
  unfold NoWrap at t0
  have w0 := keepIn hpre hh hf (fxG hpre).2 hs.kG.symm hs.oG.symm (o := 0) (by decide)
  have w8 := keepIn hpre hh hf (fxG hpre).2 hs.kG.symm hs.oG.symm (o := 8) (by decide)
  rw [BitVec.add_zero] at w0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (fxG hpre).1.of_kept hk, (fxG hpre).2, w0.trans hpre.t0, w8.trans hpre.t1, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact (mapG hpre hk (by decide)).1
  · rw [ha]; exact (mapG hpre hk (by decide)).2
  · rw [ho]; exact (mapG hpre hk (by decide)).1
  · rw [ho]; exact (mapG hpre hk (by decide)).2
  · rw [hsp]; exact (mapG hpre hk (by decide)).1
  · rw [hsp]; exact (mapG hpre hk (by decide)).2
  · rw [ha, eA]; omega
  · rw [ho, eO]; omega
  · rw [ha, ho]; unfold Apart; rw [eA, eO]; omega
  · rw [ha, hsp]; unfold Apart; rw [eA, eK]; omega
  · rw [ha]; unfold Apart; rw [eA]; omega
  · rw [ho, hsp]; unfold Apart; rw [eO, eK]; omega
  · rw [ho]; unfold Apart; rw [eO]; omega
  · rw [hsp]; unfold Apart; rw [eK]; omega

/-- `out` after turn `t`'s add-in: chunk `t` written with the pattern's terms, the rest kept. -/
theorem out_turn {m : MachineData} {h p t : Nat} {d d' : DataMem} (hO : OutW m d (outV8 m h p t))
    (hw : ∀ i < 16, fwd m d' (736 + 128 * t + 8 * i) = patAcc m h (p + 1) (8 * t + i / 2) (i % 2))
    (hk : ∀ o, (o + 8 ≤ 736 + 128 * t ∨ 864 + 128 * t ≤ o) → o + 8 ≤ 2816 → fwd m d' o = fwd m d o)
    (ht : t < 8) : OutW m d' (outV8 m h p (t + 1)) := by
  intro x hx w hw'
  by_cases hx1 : x < 8 * t
  · rw [hk _ (.inl (by omega)) (by omega), hO x hx w hw']
    unfold outV8
    simp only [hx1, show x < 8 * (t + 1) by omega, ↓reduceIte]
  · by_cases hx2 : x < 8 * (t + 1)
    · rw [show 736 + 16 * x + 8 * w = 736 + 128 * t + 8 * (2 * (x - 8 * t) + w) by omega, hw _ (by omega),
        show 8 * t + (2 * (x - 8 * t) + w) / 2 = x by omega, show (2 * (x - 8 * t) + w) % 2 = w by omega]
      unfold outV8
      simp only [hx2, ↓reduceIte]
    · rw [hk _ (.inr (by omega)) (by omega), hO x hx w hw']
      unfold outV8
      simp only [hx1, hx2, ↓reduceIte]

end

end

end X86.Pilot.LiftSteps1e
