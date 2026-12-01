module

public import X86.Pilot.LiftSteps1b
public import X86.Pilot.LiftWalksV

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a vector turn's calls

Vector turn `k` of pattern `p` with `g != 0`: from its head `out`'s chunk copied, `pi`'s chunk and four splats of `g`
staged, `mul_unreduced` (`vStep`: `wV k`, one walk of a decided family by `walk_cases`, its contract through
`CallFrame.step`); back from it, `Acc8::reduce` of the accumulator (`v2Step`: `wV2`).
-/

namespace X86.Pilot.LiftSteps1d

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b

@[expose] public section

theorem cpO_range : ∀ w < 16, 192 ≤ cpO w ∧ cpO w + 8 ≤ 352 := by decide

section
variable [XHostV]

/-- A frame word kept by a callee writing frame bytes `[a, a + n)`. -/
theorem fwd_call {m : MachineData} (hpre : Pre m) {d d' : DataMem} {a n : Nat}
    (hf : SameOutside d d' (InRange (G m + BitVec.ofNat 64 a) n)) (hb : a + n ≤ 2816) {o : Nat}
    (ho : o + 8 ≤ a ∨ a + n ≤ o) (ho' : o + 8 ≤ 2816) : fwd m d' o = fwd m d o := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ea := g_add hpre (o := a) (by omega)
  have eo := g_add hpre (o := o) (by omega)
  unfold fwd
  exact keepW hf (by rw [eo]; omega) fun p hp => by
    rw [inRange_iff (by rw [ea]; omega), ea] at hp
    rw [eo]
    omega

/-- A callee's frame bytes `[a, a + n)` from 144 up lie in `LW`. -/
theorem call_lw {m : MachineData} (hpre : Pre m) {a n : Nat} (ha : 144 ≤ a) (hb : a + n ≤ 2816) {p : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 a) n p) : LW m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ea := g_add hpre (o := a) (by omega)
  rw [inRange_iff (by rw [ea]; omega), ea] at h
  unfold LW
  omega

/-- `mul_unreduced`'s precondition: `pi`'s chunk at 480, the splats at 608, the accumulator at 1760. -/
theorem mulPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hs : MulUnreduced.selfOf d = G m + BitVec.ofNat 64 480) (hr : MulUnreduced.rhsOf d = G m + BitVec.ofNat 64 608)
    (ho : MulUnreduced.outOf d = G m + BitVec.ofNat 64 1760) (hsp : rspOf d = G m + BitVec.ofNat 64 24) :
    MulUnreduced.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have eS := g_add hpre (o := 480) (by decide)
  have eR := g_add hpre (o := 608) (by decide)
  have eO := g_add hpre (o := 1760) (by decide)
  have eK := g_add hpre (o := 24) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact (mapG hpre hk (by decide)).1
  · rw [hs]; exact (mapG hpre hk (by decide)).2
  · rw [hr]; exact (mapG hpre hk (by decide)).1
  · rw [hr]; exact (mapG hpre hk (by decide)).2
  · rw [ho]; exact (mapG hpre hk (by decide)).1
  · rw [ho]; exact (mapG hpre hk (by decide)).2
  · rw [hsp]; exact (mapG hpre hk (by decide)).1
  · rw [hsp]; exact (mapG hpre hk (by decide)).2
  · rw [hs, eS]; omega
  · rw [hr, eR]; omega
  · rw [ho, eO]; omega
  · rw [hs, hr]; unfold Apart; rw [eS, eR]; omega
  · rw [hs, ho]; unfold Apart; rw [eS, eO]; omega
  · rw [hs, hsp]; unfold Apart; rw [eS, eK]; omega
  · rw [hr, ho]; unfold Apart; rw [eR, eO]; omega
  · rw [hr, hsp]; unfold Apart; rw [eR, eK]; omega
  · rw [ho, hsp]; unfold Apart; rw [eO, eK]; omega

end

end

end X86.Pilot.LiftSteps1d
