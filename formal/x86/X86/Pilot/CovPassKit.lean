module

public import X86.Pilot.CovKit
public import X86.Pilot.CovArith

/-!
# `coverage::sorted_firsts`: what a walk of the passes keeps

`pb_frame`: a walk writing only the frame keeps `PB` (its ghosts 25 to 31 kept) and both blocks' words.
`pb_slot`: one writing the frame and the destination's slot keeps `PB`, the source's words and the destination's
words other than the slot's.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

omit [XHost] in
/-- `PB`'s fields over other ghosts and memory, the blocks and the claims given. -/
theorem pb_of {g' : Nat → BitVec 64} {d d' : MachineData} (hpb : PB m0 g d) (he : ∀ j, 25 ≤ j → j ≤ 31 → g' j = g j)
    (hk : Keep m0 d') (hs : HeapBlk m0 (g 25) (nOf m0 * 8) d') (ht : HeapBlk m0 (g 26) (nOf m0 * 8) d')
    (hc : ClKept m0 d') : PB m0 g' d' := by
  refine ⟨hk, ?_, ?_, hc, hpb.n2, hpb.nlt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he 25 (by decide) (by decide)]; exact hs
  · rw [he 26 (by decide) (by decide)]; exact ht
  · rw [he 27 (by decide) (by decide)]; exact hpb.e27
  · rw [he 28 (by decide) (by decide)]; exact hpb.e28
  · rw [he 29 (by decide) (by decide)]; exact hpb.e29
  · rw [he 30 (by decide) (by decide)]; exact hpb.e30
  · rw [he 31 (by decide) (by decide)]; exact hpb.e31

/-- **A walk writing the frame only** keeps `PB` and the blocks' words. -/
theorem pb_frame {A : Cut2H} (hA : At2H k m0 176 (allocO m0 176 120) A P g st) (hc : A.heap = hpP)
    (h0 : A.rs[0]? = some (17, 184)) (hh0 : isH A 0 = false) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hfit : fits A.toCut lim = true) (hl : ∀ q ∈ lim, q.1 = 0) (hpb : PB m0 g st.data) {g' : Nat → BitVec 64}
    (he : ∀ j, 25 ≤ j → j ≤ 31 → g' j = g j) :
    PB m0 g' st'.data ∧ ∀ (p : BitVec 64) (l : List Nat) (t : Nat), (p = g 25 ∨ p = g 26) → t ≤ nOf m0 →
      Words st.data p l t → Words st'.data p l t := by
  have hG := geo hA hc h0 hh0 (by have := hpb.n2; omega) hpb.nlt
  have hb0 : (A.regions g)[0]? = some (g 17, 184) := by rw [Cut.regions_get, h0]; rfl
  have hreg : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) →
      b = g 17 ∧ nr = 184 ∧ q.2.2 ≤ 184 := by
    intro q hq b nr hb
    have hf := List.all_eq_true.mp hfit q hq
    simp only [decide_eq_true_eq] at hf
    rw [hl q hq] at hb hf
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨rfl, rfl, ?_⟩
    rw [show sizeAt A.toCut 0 = 184 by unfold sizeAt; rw [h0]; rfl] at hf
    exact hf
  obtain ⟨hk, hs, hcl⟩ := pb_keep hA hm hlim hfit hG.nc (fun q hq b nr hb => by
    obtain ⟨rfl, rfl, -⟩ := hreg q hq b nr hb
    unfold Apart
    exact hG.fc) hpb.bs hpb.keep hpb.cl
  have hlv := hA.live_leaf (reg_memO m0 176 120) hm hlim hfit
  refine ⟨pb_of hpb he hk hs ⟨(hlv _).trans hpb.bd.lv, hpb.bd.nz, hpb.bd.born⟩ hcl, fun p l t hp ht hw => ?_⟩
  have hnw : p.toNat + 8 * t ≤ 2 ^ 64 := by
    rcases hp with rfl | rfl
    · have := hG.ns; omega
    · have := hG.nt; omega
  refine words_keep hA hm hlim hnw (fun q hq b nr hb s hs => ?_) hw
  obtain ⟨rfl, rfl, h2⟩ := hreg q hq b nr hb
  rcases hp with rfl | rfl
  · have := hG.fs; omega
  · have := hG.ft; omega

end

end

end X86.Pilot.CovPass
