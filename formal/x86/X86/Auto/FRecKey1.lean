module

public import X86.Auto.FRecTail1

/-!
# `fors_recover`: the key's `th`, the roots at the call

After the last tree the tail's 24 stores have put every root in its slot: the leaf's words (`slotWords`) and the roots
kept.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **At the key's call** (after tree 23): the views, the move, the kept cells and all 24 roots. -/
theorem keyInv {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st' : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cP (IP hs m) g st)
    (hm : Match (cP.envAt k g st.data) vP.S1 st'.data) (hc23 : (g 18).toNat = 23) :
    HintsV st'.data.dmem (own m) (ro m) (hF m) (hintsC hs m 24) ∧
      HintsMov m.dmem st'.data.dmem (hF m) hs (base, 0) (Fw m) (hintsC hs m 24) ∧ Kp m st'.data.dmem ∧
      (∀ j < 24, dgAt st'.data.dmem (rootA m + BitVec.ofNat 64 (16 * j)) = rootF m j) := by
  obtain ⟨hz, hV, hM, hr, h14, hK, hroot⟩ := id hA.p
  have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
  obtain ⟨hV', hM', ho, hro⟩ := viewsFr hpre hV hM hfr (hm.kept hA.wf)
  rw [hc23] at hV hM hV' hM'
  have hra : g 17 + BitVec.ofNat 64 128 = rootA m := rootA_eq hA.fixed.base (rfl : rspOf (E0 hs m) = rspOf m)
  refine ⟨hV', hM', Kp.step hK (fun i c hc hi => ho i c hc (by omega)) hro, ?_⟩
  intro j hj
  have e1 : rootA m + BitVec.ofNat 64 (16 * j) = g 17 + BitVec.ofNat 64 (128 + 16 * j) := by
    rw [← hra, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e2 : g 17 + BitVec.ofNat 64 (128 + 16 * j) + BitVec.ofNat 64 8 = g 17 + BitVec.ofNat 64 (136 + 16 * j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 + 16 * j + 8 = 136 + 16 * j by omega]
  obtain ⟨w1, w2⟩ := slotWords hA hm hj (slotP_1 hj)
  rw [e1]
  unfold dgAt
  rw [e2, w1, w2]
  by_cases hjc : j = (g 18).toNat
  · have hgj : g 18 = BitVec.ofNat 64 j := by rw [hjc]; simp
    simp only [hgj, ↓reduceIte]
    rw [hjc, hc23]
    have := hroot
    rw [hc23] at this
    exact this
  · have hgj : g 18 ≠ BitVec.ofNat 64 j := fun h => hjc (by
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      have := (g 18).isLt
      omega)
    simp only [hgj, ↓reduceIte]
    have := hr j (by omega)
    rw [e1] at this
    unfold dgAt at this
    rw [e2] at this
    exact this

end

end

end X86.Auto.FRec
