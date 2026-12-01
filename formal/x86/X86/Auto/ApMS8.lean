module

public import X86.Auto.ApMS7
public meta import X86.Auto.ApMS7
public meta import X86.Sym

/-!
# `apply_map`: turn 1's squaring loop
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem s8 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 280 [] c8 (fun g' d => IM 1 m g' d ∧ FlagOK g') g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 280 [] c9 (fun g' d => IQ m g' d ∧ g' 21 = g 21) g' st') st := by
  obtain ⟨⟨⟨hK, hW, h21, hj, hacc, hbase⟩, hprod⟩, hfl⟩ := id hA.p
  refine At2H.walkA hp hA rfl (halF hpre) w8 (by walk_ret) ?_
  auto_leaves cut (
    auto_toH hA c9 (fun g' d => IQ m g' d ∧ g' 21 = g 21) [] with k5 pre (
      have hW' : Wr m st'.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel)))
    · generalize hG : edgeG k5 c8 c9 w8.S0 (c8.envAt k g st.data) = G
      have e18 : G 18 = g 18 := by rw [← hG]; rfl
      have e19 : G 19 = g 19 := by rw [← hG]; rfl
      have e20 : G 20 = g 20 := by rw [← hG]; rfl
      have e21 : G 21 = g 21 := by rw [← hG]; rfl
      have e22 : G 22 = g 22 := by rw [← hG]; rfl
      have e23 : G 23 = g 23 := by rw [← hG]; rfl
      have e24 : G 24 = g 24 := by rw [← hG]; rfl
      have e25 : G 25 = g 25 := by rw [← hG]; rfl
      have e32 : G 32 = g 32 := by rw [← hG]; rfl
      have e40 : G 40 = g 40 := by rw [← hG]; rfl
      have e41 : G 41 = g 41 := by rw [← hG]; rfl
      have e30 : G 30 = 0#64 := by rw [← hG]; rfl
      have hj1 : jN m 1 G = jN m 1 g := by unfold jN; rw [e21]
      have hb : g 24 = (SG m 1 (jN m 1 g)).2.1 ∧ g 25 = (SG m 1 (jN m 1 g)).2.2 :=
        ⟨congrArg Prod.fst hbase, congrArg Prod.snd hbase⟩
      have hs : (SG m 1 (jN m 1 g)).2 = (g 24, g 25) := hbase.symm
      refine ⟨⟨by rw [e18]; exact hK.1, by rw [e19]; exact hK.2.1, by rw [e20]; exact hK.2.2⟩, hW', ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [e21, hj1]; exact h21
      · rw [hj1]; exact hj
      · rw [hj1, e22, e23]; exact hacc
      · rw [hj1, hs, e40, e41]; rw [hprod]
      · rw [e30]; decide
      · rw [e30, hj1, hs, e24, e25]; rfl
      · unfold FlagOK; rw [e32]; exact hfl
    · exact fun q hq => nomatch hq)

end

end

end X86.Auto.ApM
