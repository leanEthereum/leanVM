module

public import X86.Auto.ApMS5
public import X86.Auto.ApMSq
public meta import X86.Auto.ApMS5
public meta import X86.Sym

/-!
# `apply_map`: turn 1's start
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- The element goal of an edge into `c7`: the new pointer inside the heap range. -/
theorem elC7 {G : Nat → BitVec 64} {x : BitVec 64 × Nat} {H : List (BitVec 64 × Nat)} (hH : H[0]? = some x)
    (hw : Within (G 21) 16 x.1 x.2) : ∀ q ∈ c7.hregs, ∀ (b : BitVec 64) (n : Nat),
      (c7.regions G)[q.fst]? = some (b, n) → ∃ x, H[q.snd]? = some x ∧ Within b n x.fst x.snd := by
  intro q hq b n hb
  rw [show c7.hregs = [(1, 0)] from rfl, List.mem_singleton] at hq
  subst hq
  refine ⟨x, hH, ?_⟩
  have e : (c7.regions G)[1]? = some (G 21, 16) := rfl
  rw [e] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  exact hw

theorem s6 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 280 [] c6 (IB m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 280 [] c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') g' st') st := by
  obtain ⟨⟨hK, hW⟩, hmid⟩ := id hA.p
  have hnz := hpre.nz
  have hnw := chNw hpre
  have ej : ((g 18).toNat - (chA m).toNat) / 16 - 0 = 0 := by rw [hK.1]; omega
  refine At2H.walkA hp hA rfl (halF hpre) w6 (by walk_ret) ?_
  auto_leaves ret (auto_no [Keep]) cut (
    auto_toH hA c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') [IH, Keep, jN, oT1, sqT1, bT1, SG, stg, FlagOK, ej]
      with k0 pre (
      have hW' : Wr m st'.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel)))
    · exact merge1 _
    · exact elC7 (x := (g 18, 256)) rfl (by
        show Within (g 18) 16 (g 18) 256
        unfold Within
        omega))

end

end

end X86.Auto.ApM
