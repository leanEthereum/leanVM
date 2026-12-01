module

public import X86.Auto.ApMEntry
public import X86.Auto.ApMWalks
public meta import X86.Auto.ApMEntry
public meta import X86.Sym

/-!
# `apply_map`: the entry step and turn 0's start
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem entry (hp : Placed code k) (hpre : PreV m) :
    Eventually stepX (fun st => ∃ g, At2H k m 280 [] c1 (IA m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := entryA (k := k) hpre
  refine At2H.walkA hp hE rfl (halF hpre) wE (by walk_ret) ?_
  auto_leaves cut (
    auto_to hE c1 (IA m) [IA, Keep] with named pre (
      have hW : Wr m st'.data.dmem := Wr.step (fun a _ => rfl) (At2H.leafFr hE rfl hm (by decide +kernel))))

/-- The challenges do not wrap. -/
theorem chNw (hpre : PreV m) : (chA m).toNat + 256 ≤ 2 ^ 64 := hpre.sep.nw (chA m, 256) (by simp [ownC, roC])

/-- Turn 0's first coefficient is at `ch + 128`. -/
theorem e128 (hpre : PreV m) : (chA m + 128#64).toNat = (chA m).toNat + 128 ∧
    ((chA m + 128#64).toNat - (chA m).toNat) / 16 - 8 = 0 := by
  have h := chNw hpre
  have e : (chA m + 128#64).toNat = (chA m).toNat + 128 := by
    rw [show (128#64) = BitVec.ofNat 64 128 from rfl, toNat_add_ofNat _ _ (by omega)]
  exact ⟨e, by rw [e]; omega⟩

/-- Turn 0's start. -/
theorem s1 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 280 [] c1 (IA m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 280 [] c2 (IH 0 m) g' st') st := by
  obtain ⟨hK, hW⟩ := id hA.p
  have hnz := hpre.nz
  have hnw := chNw hpre
  have ej : ((g 18 + 128#64).toNat - (chA m).toNat) / 16 - 8 = 0 := by rw [hK.1]; exact (e128 hpre).2
  have ej' : (g 18 + 128#64).toNat = (chA m).toNat + 128 := by rw [hK.1]; exact (e128 hpre).1
  have ej2 : ((chA m).toNat + 128 - (chA m).toNat) / 16 - 8 = 0 := by omega
  refine At2H.walkA hp hA rfl (halF hpre) w1 (by walk_ret) ?_
  auto_leaves ret (auto_no [Keep]) cut (
    auto_toH hA c2 (IH 0 m) [IH, Keep, jN, oT, SG, stg, ej, ej', ej2] with k0 pre (
      have hW' : Wr m st'.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel)))
    · exact Prod.ext hK.2.1 hK.2.2
    · intro q hq b n hb
      rw [show c2.hregs = [(1, 0)] from rfl, List.mem_singleton] at hq
      subst hq
      refine ⟨(g 18, 256), rfl, ?_⟩
      generalize hG : edgeG k0 c1 c2 w1.S1 (c1.envAt k g st.data) = G at hb
      have e : (c2.regions G)[1]? = some (G 21, 16) := rfl
      rw [e] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h21 : G 21 = g 18 + 128#64 := by rw [← hG]; rfl
      rw [h21]
      unfold Within
      rw [hK.1] at ej' ⊢
      dsimp only
      omega)

end

end

end X86.Auto.ApM
