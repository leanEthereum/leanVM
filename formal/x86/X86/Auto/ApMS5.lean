module

public import X86.Auto.ApMS4
public meta import X86.Auto.ApMS4
public meta import X86.Sym

/-!
# `apply_map`: the end of turn 0's coefficient
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- A word of the frame at a cut, as the memory. -/
theorem ldF (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 280 [] A P g st) (hr : A.rs[0]? = some (17, 288)) {o : Nat} (ho : o + 8 ≤ 288) :
    (Sym.load 0 o 8).eval (A.envAt k g st.data) = word st.data.dmem (W m + BitVec.ofNat 64 o) := by
  have hb : (A.regions g)[0]? = some (g 17, 288) := by rw [Cut.regions_get, hr]; rfl
  have hmap : Mapped st.data.dmem (g 17) 288 := by
    rw [At2H.frameBase hA]
    exact (hpre.sep.kept hA.kept).map (W m, 288) (by simp [ownC])
  rw [ev_load hb hmap ho, At2H.frameBase hA]
  rfl

/-- The next coefficient of turn 0: no wrap, the index plus one. -/
theorem nxt (hpre : PreV m) {g18 g21 : BitVec 64} (h18 : g18 = chA m)
    (h1 : g21.toNat = (chA m).toNat + 16 * (8 + ((g21.toNat - (chA m).toNat) / 16 - 8)))
    (h2 : (g21.toNat - (chA m).toNat) / 16 - 8 < 8)
    (hne : ¬(16 + g21.toNat) % 18446744073709551616 = (g18.toNat + 256) % 18446744073709551616) :
    (16#64 + g21).toNat = 16 + g21.toNat ∧ ((16#64 + g21).toNat - (chA m).toNat) / 16 - 8 =
      (g21.toNat - (chA m).toNat) / 16 - 8 + 1 ∧ (g21.toNat - (chA m).toNat) / 16 - 8 + 1 < 8 := by
  have hnw := chNw hpre
  subst h18
  have e : (16#64 + g21).toNat = 16 + g21.toNat := by
    rw [BitVec.toNat_add]
    have : (16#64).toNat = 16 := rfl
    omega
  exact ⟨e, by rw [e]; omega, by omega⟩

omit [XHostV] [AllocModel] in
/-- The element goal of an edge into `c2`: the new pointer inside the heap range. -/
theorem elC2 {G : Nat → BitVec 64} {x : BitVec 64 × Nat} {H : List (BitVec 64 × Nat)} (hH : H[0]? = some x)
    (hw : Within (G 21) 16 x.1 x.2) : ∀ q ∈ c2.hregs, ∀ (b : BitVec 64) (n : Nat),
      (c2.regions G)[q.fst]? = some (b, n) → ∃ x, H[q.snd]? = some x ∧ Within b n x.fst x.snd := by
  intro q hq b n hb
  rw [show c2.hregs = [(1, 0)] from rfl, List.mem_singleton] at hq
  subst hq
  refine ⟨x, hH, ?_⟩
  have e : (c2.regions G)[1]? = some (G 21, 16) := rfl
  rw [e] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  exact hw

/-- Turn 0's last coefficient: the index is 7. -/
theorem end7 (hpre : PreV m) {g18 g21 : BitVec 64} (h18 : g18 = chA m)
    (h1 : g21.toNat = (chA m).toNat + 16 * (8 + ((g21.toNat - (chA m).toNat) / 16 - 8)))
    (h2 : (g21.toNat - (chA m).toNat) / 16 - 8 < 8)
    (heq : (16 + g21.toNat) % 18446744073709551616 = (g18.toNat + 256) % 18446744073709551616) :
    (g21.toNat - (chA m).toNat) / 16 - 8 = 7 := by
  have hnw := chNw hpre
  subst h18
  omega

omit [XHostV] [AllocModel] in
theorem xor_apply (a b : BitVec 64) : BinOp.xor.apply Width.W64 a b = a ^^^ b := by
  simp [BinOp.apply, low_W64, ext_W64]

theorem s5 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 280 [] c5 (fun g' d => IM 0 m g' d ∧ IZ m g' d) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m 280 [] c6 (IB m) g' st') ∨
      ∃ g', At2H k m 280 [] c2 (IH 0 m) g' st' ∧ jN m 0 g' = jN m 0 g + 1) st := by
  obtain ⟨⟨⟨hK, hW, h21, hj, hacc, hbase⟩, hprod⟩, hz0, hz1⟩ := id hA.p
  have hnw := chNw hpre
  have h1 := h21
  have h2 := hj
  unfold jN oT at h1 h2
  simp only [↓reduceIte] at h1 h2
  refine At2H.walkA hp hA rfl (halF hpre) w5 (by constructor <;> walk_ret) ?_
  auto_leaves cut (
    cut_to [c6 => (
        auto_to hA c6 (IB m) [IB, IA, Keep] with k2 pre (
          have hW' : Wr m st'.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel)))
        have e7 : jN m 0 g = 7 := by
          conds hc []
          exact end7 hpre hK.1 h1 h2 hc
        have a7 : (g 22, g 23) = (stg m 8 1 (vP m) 7).1 := by
          have := hacc
          rw [e7] at this
          exact this
        have b7 : (g 24, g 25) = (stg m 8 1 (vP m) 7).2 := by
          have := hbase
          rw [e7] at this
          exact this
        have p7 : (g 40, g 41) = mulP (chP m (8 + 7)).1 (chP m (8 + 7)).2 (g 24) (g 25) := by
          have := hprod
          rw [e7] at this
          exact this
        exact accS m 8 1 (vP m) 7 (g 24) (g 25) a7 b7 p7),
      c2 => (
        auto_toH hA c2 (IH 0 m) [IH, Keep, jN, oT, SG, stg] with k0 pre (
          have hW' : Wr m st'.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel))
          conds hc []
          obtain ⟨ea, ej, hlt⟩ := nxt hpre hK.1 h1 h2 hc
          have ej' : (16 + (g 21).toNat - (chA m).toNat) / 16 - 8 = jN m 0 g + 1 := by rw [← ea]; exact ej)
        · rw [xor_apply, xor_apply, ea, ej']
          exact accS m 8 1 (vP m) (jN m 0 g) (g 24) (g 25) hacc hbase hprod
        · rw [ldF hpre hA rfl (by decide), ldF hpre hA rfl (by decide), ea, ej']
          show _ = (stg m 8 1 (vP m) (jN m 0 g + 1)).snd
          rw [baseS m 8 1 (vP m) (jN m 0 g) hbase]
          exact Prod.ext hz0 hz1
        · conds hc []
          obtain ⟨ea, ej, hlt⟩ := nxt hpre hK.1 h1 h2 hc
          exact elC2 (x := (g 18, 256)) rfl (by
            show Within (16#64 + g 21) 16 (g 18) 256
            unfold Within
            rw [hK.1, ea]
            omega))])

end

end

end X86.Auto.ApM
