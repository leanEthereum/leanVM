module

public import X86.Pilot.FmAddTurnKit

/-!
# `leaf::Formula::add`: the recursive call's precondition

`pre_elem`: at the call on `Sum`'s element `j` (its `Coord` at RDI, the header, the constant and `public` the
caller's, RSP 208 below the caller's return address), the callee's `Pre`, at a smaller depth: the element decoded in
the bytes the callee only reads (`ro_trans`), the stack inside the caller's, the vector as `Mid` leaves it.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] in
theorem ro_out {m : MachineData} {a : BitVec 64} (h : Ro m a) : ¬(Wr m a ∨ m.dmem.get? a = none) :=
  fun h' => h'.elim h.2.1 fun h0 => by have := h.1; rw [h0] at this; exact absurd this (by decide)

/-- **The callee's precondition** at `Sum`'s element `j`. -/
theorem pre_elem {m m1 : MachineData} (hpre : Pre m) {q : BitVec 64} {cs : List Coord} {j : Nat}
    (hsa : SumAt m q cs) (hj : j < cs.length) {n : Nat} {ts : List (Tm × V)} {kv : V} (hM : Mid m m1.dmem n ts kv)
    (hn : cnt cs[j] ≤ n) (hdi : cP m1 = q + BitVec.ofNat 64 (32 * j)) (hpub : pubOf m1 = pubOf m)
    (hv : vOf m1 = vOf m) (hk : kP m1 = kP m) (hsp : rspOf m1 = B m + BitVec.ofNat 64 8) (hdf : m1.df = false) :
    Pre m1 ∧ dOf m1 < dOf m ∧ cOf m1 = cs[j] ∧ Sub m m1 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hal := hpre.al
  have hnw := hsa.nw
  unfold NoWrap at hnw
  have hlt := hsa.lt
  have hel : ∀ i < 32, Rt m (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 i) := fun i hi => by
    rw [← add_ofNat_add]; exact hsa.ro _ (by omega)
  have h1 : CoordAt m1.dmem (Rt m) (cP m1) cs[j] := by
    rw [hdi]
    exact (hsa.els j hj).congr hM.fr (fun a ha _ => ro_out ha.1) fun i hi => ro_out (hel i hi).1
  have hc := cOf_of h1
  have hdep : dOf m1 < dOf m := by
    unfold dOf; rw [hc, hsa.c]; exact Coord.depth_lt cs j hj
  have hs : Sub m m1 := ⟨hv, hk, hsp, by unfold nK; omega⟩
  obtain ⟨s1, s2, s3⟩ := sub_geo hpre hs
  have hrt : ∀ a, Rt m a → Rt m1 a := fun a ha => ⟨ro_trans hpre hs hM ha.1, ha.2⟩
  have hro : ∀ a, Ro m a → Ro m1 a := fun a ha => ro_trans hpre hs hM ha
  have hwN := hpre.stk.wNw
  have hwG := hpre.stk.wG
  have hvW := hpre.vW
  have hkW := hpre.kW
  unfold NoWrap at hwN
  unfold Apart at hwG hvW hkW
  have hsp1 : (rspOf m1).toNat = (B m).toNat + 8 := by rw [hsp, s3]
  have hwm : Mapped m.dmem (W (nK m1) m1) (stack + nK m1 + 8) :=
    (part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by omega) (by omega)).1
  have hpu := hpre.pub
  rw [hsa.c] at hpu
  refine ⟨{ stk := ⟨by omega, mapped_mid hpre hM.ko hwm (by unfold NoWrap; omega) fun h0 => by
              have := hpre.bW h0; unfold Apart at this ⊢; omega,
            by unfold NoWrap; omega, by unfold Apart; omega, hdf⟩
            al := by rw [hsp1]; omega
            dec := by rw [hc]; exact h1.mono hrt
            top := fun i hi => by rw [hdi]; exact hrt _ (hel i hi)
            pNw := by rw [hdi]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
            pub := by
              rw [hc, hpub]
              cases hpu with
              | sum h => exact h j hj
            vM := by rw [hv]; exact hdr_mapped hpre hM
            vN := by rw [hv]; exact hpre.vN
            vG := by rw [hv]; exact hpre.vG
            vW := by rw [hv]; unfold Apart; omega
            kM := by rw [hk]; exact mapped_mid hpre hM.ko hpre.kM hpre.kN hpre.bk
            kN := by rw [hk]; exact hpre.kN
            kG := by rw [hk]; exact hpre.kG
            kW := by rw [hk]; unfold Apart; omega
            vk := by rw [hv, hk]; exact hpre.vk
            vec := by rw [hv]; exact hM.vec
            kinds := by unfold ptrM lenM; rw [hv]; exact hM.kinds
            bW := fun h0 => by
              unfold capM at h0
              unfold ptrM capM
              rw [hv] at h0 ⊢
              have := hM.bW h0
              unfold Apart at this ⊢
              omega
            bk := fun h0 => by
              unfold capM at h0
              unfold ptrM capM
              rw [hv] at h0 ⊢
              rw [hk]
              exact hM.bk h0
            fit := by unfold lenM; rw [hv, hc]; have := hM.fit; omega
            jR := fun i hi => hro _ (hpre.jR i hi)
            jNw := hpre.jNw
            jw := fun t ht => by
              rw [← hpre.jw t ht]
              exact hM.fr.word fun i hi => by
                rw [← add_ofNat_add]; exact ro_out (hpre.jR _ (by omega))
            lR := fun i hi => hro _ (hpre.lR i hi)
            lNw := hpre.lNw
            hR := fun i hi => hro _ (hpre.hR i hi)
            hNw := hpre.hNw
            mR := fun i hi => hro _ (hpre.mR i hi)
            mAt := hpre.mAt.of_sameOutside hM.fr fun i hi => ro_out (hpre.mR i (by
              have : GPow.mBytes.length = 8 := rfl
              omega))
            mNw := hpre.mNw
            lh := hpre.lh }, hdep, hc, hs⟩

end

end X86.Pilot.FmAdd
