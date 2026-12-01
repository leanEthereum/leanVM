module

public import X86.Auto.DedupByP1b
public meta import X86.Auto.DedupByWalks
public meta import X86.Sym

/-!
# `dedup_by_key`: the second phase's head

`carve5`: `v[R]` (8 bytes) and the pair `v[w - 1], v[w]` (16) carved at once (`.carve2`), apart since `w < R`.
`step5`: both items checked against the claims' count (the traps refuted), their claims placed as the byte loop's
elements, apart since the last kept is an original index below `R`.
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- **`v[R]` and the pair `v[w - 1], v[w]` carved.** -/
theorem carve5 (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 24 [] c4 (Inv4 m) g st) :
    ∃ g', At2H k m 24 [] c5 (Inv5 m) g' st ∧ iR g' = iR g := by
  obtain ⟨hK, hC, hWR, hRl⟩ := id hA.p
  have hw1 := hC.w1
  have hx1 : (at8 (.var 29)).eval (c4.envAt k g st.data) = vp m + BitVec.ofNat 64 (8 * iR g) := by
    simp only [at8, ev_bin, ev_var, ev_lit, vars_envAt, BinOp.apply, low_W64, ext_W64]
    rw [hK.2.2.2, rec_addr]
  have hx2 : (at8m (.var 30)).eval (c4.envAt k g st.data) = vp m + BitVec.ofNat 64 (8 * (iW g - 1)) := by
    simp only [at8m, at8, ev_bin, ev_var, ev_lit, vars_envAt, BinOp.apply, low_W64, ext_W64]
    have hw1' : 1 ≤ (g 30).toNat := hw1
    rw [hK.2.2.2, rec_addr, show 8 * (g 30).toNat = 8 * (iW g - 1) + 8 by unfold iW; omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have e1 := (At2H.g'_eq (A := c4) (B := c5) (σ0 := [(31, at8 (.var 29)), (32, at8m (.var 30))])
    (S := c4.toCut2.S) (env := c4.envAt k g st.data) (j := 31) (v := at8 (.var 29)) (by decide +kernel)).trans hx1
  have e2 := (At2H.g'_eq (A := c4) (B := c5) (σ0 := [(31, at8 (.var 29)), (32, at8m (.var 30))])
    (S := c4.toCut2.S) (env := c4.envAt k g st.data) (j := 32) (v := at8m (.var 30)) (by decide +kernel)).trans hx2
  have w1 := recs_wi (nwL hpre) (i := iR g) (c := 1) (by omega) (by omega) (by omega)
  have w2 := recs_wi (nwL hpre) (i := iW g - 1) (c := 2) (by omega) (by omega) (by omega)
  have ap := recs_apart (nwL hpre) (i := iR g) (j := iW g - 1) (a := 1) (b := 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨_, At2H.carve2S hA 31 32 8 16 0 (at8 (.var 29)) (at8m (.var 30)) ok45 (y := (vp m, 8 * vlen m))
    (by rw [H_heap hpre rfl hK]; rfl) (by rw [e1]; exact w1) (by rw [e2]; exact w2) (by rw [e1, e2]; exact ap)
    (by auto_vc [Inv5, Inv4, Keep, iR, iW, hx1, hx2]), by auto_vc [iR]⟩

/-- **Both items checked, their claims placed** as the byte loop's elements. -/
theorem step5 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c5 (Inv5 m) g st) :
    Eventually (stepX) (fun st' => ∃ g', At2H k m 24 [] c6 (Inv6 m) g' st' ∧ iR g' = iR g) st := by
  obtain ⟨⟨hK, hC, hWR, hRl⟩, h31, h32⟩ := id hA.p
  have hw1 := hC.w1
  have hM2 : Mapped st.data.dmem (g 31) 8 := hA.wf.mapped 2 _ _ rfl
  have hM3 : Mapped st.data.dmem (g 32) 16 := hA.wf.mapped 3 _ _ rfl
  have l2 : (Sym.load 2 0 8).eval (c5.envAt k g st.data) = cur m m (iR g) := by
    rw [ev_load (b := g 31) rfl hM2 (by decide), h31, BitVec.add_zero]
    exact hC.tl _ (Nat.le_refl _) hRl
  have l3 : (Sym.load 3 0 8).eval (c5.envAt k g st.data) = cur m st.data (iW g - 1) := by
    rw [ev_load (b := g 32) rfl hM3 (by decide), h32, BitVec.add_zero]
    rfl
  obtain ⟨q, hq, eq⟩ := hC.lq
  have ha : (cur m m (iR g)).toNat < nOf m := by rw [← idx_eq]; exact hpre.lt _ hRl
  have hb : (cur m st.data (iW g - 1)).toNat < nOf m := by rw [eq, ← idx_eq]; exact hpre.lt _ (by omega)
  have hne : (cur m m (iR g)).toNat ≠ (cur m st.data (iW g - 1)).toNat := by
    have := idx_ne hpre hRl (j := q) (by omega) (by omega)
    rwa [idx_eq, idx_eq, ← eq] at this
  refine hA.walk hp w5 (by walk_ret) ?_
  auto_leaves
    cut (auto_toH2 hA c6 (Inv6 m) [Inv6, Inv4, Keep, iR, iW, l2, l3]
           pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel))
         · exact hC.frame hpre hs
         · exact cl_eq hK _
         · rw [cur_fr hpre hs (j := (g 30).toNat - 1) (by omega)]; exact cl_eq hK _
         case el =>
           exact place2 hpre rfl rfl rfl (by rw [H_heap hpre rfl hK]; rfl) (by auto_vc [cl_eq hK, l2])
             (by auto_vc [cl_eq hK, l3]) ha hb
         case ap => exact apart2 hpre rfl rfl rfl (by auto_vc [cl_eq hK, l2]) (by auto_vc [cl_eq hK, l3]) ha hb hne)
    trap (auto_no [l2, l3]
          all_goals (simp only [l2, l3, hK.2.1] at hc; unfold nOf at ha hb; omega))

end

end

end X86.Auto.DedupBy
