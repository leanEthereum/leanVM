module

public import X86.Auto.DedupByP2
public meta import X86.Auto.DedupByWalks
public meta import X86.Sym

/-!
# `dedup_by_key`: the second phase's byte loop

`byte2`: one byte of the claims of `v[R]` and of the last kept compared. Equal and not the last: the next byte; equal at
the last: `v[R]` dropped, the next head (or the return with the length `w`); different: the store (`c7`).
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

/-- The second phase's exits: the return, the next head. -/
def Q2 [XHost] [AllocModel] (k : Nat) (m : MachineData) (R : Nat) (st : MachineState) : Prop :=
  Ret m st ∨ ∃ g', At2H k m 24 [] c4 (Inv4 m) g' st ∧ iR g' = R + 1

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

theorem cmp2 (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 24 [] c6 (Inv6 m) g st) :
    (SBool.cmp .eq .W8 (.bin .merge .W8 (.reg .rbp) (.un .trunc .W8 (.loadx 2 0 (.var 41) 1)))
      (.loadx 3 0 (.var 41) 1)).eval (c6.envAt k g st.data) =
    decide (byM m (cur m m (iR g)).toNat (g 41).toNat = byM m (cur m st.data (iW g - 1)).toNat (g 41).toNat) := by
  obtain ⟨⟨-, hC, hWR, hRl⟩, h35, h36, -, hj, -⟩ := id hA.p
  obtain ⟨q, hq, eq⟩ := hC.lq
  rw [At2H.cmpB hA rfl rfl _ (by rw [ev_var, vars_envAt]; exact hj), ev_var, vars_envAt, h35, h36,
    clB hpre hC.wr (by rw [← idx_eq]; exact hpre.lt _ hRl) hj,
    clB hpre hC.wr (by rw [eq, ← idx_eq]; exact hpre.lt _ (by omega)) hj]

theorem byte2 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c6 (Inv6 m) g st) :
    Eventually (stepX) (fun st' => (Q2 k m (iR g) st' ∨ ∃ g', At2H k m 24 [] c7 (Inv7 m) g' st' ∧ iR g' = iR g) ∨
      ∃ g', At2H k m 24 [] c6 (Inv6 m) g' st' ∧ iR g' = iR g ∧ (g 41).toNat < (g' 41).toNat) st := by
  obtain ⟨⟨hK, hC, hWR, hRl⟩, h35, h36, h37, hj, hpf⟩ := id hA.p
  have hw1 := hC.w1
  have hb := cmp2 hpre hA
  obtain ⟨q, hq, eq⟩ := hC.lq
  have ha : (cur m m (iR g)).toNat < nOf m := by rw [← idx_eq]; exact hpre.lt _ hRl
  have hb' : (cur m st.data (iW g - 1)).toNat < nOf m := by rw [eq, ← idx_eq]; exact hpre.lt _ (by omega)
  have hne : (cur m m (iR g)).toNat ≠ (cur m st.data (iW g - 1)).toNat := by
    have := idx_ne hpre hRl (j := q) (by omega) (by omega)
    rwa [idx_eq, idx_eq, ← eq] at this
  have hv := vlen_lt hpre
  have e1 : (g 29 + 1#64).toNat = iR g + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold iR at hRl ⊢; omega
  have e41 : (g 41 + 1#64).toNat = (g 41).toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine At2H.walkB hp hA (x := .var 41) (N := 64) (by rw [ev_var, vars_envAt]; exact hj) w6 (by walk_ret) ?_
  auto_leaves
    ret (auto_retW hA [1]
         have hbe := of_decide_eq_true (hb.symm.trans hc.2.2.1)
         have h64 : (g 41).toNat + 1 = 64 := by have h := hc.2.1; auto_vc []
         have hle : vlen m = iR g + 1 := by have h := hc.1; auto_vc [Keep, iR]
         have hp := pfx_succ hpf hbe
         rw [h64] at hp
         have hk := hC.skip hRl (by rw [idx_eq]; exact eqK_of hp)
         rw [← hle] at hk
         exact .inl (.inl (.inl ⟨h1, h2, retAt hpre hA rfl rfl hC.wr hm (by decide +kernel) (t := .var 30)
           (by decide +kernel) (by rw [ev_var, vars_envAt]; exact bv_nat _) hk.out (by omega) h3⟩)))
    cut (cut_to [
      c6 => (auto_toH2 hA c6 (Inv6 m) [Inv6, Inv4, Keep, iR, iW, h35, h37]
               pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel)
                    have hbe := of_decide_eq_true (hb.symm.trans hc.2.1))
             · exact hC.frame hpre hs
             · rw [cur_fr hpre hs (j := (g 30).toNat - 1) (by omega)]; exact h36
             · rw [cur_fr hpre hs (j := (g 30).toNat - 1) (by omega), e41]; exact pfx_succ hpf hbe
             case el =>
               exact place2 hpre rfl rfl rfl (by rw [H_heap hpre rfl hK]; rfl) (by auto_vc [h35]) (by auto_vc [h36])
                 ha hb'
             case ap => exact apart2 hpre rfl rfl rfl (by auto_vc [h35]) (by auto_vc [h36]) ha hb' hne),
      c4 => (auto_toH hA c4 (Inv4 m) [Inv4, Keep, iR, iW]
               pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel)
                    have hbe := of_decide_eq_true (hb.symm.trans hc.2.2.1)
                    have h64 : (g 41).toNat + 1 = 64 := by have h := hc.2.1; auto_vc []
                    have hgt : iR g + 1 < vlen m := by have h := hc.1; auto_vc [Keep, iR])
             · rw [e1]
               refine (hC.frame hpre hs).skip hRl ?_
               rw [cur_fr hpre hs (j := iW g - 1) (by unfold iW; omega), idx_eq]
               have hp := pfx_succ hpf hbe
               rw [h64] at hp
               exact eqK_of hp),
      c7 => (auto_toH hA c7 (Inv7 m) [Inv7, Inv4, Keep, iR, iW, h37]
               pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel)
                    have hbe := of_decide_eq_false (hb.symm.trans hc.1))
             · exact hC.frame hpre hs
             · rw [cur_fr hpre hs (j := (g 30).toNat - 1) (by omega)]; exact eqK_ne hj hbe)])

/-- **The second byte loop**: to the next head, the return or the store. -/
theorem loop2 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c6 (Inv6 m) g st) :
    Eventually (stepX) (fun st' => Q2 k m (iR g) st' ∨ ∃ g', At2H k m 24 [] c7 (Inv7 m) g' st' ∧ iR g' = iR g) st :=
  Sym.loop (fun n st => ∃ g', At2H k m 24 [] c6 (Inv6 m) g' st ∧ iR g' = iR g ∧ n = 64 - (g' 41).toNat)
    (fun _ _ ⟨g', hA', hr, hn⟩ => (byte2 hp hpre hA').mono fun _ h => h.elim (fun q => .inl (hr ▸ q))
      fun ⟨g'', hB, h1, h2⟩ => .inr ⟨_, by have := hB.p.2.2.2.2.1; omega, g'', hB, h1.trans hr, rfl⟩)
    ⟨g, hA, rfl, rfl⟩

end

end

end X86.Auto.DedupBy
