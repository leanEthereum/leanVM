module

public import X86.Auto.DedupByP1
public import X86.Auto.ViewLoop
public meta import X86.Auto.DedupByWalks
public meta import X86.Sym

/-!
# `dedup_by_key`: the first phase's byte loop

`byte1`: one byte of the claims of `v[w]` and `v[w - 1]` compared. Equal and not the last: the next byte; equal at the
last: `v[w]` dropped, the second phase's head (or the return with the length `w`); different: `v[w]` kept, the next
head (or the return).
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

/-- The first byte loop's exits: the return, the second phase's head, the next head. -/
def Q1 [XHostV] [AllocModel] (k : Nat) (m : MachineData) (w : Nat) (st : MachineState) : Prop :=
  Ret m st ∨ (∃ g', At2H k m 24 [] c4 (Inv4 m) g' st ∧ iR g' = w + 1) ∨
    ∃ g', At2H k m 24 [] c1 (Inv1 m) g' st ∧ iN g' = w + 1

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem cmp1 (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 24 [] c3 (Inv3 m) g st) :
    (SBool.cmp .eq .W8 (.bin .merge .W8 (.reg .rbx) (.un .trunc .W8 (.loadx 2 0 (.var 40) 1)))
      (.loadx 3 0 (.var 40) 1)).eval (c3.envAt k g st.data) =
    decide (byM m (cur m m (iN g)).toNat (g 40).toNat = byM m (cur m m (iN g - 1)).toNat (g 40).toNat) := by
  obtain ⟨⟨-, hC, -, hlt⟩, h27, h28, hj, -⟩ := id hA.p
  have hw1 := hC.w1
  rw [At2H.cmpB hA rfl rfl _ (by rw [ev_var, vars_envAt]; exact hj), ev_var, vars_envAt, h27, h28,
    clB hpre hC.wr (by rw [← idx_eq]; exact hpre.lt _ hlt) hj,
    clB hpre hC.wr (by rw [← idx_eq]; exact hpre.lt _ (by omega)) hj]

theorem byte1 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c3 (Inv3 m) g st) :
    Eventually (stepX) (fun st' => Q1 k m (iN g) st' ∨
      ∃ g', At2H k m 24 [] c3 (Inv3 m) g' st' ∧ iN g' = iN g ∧ (g 40).toNat < (g' 40).toNat) st := by
  obtain ⟨⟨hK, hC, hph, hlt⟩, h27, h28, hj, hpf⟩ := id hA.p
  have hw1 := hC.w1
  have hb := cmp1 hpre hA
  have hcl : cur m st.data (iN g - 1) = cur m m (iN g - 1) := hph _ (by omega)
  have hv := vlen_lt hpre
  have e1 : (g 22 + 1#64).toNat = iN g + 1 := toNat_succ hlt (by omega)
  refine At2H.walkB hp hA (x := .var 40) (N := 64) (by rw [ev_var, vars_envAt]; exact hj) w3 (by walk_ret) ?_
  auto_leaves
    ret (auto_retW hA [1]
         first
         | have hbe := of_decide_eq_true (hb.symm.trans hc.2.2.1)
           conds hc [Keep, iN, e1] [hK, hlt]
           have hk := hC.skip hlt (by rw [hcl, idx_eq]; exact eqK_of (pfx_full hpf hbe (by auto_bv)))
           rw [show iN g + 1 = vlen m by auto_bv] at hk
           exact .inl (.inl ⟨h1, h2, retAt hpre hA rfl rfl hC.wr hm (by decide +kernel) (t := .var 22)
             (by decide +kernel) (by rw [ev_var, vars_envAt]; exact bv_nat _) hk.out (by auto_bv) h3⟩)
         | have hbe := of_decide_eq_false (hb.symm.trans hc.2.1)
           conds hc [Keep, iN, e1] [hK, hlt]
           have hk := hC.next hlt (by rw [hcl, idx_eq]; exact eqK_ne hj hbe)
           rw [show iN g + 1 = vlen m by auto_bv] at hk
           exact .inl (.inl ⟨h1, h2, retF hpre hC.wr (At2H.leafFr hA rfl hm (by decide +kernel)) hk.out h3⟩))
    cut (cut_to [
      c3 => (auto_self hA (Inv3 m) [Inv3, Inv1, Keep, iN, h27, h28]
               pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel)
                    have hbe := of_decide_eq_true (hb.symm.trans hc.2.1))
             · exact hC.frame hpre hs
             · exact fun j hj => (cur_fr hpre hs hj).trans (hph j hj)
             · rw [toNat_succ hj (by decide)]; exact pfx_succ hpf hbe),
      c4 => (auto_toH hA c4 (Inv4 m) [Inv4, Keep, iR, iW]
               pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel)
                    have hbe := of_decide_eq_true (hb.symm.trans hc.2.2.1)
                    conds hc [Keep, iN, e1] [hK, hlt]
                    have hgt : iN g + 1 < vlen m := by auto_bv)
             · rw [e1]
               refine (hC.frame hpre hs).skip hlt ?_
               rw [cur_fr hpre hs (by auto_bv), hcl, idx_eq]
               exact eqK_of (pfx_full hpf hbe (by auto_bv))),
      c1 => (auto_toH hA c1 (Inv1 m) [Inv1, Keep, iN]
               pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel)
                    have hbe := of_decide_eq_false (hb.symm.trans hc.2.1))
             · rw [e1]
               refine (hC.frame hpre hs).next hlt ?_
               rw [cur_fr hpre hs (by auto_bv), hcl, idx_eq]
               exact eqK_ne hj hbe
             · exact fun j hj => (cur_fr hpre hs hj).trans (hph j hj))])

end

end

end X86.Auto.DedupBy
