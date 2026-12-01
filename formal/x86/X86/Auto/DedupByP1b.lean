module

public import X86.Auto.DedupByP1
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
def Q1 [XHost] [AllocModel] (k : Nat) (m : MachineData) (w : Nat) (st : MachineState) : Prop :=
  Ret m st ∨ (∃ g', At2H k m 24 [] c4 (Inv4 m) g' st ∧ iR g' = w + 1) ∨
    ∃ g', At2H k m 24 [] c1 (Inv1 m) g' st ∧ iN g' = w + 1

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

omit [XHost] in
/-- Two claims placed as a byte loop's elements (regions 2 and 3), inside the claims (heap range 1). -/
theorem place2 (hpre : PreV m) {B : Cut2H} {g' : Nat → BitVec 64} {H : List (BitVec 64 × Nat)} {j1 j2 a b : Nat}
    (hh : B.hregs = [(2, 1), (3, 1)]) (h2 : B.rs[2]? = some (j1, 64)) (h3 : B.rs[3]? = some (j2, 64))
    (hH : H[1]? = some (clOf m, 64 * nOf m)) (e1 : g' j1 = clA m a) (e2 : g' j2 = clA m b) (ha : a < nOf m)
    (hb : b < nOf m) :
    ∀ q ∈ B.hregs, ∀ b n, (B.regions g')[q.1]? = some (b, n) → ∃ x, H[q.2]? = some x ∧ Within b n x.1 x.2 :=
  hregs_two hh h2 h3 hH (by rw [e1]; exact recs_wi (nwC hpre) (c := 1) (by omega) (by omega) (by omega))
    (by rw [e2]; exact recs_wi (nwC hpre) (c := 1) (by omega) (by omega) (by omega))

omit [XHost] in
/-- The two claims apart. -/
theorem apart2 (hpre : PreV m) {B : Cut2H} {g' : Nat → BitVec 64} {j1 j2 a b : Nat} (h2 : B.rs[2]? = some (j1, 64))
    (h3 : B.rs[3]? = some (j2, 64)) (hl : B.rs.length = 4) (e1 : g' j1 = clA m a) (e2 : g' j2 = clA m b)
    (ha : a < nOf m) (hb : b < nOf m) (hne : a ≠ b) :
    ∀ b1 n1 b2 n2, (B.regions g')[B.rs.length - 2]? = some (b1, n1) →
      (B.regions g')[B.rs.length - 1]? = some (b2, n2) → Apart b1 n1 b2 n2 :=
  ap_two (by rw [hl]; exact h2) (by rw [hl]; exact h3) (by
    rw [e1, e2]; exact recs_apart (nwC hpre) (a := 1) (b := 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))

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
  refine At2H.walkB hp hA (x := .var 40) (N := 64) (by rw [ev_var, vars_envAt]; exact hj) w3 (by walk_ret) ?_
  have ha : (cur m m (iN g)).toNat < nOf m := by rw [← idx_eq]; exact hpre.lt _ hlt
  have hb' : (cur m m (iN g - 1)).toNat < nOf m := by rw [← idx_eq]; exact hpre.lt _ (by omega)
  have hne : (cur m m (iN g)).toNat ≠ (cur m m (iN g - 1)).toNat := by
    have := idx_ne hpre hlt (j := iN g - 1) (by omega) (by omega); rwa [idx_eq, idx_eq] at this
  have hcl : cur m st.data (iN g - 1) = cur m m (iN g - 1) := hph _ (by omega)
  have hv := vlen_lt hpre
  have e1 : (g 22 + 1#64).toNat = iN g + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold iN at hlt ⊢; omega
  have e40 : (g 40 + 1#64).toNat = (g 40).toNat + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  auto_leaves
    ret (auto_retW hA [1]
         first
         | have hbe := of_decide_eq_true (hb.symm.trans hc.2.2.1)
           have h64 : (g 40).toNat + 1 = 64 := by have h := hc.2.1; auto_vc []
           have hle : vlen m = iN g + 1 := by
             have h := hc.1
             simp only [sev_or, Bool.or_eq_true] at h
             rcases h with h | h <;> auto_vc [Keep, iN]
           have hp := pfx_succ hpf hbe
           rw [h64] at hp
           have hk := hC.skip hlt (by rw [hcl, idx_eq]; exact eqK_of hp)
           rw [← hle] at hk
           exact .inl (.inl ⟨h1, h2, retAt hpre hA rfl rfl hC.wr hm (by decide +kernel) (t := .var 22)
             (by decide +kernel) (by rw [ev_var, vars_envAt]; exact bv_nat _) hk.out
             (by omega) h3⟩)
         | have hbe := of_decide_eq_false (hb.symm.trans hc.2.1)
           have hle : vlen m = iN g + 1 := by have h := hc.1; auto_vc [Keep, iN]
           have hk := hC.next hlt (by rw [hcl, idx_eq]; exact eqK_ne hj hbe)
           rw [← hle] at hk
           exact .inl (.inl ⟨h1, h2, retF hpre hC.wr (At2H.leafFr hA rfl hm (by decide +kernel)) hk.out h3⟩))
    cut (cut_to [
      c3 => (auto_toH2 hA c3 (Inv3 m) [Inv3, Inv1, Keep, iN, h27, h28]
               pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel)
                    have hbe := of_decide_eq_true (hb.symm.trans hc.2.1))
             · exact hC.frame hpre hs
             · exact fun j hj => (cur_fr hpre hs hj).trans (hph j hj)
             · rw [e40]; exact pfx_succ hpf hbe
             case el =>
               exact place2 hpre rfl rfl rfl (by rw [H_heap hpre rfl hK]; rfl) (by auto_vc [h27])
                 (by auto_vc [h28]) ha hb'
             case ap => exact apart2 hpre rfl rfl rfl (by auto_vc [h27]) (by auto_vc [h28]) ha hb' hne),
      c4 => (auto_toH hA c4 (Inv4 m) [Inv4, Keep, iR, iW]
               pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel)
                    have hbe := of_decide_eq_true (hb.symm.trans hc.2.2.1)
                    have h64 : (g 40).toNat + 1 = 64 := by have h := hc.2.1; auto_vc []
                    have hgt : iN g + 1 < vlen m := by
                      have h := hc.1
                      simp only [sev_or, Bool.or_eq_false_iff] at h
                      have h1 := h.1
                      have h2 := h.2
                      auto_vc [Keep, iN])
             · rw [e1]
               refine (hC.frame hpre hs).skip hlt ?_
               rw [cur_fr hpre hs (by omega), hcl, idx_eq]
               have := pfx_succ hpf hbe
               rw [h64] at this
               exact eqK_of this),
      c1 => (auto_toH hA c1 (Inv1 m) [Inv1, Keep, iN]
               pre (have hs := At2H.leafFr hA rfl hm (by decide +kernel)
                    have hbe := of_decide_eq_false (hb.symm.trans hc.2.1))
             · rw [e1]
               refine (hC.frame hpre hs).next hlt ?_
               rw [cur_fr hpre hs (by omega), hcl, idx_eq]
               exact eqK_ne hj hbe
             · exact fun j hj => (cur_fr hpre hs hj).trans (hph j hj))])

/-- **The first byte loop**: to the return, the second phase's head or the next head. -/
theorem loop1 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 24 [] c3 (Inv3 m) g st) : Eventually (stepX) (Q1 k m (iN g)) st :=
  Sym.loop (fun n st => ∃ g', At2H k m 24 [] c3 (Inv3 m) g' st ∧ iN g' = iN g ∧ n = 64 - (g' 40).toNat)
    (fun _ _ ⟨g', hA', hw, hn⟩ => (byte1 hp hpre hA').mono fun _ h => h.elim (fun q => .inl (hw ▸ q))
      fun ⟨g'', hB, h1, h2⟩ => .inr ⟨_, by have := hB.p.2.2.2.1; omega, g'', hB, h1.trans hw, rfl⟩)
    ⟨g, hA, rfl, rfl⟩

end

end

end X86.Auto.DedupBy
