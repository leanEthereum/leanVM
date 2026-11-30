module

public import X86.Pilot.WitPH177K

/-!
# `Witness::prove`'s head: the claim's assembly and `lanes` freed (177 to 209)

Past the loop's last turn the walk copies the claim to frame 1440 (the point's header from 59456, the weights'
`(1600, block, 1600)`, `mu` from 33856); `free(lanes)` by `hfCall`; cut 209 (`free177`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The claim at 1440 and `lanes` freed** (177 to 209, after the last turn). -/
theorem free177 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {j : Nat} {st st1 : MachineState} (a : A177 C R K k m seg rl j st) (hj : j + 1 = 1600)
    (h : CS m 1752 st st1)
    (kw1 : ∀ x ∈ keep177, word st1.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x))
    (c0 : ∀ x, x = 0 ∨ x = 8 ∨ x = 16 →
      word st1.data.dmem (G m + BitVec.ofNat 64 (1472 + x)) = word st.data.dmem (G m + BitVec.ofNat 64 (59488 + x)))
    (c24 : word st1.data.dmem (G m + BitVec.ofNat 64 1496) = BitVec.ofNat 64 1600)
    (c32 : word st1.data.dmem (G m + BitVec.ofNat 64 1504) = word st.data.dmem (G m + BitVec.ofNat 64 56))
    (c40 : word st1.data.dmem (G m + BitVec.ofNat 64 1512) = BitVec.ofNat 64 1600)
    (cmu : ∀ i < 32, word st1.data.dmem (G m + BitVec.ofNat 64 (1520 + 8 * i)) =
      word st.data.dmem (G m + BitVec.ofNat 64 (33888 + 8 * i)))
    (hdi : reg st1.data .rdi = reg st.data .r12)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) {env : Env}
    (hpc1 : Stop.Ok env k st1 (.call "free" 209)) : Eventually stepX (H209 C R K k m seg rl) st1 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have wl := a.wl
  have bd := a.hk.bd
  have blk := wl.blk
  -- `lanes`
  obtain ⟨lV, lE, lF⟩ := wl.kp.lanes
  have hlen : lenAt st.data.dmem (ab m 3040) = 32 := by
    have := congrArg List.length lE
    simp only [vecE, esAt, eqL, List.length_map, List.length_range, a.hk.rlL] at this
    exact this
  have hcap0 : capAt st.data.dmem (ab m 3040) ≠ 0 := by have := lV.le; omega
  obtain ⟨pNZ, pLv, pM, pN, pG, -⟩ := lV.own hcap0
  have hn : 0 < capAt st.data.dmem (ab m 3040) * 16 := Nat.mul_pos (Nat.pos_of_ne_zero hcap0) (by decide)
  obtain ⟨obS, obO, obP⟩ := wl.ob
  have hP : NPs m st.data.dmem (ptrAt st.data.dmem (ab m 3040)) (capAt st.data.dmem (ab m 3040) * 16) :=
    obP (vb st.data.dmem (ab m 3040)) (by simp)
  have hdi' : reg st1.data .rdi = ptrAt st.data.dmem (ab m 3040) :=
    hdi.trans (wl.r12.trans (by unfold fw ptrAt; rw [at_8]))
  have lFr := lF hcap0
  refine hfCall hK hfree hpre bd a.hk.sep h hn hdi' pNZ pLv pM pN pG lFr hP hpc1
    fun st2 hpc2 hsp2 hf hko hlvO hcs2 bd2 sep2 hps => .done _ ?_
  have kb : ∀ x ∈ keep177, 24 ≤ x ∧ x + 8 ≤ 87936 := by decide
  have kw : ∀ x ∈ keep177, word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) :=
    fun x hx => (hfWord1 hK hpre bd h lFr hf (kb x hx).1 (kb x hx).2).trans (kw1 x hx)
  have kf : ∀ o, 32 + o ∈ keep177 → fw m st2.data.dmem o = fw m st.data.dmem o := fun o ho => by
    unfold fw; rw [aG]; exact kw _ ho
  have hi : ∀ x, 1776 ≤ x → x + 8 ≤ 87936 →
      word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := fun x h1 h2 =>
    hfWord hK hpre bd h lFr hf (by omega) h2
  have wk1 : ∀ x, 24 ≤ x → x + 8 ≤ 87936 →
      word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st1.data.dmem (G m + BitVec.ofNat 64 x) := fun x h1 h2 =>
    hfWord1 hK hpre bd h lFr hf h1 h2
  have hl0 : (vb st.data.dmem (ab m 3040)).2 ≠ 0 := by simp only [vb]; omega
  have aL := lanesApart ⟨obS, obO, obP⟩ hl0
  -- the weights' block
  have bN := blk.nw
  have bA : Apart (fw m st.data.dmem 24) 25600 (ptrAt st.data.dmem (ab m 3040))
      (capAt st.data.dmem (ab m 3040) * 16) := aL (fw m st.data.dmem 24, 25600) (by simp) (by simp)
  have bS : ∀ i < 25600, st2.data.dmem.get? (fw m st.data.dmem 24 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (fw m st.data.dmem 24 + BitVec.ofNat 64 i) := fun i hi' =>
    hfSame hK hpre h hf (blk.map i hi') (not_inRange_of_apart bA bN pN hi') (fresh_stk hK hpre (blk.fr i hi'))
      (not_inRange_of_apart blk.g bN base_nw hi')
  have bne : fw m st.data.dmem 24 ≠ ptrAt st.data.dmem (ab m 3040) := fun he => by
    have := bA; rw [he] at this; unfold Apart at this; omega
  have b24 : fw m st.data.dmem 24 = word st.data.dmem (G m + BitVec.ofNat 64 56) := by unfold fw; rw [aG]
  -- the claim's header words
  have p0 : word st2.data.dmem (G m + BitVec.ofNat 64 1472) = word st.data.dmem (G m + BitVec.ofNat 64 59488) :=
    (wk1 _ (by omega) (by omega)).trans (c0 0 (.inl rfl))
  have p8 : word st2.data.dmem (G m + BitVec.ofNat 64 1480) = word st.data.dmem (G m + BitVec.ofNat 64 59496) :=
    (wk1 _ (by omega) (by omega)).trans (c0 8 (.inr (.inl rfl)))
  have p16 : word st2.data.dmem (G m + BitVec.ofNat 64 1488) = word st.data.dmem (G m + BitVec.ofNat 64 59504) :=
    (wk1 _ (by omega) (by omega)).trans (c0 16 (.inr (.inr rfl)))
  have q0 : word st2.data.dmem (G m + BitVec.ofNat 64 1496) = BitVec.ofNat 64 1600 :=
    (wk1 _ (by omega) (by omega)).trans c24
  have q8 : word st2.data.dmem (G m + BitVec.ofNat 64 1504) = fw m st.data.dmem 24 :=
    (wk1 _ (by omega) (by omega)).trans (c32.trans b24.symm)
  have q16 : word st2.data.dmem (G m + BitVec.ofNat 64 1512) = BitVec.ofNat 64 1600 :=
    (wk1 _ (by omega) (by omega)).trans c40
  have hwr : ∀ i < 1600, eAt st.data.dmem (fw m st.data.dmem 24) i = wgt rl i := fun i hi2 => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < j + 1 by omega) with hi3 | rfl
    · exact wl.wr i hi3
    · exact a.wj
  -- the point, its header copied from 59456
  have ptv : OwnV m st.data.dmem (at' (B m) 59456) ((instOf m).drop 4 ++ seg) := wl.kp.point
  rw [aG] at ptv
  have pt2 : OwnV m st2.data.dmem (G m + BitVec.ofNat 64 (32 + 59456)) ((instOf m).drop 4 ++ seg) :=
    hfOwn hK hpre h hn pN hf hlvO ptv (fun x hx => hi _ (by omega) (by omega))
      fun hc0 => by
        have e : vb st.data.dmem (ab m 59456) = (ptrAt st.data.dmem (G m + BitVec.ofNat 64 (32 + 59456)),
            capAt st.data.dmem (G m + BitVec.ofNat 64 (32 + 59456)) * 16) := by unfold vb ab; rw [aG]
        have := aL (vb st.data.dmem (ab m 59456)) (by simp) (by rw [e]; simp only; omega)
        rw [e] at this
        exact this
  have e1440 : at' (B m) 1440 = G m + BitVec.ofNat 64 1472 := aG m 1440
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [e1440, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [e1440, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e59456 : G m + BitVec.ofNat 64 (32 + 59456) = G m + BitVec.ofNat 64 59488 := rfl
  have ptO : OwnV m st2.data.dmem (G m + BitVec.ofNat 64 1472) ((instOf m).drop 4 ++ seg) := by
    rw [e59456] at pt2
    refine ownMove pt2 (p0.trans (hi _ (by omega) (by omega)).symm) ?_ ?_ fun hc0 => ?_
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact p8.trans (hi _ (by omega) (by omega)).symm
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact p16.trans (hi _ (by omega) (by omega)).symm
    · obtain ⟨-, -, fr2⟩ := pt2
      exact freshApart hK hpre (by omega) (by decide) (fun i hi' => fr2 hc0 i hi')
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have wtO : OwnV m st2.data.dmem (G m + BitVec.ofNat 64 1496) (firstM (instOf m) seg rl).weights := by
    refine wtOwn q0 (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact q8)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact q16) blk.ne ?_ blk.map blk.nw blk.g ?_ blk.fr bS hwr _ _
    · rw [hlvO _ bne, hcWalkLive hK hpre h]; exact blk.lv
    · exact freshApart hK hpre (by decide) (by decide) blk.fr
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have muO : esAt st2.data.dmem (G m + BitVec.ofNat 64 1520) 16 =
      esAt st.data.dmem (G m + BitVec.ofNat 64 (32 + 33856)) 16 := muAt fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, wk1 _ (by omega) (by omega),
      show 32 + 33856 + 8 * t = 33888 + 8 * t by omega]
    exact cmu t ht
  have kc : ∀ o, o = 784 ∨ o = 792 ∨ o = 808 ∨ o = 816 → fw m st2.data.dmem o = fw m st.data.dmem o := fun o ho =>
    kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
  have v1 : vb st2.data.dmem (ab m 1440) = vb st.data.dmem (ab m 59456) := by
    simp only [vb, ptrAt, capAt, aG, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, p0, p8]
  have v2 : vb st2.data.dmem (ab m 1464) = (fw m st.data.dmem 24, 25600) := by
    simp only [vb, ptrAt, capAt, aG, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, q0, q8]
    rfl
  refine ⟨hpc2, hkFree hK hpre a.hk h hn pN hf hlvO bd2 sep2 hps (fun x hx => kw x (List.mem_append_left _ hx))
    (fun o ho h0' => aL o (List.mem_append_right _ ho) h0') ((hcs2 .rbp rfl).trans hrbp),
    hfTr hK hpre h hn hP hps hko hlvO a.tr, ⟨(kf 544 (by decide)).trans wl.kp.o544,
    (kf 536 (by decide)).trans wl.kp.t536, ?_, ?_, ?_⟩, clOb ⟨obS, obO, obP⟩ v1 v2 (old_eq kc) hps⟩
  · show OwnV m st2.data.dmem (at' (B m) 1440) _
    rw [e1440]; exact ptO
  · rw [e1464]; exact wtO
  · rw [e1488, muO, ← aG]; exact wl.kp.mu

end

end

end X86.Pilot.WitPHead
