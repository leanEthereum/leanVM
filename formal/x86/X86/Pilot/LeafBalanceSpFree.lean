module

public import X86.Pilot.LeafBalanceSpAlloc

/-!
# `prove_balance`: a spare buffer's old block dropped (934 to 938)

`zeroM`: no old block (capacity zero), nothing freed. `freeM`: `free` of the old block, the walk to the call writing
the return slot alone. Both give `M938`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceFree
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- The spare buffers' blocks, tree `t`'s first. -/
theorem spBlks_perm [AllocModel] (d : DataMem) (m : MachineData) {t : Nat} (ht : t < 3) :
    (spBlks d m).Perm (blkR d (fa m (544 + 24 * t)) 16 :: spOth d m t) := by
  have hr : List.range 3 = [0, 1, 2] := rfl
  unfold spBlks spOth
  rw [hr]
  rcases t3_cases ht with rfl | rfl | rfl
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _
  · exact List.perm_middle (l₁ := [blkR d (fa m (544 + 24 * 0)) 16, blkR d (fa m (544 + 24 * 1)) 16])
      (l₂ := [])

/-- The owned blocks of `M934`, tree `t`'s old one between the others. -/
theorem own934_perm [AllocModel] (d : DataMem) (m : MachineData) {t : Nat} (ht : t < 3) (p : BitVec 64) (n : Nat)
    (R E : List (BitVec 64 × Nat)) :
    ((p, n) :: (R ++ spBlks d m ++ E)).Perm
      (((p, n) :: R) ++ blkR d (fa m (544 + 24 * t)) 16 :: (spOth d m t ++ E)) := by
  have h := ((spBlks_perm d m ht).append_left R).append_right E
  simp only [List.cons_append, List.append_assoc] at h ⊢
  exact h.cons _

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- **No old block**: `M938` at once. -/
theorem zeroM {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {t : Nat} {p : BitVec 64} {st : MachineState}
    (h : M934 C I k K m al be point ls lam j r L chi t p st) (hcap : capAt st.data.dmem (fa m (544 + 24 * t)) = 0) :
    M938 C I K m al be point ls lam j r L chi t p st := by
  have hown := Own.perm h.own (List.Perm.filter _ (own934_perm st.data.dmem m h.lt p (16 * spLen L t)
    (rcBlks st.data.dmem m) (eqBlks st.data.dmem m (eqOf point j))))
  have h0 : (blkR st.data.dmem (fa m (544 + 24 * t)) 16).2 = 0 := by simp only [blkR, blkAt, hcap, ↓reduceIte]
  have hown' : Own K m st.data.dmem (((p, 16 * spLen L t) :: rcBlks st.data.dmem m) ++
      (spOth st.data.dmem m t ++ eqBlks st.data.dmem m (eqOf point j))) :=
    Own.perm hown (by
      simp only [nz, List.filter_append, List.filter_cons, h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact List.Perm.refl _)
  refine ⟨h.rc, h.lt, h.r13, h.r12, h.r14, h.rbx, h.r15, h.ws, h.eq, fun t' ht' _ => h.sp t' ht', ?_, h.p0, h.pos,
    h.big, h.pG⟩
  simpa only [List.cons_append, List.append_assoc] using hown'

/-- **`free` of the old block**: from `M934` through a walk writing the return slot and `free`, back at 938. -/
theorem freeM (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {t : Nat}
    {p : BitVec 64} {st st1 st2 : MachineState} (h : M934 C I k K m al be point ls lam j r L chi t p st)
    (hcap : capAt st.data.dmem (fa m (544 + 24 * t)) ≠ 0)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hs1 : (rspOf st1.data).toNat = (B m).toNat - 8)
    (hdi : reg st1.data .rdi = ptrAt st.data.dmem (fa m (544 + 24 * t)))
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df)
    (h12 : reg st1.data .r12 = reg st.data .r12) (h13 : reg st1.data .r13 = reg st.data .r13)
    (h14 : reg st1.data .r14 = reg st.data .r14) (hbx : reg st1.data .rbx = reg st.data .rbx)
    (h15 : reg st1.data .r15 = reg st.data .r15)
    (hq : FreePost st1.data st2.data) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) :
    M938 C I K m al be point ls lam j r L chi t p st2 := by
  have hbd := h.rc.bd
  have ht := h.lt
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have hown := Own.perm h.own (List.Perm.filter _ (own934_perm st.data.dmem m ht p (16 * spLen L t)
    (rcBlks st.data.dmem m) (eqBlks st.data.dmem m (eqOf point j))))
  have hv := (h.sp t ht).1
  have o0 := (hv.own hcap).1
  have hn : (blkR st.data.dmem (fa m (544 + 24 * t)) 16).2 ≠ 0 := by
    simp only [blkR, blkAt, hcap, ↓reduceIte]; exact Nat.mul_ne_zero hcap (by decide)
  have hrsp2 : rspOf st2.data = B m := by
    apply BitVec.eq_of_toNat_eq
    rw [hsp2, X86.Sym.toNat_add_ofNat _ _ (by omega), hs1]
    omega
  obtain ⟨hb2, hcs2, hf2, hl2, hown2, hag2, hps2⟩ := afterFree hpre hK hbd hown hn o0 (lim := [(0, 24, 32)])
    (by decide) hf1 hk1 hs1 hdi hrbp1 hdf1 hq hrsp2
  -- the blocks kept
  have hsub : (rcBlks st.data.dmem m ++ (spOth st.data.dmem m t ++ eqBlks st.data.dmem m (eqOf point j))).Sublist
      (((p, 16 * spLen L t) :: rcBlks st.data.dmem m) ++ blkR st.data.dmem (fa m (544 + 24 * t)) 16 ::
        (spOth st.data.dmem m t ++ eqBlks st.data.dmem m (eqOf point j))) :=
    ((List.sublist_cons_self _ _).append_left _).cons _
  have hagS : ∀ r ∈ rcBlks st.data.dmem m ++ (spOth st.data.dmem m t ++ eqBlks st.data.dmem m (eqOf point j)),
      Ag st.data.dmem st2.data.dmem r.1 r.2 := fun r hr => hag2 r (List.mem_cons_of_mem _ hr)
  have hlB := liveB hl2 (Own.sub hown hsub) hagS
  -- what the free wrote misses the frame
  have hX : ∀ q, FrX m [(0, 24, 32)] (ptrAt st.data.dmem (fa m (544 + 24 * t)))
      (blkR st.data.dmem (fa m (544 + 24 * t)) 16).2 st1.data q → q.toNat < (B m).toNat ∨
        ¬InRange (Stack K m).1 (Stack K m).2 q := fun q hq => by
    rcases hq with ⟨w, hw, a1, a2⟩ | hq | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      simp only [] at a1 a2
      exact .inl (by omega)
    · have hmem : blkR st.data.dmem (fa m (544 + 24 * t)) 16 ∈ ((p, 16 * spLen L t) :: rcBlks st.data.dmem m) ++
          blkR st.data.dmem (fa m (544 + 24 * t)) 16 :: (spOth st.data.dmem m t ++
            eqBlks st.data.dmem m (eqOf point j)) := List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨-, -, o3⟩ := hown.live _ hmem hn
      have hS := Own.apart hown hmem hn (b := Stack K m) (by simp) (by simp only [Stack]; omega)
      exact .inr (LeafBalanceStepKit.apart_notIn hS o3 (LeafBalanceStepKit.stack_ok hpre).1 hq)
    · exact .inr fun hs => LeafBalanceStepKit.stack_notBase hpre hs hq
    · exact .inl (win_bw hpre hK hs1 (q := q) (by unfold InRange at hq ⊢; omega)).2
  have hagF : ∀ o n, o + n ≤ 2368 → Ag st.data.dmem st2.data.dmem (fa m o) n := fun o n ho q hq =>
    hf2 q fun hx => by
      rw [inF_iff hpre (by omega)] at hq
      rcases hX q hx with h' | h'
      · omega
      · exact h' (by rw [inStack_iff hpre, g4, g5]; omega)
  have hF : ∀ q, FrX m [(0, 24, 32)] (ptrAt st.data.dmem (fa m (544 + 24 * t)))
      (blkR st.data.dmem (fa m (544 + 24 * t)) 16).2 st1.data q → ¬InRange (fa m 8) 8 q ∧
      ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧ ¬InRange (fa m 80) 40 q ∧
      ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q := fun q hq => by
    rcases hX q hq with h' | h'
    · rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
        inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
      omega
    · exact rc_out hpre h'
  obtain ⟨hrc2, hrcE, hagL⟩ := RC.keepAg h.rc hb2 hagS hlB hf2 hF (StackOpenPs.psOf_congr hps2)
  have hspZ : ∀ t' < 3, t' ≠ t → blkR st.data.dmem (fa m (544 + 24 * t')) 16 ∈
      rcBlks st.data.dmem m ++ (spOth st.data.dmem m t ++ eqBlks st.data.dmem m (eqOf point j)) :=
    fun t' ht' he => List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨t', List.mem_filter.mpr ⟨List.mem_range.mpr ht', by simpa using he⟩, rfl⟩))
  obtain ⟨hws2, heq2, heqE, hspR⟩ := keepRest ht (fun o n h1 _ => hagF o n h1) hagL h.ws h.eq
    (fun x hx => List.mem_append_right _ (List.mem_append_right _ hx)) (fun t' ht' _ => (h.sp t' ht').1) hspZ
  have hoE : spOth st2.data.dmem m t = spOth st.data.dmem m t := List.map_congr_left fun t' ht' => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht'
    exact (hspR t' (List.mem_range.mp h1) (by simpa using h2)).2.2
  refine ⟨hrc2, ht, (hcs2 .r13 rfl).trans (h13.trans h.r13), (hcs2 .r12 rfl).trans (h12.trans h.r12),
    (hcs2 .r14 rfl).trans (h14.trans h.r14), (hcs2 .rbx rfl).trans (hbx.trans h.rbx),
    (hcs2 .r15 rfl).trans (h15.trans h.r15), hws2, heq2, fun t' ht' he => ⟨(hspR t' ht' he).1, fun hl' => ?_⟩, ?_,
    h.p0, h.pos, h.big, h.pG⟩
  · rw [(hspR t' ht' he).2.1]
    exact (h.sp t' ht').2 hl'
  · rw [hrcE, hoE, heqE]
    simpa only [List.cons_append, List.append_assoc] using hown2

end

end

end X86.Pilot.LeafBalanceRound
