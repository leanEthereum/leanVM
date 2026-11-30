module

public import X86.Pilot.LeafBalanceR872C2

/-!
# `prove_balance`: `SplitEq` built (898 to 911)

`eqDone`: from `M898`, walk `w898` writes `lo_bits` at 1864, `eq`'s reference at 632 and the span at 640: the spare
buffers' loop at tree 0 with `eq = SplitEq::new(&point[j + 1..])`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt eAt vecE)

@[expose] public section

theorem perm_eq {α : Type} [BEq α] [LawfulBEq α] (a b : α) (R S : List α) :
    (a :: (R ++ (b :: S))).Perm (R ++ S ++ [b, a]) :=
  List.perm_iff_count.mpr fun x => by
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- `w898`'s writes. -/
def limC3 : List (Nat × Nat × Nat) := [(0, 664, 680), (0, 1896, 1904)]

/-- **`SplitEq` built**: the spare buffers' loop at tree 0. -/
theorem eqDone (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 : MachineState} (h : M898 C I k K m al be point ls lam j r L chi st)
    (hpc1 : st1.pc = Host.addrOf (k + 911)) (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limC3))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hrsp1 : rspOf st1.data = B m)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df)
    (h13 : reg st1.data .r13 = BitVec.ofNat 64 160) (h12 : reg st1.data .r12 = BitVec.ofNat 64 0)
    (h14 : reg st1.data .r14 = reg st.data .r14)
    (w632 : word st.data.dmem (fa m 1816) ≠ BitVec.ofNat 64 (2 ^ 64 - 1) →
      word st1.data.dmem (fa m 632) = fa m 1816)
    (w640 : word st1.data.dmem (fa m 640) = 32#64) (w1864 : word st1.data.dmem (fa m 1864) = reg st.data .r12) :
    P911 C I k K m al be point ls lam j r L chi 0 st1 := by
  have hrc := h.rc
  have hbd := hrc.bd
  have hj := h.lt
  have hlim : limOk limC3 = true := by decide
  have hlR : limR limC3 = true := by decide
  have hX : ∀ q, FW m limC3 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq => fw_stack hpre hK hlim hq
  have hb1 : Body K m st1 := LeafBalanceStepKit.Body.stackOnly hpre hbd hX hf1 hk1 (fw_sv hpre hK hlim)
    (fw_fix hpre hK hlim) hrsp1 (hrbp1.trans hbd.rbp) (hdf1.trans hbd.df)
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf1 q fun hx => (hbd.psS q hq).2.1 (hX q hx)
  have hl : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => LeafBalanceStepKit.stack_notBase hpre (hX _ hx) (inRange_add base_nw hi)
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf1 q fun hx => LeafBalanceStepKit.stack_notPs hpre (hX q hx) (StackOpenPs.inR_shift hq (by decide))
  have hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++
      (blkR st.data.dmem (fa m 1840) 16 :: blkR st.data.dmem (fa m 1816) 16 :: spBlks st.data.dmem m)) :=
    Own.perm h.own (List.Perm.filter _ List.perm_middle.symm)
  obtain ⟨hrc1, hrcE, hagL⟩ := RC.keep hpre hrc hb1 hown hf1 (fun q hq => .inl (hX q hq))
    (fun q hq => fw_rc hpre hK hlim hlR hq) (LiveK.of_eq hl) (StackOpenPs.psOf_congr hpsA)
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have ag : ∀ o, o + 24 ≤ 2368 → (o + 24 ≤ 632 ∨ 648 ≤ o ∧ o + 24 ≤ 1864) →
      Ag st.data.dmem st1.data.dmem (fa m o) 24 := fun o ho h2 q hq => hf1 q fun ⟨w, hw, a1, a2⟩ => by
    rw [inF_iff hpre (by omega)] at hq
    simp only [limC3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only [] at a1 a2 <;> omega
  have hmZ : ∀ x, x ∈ blkR st.data.dmem (fa m 1840) 16 :: blkR st.data.dmem (fa m 1816) 16 ::
      spBlks st.data.dmem m → x ∈ rcBlks st.data.dmem m ++ (blkR st.data.dmem (fa m 1840) 16 ::
        blkR st.data.dmem (fa m 1816) 16 :: spBlks st.data.dmem m) := fun x hx => List.mem_append_right _ hx
  have hsp : ∀ t < 3, VecAt st1.data.dmem (fa m (544 + 24 * t)) 16 ∧
      blkR st1.data.dmem (fa m (544 + 24 * t)) 16 = blkR st.data.dmem (fa m (544 + 24 * t)) 16 := fun t ht => by
    have hmem := hmZ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)))
    have hv := vec16_keep (h.sp t ht) (ag _ (by omega) (by omega)) (hagL _ hmem).1 (hagL _ hmem).2
    exact ⟨hv.1, hv.2.2.1⟩
  have m16 := hmZ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have m40 := hmZ _ (List.mem_cons_self ..)
  have hlo := vec16_keep h.lo.1 (ag 1816 (by decide) (by decide)) (hagL _ m16).1 (hagL _ m16).2
  have hhi := vec16_keep h.hi.1 (ag 1840 (by decide) (by decide)) (hagL _ m40).1 (hagL _ m40).2
  have hspE : spBlks st1.data.dmem m = spBlks st.data.dmem m :=
    List.map_congr_left fun t ht => (hsp t (List.mem_range.mp ht)).2
  have kw : ∀ o, o + 24 ≤ 632 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho => by
    have := (ag o (by omega) (by omega)).word (o := 0) (by decide)
    rwa [at_fa, Nat.add_zero] at this
  have hlt : j < point.length := hj
  have heq : eqOf point j = some (splitEq (point.drop (j + 1))) := by simp only [eqOf, hlt, ↓reduceIte]
  have hcap : word st.data.dmem (fa m 1816) ≠ BitVec.ofNat 64 (2 ^ 64 - 1) := fun he => by
    have := h.lo.1.capOk
    unfold capAt at this
    rw [he] at this
    exact absurd this (by decide)
  refine ⟨hpc1, hrc1, by decide, h13, h12, h14.trans h.r14, fun p hp => ?_, ?_,
    fun t ht => ⟨(hsp t ht).1, fun h0 => absurd h0 (Nat.not_lt_zero _)⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (kw 16 (by decide)).trans (h.ws (16, _) (by simp))
    · show word st1.data.dmem (fa m 56) = _
      have h376 : ptrAt st1.data.dmem (fa m 376) = ptrAt st.data.dmem (fa m 376) := by
        unfold ptrAt; rw [fa_add]; exact kw 384 (by decide)
      rw [h376, kw 56 (by decide)]
      exact h.ws (56, _) (by simp)
    · simp only [eqRef, hlt, ↓reduceIte]
      exact w632 hcap
    · exact w640
  · rw [heq]
    refine ⟨hlo.1, hlo.2.1.trans h.lo.2, hhi.1, hhi.2.1.trans h.hi.2, ?_⟩
    rw [w1864, h.r12]
    simp only [splitEq, List.length_drop]
  · rw [heq, hrcE, hspE]
    simp only [eqBlks]
    rw [hlo.2.2.1, hhi.2.2.1]
    have hm : ∀ x, x ∈ rcBlks st.data.dmem m ++ spBlks st.data.dmem m ++
        [blkR st.data.dmem (fa m 1816) 16, blkR st.data.dmem (fa m 1840) 16] →
        x ∈ rcBlks st.data.dmem m ++ (blkR st.data.dmem (fa m 1840) 16 :: blkR st.data.dmem (fa m 1816) 16 ::
          spBlks st.data.dmem m) := fun x hx =>
      List.perm_middle.symm.subset ((perm_eq _ _ _ _).symm.subset hx)
    exact Own.keep (Own.perm h.own (List.Perm.filter _ (perm_eq ..))) (fun r hr => (hagL r (hm r hr)).2)
      (fun r hr => (hagL r (hm r hr)).1) (fun q hq => (ConstraintsProvePs.psBytes_congr hpsA q).mp hq)
      (fun q hq => (LeafBalanceStepKit.psCap_congr hh q).mp hq)

end

end

end X86.Pilot.LeafBalanceRound
