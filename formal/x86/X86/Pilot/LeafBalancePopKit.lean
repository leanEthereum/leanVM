module

public import X86.Pilot.LeafBalanceRootPushFree

/-!
# `prove_balance`: the pop (665 to 701 or 718), the memory

`crSplit`: the roots' cut's owned blocks around tree `t`'s top's runs' block. `popOf`: `Pop` from the roots' cut
through writes to the frame (missing its fixed words, the levels' headers but tree `t`'s length, the roots and the
trees) and the free of the runs' block, the other blocks kept.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- **Three trees' lists with tree `t`'s swapped**: the counts move with the swap. -/
theorem flat3_swap {α : Type} [DecidableEq α] {f g : Nat → List α} {t : Nat} (ht : t < 3)
    (hg : ∀ t' < 3, t' ≠ t → g t' = f t') :
    ((List.range 3).flatMap f ++ g t).Perm ((List.range 3).flatMap g ++ f t) := by
  rw [flat3, flat3, List.perm_iff_count]
  intro a
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · rw [hg 1 (by decide) (by decide), hg 2 (by decide) (by decide)]
    simp only [List.count_append]; omega
  · rw [hg 0 (by decide) (by decide), hg 2 (by decide) (by decide)]
    simp only [List.count_append]; omega
  · rw [hg 0 (by decide) (by decide), hg 1 (by decide) (by decide)]
    simp only [List.count_append]; omega

/-- **The roots' cut's blocks around tree `t`'s top's runs' block.** -/
theorem crSplit (d : DataMem) (m : MachineData) {t n : Nat} (ht : t < 3)
    (hn : lenAt d (fa m (1728 + 24 * t)) = n + 1) : ∃ A B',
    treeBlks d (fa m 2080) ++ levsBlks d m =
      A ++ blkR d (at' (at' (ptrAt d (fa m (1728 + 24 * t))) (48 * n)) 24) 16 :: B' ∧
    (∀ r ∈ treeBlks d (fa m 2080), r ∈ A ++ B') ∧
    (∀ t' < 3, t' ≠ t → ∀ r ∈ levBlks d (fa m (1728 + 24 * t')), r ∈ A ++ B') ∧
    blkR d (fa m (1728 + 24 * t)) 48 ∈ A ++ B' ∧
    (∀ i < n, ∀ r ∈ lvBlks d (at' (ptrAt d (fa m (1728 + 24 * t))) (48 * i)), r ∈ A ++ B') ∧
    blkR d (at' (ptrAt d (fa m (1728 + 24 * t))) (48 * n)) 16 ∈ A ++ B' ∧
    ∀ g : Nat → List (BitVec 64 × Nat), g t = blkR d (fa m (1728 + 24 * t)) 48 ::
      (List.range n).flatMap (fun i => lvBlks d (at' (ptrAt d (fa m (1728 + 24 * t))) (48 * i))) →
      (∀ t' < 3, t' ≠ t → g t' = levBlks d (fa m (1728 + 24 * t'))) →
      (A ++ B').Perm (treeBlks d (fa m 2080) ++ (List.range 3).flatMap g ++
        [blkR d (at' (ptrAt d (fa m (1728 + 24 * t))) (48 * n)) 16]) := by
  obtain ⟨X1, X2, hsp, hX⟩ := levSplit d m ht
  have hlp := LeafBalanceLayer.levBlks_pop d (fa m (1728 + 24 * t)) hn
  refine ⟨treeBlks d (fa m 2080) ++ X1 ++ (blkR d (fa m (1728 + 24 * t)) 48 ::
      (List.range n).flatMap (fun i => lvBlks d (at' (ptrAt d (fa m (1728 + 24 * t))) (48 * i)))) ++
      [blkR d (at' (ptrAt d (fa m (1728 + 24 * t))) (48 * n)) 16], X2, ?_, fun r hr => by simp [hr],
    fun t' ht' hne r hr => ?_, by simp, fun i hi r hr => ?_, by simp, fun g hgt hgo => ?_⟩
  · rw [hsp, hlp]; unfold lvBlks; simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rcases List.mem_append.mp (hX t' ht' hne r hr) with h' | h' <;> simp [h']
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hr⟩))))
  · have hs := flat3_swap (f := fun t' => levBlks d (fa m (1728 + 24 * t'))) ht hgo
    rw [hgt] at hs
    have he : (List.range 3).flatMap (fun t' => levBlks d (fa m (1728 + 24 * t'))) = levsBlks d m := rfl
    rw [he, hsp, hlp] at hs
    rw [List.perm_iff_count] at hs ⊢
    intro a
    have := hs a
    simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- **`Pop` from the roots' cut** through writes to the frame (outside its words below 64, 112 and tree `t`'s length)
and the runs' block's free; the other blocks kept, the new length `n`. -/
theorem popOf {al : List V} {be : V} {t n : Nat} {st st' : MachineState}
    (h : CR C I k K m al be t st) (hn : lenAt st.data.dmem (fa m (1728 + 24 * t)) = n + 1)
    (hbd' : Body K m st')
    (fAg : ∀ o w, o + w ≤ 2368 → 64 ≤ o → (o + w ≤ 112 ∨ 120 ≤ o) → (o + w ≤ 1744 + 24 * t ∨ 1752 + 24 * t ≤ o) →
      Ag st.data.dmem st'.data.dmem (fa m o) w)
    (wl : lenAt st'.data.dmem (fa m (1728 + 24 * t)) = n)
    (w8 : word st'.data.dmem (fa m 8) = fa m (400 + 8 * t)) (w112 : word st'.data.dmem (fa m 112) = BitVec.ofNat 64 t)
    (w40 : word st'.data.dmem (fa m 40) = BitVec.ofNat 64 (n + 1))
    (w56 : word st'.data.dmem (fa m 56) = fa m (1728 + 24 * t))
    (w16 : word st'.data.dmem (fa m 16) = word st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)))
    (w32 : word st'.data.dmem (fa m 32) = ptrAt st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)))
    (w24 : word st'.data.dmem (fa m 24) =
      word st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 16))
    {A B' : List (BitVec 64 × Nat)}
    (hmT : ∀ r ∈ treeBlks st.data.dmem (fa m 2080), r ∈ A ++ B')
    (hmO : ∀ t' < 3, t' ≠ t → ∀ r ∈ levBlks st.data.dmem (fa m (1728 + 24 * t')), r ∈ A ++ B')
    (hmB : blkR st.data.dmem (fa m (1728 + 24 * t)) 48 ∈ A ++ B')
    (hmE : ∀ i < n, ∀ r ∈ lvBlks st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * i)),
      r ∈ A ++ B')
    (hmV : blkR st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 16 ∈ A ++ B')
    (hperm : ∀ g : Nat → List (BitVec 64 × Nat), g t = blkR st.data.dmem (fa m (1728 + 24 * t)) 48 ::
      (List.range n).flatMap (fun i => lvBlks st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * i))) →
      (∀ t' < 3, t' ≠ t → g t' = levBlks st.data.dmem (fa m (1728 + 24 * t'))) →
      (A ++ B').Perm (treeBlks st.data.dmem (fa m 2080) ++ (List.range 3).flatMap g ++
        [blkR st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 16]))
    (hag : ∀ r ∈ A ++ B', Ag st.data.dmem st'.data.dmem r.1 r.2)
    (hlB : ∀ r ∈ A ++ B', r.2 ≠ 0 → live st'.data.dmem r.1 = live st.data.dmem r.1)
    (hown' : Own K m st'.data.dmem (A ++ B')) (hps : psOf st'.data.dmem (psR m) = psOf st.data.dmem (psR m)) :
    Pop C I K m al be t st' ∧ topE st'.data.dmem m t = at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n) := by
  have ht := h.lt
  have fwo : ∀ o, o + 8 ≤ 2368 → 64 ≤ o → (o + 8 ≤ 112 ∨ 120 ≤ o) →
      (o + 8 ≤ 1744 + 24 * t ∨ 1752 + 24 * t ≤ o) → word st'.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o h1 h2 h3 h4 => by have := (fAg o 8 h1 h2 h3 h4).word (o := 0) (by decide); rwa [at_zero] at this
  -- tree `t`'s levels
  have hL := h.lvs t ht
  simp only [Nat.lt_irrefl, ↓reduceIte] at hL
  have hlen : (levelsT I al be t).length = n + 1 := hL.2.1.symm.trans hn
  have hv := hL.1
  have hcap : n + 1 ≤ capAt st.data.dmem (fa m (1728 + 24 * t)) := hn ▸ hv.le
  have hc0 : capAt st.data.dmem (fa m (1728 + 24 * t)) ≠ 0 := by omega
  obtain ⟨-, -, bM, bN, -, -⟩ := hv.own hc0
  have hagB : Ag st.data.dmem st'.data.dmem (ptrAt st.data.dmem (fa m (1728 + 24 * t)))
      (capAt st.data.dmem (fa m (1728 + 24 * t)) * 48) := by
    have := hag _ hmB; simpa only [blkR, blkAt_eq] using this
  have h0 : word st'.data.dmem (fa m (1728 + 24 * t)) = word st.data.dmem (fa m (1728 + 24 * t)) :=
    fwo _ (by omega) (by omega) (by omega) (by omega)
  have h8 : ptrAt st'.data.dmem (fa m (1728 + 24 * t)) = ptrAt st.data.dmem (fa m (1728 + 24 * t)) := by
    unfold ptrAt; rw [fa_add]; exact fwo _ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hLt, hLb⟩ := LevelsAt.take hL (n := n) (by omega) h0 h8 wl (ag_comm hagB)
    (fun i hi r hr => hag r (hmE i hi r hr)) (liveV hlB hmB (by decide))
    (fun i hi r hr => hlB r (hmE i hi r hr))
  have hdl : (levelsT I al be t).take n = popLv I al be t t := by
    simp only [popLv, Nat.lt_irrefl, ↓reduceIte, List.dropLast_eq_take, hlen, Nat.add_sub_cancel]
  -- the top
  have hTe : topE st'.data.dmem m t = at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n) := by
    unfold topE; rw [h8, wl]
  have hel := hL.2.2 n (by omega)
  obtain ⟨hvT, heT, -⟩ := hel
  have hvals : ((levelsT I al be t)[n]'(by omega)).1 = valsT I al be t := by
    simp [valsT, List.getLast?_eq_getElem?, hlen]
  have hagH : Ag st.data.dmem st'.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 48 :=
    hagB.sub (by omega)
  have t0 := hagH.word (o := 0) (by decide)
  rw [at_zero] at t0
  have t8 : ptrAt st'.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) =
      ptrAt st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) := hagH.word (o := 8) (by decide)
  have t16w := hagH.word (o := 16) (by decide)
  have t16 : lenAt st'.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) =
      lenAt st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) := by
    unfold lenAt; exact congrArg _ t16w
  have hbV : Ag st.data.dmem st'.data.dmem
      (ptrAt st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)))
      (capAt st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) * 16) := by
    have := hag _ hmV; simpa only [blkR, blkAt_eq] using this
  have hvT' := vecAt_move hvT (by decide) t0 t8 (Nat.le_of_eq t16) (liveV hlB hmV (by decide)) hbV
    fun hc => (hvT.own hc).2.2.2.2.2
  have heT' : vecE st'.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) = valsT I al be t := by
    rw [vecE_move hvT t8 t16 (ag_comm hbV), heT, hvals]
  have hlT : lenAt st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) =
      (valsT I al be t).length := by
    rw [← hvals, ← heT]; unfold vecE esAt; simp
  -- the other trees
  have hLo : ∀ t' < 3, t' ≠ t → LevelsAt st'.data.dmem (fa m (1728 + 24 * t')) (popLv I al be t t') ∧
      levBlks st'.data.dmem (fa m (1728 + 24 * t')) = levBlks st.data.dmem (fa m (1728 + 24 * t')) :=
    fun t' ht' hne => by
      have e : popLv I al be t t' = if t' < t then stackOf (muP I al be) (levelsT I al be t') else
          levelsT I al be t' := by
        unfold popLv; by_cases h1 : t' < t <;> simp [h1, hne]
      rw [e]
      exact LevelsAt.keep (h.lvs t' ht') (fAg _ 24 (by omega) (by omega) (by omega) (by omega))
        (fun r hr => hag r (hmO t' ht' hne r hr)) (fun r hr => hlB r (hmO t' ht' hne r hr))
  have hT := TreesAt.congr h.tr (fAg 2080 264 (by omega) (by omega) (by omega) (by omega))
    (fun r hr => hag r (hmT r hr)) (fun r hr => hlB r (hmT r hr))
  refine ⟨⟨hbd', ht, fun p hp => ?_, hT.1, fun t' ht' => ?_, fun t' ht' => ?_, ⟨hTe ▸ hvT', hTe ▸ heT'⟩,
    by rw [wl, show capAt st'.data.dmem (fa m (1728 + 24 * t)) = capAt st.data.dmem (fa m (1728 + 24 * t)) by
      unfold capAt; rw [h0]]; omega, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (fwo 80 (by omega) (by omega) (by omega) (by omega)).trans
        (h.ws (80, BitVec.ofNat 64 (muP I al be)) (by simp))
    · exact (fwo 400 (by omega) (by omega) (by omega) (by omega)).trans (h.ws (400, fa m 1728) (by simp))
    · exact (fwo 408 (by omega) (by omega) (by omega) (by omega)).trans (h.ws (408, fa m 1752) (by simp))
    · exact (fwo 416 (by omega) (by omega) (by omega) (by omega)).trans (h.ws (416, fa m 1776) (by simp))
    · exact w8
    · exact w112
    · show word st'.data.dmem (fa m 40) = _; rw [w40, wl]
    · exact w56
    · show word st'.data.dmem (fa m 16) = _; rw [w16, hTe, t0]
    · show word st'.data.dmem (fa m 32) = _; rw [w32, hTe, t8]
    · show word st'.data.dmem (fa m 24) = _
      rw [w24, ← hlT]
      unfold lenAt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · by_cases hc : t' = t
    · subst hc; rw [← hdl]; exact hLt
    · exact (hLo t' ht' hc).1
  · rw [fwo _ (by omega) (by omega) (by omega) (by omega), fwo _ (by omega) (by omega) (by omega) (by omega)]
    exact h.roots t' ht'
  · refine Own.perm hown' (((hperm (fun t' => levBlks st'.data.dmem (fa m (1728 + 24 * t'))) hLb
      fun t' ht' hne => (hLo t' ht' hne).2).filter _).trans (List.Perm.of_eq ?_))
    unfold popBlks
    rw [hT.2, hTe]
    have hb : blkR st'.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 16 =
        blkR st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 16 := by
      unfold blkR blkAt capAt; rw [t0, t8]
    rw [hb]
    rfl
  · unfold CT0; rw [hps]; exact h.cont
  · exact hTe

end

end

end X86.Pilot.LeafBalanceRoot
