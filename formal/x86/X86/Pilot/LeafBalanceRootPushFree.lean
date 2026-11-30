module

public import X86.Pilot.LeafBalanceRootPushOdd

/-!
# `prove_balance`: the push with `mu` even and a values' block (718 to 727 to 745), the memory

`Mid`: what the store's cut holds of memory. `toR745`: the store's cut from `Mid` through a walk writing nothing.
`freeVals`: the top's values' block freed by `free` (its precondition, and after it `Mid` with the other blocks kept).
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceFree
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

variable (C I K) in
/-- **The store's cut's memory** (tree `t`'s top pushed back or freed). -/
structure Mid (m : MachineData) (al : List V) (be : V) (t : Nat) (st : MachineState) : Prop where
  bd : Body K m st
  ws : WordsAt st.data.dmem (B m) [(80, BitVec.ofNat 64 (muP I al be)), (400, fa m 1728), (408, fa m 1752),
    (416, fa m 1776)]
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t' < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t')) (pushLv I al be t t')
  roots : ∀ t' < t, pair (word st.data.dmem (fa m (680 + 16 * t'))) (word st.data.dmem (fa m (672 + 16 * t'))) =
    rootT I al be t'
  own : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m)
  cont : CT0 C I m (afterLeaves C I al be) st.data.dmem

/-- **The store's cut** from its memory through a walk writing nothing. -/
theorem toR745 (hpre : Pre C I K m) {al : List V} {be : V} {t : Nat} {st st1 : MachineState}
    (h : Mid C I K m al be t st) (ht : t < 3) (hpc : st1.pc = Host.addrOf (k + 745))
    (hf : SameOutside st.data.dmem st1.data.dmem (FW m [])) (hk : Kept st.data.dmem st1.data.dmem)
    (hrsp : rspOf st1.data = B m) (hrbp : reg st1.data .rbp = reg st.data .rbp) (hdf : st1.data.df = st.data.df)
    (hrbx : reg st1.data .rbx = fa m (400 + 8 * t)) (hr13 : reg st1.data .r13 = BitVec.ofNat 64 t)
    (hr15 : reg st1.data .r15 = FieldPowers.lo (rootT I al be t))
    (hr12 : reg st1.data .r12 = FieldPowers.hi (rootT I al be t)) :
    R745 C I k K m al be t st1 := by
  have hno : ∀ q, ¬FW m [] q := fun q ⟨p, hp, _⟩ => absurd hp (by simp)
  have hown : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m ++ []) := by
    rw [List.append_nil]; exact h.own
  obtain ⟨hb1, hL1, hT1, hO1, -, hps1⟩ := levKeep hpre h.bd h.lvs h.tr hown (W := FW m [])
    (fun q hq => absurd hq (hno q)) (fun _ _ _ _ hx => hno _ hx) (fun _ _ _ _ hx => hno _ hx)
    (fun q hq => absurd hq (hno q)) hf hk hrsp hrbp hdf
  have fw : ∀ o, word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o =>
    hf.word fun _ _ hx => hno _ hx
  refine ⟨hpc, hb1, ht, hrbx, hr13, hr15, hr12, fun p hp => ?_, hT1, hL1, fun t' ht' => ?_, ?_, ?_⟩
  · rw [show B m + BitVec.ofNat 64 p.1 = fa m p.1 from rfl, fw]; exact h.ws p hp
  · rw [fw, fw]; exact h.roots t' ht'
  · rw [List.append_nil] at hO1; exact hO1
  · unfold CT0; rw [hps1]; exact h.cont

/-- **The top's values' block freed**: `free`'s precondition at the call, and after it `Mid`. -/
theorem freeVals (hpre : Pre C I K m) (hK : 32 ≤ K) {al : List V} {be : V} {t : Nat} {st : MachineState}
    {d1 : MachineData} (h : P718 C I k K m al be t st) (hev : muP I al be % 2 = 0)
    (hcap : capAt st.data.dmem (topE st.data.dmem m t) ≠ 0)
    (hf1 : SameOutside st.data.dmem d1.dmem (FW m [(0, 24, 32)])) (hk1 : Kept st.data.dmem d1.dmem)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdi : reg d1 .rdi = ptrAt st.data.dmem (topE st.data.dmem m t))
    (hrbp1 : reg d1 .rbp = reg st.data .rbp) (hdf1 : d1.df = st.data.df) :
    FreePre d1 ∧ ∀ st2 : MachineState, FreePost d1 st2.data → rspOf st2.data = B m →
      (∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) ∧ Mid C I K m al be t st2 := by
  have hpop := h.pop
  have hbd := hpop.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨sNw, -⟩ := LeafBalanceStepKit.stack_ok hpre
  have hSb : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  obtain ⟨hv, -⟩ := hpop.top
  obtain ⟨o1, -, -, o3, o5, -⟩ := hv.own hcap
  have hown : Own K m st.data.dmem ((treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m) ++
      (ptrAt st.data.dmem (topE st.data.dmem m t), capAt st.data.dmem (topE st.data.dmem m t) * 16) :: []) := by
    have ho := hpop.own
    unfold popBlks at ho
    simp only [blkR, blkAt, hcap, ite_false] at ho
    exact ho
  have hn : capAt st.data.dmem (topE st.data.dmem m t) * 16 ≠ 0 := Nat.mul_ne_zero hcap (by decide)
  have hmem := List.mem_append_right (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m)
    (List.mem_singleton_self (ptrAt st.data.dmem (topE st.data.dmem m t),
      capAt st.data.dmem (topE st.data.dmem m t) * 16))
  refine ⟨freePre hpre hK hbd hown hmem hn o5 (lim := [(0, 24, 32)]) (by decide) hf1 hk1 hs1 hdi hdf1,
    fun st2 hq hrsp2 => ?_⟩
  obtain ⟨hb2, hcs, hf, hl, hownK, hag, hpsA⟩ := afterFree hpre hK hbd hown hn o1 (lim := [(0, 24, 32)])
    (by decide) hf1 hk1 hs1 hdi hrbp1 hdf1 hq hrsp2
  rw [List.append_nil] at hownK hag
  have hown0 : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m) :=
    Own.sub hown (List.sublist_append_left _ _)
  have hlB := liveB hl hown0 hag
  -- the frame is kept
  have fAg : ∀ o n, o + n ≤ 2368 → Ag st.data.dmem st2.data.dmem (fa m o) n := fun o n hon q hq => hf q fun hx => by
    rw [inF_iff hpre (by omega)] at hq
    have hS : InRange (Stack K m).1 (Stack K m).2 q := by rw [inStack_iff hpre, g4, g5]; omega
    obtain ⟨e0, -⟩ := b0_toNat hpre hK
    rcases hx with ⟨p, hp, l1, l2⟩ | h1 | h1 | h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [] at l1 l2
      omega
    · exact LeafBalanceStepKit.apart_notIn (Own.apart hown hmem hn (b := Stack K m) (by simp) hSb) o3 sNw h1 hS
    · exact LeafBalanceStepKit.stack_notBase hpre hS h1
    · have := (win_bw hpre hK hs1 (q := q) (by unfold InRange at h1 ⊢; omega)).2
      omega
  have fw : ∀ o, o + 8 ≤ 2368 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho => by
    have := (fAg o 8 ho).word (o := 0) (by decide); rwa [at_zero] at this
  have mT : ∀ r ∈ treeBlks st.data.dmem (fa m 2080),
      r ∈ treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m := fun r hr => List.mem_append_left _ hr
  have mL : ∀ t' < 3, ∀ r ∈ levBlks st.data.dmem (fa m (1728 + 24 * t')),
      r ∈ treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m :=
    fun t' ht r hr => List.mem_append_right _ (mem_levs ht hr)
  have hT := TreesAt.congr hpop.tr (fAg 2080 264 (by omega)) (fun r hr => hag r (mT r hr))
    (fun r hr => hlB r (mT r hr))
  have hL : ∀ t' < 3, LevelsAt st2.data.dmem (fa m (1728 + 24 * t')) (pushLv I al be t t') ∧
      levBlks st2.data.dmem (fa m (1728 + 24 * t')) = levBlks st.data.dmem (fa m (1728 + 24 * t')) :=
    fun t' ht => by
      rw [← popLv_even hev]
      exact LevelsAt.keep (hpop.lvs t' ht) (fAg _ 24 (by omega)) (fun r hr => hag r (mL t' ht r hr))
        (fun r hr => hlB r (mL t' ht r hr))
  have hls : levsBlks st2.data.dmem m = levsBlks st.data.dmem m :=
    flatMap_congr' fun t' ht => (hL t' (List.mem_range.mp ht)).2
  refine ⟨hcs, hb2, fun p hp => ?_, hT.1, fun t' ht => (hL t' ht).1, fun t' ht' => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (fw 80 (by omega)).trans (hpop.ws (80, BitVec.ofNat 64 (muP I al be)) (by simp))
    · exact (fw 400 (by omega)).trans (hpop.ws (400, fa m 1728) (by simp))
    · exact (fw 408 (by omega)).trans (hpop.ws (408, fa m 1752) (by simp))
    · exact (fw 416 (by omega)).trans (hpop.ws (416, fa m 1776) (by simp))
  · have := hpop.lt
    rw [fw _ (by omega), fw _ (by omega)]; exact hpop.roots t' ht'
  · rw [hT.2, hls]; exact hownK
  · unfold CT0; rw [StackOpenPs.psOf_congr hpsA]; exact hpop.cont

end

end

end X86.Pilot.LeafBalanceRoot
