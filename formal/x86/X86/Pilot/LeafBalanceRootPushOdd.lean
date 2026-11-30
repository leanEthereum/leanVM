module

public import X86.Pilot.LeafBalanceRootPushEven

/-!
# `prove_balance`: the push with `mu` odd (718 to 745), the memory

`pushOdd`: the store's cut from the product's end when `mu` is odd. The walk writes the levels' length back (one more)
and the top's header in the levels' block (its values' header as it was, its runs `{0, 8, 0}`); every other owned
block lies apart from the levels' block. `levSplit`: one tree's levels' blocks among the three's; `flat3_push`: the
three trees' lists with one grown.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem flat3 {α : Type} (h : Nat → List α) : (List.range 3).flatMap h = h 0 ++ (h 1 ++ h 2) := by
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **Three trees' lists with tree `t`'s grown by `x`**: a permutation of the old ones then `x`. -/
theorem flat3_push {α : Type} [DecidableEq α] {f g : Nat → List α} {t : Nat} (ht : t < 3) {x : List α}
    (hg : ∀ t' < 3, g t' = if t' = t then f t' ++ x else f t') :
    ((List.range 3).flatMap g).Perm ((List.range 3).flatMap f ++ x) := by
  rw [flat3, flat3, hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), List.perm_iff_count]
  intro a
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
    simp only [List.count_append, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide,
      show (1 : Nat) ≠ 2 by decide] <;> omega

/-- **One tree's levels' blocks among the three's.** -/
theorem levSplit (d : DataMem) (m : MachineData) {t : Nat} (ht : t < 3) : ∃ X1 X2,
    levsBlks d m = X1 ++ levBlks d (fa m (1728 + 24 * t)) ++ X2 ∧
    ∀ t' < 3, t' ≠ t → ∀ r ∈ levBlks d (fa m (1728 + 24 * t')), r ∈ X1 ++ X2 := by
  have e : levsBlks d m = levBlks d (fa m (1728 + 24 * 0)) ++ (levBlks d (fa m (1728 + 24 * 1)) ++
      levBlks d (fa m (1728 + 24 * 2))) := flat3 _
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · refine ⟨[], levBlks d (fa m (1728 + 24 * 1)) ++ levBlks d (fa m (1728 + 24 * 2)), by rw [e, List.nil_append],
      fun t' ht' hne r hr => ?_⟩
    rcases (by omega : t' = 1 ∨ t' = 2) with rfl | rfl
    · exact List.mem_append_right _ (List.mem_append_left _ hr)
    · exact List.mem_append_right _ (List.mem_append_right _ hr)
  · refine ⟨levBlks d (fa m (1728 + 24 * 0)), levBlks d (fa m (1728 + 24 * 2)), by rw [e, List.append_assoc],
      fun t' ht' hne r hr => ?_⟩
    rcases (by omega : t' = 0 ∨ t' = 2) with rfl | rfl
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ hr
  · refine ⟨levBlks d (fa m (1728 + 24 * 0)) ++ levBlks d (fa m (1728 + 24 * 1)), [],
      by rw [e, List.append_nil, List.append_assoc], fun t' ht' hne r hr => ?_⟩
    rcases (by omega : t' = 0 ∨ t' = 1) with rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ hr)
    · exact List.mem_append_left _ (List.mem_append_right _ hr)

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- **The push with `mu` odd**: the levels' length one more, the top's header rewritten in the levels' block. -/
theorem pushOdd (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {t : Nat} {st st1 : MachineState}
    (h : P718 C I k K m al be t st) (hod : muP I al be % 2 = 1)
    (hlim : LeafBalanceLayer.limFix [(0, 1776 + 24 * t, 1784 + 24 * t)] = true)
    (hpc : st1.pc = Host.addrOf (k + 745))
    (hf : SameOutside st.data.dmem st1.data.dmem
      (fun q => FW m [(0, 1776 + 24 * t, 1784 + 24 * t)] q ∨ InRange (topE st.data.dmem m t) 48 q))
    (hk : Kept st.data.dmem st1.data.dmem) (hrsp : rspOf st1.data = B m)
    (hrbp : reg st1.data .rbp = reg st.data .rbp) (hdf : st1.data.df = st.data.df)
    (hrbx : reg st1.data .rbx = fa m (400 + 8 * t)) (hr13 : reg st1.data .r13 = BitVec.ofNat 64 t)
    (hr15 : reg st1.data .r15 = reg st.data .r15) (hr12 : reg st1.data .r12 = reg st.data .r12)
    (wl : word st1.data.dmem (fa m (1744 + 24 * t)) = word st.data.dmem (fa m 40))
    (w0 : word st1.data.dmem (topE st.data.dmem m t) = word st.data.dmem (fa m 16))
    (w8 : word st1.data.dmem (at' (topE st.data.dmem m t) 8) = word st.data.dmem (fa m 32))
    (w16 : word st1.data.dmem (at' (topE st.data.dmem m t) 16) = word st.data.dmem (fa m 24))
    (w24 : word st1.data.dmem (at' (topE st.data.dmem m t) 24) = 0#64)
    (w40 : word st1.data.dmem (at' (topE st.data.dmem m t) 40) = 0#64) :
    R745 C I k K m al be t st1 := by
  have hpop := h.pop
  have hbd := hpop.bd
  have ht := hpop.lt
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨sNw, -⟩ := LeafBalanceStepKit.stack_ok hpre
  have hSb : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  -- tree `t`'s levels and their block
  have hL := hpop.lvs t ht
  have hpl : popLv I al be t t = (levelsT I al be t).dropLast := by simp [popLv]
  have hlen : lenAt st.data.dmem (fa m (1728 + 24 * t)) = (popLv I al be t t).length := hL.2.1
  have hcap := hpop.cap
  have hc0 : capAt st.data.dmem (fa m (1728 + 24 * t)) ≠ 0 := by omega
  have hcO := hL.1.capOk
  obtain ⟨-, -, bM, bN, -, -⟩ := hL.1.own hc0
  have hown : Own K m st.data.dmem (popBlks st.data.dmem m t) := hpop.own
  have hS : Apart (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (capAt st.data.dmem (fa m (1728 + 24 * t)) * 48)
      (Stack K m).1 (Stack K m).2 := by
    have hm : blkR st.data.dmem (fa m (1728 + 24 * t)) 48 ∈ popBlks st.data.dmem m t :=
      List.mem_append_left _ (List.mem_append_right _ (mem_levs ht (mem_lev_blk _ _)))
    have := Own.apart hown hm (by simp only [blkR, blkAt_eq]; omega) (b := Stack K m) (by simp) hSb
    simpa only [blkR, blkAt_eq] using this
  have bN' : (ptrAt st.data.dmem (fa m (1728 + 24 * t))).toNat +
      capAt st.data.dmem (fa m (1728 + 24 * t)) * 48 ≤ 2 ^ 64 := bN
  have hTn : (topE st.data.dmem m t).toNat = (ptrAt st.data.dmem (fa m (1728 + 24 * t))).toNat +
      48 * lenAt st.data.dmem (fa m (1728 + 24 * t)) :=
    X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hTin : ∀ q, InRange (topE st.data.dmem m t) 48 q →
      InRange (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (capAt st.data.dmem (fa m (1728 + 24 * t)) * 48) q :=
    fun q hq => by
      rw [X86.Sym.inRange_iff (by omega)] at hq
      rw [X86.Sym.inRange_iff bN]
      omega
  have hTS : ∀ q, InRange (topE st.data.dmem m t) 48 q → ¬InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    LeafBalanceStepKit.apart_notIn hS bN sNw (hTin q hq)
  have fS : ∀ q : BitVec 64, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 2368 →
      InRange (Stack K m).1 (Stack K m).2 q := fun q h1 h2 => by
    rw [inStack_iff hpre, g4, g5]; omega
  -- the bytes written
  have hW : ∀ q, (FW m [(0, 1776 + 24 * t, 1784 + 24 * t)] q ∨ InRange (topE st.data.dmem m t) 48 q) →
      InRange (Stack K m).1 (Stack K m).2 q ∨ ∃ r ∈ popBlks st.data.dmem m t, InRange r.1 r.2 q := by
    rintro q (hx | hx)
    · exact .inl (fwF_stack hpre hK hlim hx)
    · refine .inr ⟨blkR st.data.dmem (fa m (1728 + 24 * t)) 48,
        List.mem_append_left _ (List.mem_append_right _ (mem_levs ht (mem_lev_blk _ _))), ?_⟩
      simp only [blkR, blkAt_eq]
      exact hTin q hx
  have hmiss := fun q hq => owned_miss hpre hbd hown (hW q hq)
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => (hmiss _ hx).2.1 (inRange_add base_nw hi)
  have hb1 : Body K m st1 := by
    refine Body.ownedKeep hpre hbd hown hW hf hk (fun p hp i hi hx => ?_) (fun p hp i hi hx => ?_) hrsp
      (hrbp.trans hbd.rbp) (hdf.trans hbd.df)
    · rcases hx with hx | hx
      · exact fwF_sv hpre hK hlim p hp i hi hx
      · exact hTS _ hx (sv_stack hpre p hp i hi)
    · rcases hx with hx | hx
      · exact fwF_fix hpre hK hlim p hp i hi hx
      · exact hTS _ hx (fix_stack hpre hK p hp i hi)
  -- the frame
  have fAg : ∀ o n, o + n ≤ 2368 → (o + n ≤ 1744 + 24 * t ∨ 1752 + 24 * t ≤ o) →
      Ag st.data.dmem st1.data.dmem (fa m o) n := fun o n h1 h2 q hq => by
    refine hf q ?_
    rw [inF_iff hpre (by omega)] at hq
    rintro (⟨p, hp, l1, l2⟩ | hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [] at l1 l2
      omega
    · exact hTS q hx (fS q (by omega) (by omega))
  have fwo : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 1744 + 24 * t ∨ 1752 + 24 * t ≤ o) →
      word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o h1 h2 => by
    have := (fAg o 8 h1 h2).word (o := 0) (by decide); rwa [at_zero] at this
  -- the other owned blocks lie apart from tree `t`'s levels' block
  obtain ⟨X1, X2, hsp, hX⟩ := levSplit st.data.dmem m ht
  have hpb : popBlks st.data.dmem m t = (treeBlks st.data.dmem (fa m 2080) ++ X1) ++
      (ptrAt st.data.dmem (fa m (1728 + 24 * t)), capAt st.data.dmem (fa m (1728 + 24 * t)) * 48) ::
      ((List.range (lenAt st.data.dmem (fa m (1728 + 24 * t)))).flatMap (fun i =>
        lvBlks st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * i))) ++ X2 ++
        [blkR st.data.dmem (topE st.data.dmem m t) 16]) := by
    unfold popBlks
    rw [show ((List.range 3).flatMap fun t' => levBlks st.data.dmem (fa m (1728 + 24 * t'))) =
      levsBlks st.data.dmem m from rfl, hsp]
    unfold levBlks
    simp only [blkR, blkAt_eq, List.append_assoc, List.cons_append]
  have hown' := hpb ▸ hown
  have hsepB := LeafBalanceFree.Own.around hown'
  have hagO : ∀ r ∈ (treeBlks st.data.dmem (fa m 2080) ++ X1) ++
      ((List.range (lenAt st.data.dmem (fa m (1728 + 24 * t)))).flatMap (fun i =>
        lvBlks st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * i))) ++ X2 ++
        [blkR st.data.dmem (topE st.data.dmem m t) 16]), Ag st.data.dmem st1.data.dmem r.1 r.2 := by
    intro r hr q hq
    have h0 : r.2 ≠ 0 := by unfold InRange at hq; omega
    have hr' : r ∈ (treeBlks st.data.dmem (fa m 2080) ++ X1) ++
        (ptrAt st.data.dmem (fa m (1728 + 24 * t)), capAt st.data.dmem (fa m (1728 + 24 * t)) * 48) ::
        ((List.range (lenAt st.data.dmem (fa m (1728 + 24 * t)))).flatMap (fun i =>
          lvBlks st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * i))) ++ X2 ++
          [blkR st.data.dmem (topE st.data.dmem m t) 16]) := by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    obtain ⟨-, -, rN⟩ := hown'.live r hr' h0
    refine hf q ?_
    rintro (hx | hx)
    · exact LeafBalanceStepKit.apart_notIn (Own.apart hown' hr' h0 (b := Stack K m) (by simp) hSb) rN sNw hq
        (fwF_stack hpre hK hlim hx)
    · exact LeafBalanceFree.notIn_of_sep (hsepB r hr) rN bN hq (by simp only []; omega) (hTin q hx)
  have mT : ∀ r ∈ treeBlks st.data.dmem (fa m 2080), Ag st.data.dmem st1.data.dmem r.1 r.2 := fun r hr =>
    hagO r (by simp [hr])
  have mO : ∀ t' < 3, t' ≠ t → ∀ r ∈ levBlks st.data.dmem (fa m (1728 + 24 * t')),
      Ag st.data.dmem st1.data.dmem r.1 r.2 := fun t' ht' hne r hr => by
    refine hagO r ?_
    rcases List.mem_append.mp (hX t' ht' hne r hr) with h' | h' <;> simp [h']
  have mE : ∀ i < lenAt st.data.dmem (fa m (1728 + 24 * t)),
      ∀ r ∈ lvBlks st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * i)),
      Ag st.data.dmem st1.data.dmem r.1 r.2 := fun i hi r hr =>
    hagO r (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hr⟩))))
  have mV : Ag st.data.dmem st1.data.dmem (ptrAt st.data.dmem (topE st.data.dmem m t))
      (capAt st.data.dmem (topE st.data.dmem m t) * 16) := by
    have := hagO _ (by simp : blkR st.data.dmem (topE st.data.dmem m t) 16 ∈ _)
    simpa only [blkR, blkAt_eq] using this
  -- the trees' fields
  have hT := TreesAt.congr hpop.tr (fAg 2080 264 (by omega) (by omega)) mT (fun _ _ _ => hlv _)
  -- the top pushed back alone
  obtain ⟨hv, he⟩ := hpop.top
  have hlT : lenAt st.data.dmem (topE st.data.dmem m t) = (valsT I al be t).length := by
    rw [← he]; unfold vecE esAt; simp
  have hvO := hv.capOk
  have hvL := hv.le
  have ws16 : word st.data.dmem (fa m 16) = word st.data.dmem (topE st.data.dmem m t) :=
    hpop.ws (16, word st.data.dmem (topE st.data.dmem m t)) (by simp)
  have ws32 : word st.data.dmem (fa m 32) = ptrAt st.data.dmem (topE st.data.dmem m t) :=
    hpop.ws (32, ptrAt st.data.dmem (topE st.data.dmem m t)) (by simp)
  have ws24 : word st.data.dmem (fa m 24) = BitVec.ofNat 64 (valsT I al be t).length :=
    hpop.ws (24, BitVec.ofNat 64 (valsT I al be t).length) (by simp)
  have ws40 : word st.data.dmem (fa m 40) = BitVec.ofNat 64 (lenAt st.data.dmem (fa m (1728 + 24 * t)) + 1) :=
    hpop.ws (40, BitVec.ofNat 64 (lenAt st.data.dmem (fa m (1728 + 24 * t)) + 1)) (by simp)
  have w16' : lenAt st1.data.dmem (topE st.data.dmem m t) = lenAt st.data.dmem (topE st.data.dmem m t) := by
    rw [hlT]
    unfold lenAt
    rw [show topE st.data.dmem m t + BitVec.ofNat 64 16 = at' (topE st.data.dmem m t) 16 from rfl, w16, ws24,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨hTop, hTb⟩ := lvTop hv he (w0.trans ws16) (w8.trans ws32)
    w16' mV (fun _ => hlv _) w24 w40
  -- tree `t`'s levels one longer
  have hTe : topE st.data.dmem m t =
      at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * (popLv I al be t t).length) := by
    unfold topE; rw [hlen]
  have h16 : lenAt st1.data.dmem (fa m (1728 + 24 * t)) = (popLv I al be t t).length + 1 := by
    unfold lenAt
    rw [fa_add, show 1728 + 24 * t + 16 = 1744 + 24 * t by omega, wl, ws40, BitVec.toNat_ofNat, ← hlen]
    exact Nat.mod_eq_of_lt (by omega)
  have hel : ∀ i < (popLv I al be t t).length,
      Ag st.data.dmem st1.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * i)) 48 :=
    fun i hi q hq => by
      have hin : InRange (ptrAt st.data.dmem (fa m (1728 + 24 * t)))
          (capAt st.data.dmem (fa m (1728 + 24 * t)) * 48) q := StackOpenPs.inR_shift hq (by omega)
      refine hf q ?_
      rintro (hx | hx)
      · exact LeafBalanceStepKit.apart_notIn hS bN sNw hin (fwF_stack hpre hK hlim hx)
      · have e : (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * i)).toNat =
            (ptrAt st.data.dmem (fa m (1728 + 24 * t))).toNat + 48 * i := X86.Sym.toNat_add_ofNat _ _ (by omega)
        rw [X86.Sym.inRange_iff (by omega)] at hq hx
        omega
  obtain ⟨hLt, hLb⟩ := levelsPush hL (by omega) (fwo _ (by omega) (by omega))
    (by unfold ptrAt; rw [fa_add]; exact fwo _ (by omega) (by omega)) h16 (fun _ => hlv _) (bM.of_kept hk) hel
    (fun i hi => mE i (by omega)) (fun _ _ _ _ _ => hlv _) (hTe ▸ hTop)
  have hLe : (popLv I al be t t) ++ [(valsT I al be t, [])] = pushLv I al be t t := by
    simp [pushLv, stackOf, hod, hpl, valsT]
  -- the other trees' levels
  have hLo : ∀ t' < 3, t' ≠ t → LevelsAt st1.data.dmem (fa m (1728 + 24 * t')) (pushLv I al be t t') ∧
      levBlks st1.data.dmem (fa m (1728 + 24 * t')) = levBlks st.data.dmem (fa m (1728 + 24 * t')) :=
    fun t' ht' hne => by
      have e : popLv I al be t t' = pushLv I al be t t' := by
        unfold popLv pushLv
        by_cases h1 : t' < t
        · simp only [h1, ↓reduceIte, show t' ≤ t by omega]
        · simp only [h1, hne, ↓reduceIte, show ¬t' ≤ t by omega]
      rw [← e]
      exact LevelsAt.keep (hpop.lvs t' ht') (fAg _ 24 (by omega) (by omega)) (mO t' ht' hne) (fun _ _ _ => hlv _)
  -- the prover state
  have hag : ∀ q, PsBytes st.data.dmem (psR m) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hmiss q hx).2.2.1 hq
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hmiss q hx).1 (StackOpenPs.inR_shift hq (by decide))
  have hownK := Own.keepK hown hlv hk (fun q h => (ConstraintsProvePs.psBytes_congr hag q).mp h)
    fun q h => (LeafBalanceStepKit.psCap_congr hh q).mp h
  refine ⟨hpc, hb1, ht, hrbx, hr13, hr15.trans h.r15, hr12.trans h.r12, fun p hp => ?_, hT.1, fun t' ht' => ?_,
    fun t' ht' => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (fwo 80 (by omega) (by omega)).trans (hpop.ws (80, BitVec.ofNat 64 (muP I al be)) (by simp))
    · exact (fwo 400 (by omega) (by omega)).trans (hpop.ws (400, fa m 1728) (by simp))
    · exact (fwo 408 (by omega) (by omega)).trans (hpop.ws (408, fa m 1752) (by simp))
    · exact (fwo 416 (by omega) (by omega)).trans (hpop.ws (416, fa m 1776) (by simp))
  · by_cases hc : t' = t
    · subst hc; rw [← hLe]; exact hLt
    · exact (hLo t' ht' hc).1
  · rw [fwo _ (by omega) (by omega), fwo _ (by omega) (by omega)]; exact hpop.roots t' ht'
  · refine Own.perm hownK ?_
    rw [hT.2]
    have hg : ∀ t' < 3, levBlks st1.data.dmem (fa m (1728 + 24 * t')) =
        if t' = t then levBlks st.data.dmem (fa m (1728 + 24 * t')) ++ lvBlks st1.data.dmem (topE st.data.dmem m t)
        else levBlks st.data.dmem (fa m (1728 + 24 * t')) := fun t' ht' => by
      by_cases hc : t' = t
      · subst hc; simp only [↓reduceIte]; rw [hLb, ← hTe]
      · simp only [hc, ↓reduceIte]; exact (hLo t' ht' hc).2
    have hp2 := ((flat3_push ht hg).append_left (treeBlks st.data.dmem (fa m 2080))).filter (fun r => r.2 != 0)
    have hz : nz [(ptrAt st1.data.dmem (at' (topE st.data.dmem m t) 24), 0)] = [] := nz_zero rfl
    have eq : nz (treeBlks st.data.dmem (fa m 2080) ++ ((List.range 3).flatMap
        (fun t' => levBlks st.data.dmem (fa m (1728 + 24 * t'))) ++
        lvBlks st1.data.dmem (topE st.data.dmem m t))) = nz (popBlks st.data.dmem m t) := by
      rw [hTb]
      unfold popBlks
      simp only [nz_append, nz_cons _ [(ptrAt st1.data.dmem (at' (topE st.data.dmem m t) 24), 0)], hz,
        List.append_nil, List.append_assoc]
    have hp3 : (nz (treeBlks st.data.dmem (fa m 2080) ++ ((List.range 3).flatMap
        (fun t' => levBlks st1.data.dmem (fa m (1728 + 24 * t')))))).Perm
        (nz (treeBlks st.data.dmem (fa m 2080) ++ ((List.range 3).flatMap
        (fun t' => levBlks st.data.dmem (fa m (1728 + 24 * t'))) ++
        lvBlks st1.data.dmem (topE st.data.dmem m t)))) := hp2
    rw [eq] at hp3
    exact hp3.symm
  · unfold CT0; rw [StackOpenPs.psOf_congr hag]; exact hpop.cont

end

end

end X86.Pilot.LeafBalanceRoot
