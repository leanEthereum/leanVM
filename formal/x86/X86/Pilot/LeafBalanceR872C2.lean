module

public import X86.Pilot.LeafBalanceR872C1

/-!
# `prove_balance`: `SplitEq`'s high half (891 to 898)

`M898`: back from `eq_table(&point[j + 1 + lo..])` into frame 1840. `toM898`: from `M891`'s walk `w891` and the call.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt eAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **Back from `eq_table` of `SplitEq`'s high half** (898): R12 the low half's coordinates, R13 frame 1816. -/
structure M898 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 898)
  rc : RC C I K m al be point ls lam j r L chi st
  lt : j < point.length
  r12 : reg st.data .r12 = BitVec.ofNat 64 (min (point.length - (j + 1)) 10)
  r13 : reg st.data .r13 = fa m 1816
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  ws : WordsAt st.data.dmem (B m) [(16, BitVec.ofNat 64 j), (56, ptrAt st.data.dmem (fa m 376))]
  sp : ∀ t < 3, VecAt st.data.dmem (fa m (544 + 24 * t)) 16
  lo : VecAt st.data.dmem (fa m 1816) 16 ∧ vecE st.data.dmem (fa m 1816) = (splitEq (point.drop (j + 1))).lo
  hi : VecAt st.data.dmem (fa m 1840) 16 ∧ vecE st.data.dmem (fa m 1840) = (splitEq (point.drop (j + 1))).hi
  own : Own K m st.data.dmem (blkR st.data.dmem (fa m 1840) 16 :: (rcBlks st.data.dmem m ++
    (blkR st.data.dmem (fa m 1816) 16 :: spBlks st.data.dmem m)))

variable {C I k K} {D : Nat} {m : MachineData}

/-- `w891`'s writes: the return slot. -/
def limC2 : List (Nat × Nat × Nat) := [(0, 24, 32)]

/-- **`eq_table`'s precondition at the second call.** -/
theorem pre898 (hKe : D + 640 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 : MachineState} (h : M891 C I k K m al be point ls lam j r L chi st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limC2)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24) (hdf1 : st1.data.df = st.data.df)
    (hdi : reg st1.data .rdi = fa m 1840)
    (hsi : reg st1.data .rsi = word st.data.dmem (fa m 88) +
      BitVec.ofNat 64 (16 * (j + 1 + min (point.length - (j + 1)) 10)))
    (hdx : reg st1.data .rdx = BitVec.ofNat 64 (point.length - (j + 1) - min (point.length - (j + 1)) 10))
    : EqTab.Pre D st1.data := by
  have hrc := h.rc
  have hbd := hrc.bd
  have hj := h.lt
  have hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++
      (blkR st.data.dmem (fa m 1816) 16 :: spBlks st.data.dmem m)) :=
    Own.perm h.own (List.Perm.filter _ List.perm_middle.symm)
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  have hlim : limOk limC2 = true := by decide
  -- the point's block
  have h0 : 16 * (word st.data.dmem (fa m 128)).toNat ≠ 0 := by have := hrc.pt.2.1; omega
  obtain ⟨-, pM, pN⟩ := hown.live _ mem_rc_pt h0
  have hs0 : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  have pS := Own.apart hown mem_rc_pt h0 (b := Stack K m) (by simp) hs0
  have pG := hrc.pg (by omega)
  have pcap := hrc.pt.2.1
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hn2 : EqTableSerial.nOf st1.data = point.length - (j + 1) - min (point.length - (j + 1)) 10 := by
    show (reg st1.data .rdx).toNat = _
    unfold NoWrap at pN
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn48 : EqTableSerial.nOf st1.data ≤ 48 := by
    have := hrc.pb.2; have := List.length_pos_iff.mpr hrc.pb.1; rw [hn2]; omega
  refine etPre hpre hKe hbd hlim hf1 hk1 hs1 hdf1 (o := 1840) (by decide) hdi hn48 pM pN pS pG (by omega) ?_
  rw [show EqTableSerial.rP st1.data = _ from hsi, hn2]
  rcases rp_cases (a := j + 1 + min (point.length - (j + 1)) 10)
    (n := point.length - (j + 1) - min (point.length - (j + 1)) 10) pN (by omega) with e | ⟨e1, e2⟩
  · exact .inl ⟨by rw [e]; omega, by rw [e]; omega⟩
  · exact .inr ⟨e1, e2⟩

/-- **Back from the second `eq_table`**: `M898`, given `w891`'s call leaf and the call's postcondition. -/
theorem toM898 (hKe : D + 640 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 st2 : MachineState} (h : M891 C I k K m al be point ls lam j r L chi st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limC2)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24) (hrbp1 : reg st1.data .rbp = reg st.data .rbp)
    (hdf1 : st1.data.df = st.data.df) (hdi : reg st1.data .rdi = fa m 1840)
    (hsi : reg st1.data .rsi = word st.data.dmem (fa m 88) +
      BitVec.ofNat 64 (16 * (j + 1 + min (point.length - (j + 1)) 10)))
    (hdx : reg st1.data .rdx = BitVec.ofNat 64 (point.length - (j + 1) - min (point.length - (j + 1)) 10))
    (h12 : reg st1.data .r12 = reg st.data .r12) (h13 : reg st1.data .r13 = reg st.data .r13)
    (h14 : reg st1.data .r14 = reg st.data .r14)
    (hpc2 : st2.pc = Host.addrOf (k + 898)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hpre1 : EqTab.Pre D st1.data) (hq : EqTab.Post D st1.data st2.data) :
    M898 C I k K m al be point ls lam j r L chi st2 := by
  have hrc := h.rc
  have hbd := hrc.bd
  have hj := h.lt
  have hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++
      (blkR st.data.dmem (fa m 1816) 16 :: spBlks st.data.dmem m)) :=
    Own.perm h.own (List.Perm.filter _ List.perm_middle.symm)
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  have hlim : limOk limC2 = true := by decide
  have hlR : limR limC2 = true := by decide
  -- the point's block
  have h0 : 16 * (word st.data.dmem (fa m 128)).toNat ≠ 0 := by have := hrc.pt.2.1; omega
  obtain ⟨-, pM, pN⟩ := hown.live _ mem_rc_pt h0
  have hs0 : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  have pS := Own.apart hown mem_rc_pt h0 (b := Stack K m) (by simp) hs0
  have pG := hrc.pg (by omega)
  have pcap := hrc.pt.2.1
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hn2 : EqTableSerial.nOf st1.data = point.length - (j + 1) - min (point.length - (j + 1)) 10 := by
    show (reg st1.data .rdx).toNat = _
    unfold NoWrap at pN
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn48 : EqTableSerial.nOf st1.data ≤ 48 := by
    have := hrc.pb.2; have := List.length_pos_iff.mpr hrc.pb.1; rw [hn2]; omega
  have hsv2 := hq.2.2.2.2.2.2.2.2.2
  obtain ⟨hrc2, hrcE, hown2, hagL, pV, pE, -, hfr2, hps2⟩ := etAfter hpre hKe hrc hown hlim hlR hf1 hk1 hs1 hrbp1
    hdf1 (o := 1840) (Or.inr rfl) hdi hpre1 hn48 hq hsp2
  -- frame bytes kept
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have kb2 : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 1840 →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q q1 q2 => hfr2 q fun hx => by
    have hS : InRange (Stack K m).1 (Stack K m).2 q := by rw [inStack_iff hpre, g4, g5]; omega
    rcases hx with hx | hx | hx | hx
    · rw [inF_iff hpre (by decide)] at hx; omega
    · omega
    · exact LeafBalanceStepKit.stack_notBase hpre hS hx
    · have := (part_ok fM fN hk1 (b := q) (n := 1) (by rw [e0]; omega) (by rw [e0]; omega)).1 0 (by decide)
      rw [BitVec.add_zero, hx] at this; exact absurd this (by decide)
  have kb1 : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 2368 →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q q1 q2 => hf1 q fun ⟨w, hw, a1, a2⟩ => by
    simp only [limC2, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; simp only [] at a1 a2; omega
  have fw : ∀ o, o + 8 ≤ 1840 → ∀ i < 8, (fa m o + BitVec.ofNat 64 i).toNat = (B m).toNat + (o + i) :=
    fun o ho i hi => by rw [fa_add, fa_toNat hpre (by omega)]
  have w21 : ∀ o, o + 8 ≤ 1840 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    word_congr fun i hi => by
      rw [kb2 _ (by rw [fw o ho i hi]; omega) (by rw [fw o ho i hi]; omega),
        kb1 _ (by rw [fw o ho i hi]; omega) (by rw [fw o ho i hi]; omega)]
  have ag : ∀ o, o + 24 ≤ 1840 → Ag st.data.dmem st2.data.dmem (fa m o) 24 := fun o ho q hq => by
    rw [inF_iff hpre (by omega)] at hq
    rw [kb2 q (by omega) (by omega), kb1 q (by omega) (by omega)]
  have hmZ : ∀ x, x ∈ blkR st.data.dmem (fa m 1816) 16 :: spBlks st.data.dmem m →
      x ∈ rcBlks st.data.dmem m ++ (blkR st.data.dmem (fa m 1816) 16 :: spBlks st.data.dmem m) :=
    fun x hx => List.mem_append_right _ hx
  -- the spare buffers and the low half
  have hsp : ∀ t < 3, VecAt st2.data.dmem (fa m (544 + 24 * t)) 16 ∧
      blkR st2.data.dmem (fa m (544 + 24 * t)) 16 = blkR st.data.dmem (fa m (544 + 24 * t)) 16 := fun t ht => by
    have hmem := hmZ _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))
    have hv := vec16_keep (h.sp t ht) (ag _ (by omega)) (hagL _ hmem).1 (hagL _ hmem).2
    exact ⟨hv.1, hv.2.2.1⟩
  have hlo := vec16_keep h.lo.1 (ag 1816 (by decide)) (hagL _ (hmZ _ (List.mem_cons_self ..))).1
    (hagL _ (hmZ _ (List.mem_cons_self ..))).2
  have hspE : spBlks st2.data.dmem m = spBlks st.data.dmem m :=
    List.map_congr_left fun t ht => (hsp t (List.mem_range.mp ht)).2
  have h376 : ptrAt st2.data.dmem (fa m 376) = ptrAt st.data.dmem (fa m 376) := by
    unfold ptrAt; rw [fa_add]; exact w21 384 (by decide)
  -- the high half's coordinates
  have hag1 : Ag st.data.dmem st1.data.dmem (word st.data.dmem (fa m 88) +
      BitVec.ofNat 64 (16 * (j + 1 + min (point.length - (j + 1)) 10)))
      (16 * (point.length - (j + 1) - min (point.length - (j + 1)) 10)) := fun q hq => hf1 q fun hx => by
    have hS := fw_stack hpre (by omega) hlim hx
    rw [inStack_iff hpre, g4, g5] at hS
    rcases rp_cases (a := j + 1 + min (point.length - (j + 1)) 10)
      (n := point.length - (j + 1) - min (point.length - (j + 1)) 10) pN (by omega) with e | ⟨e1, -⟩
    · unfold NoWrap at pN
      rw [X86.Sym.inRange_iff (by rw [e]; omega), e] at hq
      unfold Apart at pS
      rw [g4, g5] at pS
      omega
    · unfold InRange at hq; omega
  have hval : esAt st1.data.dmem (EqTableSerial.rP st1.data) (EqTableSerial.nOf st1.data) =
      (point.drop (j + 1)).drop (min (point.drop (j + 1)).length 10) := by
    rw [show EqTableSerial.rP st1.data = _ from hsi, hn2, esAt_ag (Nat.le_refl _) hag1]
    exact hi_args st.data.dmem _ hrc.pt.1 hj
  refine ⟨hpc2, hrc2, hj, (hsv2.1 .r12 rfl).trans (h12.trans h.r12), (hsv2.1 .r13 rfl).trans (h13.trans h.r13),
    (hsv2.1 .r14 rfl).trans (h14.trans h.r14), fun p hp => ?_, fun t ht => (hsp t ht).1,
    ⟨hlo.1, hlo.2.1.trans h.lo.2⟩, ⟨pV, by rw [pE, hval]; rfl⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (w21 16 (by decide)).trans (h.ws (16, BitVec.ofNat 64 j) (by simp))
    · show word st2.data.dmem (fa m 56) = _
      rw [h376, w21 56 (by decide)]
      exact h.ws (56, _) (by simp)
  · rw [hrcE, hspE, hlo.2.2.1]
    exact hown2

end

end

end X86.Pilot.LeafBalanceRound
