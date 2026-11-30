module

public import X86.Pilot.LeafBalanceR872Mid

/-!
# `prove_balance`: `SplitEq`'s low half (872 to 891)

`pre1`: `eq_table`'s precondition at the first call (frame 1816, `point[j + 1..][..lo]`, inside the point's block).
`toM891`: back from it, `M891`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt eAt vecE)
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K D : Nat} {m : MachineData}

/-- `w872`'s writes before the first call. -/
def limC1 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 48, 56), (0, 88, 96)]

/-- The point's block, owned at a round's cut: data memory, apart from the stack and the registry, at least the
point long. -/
theorem pt_blk {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))}
    {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {st : MachineState}
    (h : CS C I k K m al be point ls lam j r L chi st) (hj : j < point.length) :
    Mapped st.data.dmem (word st.data.dmem (fa m 88)) (16 * (word st.data.dmem (fa m 128)).toNat) ∧
      NoWrap (word st.data.dmem (fa m 88)) (16 * (word st.data.dmem (fa m 128)).toNat) ∧
      Apart (word st.data.dmem (fa m 88)) (16 * (word st.data.dmem (fa m 128)).toNat) (Stack K m).1 (Stack K m).2 ∧
      Apart (word st.data.dmem (fa m 88)) (16 * (word st.data.dmem (fa m 128)).toNat) base size ∧
      point.length ≤ (word st.data.dmem (fa m 128)).toNat := by
  have hown := own_cs h.own
  have h0 : 16 * (word st.data.dmem (fa m 128)).toNat ≠ 0 := by have := h.pt.2.1; omega
  obtain ⟨-, pM, pN⟩ := hown.live _ mem_rc_pt h0
  have hs0 : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  exact ⟨pM, pN, Own.apart hown mem_rc_pt h0 (b := Stack K m) (by simp) hs0, h.pg (by omega), h.pt.2.1⟩


/-- **`eq_table`'s precondition at the first call.** -/
theorem pre891 (hKe : D + 640 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 : MachineState} (h : CS C I k K m al be point ls lam j r L chi st) (hj : j < point.length)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limC1)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24) (hdf1 : st1.data.df = st.data.df)
    (hdi : reg st1.data .rdi = fa m 1816)
    (hsi : reg st1.data .rsi = word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1)))
    (hdx : reg st1.data .rdx = BitVec.ofNat 64 (min (point.length - (j + 1)) 10))
    : EqTab.Pre D st1.data := by
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨pM, pN, pS, pG, pcap⟩ := pt_blk h hj
  have hlim : limOk limC1 = true := by decide
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hlt : point.length < 2 ^ 64 := by unfold NoWrap at pN; omega
  have hn1 : EqTableSerial.nOf st1.data = min (point.length - (j + 1)) 10 := by
    show (reg st1.data .rdx).toNat = _
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrp : EqTableSerial.rP st1.data = word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1)) := hsi
  refine etPre hpre hKe hbd hlim hf1 hk1 hs1 hdf1 (o := 1816) (by decide) hdi
    (by rw [hn1]; omega) pM pN pS pG (by omega) ?_
  rw [hrp, hn1]
  rcases rp_cases (a := j + 1) (n := min (point.length - (j + 1)) 10) pN (by omega) with e | ⟨e1, e2⟩
  · exact .inl ⟨by rw [e]; omega, by rw [e]; omega⟩
  · exact .inr ⟨e1, e2⟩

/-- **Back from the first `eq_table`**: `M891`, given `w872`'s call leaf and the call's postcondition. -/
theorem toM891 (hKe : D + 640 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 st2 : MachineState} (h : CS C I k K m al be point ls lam j r L chi st) (hj : j < point.length)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limC1)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24) (hrbp1 : reg st1.data .rbp = reg st.data .rbp)
    (hdf1 : st1.data.df = st.data.df) (hdi : reg st1.data .rdi = fa m 1816)
    (hsi : reg st1.data .rsi = word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1)))
    (hdx : reg st1.data .rdx = BitVec.ofNat 64 (min (point.length - (j + 1)) 10))
    (hbx : reg st1.data .rbx = BitVec.ofNat 64 (point.length - (j + 1)))
    (h12 : reg st1.data .r12 = BitVec.ofNat 64 (min (point.length - (j + 1)) 10))
    (h13 : reg st1.data .r13 = fa m 1816) (h14 : reg st1.data .r14 = reg st.data .r14)
    (h15 : reg st1.data .r15 = word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1)))
    (w16 : word st1.data.dmem (fa m 16) = BitVec.ofNat 64 j) (w56 : word st1.data.dmem (fa m 56) = reg st.data .r15)
    (hpc2 : st2.pc = Host.addrOf (k + 891)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hpre1 : EqTab.Pre D st1.data) (hq : EqTab.Post D st1.data st2.data) :
    M891 C I k K m al be point ls lam j r L chi st2 := by
  have hbd := h.bd
  have hrc := RC.ofCS h
  have hown := own_cs h.own
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨pM, pN, pS, pG, pcap⟩ := pt_blk h hj
  have hlim : limOk limC1 = true := by decide
  have hlR : limR limC1 = true := by decide
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hlt : point.length < 2 ^ 64 := by unfold NoWrap at pN; omega
  have hn1 : EqTableSerial.nOf st1.data = min (point.length - (j + 1)) 10 := by
    show (reg st1.data .rdx).toNat = _
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsv2 := hq.2.2.2.2.2.2.2.2.2
  obtain ⟨hrc2, hrcE, hown2, hagL, pV, pE, -, hfr2, hps2⟩ := etAfter hpre hKe hrc hown hlim hlR hf1 hk1 hs1 hrbp1
    hdf1 (o := 1816) (Or.inl rfl) hdi hpre1 (by rw [hn1]; omega) hq hsp2
  -- frame bytes kept
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have kb2 : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 1816 →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q q1 q2 => hfr2 q fun hx => by
    have hS : InRange (Stack K m).1 (Stack K m).2 q := by rw [inStack_iff hpre, g4, g5]; omega
    rcases hx with hx | hx | hx | hx
    · rw [inF_iff hpre (by decide)] at hx; omega
    · omega
    · exact LeafBalanceStepKit.stack_notBase hpre hS hx
    · have := (part_ok fM fN hk1 (b := q) (n := 1) (by rw [e0]; omega) (by rw [e0]; omega)).1 0 (by decide)
      rw [BitVec.add_zero, hx] at this; exact absurd this (by decide)
  have kb1 : ∀ q, (B m).toNat + 64 ≤ q.toNat → q.toNat < (B m).toNat + 2368 →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q q1 q2 => hf1 q fun ⟨w, hw, a1, a2⟩ => by
    simp only [limC1, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only [] at a1 a2 <;> omega
  have fw : ∀ o, o + 8 ≤ 1816 → ∀ i < 8, (B m).toNat ≤ (fa m o + BitVec.ofNat 64 i).toNat ∧
      (fa m o + BitVec.ofNat 64 i).toNat < (B m).toNat + 1816 ∧ (fa m o + BitVec.ofNat 64 i).toNat =
        (B m).toNat + (o + i) := fun o ho i hi => by
    rw [fa_add, fa_toNat hpre (by omega)]; omega
  have w2 : ∀ o, o + 8 ≤ 1816 → word st2.data.dmem (fa m o) = word st1.data.dmem (fa m o) := fun o ho =>
    word_congr fun i hi => kb2 _ (fw o ho i hi).1 (fw o ho i hi).2.1
  have w1 : ∀ o, 64 ≤ o → o + 8 ≤ 1816 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o h1 ho =>
    word_congr fun i hi => kb1 _ (by rw [(fw o ho i hi).2.2]; omega) (by rw [(fw o ho i hi).2.2]; omega)
  have ag : ∀ o, 64 ≤ o → o + 24 ≤ 1816 → Ag st.data.dmem st2.data.dmem (fa m o) 24 := fun o h1 ho q hq => by
    rw [inF_iff hpre (by omega)] at hq
    rw [kb2 q (by omega) (by omega), kb1 q (by omega) (by omega)]
  -- the spare buffers
  have hsp : ∀ t < 3, VecAt st2.data.dmem (fa m (544 + 24 * t)) 16 ∧
      blkR st2.data.dmem (fa m (544 + 24 * t)) 16 = blkR st.data.dmem (fa m (544 + 24 * t)) 16 := fun t ht => by
    have hmem : blkR st.data.dmem (fa m (544 + 24 * t)) 16 ∈ rcBlks st.data.dmem m ++ spBlks st.data.dmem m :=
      List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
    have hv := vec16_keep (h.spare t ht) (ag _ (by omega) (by omega)) (hagL _ hmem).1 (hagL _ hmem).2
    exact ⟨hv.1, hv.2.2.1⟩
  have hspE : spBlks st2.data.dmem m = spBlks st.data.dmem m :=
    List.map_congr_left fun t ht => (hsp t (List.mem_range.mp ht)).2
  have h376 : ptrAt st2.data.dmem (fa m 376) = ptrAt st.data.dmem (fa m 376) := by
    unfold ptrAt; rw [fa_add]; exact (w2 384 (by decide)).trans (w1 384 (by decide) (by decide))
  have h88 : word st2.data.dmem (fa m 88) = word st.data.dmem (fa m 88) :=
    (w2 88 (by decide)).trans (w1 88 (by decide) (by decide))
  -- the low half's coordinates
  have hag1 : Ag st.data.dmem st1.data.dmem (word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1)))
      (16 * min (point.length - (j + 1)) 10) := fun q hq => hf1 q fun hx => by
    have hS := fw_stack hpre (by omega) hlim hx
    rw [inStack_iff hpre, g4, g5] at hS
    rcases rp_cases (a := j + 1) (n := min (point.length - (j + 1)) 10) pN (by omega) with e | ⟨e1, -⟩
    · unfold NoWrap at pN
      rw [X86.Sym.inRange_iff (by rw [e]; omega), e] at hq
      unfold Apart at pS
      rw [g4, g5] at pS
      omega
    · unfold InRange at hq; omega
  have hval : esAt st1.data.dmem (EqTableSerial.rP st1.data) (EqTableSerial.nOf st1.data) =
      (point.drop (j + 1)).take (min (point.drop (j + 1)).length 10) := by
    rw [show EqTableSerial.rP st1.data = _ from hsi, hn1,
      esAt_ag (c := min (point.length - (j + 1)) 10) (Nat.le_refl _) hag1]
    exact lo_args st.data.dmem _ h.pt.1 hj
  refine ⟨hpc2, hrc2, hj, (hsv2.1 .rbx rfl).trans hbx, (hsv2.1 .r12 rfl).trans h12, (hsv2.1 .r13 rfl).trans h13,
    (hsv2.1 .r14 rfl).trans (h14.trans h.r14), by rw [h88]; exact (hsv2.1 .r15 rfl).trans h15, fun p hp => ?_,
    fun t ht => (hsp t ht).1, ⟨pV, by rw [pE, hval]; rfl⟩, by rw [hrcE, hspE]; exact hown2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (w2 16 (by decide)).trans w16
  · show word st2.data.dmem (fa m 56) = _
    rw [h376, (w2 56 (by decide)), w56, h.r15]

end

end

end X86.Pilot.LeafBalanceRound
