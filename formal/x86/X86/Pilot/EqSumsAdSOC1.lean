module

public import X86.Pilot.SOCS60e
public import X86.Pilot.EqSumsAdPre

/-!
# `stack_open::commit`'s `eq_sums` call over `EqSumsAd`'s contract: its precondition, what it keeps

`S60` as `SOCS60` proves it, over `eq_sums`' contract in its callers' terms (`EqSumsAd.PreW`, `PostW`): the reduction
tables apart from `eq_sums`' stack and the registry, from the image's separation (`tab_sep`); one column (`pre60W`);
`eq_sums`' writes (`fr60W`: its frame's bytes that were not data memory are in `X60`); what it keeps (`kp60W`,
`keep60W`, as `kp60`, `keep60`).
-/

namespace X86.Pilot.EqSumsAdSOC

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg X86.Pilot.SOCS60 X86.Pilot.EqSumsAd
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE wsAt)
open X86.Pilot.LeafBalanceCallees.EqSums (outOf pOf kOf cP cN colP colN)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **A table of the image** apart from `eq_sums`' stack and the registry. -/
theorem tab_sep {K KE : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) (hsz : 0 < size)
    {st : MachineState} {d : MachineData} (c : C60 m st d) {l : Label}
    (hl : (X86.Code.image.find l).any (fun p => decide (16 ≤ usizes p.1)) = true) :
    Apart (KeccakF.tbl l) 16 (W KE d) (stack + KE + 8) ∧ Apart (KeccakF.tbl l) 16 base size := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨hW, hW1, hW2⟩ := lowR hpre hKE c.rsp
  have hs : ∀ j < 16, ¬InRange (Stack K m).1 (Stack K m).2 (KeccakF.tbl l + BitVec.ofNat 64 j) ∧
      ¬InRange base size (KeccakF.tbl l + BitVec.ofNat 64 j) := fun j hj => by
    have := (img_tbl hpre hl (inR hj)).2
    exact ⟨fun h => this (.inl h), fun h => this (.inr (.inl h))⟩
  have wN : NoWrap (W KE d) (stack + KE + 8) := by unfold NoWrap; omega
  exact ⟨(apart_of_out wN (by omega) (by decide) fun j hj hin => (hs j hj).1 (stack_in hpre hW1 (by omega) hin)).symm,
    (apart_of_out base_nw hsz (by decide) fun j hj hin => (hs j hj).2 hin).symm⟩

/-- **`eq_sums`' precondition at the call**, in its callers' terms. -/
theorem pre60W {K KE k : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) (hsz : 0 < size)
    {st : MachineState} (a60 : A60 K k m st) {d : MachineData} (c : C60 m st d) : PreW KE d := by
  obtain ⟨-, -, hn1, -, -⟩ := pre60s hpre hKE a60 c
  have ht : ∀ t ∈ tabs, Apart t 16 (W KE d) (stack + KE + 8) ∧ Apart t 16 base size := by
    intro t ht
    simp only [tabs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact tab_sep hpre hKE hsz c (l := EqTableSerial.tblL) (by decide +kernel)
    · exact tab_sep hpre hKE hsz c (l := EqTabWalks.tblL) (by decide +kernel)
    · exact tab_sep hpre hKE hsz c (l := NC38Walks.tblL) (by decide +kernel)
    · exact tab_sep hpre hKE hsz c (l := ".LCPI301_0") (by decide +kernel)
  exact ⟨pre60 hpre hKE a60 c, by rw [hn1]; decide, fun t h => (ht t h).1, fun t h => (ht t h).2⟩

omit [XHost] in
/-- `eq_sums`' frame without its new block. -/
theorem fr60W {KE : Nat} {d d' : MachineData} (hq : PostW KE d d') : SameOutside d.dmem d'.dmem (X60 KE d) := by
  obtain ⟨-, -, ⟨hF, -⟩, hfr, -⟩ := hq
  refine hfr.mono fun q h => ?_
  rcases h with h | h | h | h | h
  · exact .inl h
  · by_cases hb : blkAt d'.dmem (outOf d) 16 = 0
    · rw [hb] at h; exact absurd h (Nat.not_lt_zero _)
    refine .inr (.inr (.inr ?_))
    have e := add_sub_q (ptrAt d'.dmem (outOf d)) q
    have := (hF hb).1.2.1 _ h
    rwa [e] at this
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **A data byte outside the registry and the step's stack bytes is kept.** -/
theorem kp60W {K KE : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {st : MachineState}
    {d d' : MachineData} (c : C60 m st d) (hq : PostW KE d d') {q : BitVec 64}
    (h1 : (st.data.dmem.get? q).isSome) (h2 : ¬InRange base size q)
    (h3 : InRange (Stack K m).1 (stack + 224 + K) q → ¬Lo60 m q) : d'.dmem.get? q = st.data.dmem.get? q :=
  (c.fr.trans (fr60W hq)) q fun hx => by
    rcases cls60 hpre hKE c hx with ⟨hs, hl⟩ | hg | hn
    · exact h3 hs hl
    · exact h2 hg
    · rw [hn] at h1; exact absurd h1 (by decide)

/-- **The point and the prover state kept** through `eq_sums`. -/
theorem keep60W {K KE k : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {st : MachineState}
    (a60 : A60 K k m st) {d d' : MachineData} (c : C60 m st d) (hq : PostW KE d d')
    (hlv0 : ∀ q, (st.data.dmem.get? q).isSome → live d'.dmem q = live st.data.dmem q) :
    NewV m d'.dmem (at' (B m) 40) ∧ ptrAt d'.dmem (at' (B m) 40) = ptrAt st.data.dmem (at' (B m) 40) ∧
      blkAt d'.dmem (at' (B m) 40) 16 = blkAt st.data.dmem (at' (B m) 40) 16 ∧
      lenAt d'.dmem (at' (B m) 40) = lenAt st.data.dmem (at' (B m) 40) ∧
      vecE d'.dmem (at' (B m) 40) = vecE st.data.dmem (at' (B m) 40) ∧
      psOf d'.dmem (psA m) = psOf st.data.dmem (psA m) ∧
      (∀ q, InRange (psA m) 280 q → d'.dmem.get? q = st.data.dmem.get? q) := by
  have bd := a60.bd
  have hk : Kept st.data.dmem d'.dmem := c.cf.kept.trans hq.2.2.2.2.2.1
  have h40 : ∀ q, InRange (at' (B m) 40) 24 q → d'.dmem.get? q = st.data.dmem.get? q := fun q hq2 =>
    kp60W hpre hKE c hq (stk_data hpre bd.cf (frame_stk hpre (by decide) (by decide) hq2))
      (stk_notG hpre (frame_stk hpre (by decide) (by decide) hq2)) fun _ hl =>
        notLo hpre (o := 40) (n := 24) (by decide) (by decide) (.inl ⟨by decide, by decide⟩) hq2 hl
  have hpb : ∀ q, VBlk m st.data.dmem 40 q → d'.dmem.get? q = st.data.dmem.get? q := fun q hq2 =>
    kp60W hpre hKE c hq (newv_data a60.pt hq2) (fun hg => not_both a60.pt.fresh.2.2.2 a60.pt.fresh.1 base_nw hq2 hg)
      fun hs _ => freshO_not a60.pt.fresh hq2 (stk_m hpre (sw hs)) (stk_notB hpre (sw hs))
  have l7 := hpre.ln7
  have hle := a60.pt.vec.le
  rw [a60.ptN] at hle
  have hc : capAt st.data.dmem (at' (B m) 40) ≠ 0 := by omega
  have hbk : blkAt st.data.dmem (at' (B m) 40) 16 = capAt st.data.dmem (at' (B m) 40) * 16 := by
    unfold blkAt; simp only [hc, ite_false]
  obtain ⟨pt2, hptr, hblk, hlen⟩ := NewV.keep a60.pt h40
    (fun h0 => hlv0 _ (newv_data a60.pt (inR0 (by rw [hbk]; omega)))) fun q hq2 => hk q (newv_data a60.pt hq2)
  have hve : vecE d'.dmem (at' (B m) 40) = vecE st.data.dmem (at' (B m) 40) :=
    vecE_keep h40 fun q hq2 => hpb q (by
      unfold VBlk; rw [hbk]
      have : (q - ptrAt st.data.dmem (at' (B m) 40)).toNat < 16 * lenAt st.data.dmem (at' (B m) 40) := hq2
      show (q - ptrAt st.data.dmem (at' (B m) 40)).toNat < _
      rw [a60.ptN] at this
      omega)
  have nS : ∀ q, ¬InRange (Stack K m).1 (Stack K m).2 q → InRange (Stack K m).1 (stack + 224 + K) q →
      ¬Lo60 m q :=
    fun q h hs => absurd (sw hs) h
  have h280 : ∀ q, InRange (psA m) 280 q → d'.dmem.get? q = st.data.dmem.get? q := fun q hq2 =>
    kp60W hpre hKE c hq (ps_data hpre bd.cf hq2) (fun hg => not_both hpre.psG hpre.psN base_nw hq2 hg)
      (nS q fun hs => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq2 hs)
  refine ⟨pt2, hptr, hblk, hlen, hve, StackOpenPs.psOf_congr fun q hq2 => ?_, h280⟩
  rcases hq2 with hq2 | hq2 | hq2 | hq2
  · exact h280 q hq2
  · obtain ⟨s1, s2, s3⟩ := sb_info hpre bd (SOCS55.el_sb bd hq2)
    exact kp60W hpre hKE c hq s1 s2 (nS q s3)
  · have hm := (SOCCall.mk_congr bd.mkE q).mp (.inr (.inl hq2))
    obtain ⟨s1, s3, s2, -⟩ := hpre.psR q (SOCKit.mk_sub hm)
    exact kp60W hpre hKE c hq (by rw [bd.mkE q hm]; exact s1) s2 (nS q s3)
  · have hm := (SOCCall.mk_congr bd.mkE q).mp (.inr (.inr hq2))
    obtain ⟨s1, s3, s2, -⟩ := hpre.psR q (SOCKit.mk_sub hm)
    exact kp60W hpre hKE c hq (by rw [bd.mkE q hm]; exact s1) s2 (nS q s3)

end

end

end X86.Pilot.EqSumsAdSOC
