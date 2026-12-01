module

public import X86.Pilot.SOCS60c

/-!
# `stack_open::commit`: what `eq_sums` keeps (`S60`)

A byte of the stream's block at a cut (`sb_info`); the stack's words as at the entry (`stk60`); a data byte outside
the registry and the step's stack bytes kept (`kp60`); the point and the prover state kept (`keep60`).
-/

namespace X86.Pilot.SOCS60

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE wsAt)
open X86.Pilot.LeafBalanceCallees.EqSums (outOf pOf kOf cP cN colP colN)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **A byte of the stream's block** at a cut: data memory, outside the registry and the stack. -/
theorem sb_info {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (hb : SB m st.data.dmem q) :
    (st.data.dmem.get? q).isSome ∧ ¬InRange base size q ∧ ¬InRange (Stack K m).1 (Stack K m).2 q := by
  have hc : capAt st.data.dmem (strV m) ≠ 0 := fun h0 => by
    unfold SB blkAt InRange at hb; simp only [h0, ite_true] at hb; omega
  obtain ⟨-, -, hM, hN, hGa, -⟩ := bd.psOk.stream.own hc
  have hq2 : InRange (ptrAt st.data.dmem (strV m)) (capAt st.data.dmem (strV m) * 16) q := by
    unfold SB blkAt at hb; simp only [hc, ite_false] at hb; exact hb
  exact ⟨mapped_q hM hq2 (Nat.le_refl _), fun hg => not_both hGa hN base_nw hq2 hg,
    fun hs => (kO bd (stk_m hpre hs) (stk_notB hpre hs)).2 hb⟩

/-- **The stack's words** at `eq_sums`' call are the entry's. -/
theorem stk60 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a60 : A60 K k m st)
    {d : MachineData} (c : C60 m st d) : wsAt d.dmem (stP m) (stN m) = stackOf m := by
  have bd := a60.bd
  refine wsAt_keep fun q hq => ?_
  have hnS : ¬InRange (Stack K m).1 (Stack K m).2 q := fun hs =>
    not_both hpre.sS hpre.sN (stk_ok hpre).2.1 hq hs
  refine (c.fr q fun h => ?_).trans (bd.fr q fun h => ?_)
  · rcases h with h | h
    · exact hnS (frame_stk hpre (by decide) (by decide) h)
    · exact hnS (frame_stk hpre (by decide) (by decide) h)
  · rcases h with h | h | h | h | h | h
    · exact not_both hpre.sO hpre.sN hpre.oN hq h
    · exact not_both hpre.sP hpre.sN hpre.psN hq h
    · exact hnS (sw h)
    · exact not_both hpre.sG hpre.sN base_nw hq h
    · have := mapped_q hpre.sM hq (Nat.le_refl _)
      rw [h] at this
      exact absurd this (by decide)
    · exact s_notB hpre hq h

/-- **A data byte outside the registry and the step's stack bytes is kept.** -/
theorem kp60 {K KE : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {st : MachineState}
    {d d' : MachineData} (c : C60 m st d) (hq : LeafBalanceCallees.EqSums.Post KE d d') {q : BitVec 64}
    (h1 : (st.data.dmem.get? q).isSome) (h2 : ¬InRange base size q)
    (h3 : InRange (Stack K m).1 (stack + 224 + K) q → ¬Lo60 m q) : d'.dmem.get? q = st.data.dmem.get? q :=
  (c.fr.trans (fr60 hq)) q fun hx => by
    rcases cls60 hpre hKE c hx with ⟨hs, hl⟩ | hg | hn
    · exact h3 hs hl
    · exact h2 hg
    · rw [hn] at h1; exact absurd h1 (by decide)

/-- **The point and the prover state kept** through `eq_sums`. -/
theorem keep60 {K KE k : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {st : MachineState}
    (a60 : A60 K k m st) {d d' : MachineData} (c : C60 m st d) (hq : LeafBalanceCallees.EqSums.Post KE d d')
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
    kp60 hpre hKE c hq (stk_data hpre bd.cf (frame_stk hpre (by decide) (by decide) hq2))
      (stk_notG hpre (frame_stk hpre (by decide) (by decide) hq2)) fun _ hl =>
        notLo hpre (o := 40) (n := 24) (by decide) (by decide) (.inl ⟨by decide, by decide⟩) hq2 hl
  have hpb : ∀ q, VBlk m st.data.dmem 40 q → d'.dmem.get? q = st.data.dmem.get? q := fun q hq2 =>
    kp60 hpre hKE c hq (newv_data a60.pt hq2) (fun hg => not_both a60.pt.fresh.2.2.2 a60.pt.fresh.1 base_nw hq2 hg)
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
  have nS : ∀ q, ¬InRange (Stack K m).1 (Stack K m).2 q → InRange (Stack K m).1 (stack + 224 + K) q → ¬Lo60 m q :=
    fun q h hs => absurd (sw hs) h
  have h280 : ∀ q, InRange (psA m) 280 q → d'.dmem.get? q = st.data.dmem.get? q := fun q hq2 =>
    kp60 hpre hKE c hq (ps_data hpre bd.cf hq2) (fun hg => not_both hpre.psG hpre.psN base_nw hq2 hg)
      (nS q fun hs => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq2 hs)
  refine ⟨pt2, hptr, hblk, hlen, hve, StackOpenPs.psOf_congr fun q hq2 => ?_, h280⟩
  rcases hq2 with hq2 | hq2 | hq2 | hq2
  · exact h280 q hq2
  · obtain ⟨s1, s2, s3⟩ := sb_info hpre bd (SOCS55.el_sb bd hq2)
    exact kp60 hpre hKE c hq s1 s2 (nS q s3)
  · have hm := (SOCCall.mk_congr bd.mkE q).mp (.inr (.inl hq2))
    obtain ⟨s1, s3, s2, -⟩ := hpre.psR q (SOCKit.mk_sub hm)
    exact kp60 hpre hKE c hq (by rw [bd.mkE q hm]; exact s1) s2 (nS q s3)
  · have hm := (SOCCall.mk_congr bd.mkE q).mp (.inr (.inr hq2))
    obtain ⟨s1, s3, s2, -⟩ := hpre.psR q (SOCKit.mk_sub hm)
    exact kp60 hpre hKE c hq (by rw [bd.mkE q hm]; exact s1) s2 (nS q s3)

end

end

end X86.Pilot.SOCS60
