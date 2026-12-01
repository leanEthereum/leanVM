module

public import X86.Pilot.SOCS55a

/-!
# `stack_open::commit`: `sample_vec`'s writes (`S55`)

`X55`: `sample_vec`'s frame without its new block, whose bytes were not data memory (`fr55`); with the walk's, a
transcript step's writes, none in the frame from 176 on (`tx55`), none at the stream's bytes (`st55`); the prover
state at the call is the cut's (`psd55`).
-/

namespace X86.Pilot.SOCS55

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.RustAllocKit X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- `sample_vec`'s frame without its new block. -/
def X55 (d : MachineData) (q : BitVec 64) : Prop :=
  InRange (SampleVec.outOf d) 24 q ∨ InRange base size q ∨ InRange (WR 80 d) (stack + 112) q ∨
    InRange (SampleVec.T d) 384 q ∨ InRange (SampleVec.sfOf d) 232 q ∨ d.dmem.get? q = none

omit [XHostV] in
theorem fr55 {d d' : MachineData} (hq : SVz.PostZ d d') : SameOutside d.dmem d'.dmem (X55 d) := by
  obtain ⟨⟨-, -, -, -, hn, hfr, -⟩, -⟩ := hq
  unfold SampleVec.Fr at hfr
  refine hfr.mono fun q h => ?_
  rcases h with h | h | h | h | h | h
  · exact .inl h
  · by_cases hz : SampleVec.nOf d = 0
    · rw [hz] at h; unfold InRange at h; omega
    · obtain ⟨-, -, hF, -⟩ := hn hz
      refine .inr (.inr (.inr (.inr (.inr ?_))))
      have e := add_sub_q (SampleVec.blk d d') q
      have := hF.2.1 _ h
      rwa [e] at this
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

/-- **`sample_vec`'s writes**, with the walk's, as a transcript step's; none in the frame from 176 on. -/
theorem tx55 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState}
    (a55 : A55 K k m st) {d : MachineData} (c : C55 m st d) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 16) 8 q ∨ X55 d q) :
    TX K m st.data.dmem q ∧ (InRange (Stack K m).1 (Stack K m).2 q → (rspOf m).toNat - 48 ≤ q.toNat → False) := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have bd := a55.bd
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have e16 : (rspOf d).toNat = (rspOf m).toNat - 224 + 16 := by rw [c.rsp]; exact eB 16 (by decide)
  have hT : (SampleVec.T d).toNat = (rspOf m).toNat - 224 + 16 - 384 := by
    unfold SampleVec.T; rw [toNat_below (by omega_only [e16, h0, hK]), e16]
  have hWR : (WR 80 d).toNat = (rspOf m).toNat - 224 + 16 - (stack + 112) := by
    unfold WR; rw [toNat_below (by omega_only [e16, h0, hK]), e16]
  have low : ∀ {b : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat →
      (b.toNat + n ≤ (rspOf m).toNat - 224 + 32 ∨
        ((rspOf m).toNat - 224 + 40 ≤ b.toNat ∧ b.toNat + n ≤ (rspOf m).toNat - 224 + 96)) → InRange b n q →
      TX K m st.data.dmem q ∧ (InRange (Stack K m).1 (Stack K m).2 q → (rspOf m).toNat - 48 ≤ q.toNat → False) :=
    fun {b} {n} h1 h2 hq => by
      have h2' : b.toNat + n ≤ (rspOf m).toNat := by omega
      obtain ⟨-, hn, -⟩ := stackPart hpre (b := b) (n := n) h1 (by omega)
      have := stack_wr hpre (b := b) (n := n) h1 h2' hq
      rw [inRange_iff hn] at hq
      refine ⟨.inr (.inr (.inl ⟨this, fun h' => ?_, fun h' => ?_⟩)), fun _ _ => by omega⟩
      · rw [inRange_iff (by rw [eB 32 (by decide)]; omega), eB 32 (by decide)] at h'; omega
      · rw [inRange_iff (by rw [eB 96 (by decide)]; omega), eB 96 (by decide)] at h'; omega
  rcases h with h | h | h | h | h | h | h
  · exact low (by rw [eB 16 (by decide)]; omega) (.inl (by rw [eB 16 (by decide)]; omega)) h
  · rw [show SampleVec.outOf d = B m + BitVec.ofNat 64 40 from c.rdi] at h
    exact low (by rw [eB 40 (by decide)]; omega) (.inr ⟨by rw [eB 40 (by decide)]; omega,
      by rw [eB 40 (by decide)]; omega⟩) h
  · exact ⟨.inr (.inr (.inr (.inl h))), fun hs _ => stk_notG hpre hs h⟩
  · exact low (by rw [hWR]; omega_only [h0, hK]) (.inl (by rw [hWR]; omega_only [h0, hK])) h
  · exact low (by rw [hT]; omega_only [h0, hK]) (.inl (by rw [hT]; omega_only [h0, hK])) h
  · rw [show SampleVec.sfOf d = psA m from c.rsi] at h
    refine ⟨.inl (h.mono (by decide)), fun hs _ => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 (h.mono (by decide))
      hs⟩
  · have hn : st.data.dmem.get? q = none := by
      cases e : st.data.dmem.get? q with
      | none => rfl
      | some v =>
        have := c.cf.kept q (by rw [e]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    refine ⟨.inr (.inr (.inr (.inr hn))), fun hs _ => ?_⟩
    have := stk_data hpre bd.cf hs
    rw [hn] at this
    exact absurd this (by decide)

/-- An element of the stream at a cut is a byte of its block. -/
theorem el_sb {K : Nat} {m : MachineData} {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (hq : InRange (ptrAt st.data.dmem (strV m)) (16 * lenAt st.data.dmem (strV m)) q) : SB m st.data.dmem q := by
  have hq' : (q - ptrAt st.data.dmem (strV m)).toNat < 16 * lenAt st.data.dmem (strV m) := hq
  have hle : lenAt st.data.dmem (strV m) ≤ capAt st.data.dmem (strV m) := bd.psOk.stream.le
  unfold SB blkAt InRange
  split
  · omega
  · omega

/-- **The stream's bytes** miss `sample_vec`'s writes and the walk's. -/
theorem st55 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState}
    (a55 : A55 K k m st) {d : MachineData} (c : C55 m st d) {q : BitVec 64}
    (hq : StBytes st.data.dmem (psA m) q) : ¬(InRange (B m + BitVec.ofNat 64 16) 8 q ∨ X55 d q) := fun h => by
  have bd := a55.bd
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have e16 : (rspOf d).toNat = (rspOf m).toNat - 224 + 16 := by rw [c.rsp]; exact eB 16 (by decide)
  have hT : (SampleVec.T d).toNat = (rspOf m).toNat - 224 + 16 - 384 := by
    unfold SampleVec.T; rw [toNat_below (by omega_only [e16, h0, hK]), e16]
  have hWR : (WR 80 d).toNat = (rspOf m).toNat - 224 + 16 - (stack + 112) := by
    unfold WR; rw [toNat_below (by omega_only [e16, h0, hK]), e16]
  obtain ⟨nS, nG, nP, hd⟩ : ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q ∧
      ¬InRange (psA m) 232 q ∧ (st.data.dmem.get? q).isSome := by
    rcases hq with hq | hq
    · have hq' := strV_in hq
      refine ⟨fun hs => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq' hs,
        fun hg => not_both hpre.psG hpre.psN base_nw hq' hg, fun h2 => ?_, ps_data hpre bd.cf hq'⟩
      have n := hpre.psN
      unfold NoWrap at n
      have e : (at' (psA m) 232).toNat = (psA m).toNat + 232 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (show NoWrap (psA m) 232 by unfold NoWrap; omega)] at h2
      rw [inRange_iff (show NoWrap (at' (psA m) 232) 24 by unfold NoWrap; omega), e] at hq
      omega
    · have hb := el_sb bd hq
      have hc : capAt st.data.dmem (strV m) ≠ 0 := fun h0 => by
        unfold SB blkAt InRange at hb; simp only [h0, ite_true] at hb; omega
      obtain ⟨-, -, hM, hN, hGa, -⟩ := bd.psOk.stream.own hc
      have hq2 : InRange (ptrAt st.data.dmem (strV m)) (capAt st.data.dmem (strV m) * 16) q := by
        unfold SB blkAt at hb; simp only [hc, ite_false] at hb; exact hb
      exact ⟨fun hs => (kO bd (stk_m hpre hs) (stk_notB hpre hs)).2 hb, fun hg => not_both hGa hN base_nw hq2 hg,
        fun h2 => (kO bd (hpre.psR q (.inl (h2.mono (by decide)))).1 (ps_notB hpre (h2.mono (by decide)))).2 hb,
        mapped_q hM hq2 (Nat.le_refl _)⟩
  rcases h with h | h | h | h | h | h | h
  · exact nS (frame_stk hpre (by decide) (by decide) h)
  · rw [show SampleVec.outOf d = B m + BitVec.ofNat 64 40 from c.rdi] at h
    exact nS (frame_stk hpre (o := 40) (n := 24) (by decide) (by decide) h)
  · exact nG h
  · exact nS (stack_in hpre (by rw [hWR]; omega_only [h0, hK]) (by rw [hWR]; omega_only [h0, hK]) h)
  · exact nS (stack_in hpre (b := SampleVec.T d) (n := 384) (by rw [hT]; omega_only [h0, hK])
      (by rw [hT]; omega_only [h0, hK]) h)
  · rw [show SampleVec.sfOf d = psA m from c.rsi] at h
    exact nP h
  · have := c.cf.kept q hd
    rw [h] at this
    exact absurd this (by decide)

/-- The prover state at the call is the cut's. -/
theorem psd55 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (bd : Body K m st) {d : MachineData}
    (c : C55 m st d) : psOf d.dmem (psA m) = psOf st.data.dmem (psA m) :=
  StackOpenPs.psOf_congr fun q hq => c.fr q fun h => by
    have hs := frame_stk hpre (by decide) (by decide) h
    rcases hq with hq | hq | hq | hq
    · exact not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq hs
    · exact (kO bd (stk_m hpre hs) (stk_notB hpre hs)).2 (el_sb bd hq)
    · exact (hpre.psR q (SOCKit.mk_sub ((SOCCall.mk_congr bd.mkE q).mp (.inr (.inl hq))))).2.1 hs
    · exact (hpre.psR q (SOCKit.mk_sub ((SOCCall.mk_congr bd.mkE q).mp (.inr (.inr hq))))).2.1 hs

end

end

end X86.Pilot.SOCS55
