module

public import X86.Pilot.SOCS70a

/-!
# `stack_open::commit`: `add_scalar`'s precondition at its call (`S70`)
-/

namespace X86.Pilot.SOCS70

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- `ps`'s 280 bytes at the call are the cut's. -/
theorem ps70c {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d : MachineData}
    (c : C70 m st d) : ∀ q, InRange (psA m) 280 q → d.dmem.get? q = st.data.dmem.get? q :=
  fun q hq => c.fr q fun h => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq
    (frame_stk hpre (by decide) (by decide) h)

/-- The stream's header at the call is the cut's. -/
theorem hdr70 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d : MachineData}
    (c : C70 m st d) : ptrAt d.dmem (strV m) = ptrAt st.data.dmem (strV m) ∧
      capAt d.dmem (strV m) = capAt st.data.dmem (strV m) ∧ lenAt d.dmem (strV m) = lenAt st.data.dmem (strV m) := by
  have h280 := ps70c hpre c
  have hw : word d.dmem (strV m) = word st.data.dmem (strV m) := word_in (a := psA m) (o := 232) (by decide) h280
  exact ⟨(hdr_in (a := psA m) (o := 232) (by decide) h280).1, by unfold capAt; rw [hw],
    (hdr_in (a := psA m) (o := 232) (by decide) h280).2⟩

/-- The prover state at the call is the cut's. -/
theorem psd70 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (bd : Body K m st) {d : MachineData}
    (c : C70 m st d) : psOf d.dmem (psA m) = psOf st.data.dmem (psA m) :=
  StackOpenPs.psOf_congr fun q hq => c.fr q fun h => by
    have hs := frame_stk hpre (by decide) (by decide) h
    rcases hq with hq | hq | hq | hq
    · exact not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq hs
    · exact (kO bd (stk_m hpre hs) (stk_notB hpre hs)).2 (SOCS55.el_sb bd hq)
    · exact (hpre.psR q (SOCKit.mk_sub ((SOCCall.mk_congr bd.mkE q).mp (.inr (.inl hq))))).2.1 hs
    · exact (hpre.psR q (SOCKit.mk_sub ((SOCCall.mk_congr bd.mkE q).mp (.inr (.inr hq))))).2.1 hs

/-- **`add_scalar`'s precondition at the call.** -/
theorem pre70 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState}
    (a70 : A70 K k m st) {d : MachineData} (c : C70 m st d) : AddScalar.Pre d := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have bd := a70.bd
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hk : Kept st.data.dmem d.dmem := c.cf.kept
  have hsel : AddScalar.selfOf d = psA m := c.rdi
  have hv : AddScalar.vOf d = strV m := by unfold AddScalar.vOf; rw [hsel]; rfl
  have h280 := ps70c hpre c
  obtain ⟨hpt, hcap, hln⟩ := hdr70 hpre c
  have hsd : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (d.dmem.get? q).isSome := fun q hq =>
    hk q (stk_data hpre bd.cf hq)
  have hW : (W 384 d).toNat = (rspOf m).toNat - 224 + 16 - (stack + 384) := by
    unfold W; rw [c.rsp, toNat_below (by rw [eB 16 (by decide)]; omega_only [h0, hK]), eB 16 (by decide)]
  have wS : ∀ q, InRange (W 384 d) (stack + 392) q → InRange (Stack K m).1 (Stack K m).2 q := fun q h =>
    stack_in hpre (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK]) h
  obtain ⟨-, wN, -⟩ := stackPart hpre (b := W 384 d) (n := stack + 392) (by rw [hW]; omega_only [h0, hK])
    (by rw [hW]; omega_only [h0, hK])
  have bA : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n →
      (∀ q, InRange a n q → (m.dmem.get? q).isSome ∧ ¬PsBlk m q) → AddScalar.capM d ≠ 0 →
      Apart (AddScalar.ptrM d) (AddScalar.capM d * 16) a n := fun hna hn h hc => by
    unfold AddScalar.capM AddScalar.ptrM at *
    rw [hv, hcap] at *
    rw [hpt]
    exact blk_apart bd hna hn h hc
  have w0 : word d.dmem (psA m) = word st.data.dmem (psA m) := by
    have := word_in (a := psA m) (o := 0) (by decide) h280
    simpa only [at', BitVec.add_zero] using this
  have hn : FsAbsorb.nOf d = 0 := by
    unfold FsAbsorb.nOf FsAbsorb.selfOf
    rw [show d.regs.get64 .rdi = psA m from c.rdi]
    have := word_in (a := psA m) (o := 224) (by decide) h280
    rw [show psA m + BitVec.ofNat 64 224 = at' (psA m) 224 from rfl, this]
    exact a70.n0
  refine ⟨stk_call hpre c.rsp (by decide) (by omega) hsd (c.cf.df.trans bd.cf.df), ?_, ?_, by rw [hn]; decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.tabs.rcNw, ?_, ?_, ?_⟩
  · rw [c.rsp, eB 16 (by decide)]; have := hpre.al; omega
  · rw [hsel, w0]; exact a70.g0
  · rw [hsel]; exact fun i hi => hk _ (ps_data hpre bd.cf (inR (by omega)))
  · rw [hsel]; exact hpre.psN.mono (by decide)
  · rw [hsel]; exact hpre.psG.mono (by decide) (Nat.le_refl _)
  · rw [hsel]
    exact (apart_part hpre hpre.psS (b := W 384 d) (k := stack + 392) (by rw [hW]; omega_only [h0, hK])
      (by rw [hW]; omega_only [h0, hK])).mono (by decide) (Nat.le_refl _)
  · rw [hv]; exact VecAt.keep bd.psOk.stream (by unfold capAt at hcap; exact
      (word_in (a := psA m) (o := 232) (by decide) h280)) hpt hln c.lv hk
  · exact bA wN (by omega) fun q hq => ⟨stk_m hpre (wS q hq), stk_notB hpre (wS q hq)⟩
  · rw [hsel]
    exact bA (hpre.psN.mono (by decide)) (by decide) fun q hq =>
      ⟨(hpre.psR q (.inl (hq.mono (by decide)))).1, ps_notB hpre (hq.mono (by decide))⟩
  · obtain ⟨h1, -, -⟩ := ImageFacts.keccakF_tables bd.img
    exact h1.of_sameOutside c.fr fun i hi h => (img_tbl hpre SOCS48.rcIn
      (inR (by rwa [KeccakF.rcBytes_length] at hi))).2 (.inl (frame_stk hpre (by decide) (by decide) h))
  · rw [hsel]
    exact apart_of_out hpre.tabs.rcNw (by decide) (by decide) fun i hi h =>
      (img_tbl hpre SOCS48.rcIn h).2 (.inr (.inr (.inr (.inl (inR (by omega))))))
  · exact apart_part hpre hpre.tS.rc (b := W 384 d) (k := stack + 392) (by rw [hW]; omega_only [h0, hK])
      (by rw [hW]; omega_only [h0, hK])
  · intro he
    unfold AddScalar.lenM AddScalar.capM at he
    rw [hv, hln, hcap] at he
    unfold AddScalar.capM ncap GrowAmortized.minNZ
    rw [hv, hcap, ← he, a70.ln]
    have := hpre.fit
    simp only [show ¬(16 = 1) by decide, show 16 < 1025 by decide, ite_true, ite_false]
    omega

end

end

end X86.Pilot.SOCS70
