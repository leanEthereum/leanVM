module

public import X86.Pilot.SOCS48a

/-!
# `stack_open::commit`: `add_scalars`' precondition at its call (`S48`)
-/

namespace X86.Pilot.SOCS48

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

/-- The round constants lie in the image. -/
theorem rcIn : (X86.Code.image.find rcL).any (fun p => decide (192 ≤ usizes p.1)) = true := by decide +kernel

section
variable [XHostV] [AllocModel]

/-- `ps`'s bytes at the call are the entry's. -/
theorem ps48 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a48 : A48 K k m st)
    {d : MachineData} (c : C48 m st d) : ∀ q, InRange (psA m) 280 q → d.dmem.get? q = m.dmem.get? q :=
  fun q hq => (c.fr q fun h => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq
    (frame_stk hpre (by decide) (by decide) h)).trans (a48.psE q (.inl hq))

/-- **`add_scalars`' precondition at the call.** -/
theorem pre48 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 400 ≤ K) {st : MachineState}
    (a48 : A48 K k m st) {d : MachineData} (c : C48 m st d) : AddScalars.Pre d := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have bd := a48.bd
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hk : Kept st.data.dmem d.dmem := c.cf.kept
  have hsel : AddScalars.selfOf d = psA m := c.rdi
  have hxs : AddScalars.xsP d = B m + BitVec.ofNat 64 64 := c.rsi
  have hn : AddScalars.nOf d = 2 := by unfold AddScalars.nOf; rw [c.rdx]; rfl
  have hv : AddScalars.vOf d = strV m := by unfold AddScalars.vOf; rw [hsel]; rfl
  have h280 : ∀ q, InRange (psA m) 280 q → d.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    c.fr q fun h => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq (frame_stk hpre (by decide) (by decide) h)
  have h280m := ps48 hpre a48 c
  have hpt : ptrAt d.dmem (strV m) = ptrAt st.data.dmem (strV m) := (hdr_in (a := psA m) (o := 232) (by decide) h280).1
  have hln : lenAt d.dmem (strV m) = lenAt st.data.dmem (strV m) :=
    (hdr_in (a := psA m) (o := 232) (by decide) h280).2
  have hcw : word d.dmem (strV m) = word st.data.dmem (strV m) := word_in (a := psA m) (o := 232) (by decide) h280
  have hcap : capAt d.dmem (strV m) = capAt st.data.dmem (strV m) := by unfold capAt; rw [hcw]
  have hsd : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (d.dmem.get? q).isSome := fun q hq =>
    hk q (stk_data hpre bd.cf hq)
  have hW : (W 416 d).toNat = (rspOf m).toNat - 224 + 16 - (stack + 416) := by
    unfold W; rw [c.rsp, toNat_below (by rw [eB 16 (by decide)]; omega), eB 16 (by decide)]
  have wS : ∀ q, InRange (W 416 d) (stack + 424) q → InRange (Stack K m).1 (Stack K m).2 q := fun q h =>
    stack_in hpre (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK]) h
  obtain ⟨-, wN, -⟩ := stackPart hpre (b := W 416 d) (n := stack + 424) (by rw [hW]; omega_only [h0, hK])
    (by rw [hW]; omega_only [h0, hK])
  have e64 := eB 64 (by decide)
  obtain ⟨-, xN, xG⟩ := stackPart hpre (b := B m + BitVec.ofNat 64 64) (n := 32) (by rw [e64]; omega_only [h0])
    (by rw [e64]; omega_only [h0])
  have xS : ∀ q, InRange (B m + BitVec.ofNat 64 64) 32 q → InRange (Stack K m).1 (Stack K m).2 q := fun q h =>
    frame_stk hpre (o := 64) (n := 32) (by decide) (by decide) h
  have rcI : ∀ q, InRange (tbl rcL) 192 q → (m.dmem.get? q).isSome ∧ ¬PsBlk m q := fun q hq =>
    ⟨(img_tbl hpre rcIn hq).1, fun hb => (img_tbl hpre rcIn hq).2 (.inr (.inr (.inr (.inr hb))))⟩
  have bA : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n →
      (∀ q, InRange a n q → (m.dmem.get? q).isSome ∧ ¬PsBlk m q) → AddScalars.capM d ≠ 0 →
      Apart (AddScalars.ptrM d) (AddScalars.capM d * 16) a n := fun hna hn h hc => by
    unfold AddScalars.capM AddScalars.ptrM at *
    rw [hv, hcap] at *
    rw [hpt]
    exact blk_apart bd hna hn h hc
  have w0 : word d.dmem (psA m) = word m.dmem (psA m) := by
    have := word_in (a := psA m) (o := 0) (by decide) h280m
    simpa only [at', BitVec.add_zero] using this
  refine ⟨stk_call hpre c.rsp (by decide) (by omega) hsd (c.cf.df.trans bd.cf.df), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hpre.tabs.rcNw, ?_,
    apart_part hpre hpre.tS.rc (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK]), hpre.tG.rc,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c.rsp, eB 16 (by decide)]; have := hpre.al; omega
  · rw [hsel, w0]; exact hpre.ground
  · show (word d.dmem (AddScalars.selfOf d + BitVec.ofNat 64 224)).toNat ≤ 4
    rw [hsel, word_in (o := 224) (by decide) h280m]
    exact hpre.n4
  · rw [hsel]; exact fun i hi => hk _ (ps_data hpre bd.cf (inR (by omega)))
  · rw [hsel]; exact hpre.psN.mono (by decide)
  · rw [hsel]; exact hpre.psG.mono (by decide) (Nat.le_refl _)
  · rw [hsel]
    exact (apart_part hpre hpre.psS (b := W 416 d) (k := stack + 424) (by rw [hW]; omega_only [h0, hK])
      (by rw [hW]; omega_only [h0, hK])).mono (by decide) (Nat.le_refl _)
  · rw [hv]; exact VecAt.keep bd.psOk.stream hcw hpt hln c.lv hk
  · exact bA wN (by omega) fun q hq => ⟨stk_m hpre (wS q hq), stk_notB hpre (wS q hq)⟩
  · rw [hsel]
    exact bA (hpre.psN.mono (by decide)) (by decide) fun q hq =>
      ⟨(hpre.psR q (.inl (hq.mono (by decide)))).1, ps_notB hpre (hq.mono (by decide))⟩
  · obtain ⟨h1, -, -⟩ := ImageFacts.keccakF_tables bd.img
    exact h1.of_sameOutside c.fr fun i hi h => (img_tbl hpre rcIn (inR (by rwa [KeccakF.rcBytes_length] at hi))).2
      (.inl (frame_stk hpre (by decide) (by decide) h))
  · rw [hsel]
    exact apart_of_out hpre.tabs.rcNw (by decide) (by decide) fun i hi h =>
      (img_tbl hpre rcIn h).2 (.inr (.inr (.inr (.inl (inR (by omega))))))
  · exact fun hc => (bA hpre.tabs.rcNw (by decide) rcI hc).symm
  · rw [hxs, hn]; exact fun i hi => hsd _ (xS _ (inR hi))
  · rw [hxs, hn]; exact xN
  · rw [hxs, hn, hsel]
    exact (apart_part hpre hpre.psS (b := B m + BitVec.ofNat 64 64) (k := 32) (by rw [e64]; omega_only [h0])
      (by rw [e64]; omega_only [h0])).symm.mono (Nat.le_refl _) (by decide)
  · rw [hxs, hn]; unfold Apart; rw [hW, e64]; omega
  · rw [hxs, hn]; exact xG
  · rw [hxs, hn]
    exact fun hc => (bA xN (by decide) (fun q hq => ⟨stk_m hpre (xS q hq), stk_notB hpre (xS q hq)⟩) hc).symm
  · unfold AddScalars.lenM; rw [hv, hn, hln]; have := bd.len; have := hpre.fit; omega

end

end

end X86.Pilot.SOCS48
