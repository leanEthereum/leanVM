module

public import X86.Pilot.SOCS52a

/-!
# `stack_open::commit`: `grind`'s precondition with `grind_from`'s extras at its call (`S52`)
-/

namespace X86.Pilot.SOCS52

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

section
variable [XHostV] [AllocModel]

theorem tIn52 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a52 : A52 K k m st)
    {d : MachineData} (c : C52 m st d) : GrindN.tIn d = (psOf st.data.dmem (psA m)).t := by
  unfold GrindN.tIn
  rw [show AddScalar.selfOf d = psA m from c.rdi, ← StackOpenHead.psOf_t, psd52 hpre a52.bd c]

omit [XHostV] in
theorem bits52 {m : MachineData} {st : MachineState} {d : MachineData} (c : C52 m st d) : GrindN.bitsOf d = 15 := by
  unfold GrindN.bitsOf; rw [c.rsi]; rfl

/-- **`grind`'s precondition with `grind_from`'s extras at the call**, given the single-thread ambient state there
(`stack_open::commit`'s cuts do not carry it yet). -/
theorem pre52 {K KG D k : Nat} {m : MachineData} (hpre : Pre K m) (hK : KG + 16 ≤ K) (hD : D + 3696 ≤ KG)
    {st : MachineState} (a52 : A52 K k m st) {d : MachineData} (c : C52 m st d) (hamb : Amb (stack + (KG + 32)) d) :
    GrindN.Pre' KG D d := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have bd := a52.bd
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hk : Kept st.data.dmem d.dmem := c.cf.kept
  have hsel : AddScalar.selfOf d = psA m := c.rdi
  have hv : AddScalar.vOf d = strV m := by unfold AddScalar.vOf; rw [hsel]; rfl
  have h280 := ps52c hpre c
  obtain ⟨hpt, hcap, hln, hcw⟩ := hdr52 hpre c
  have hsd : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (d.dmem.get? q).isSome := fun q hq =>
    hk q (stk_data hpre bd.cf hq)
  have hW : (W (KG + 32) d).toNat = (rspOf m).toNat - 224 + 16 - (stack + (KG + 32)) := by
    unfold W; rw [c.rsp, toNat_below (by rw [eB 16 (by decide)]; omega_only [h0, hK]), eB 16 (by decide)]
  have wS : ∀ q, InRange (W (KG + 32) d) (stack + KG + 40) q → InRange (Stack K m).1 (Stack K m).2 q := fun q h =>
    stack_in hpre (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK]) h
  obtain ⟨-, wN, -⟩ := stackPart hpre (b := W (KG + 32) d) (n := stack + KG + 40) (by rw [hW]; omega_only [h0, hK])
    (by rw [hW]; omega_only [h0, hK])
  have bA : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n →
      (∀ q, InRange a n q → (m.dmem.get? q).isSome ∧ ¬PsBlk m q) → AddScalar.capM d ≠ 0 →
      Apart (AddScalar.ptrM d) (AddScalar.capM d * 16) a n := fun hna hn h hc => by
    unfold AddScalar.capM AddScalar.ptrM at *
    rw [hv, hcap] at *
    rw [hpt]
    exact blk_apart bd hna hn h hc
  have tw : ∀ {l : Label} {n : Nat}, (X86.Code.image.find l).any (fun p => decide (n ≤ usizes p.1)) = true →
      ∀ i < n, ¬InRange (B m + BitVec.ofNat 64 16) 8 (tbl l + BitVec.ofNat 64 i) := fun hc i hi h =>
    (img_tbl hpre hc (inR hi)).2 (.inl (frame_stk hpre (by decide) (by decide) h))
  have w0 : word d.dmem (psA m) = word st.data.dmem (psA m) := by
    have := word_in (a := psA m) (o := 0) (by decide) h280
    simpa only [at', BitVec.add_zero] using this
  have hn4 : (GrindN.tIn d).n ≤ 4 := by rw [tIn52 hpre a52 c]; exact a52.n4
  have hpre0 : GrindN.Pre KG d := by
    refine ⟨by rw [bits52 c]; decide, by rw [bits52 c]; decide, by omega,
      stk_call hpre c.rsp (by decide) (by omega) hsd (c.cf.df.trans bd.cf.df), ?_, ?_, hn4, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hpre.tabs.rcNw, ?_, ?_, ?_⟩
    · rw [c.rsp, eB 16 (by decide)]; have := hpre.al; omega
    · rw [hsel, w0]; exact a52.g0
    · rw [hsel]; exact fun i hi => hk _ (ps_data hpre bd.cf (inR (by omega)))
    · rw [hsel]; exact hpre.psN.mono (by decide)
    · rw [hsel]; exact hpre.psG.mono (by decide) (Nat.le_refl _)
    · rw [hsel]
      exact (apart_part hpre hpre.psS (b := W (KG + 32) d) (k := stack + KG + 40) (by rw [hW]; omega_only [h0, hK])
        (by rw [hW]; omega_only [h0, hK])).mono (by decide) (Nat.le_refl _)
    · rw [hv]; exact VecAt.keep bd.psOk.stream hcw hpt hln c.lv hk
    · exact bA wN (by omega) fun q hq => ⟨stk_m hpre (wS q hq), stk_notB hpre (wS q hq)⟩
    · rw [hsel]
      exact bA (hpre.psN.mono (by decide)) (by decide) fun q hq =>
        ⟨(hpre.psR q (.inl (hq.mono (by decide)))).1, ps_notB hpre (hq.mono (by decide))⟩
    · obtain ⟨h1, -, -⟩ := ImageFacts.keccakF_tables bd.img
      exact h1.of_sameOutside c.fr fun i hi => tw SOCS48.rcIn i (by rwa [KeccakF.rcBytes_length] at hi)
    · rw [hsel]
      exact apart_of_out hpre.tabs.rcNw (by decide) (by decide) fun i hi h =>
        (img_tbl hpre SOCS48.rcIn h).2 (.inr (.inr (.inr (.inl (inR (by omega))))))
    · exact apart_part hpre hpre.tS.rc (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK])
    · intro he
      unfold AddScalar.lenM AddScalar.capM at he
      rw [hv, hln, hcap] at he
      unfold AddScalar.capM ncap GrowAmortized.minNZ
      rw [hv, hcap, ← he, a52.ln]
      have := hpre.fit
      simp only [show ¬(16 = 1) by decide, show 16 < 1025 by decide, ite_true, ite_false]
      omega
  obtain ⟨hm0, hm1⟩ := ImageFacts.permute_masks bd.img
  obtain ⟨n, hn, hpn⟩ := hpre.gx _ a52.run
  refine ⟨hpre0, hD, ⟨n, hn, by rw [tIn52 hpre a52 c, bits52 c]; exact hpn⟩,
    (Reg0Alloc.regInv_same a52.rg c.lv c.cf.kept).r0, hpre.tG.rc,
    hm0.of_sameOutside c.fr fun i hi => tw m0In i (by rwa [HashManyCall.m0_len] at hi),
    hpre.tabs.m0Nw, hpre.tabs.m0Al, hm1.of_sameOutside c.fr fun i hi => tw m1In i (by rwa [HashManyCall.m1_len] at hi),
    hpre.tabs.m1Nw, hpre.tabs.m1Al,
    apart_part hpre hpre.tS.m0 (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK]),
    apart_part hpre hpre.tS.m1 (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK]),
    hpre.tG.m0, hpre.tG.m1, hpre.tabs.rcM0, hpre.tabs.rcM1, hpre.tabs.m0M1, hamb⟩

end

end

end X86.Pilot.SOCS52
