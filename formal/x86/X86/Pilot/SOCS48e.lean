module

public import X86.Pilot.SOCS48d

/-!
# `stack_open::commit`: back from `add_scalars`, `A52`, and the step `S48`
-/

namespace X86.Pilot.SOCS48

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.ProverTr X86.Pilot.StackOpenModel X86.Cfg
  X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The root sent**: the prover state after `add_scalars` from the one at the call. -/
theorem ps52 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 400 ≤ K) {st : MachineState}
    (a48 : A48 K k m st) {d d' : MachineData} (c : C48 m st d) (hq : AddScalars.Post d d')
    (hmk : ∀ q, MkBytes m.dmem (psA m) q → d'.dmem.get? q = m.dmem.get? q) :
    psOf d'.dmem (psA m) = (hashToScalars (rootM m)).foldl PS.send (psOf d.dmem (psA m)) := by
  obtain ⟨hT, -, hlen, hel, -, -, hfr, -⟩ := hq
  have hsel : AddScalars.selfOf d = psA m := c.rdi
  have hv : AddScalars.vOf d = at' (psA m) 232 := by unfold AddScalars.vOf; rw [hsel]
  have hn : AddScalars.nOf d = 2 := by unfold AddScalars.nOf; rw [c.rdx]; rfl
  have hxs := xs48 hpre a48 c
  have h280m := ps48 hpre a48 c
  have hs0 : psOf d.dmem (psA m) = s0 m := StackOpenPs.psOf_congr fun q hq => (c.fr q fun h =>
    (hpre.psR q hq).2.1 (frame_stk hpre (by decide) (by decide) h)).trans (a48.psE q hq)
  have hn0 : (psOf d.dmem (psA m)).t.n ≤ 4 := by rw [hs0]; exact hpre.n4
  have h24 : ∀ q, InRange (psA m) 24 q → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
    hfr q (miss48 hpre hK a48 c (.inr hq))
  have hteq : Round.TEq (AddScalars.t0 d) (psOf d.dmem (psA m)).t := by
    unfold AddScalars.t0
    rw [hsel]
    exact ⟨fun j hj => by simp [tOf, psOf, hj, at'], rfl⟩
  rw [hxs] at hT
  rw [hsel] at hT
  have hT' := Round.TEq.tAt (Round.TEq.observeAll hteq _) hT
  have hz : ∀ j, 25 ≤ j → (psOf d.dmem (psA m)).t.ln j = 0 := fun j hj => by
    simp [psOf, show ¬j < 25 by omega]
  have ht := StackOpenHead.tCut_of hT' (observeAll_z _ hz hn0)
    (Nat.lt_of_le_of_lt (observeAll_n hn0 _) (by decide))
  have hb : d'.dmem.get? (psA m) = d.dmem.get? (psA m) := by
    have := h24 (psA m + BitVec.ofNat 64 0) (inR (by decide))
    rwa [BitVec.add_zero] at this
  have hgr : (psOf d'.dmem (psA m)).ground = (psOf d.dmem (psA m)).ground := by
    show (if _ then _ else _) = (if _ then _ else _)
    rw [hb, word_in (o := 8) (by decide) h24, word_in (o := 16) (by decide) h24]
  have hst : (psOf d'.dmem (psA m)).stream = (psOf d.dmem (psA m)).stream ++
      [[(rootM m).getD 0 0, (rootM m).getD 1 0], [(rootM m).getD 2 0, (rootM m).getD 3 0]] := by
    show elems d'.dmem (ptrAt d'.dmem (at' (psA m) 232)) 2 (lenAt d'.dmem (at' (psA m) 232)) = _
    rw [← hv, hlen, hn]
    rw [hn] at hel
    rw [hel, hxs]
    unfold AddScalars.ysOf AddScalars.ptrM AddScalars.lenM
    rw [hv]
    rfl
  have hmr : (psOf d'.dmem (psA m)).merkle = (psOf d.dmem (psA m)).merkle := by
    rw [hs0]
    exact StackOpenHead.merkle_congr hmk
  have e : (hashToScalars (rootM m)).foldl PS.send (psOf d.dmem (psA m)) =
      { t := absorb (absorb (psOf d.dmem (psA m)).t ((rootM m).getD 0 0) ((rootM m).getD 1 0) 1)
          ((rootM m).getD 2 0) ((rootM m).getD 3 0) 1, ground := (psOf d.dmem (psA m)).ground,
        stream := (psOf d.dmem (psA m)).stream ++
          [[(rootM m).getD 0 0, (rootM m).getD 1 0], [(rootM m).getD 2 0, (rootM m).getD 3 0]],
        merkle := (psOf d.dmem (psA m)).merkle } := by
    simp only [hashToScalars, List.foldl, PS.send, FmAdd.lo_pair', FmAdd.hi_pair', List.append_assoc,
      List.cons_append, List.nil_append]
  rw [e]
  show PS.mk _ _ _ _ = PS.mk _ _ _ _
  congr 1

/-- **Back from `add_scalars`**: `A52`. -/
theorem post48 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 400 ≤ K) {st : MachineState}
    (a48 : A48 K k m st) {st1 : MachineState} (c : C48 m st st1.data) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 52)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : ASPost st1.data st2.data)
    (hcf2 : CallFrameOut st.data (B m) (ws m) (InRange (AddScalars.ptrM st1.data) (AddScalars.blkM st1.data))
      st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) : A52 K k m st2 := by
  have bd := a48.bd
  obtain ⟨hP, hr0⟩ := hq
  have hP' := hP
  obtain ⟨-, hvec, hlen, -, hold, hlk, hfr, -⟩ := hP'
  obtain ⟨hpt, hcap, hln, hl0⟩ := hdr48 hpre a48 c
  have hsel : AddScalars.selfOf st1.data = psA m := c.rdi
  have hv : AddScalars.vOf st1.data = strV m := by unfold AddScalars.vOf; rw [hsel]; rfl
  have hn : AddScalars.nOf st1.data = 2 := by unfold AddScalars.nOf; rw [c.rdx]; rfl
  have hR := blk48 hpre a48 c
  have hf : SameOutside st.data.dmem st2.data.dmem (TX K m st.data.dmem) :=
    (c.fr.trans hfr).mono fun q h => tx48 hpre hK a48 c h
  have hN : ∀ q, SB m st2.data.dmem q → SB m st.data.dmem q ∨ st.data.dmem.get? q = none := fun q hq => by
    unfold SB at hq
    have hq' : (q - ptrAt st2.data.dmem (strV m)).toNat < capAt st2.data.dmem (AddScalars.vOf st1.data) * 16 := by
      rw [hv]; have := AddScalars.blk_le st2.data.dmem (strV m); unfold InRange at hq; omega
    rcases hold _ hq' with h | h
    · rw [hv, AddScalars.inRange_eq] at h
      rw [hR] at h
      exact .inl h
    · rw [hv, AddScalars.inRange_eq] at h
      refine .inr ?_
      cases e : st.data.dmem.get? q with
      | none => rfl
      | some v =>
        have := c.cf.kept q (by rw [e]; rfl)
        rw [h] at this
        exact absurd this (by decide)
  have hlv : ∀ q, (st.data.dmem.get? q).isSome → ¬SB m st.data.dmem q →
      live st2.data.dmem q = live st.data.dmem q := fun q hq hb =>
    (hlk q (c.cf.kept q hq) (by rw [hR]; exact hb)).trans (c.lv q)
  have hlen' : lenAt st2.data.dmem (strV m) = lenAt m.dmem (strV m) + 2 := by
    rw [← hv, hlen, hn]
    unfold AddScalars.lenM
    rw [hv, hln, hl0]
  have kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], calleeSaved r = true →
      reg st2.data r = reg st.data r := fun r hr hc => (hcs2 r hc).trans (c.kr r hr)
  have bd2 := Body.keepT hpre bd (hR ▸ hcf2) hf hN hlv (hv ▸ hvec) (by rw [hlen']; omega)
    (kr .r12 (by simp) rfl) (kr .r14 (by simp) rfl) (kr .r15 (by simp) rfl) (kr .rbx (by simp) rfl)
  have hw0 : word st2.data.dmem (psA m) = 0 := by
    rw [hfr.word fun j hj => miss48 hpre hK a48 c (.inr (inR (show j < 24 by omega)))]
    have := word_in (a := psA m) (o := 0) (by decide) (ps48 hpre a48 c)
    simp only [at', BitVec.add_zero] at this
    rw [this]
    exact hpre.ground
  have hm8 : Mapped st1.data.dmem (psA m) 8 := fun i hi => c.cf.kept _ (ps_data hpre bd.cf (inR (by omega)))
  have hg : (psOf st1.data.dmem (psA m)).ground = none := StackOpenHead.ground_none hm8 (by
    have := word_in (a := psA m) (o := 0) (by decide) (ps48 hpre a48 c)
    simp only [at', BitVec.add_zero] at this
    rw [this]
    exact hpre.ground)
  have hs0 : psOf st1.data.dmem (psA m) = s0 m := StackOpenPs.psOf_congr fun q hq => (c.fr q fun h =>
    (hpre.psR q hq).2.1 (frame_stk hpre (by decide) (by decide) h)).trans (a48.psE q hq)
  have hrun : Runs (sendRoot m) (s0 m) () (psOf st2.data.dmem (psA m)) := by
    rw [ps52 hpre hK a48 c hP bd2.mkE, ← hs0]
    exact StackOpenSpec.runs_sendAll _ hg
  have r01 : Reg0 st1.data.dmem := SOCS0.Reg0.keep a48.r0 c.fr (fun q h => stk_data hpre bd.cf
    (frame_stk hpre (by decide) (by decide) h)) c.cf.kept c.lv
  have hn4 : (psOf st2.data.dmem (psA m)).t.n ≤ 4 := by
    rw [ps52 hpre hK a48 c hP bd2.mkE, hs0]
    exact absorb_n (absorb_n hpre.n4)
  obtain ⟨hB, -, -, -, -⟩ := geo hpre
  refine ⟨hpc2, by rw [hsp2, c.rsp, BitVec.add_assoc]; rfl, bd2, (kr .r13 (by simp) rfl).trans a48.r13, hw0, hrun,
    hr0 r01, hlen', (hcs2 .rbp rfl).trans c.rbp, hn4⟩

/-- **`add_scalars` of the root.** -/
theorem s48 {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) (has : Spec (Labels.label asL) AddScalars.Pre ASPost) :
    S48 K k := by
  intro m hpre st a48
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  refine walk48 hp hpre a48 fun st1 c hpc1 => ?_
  refine CallFrame.free (env := Env.ofMachine st1.data [] (fun _ => 0) 0) c.cf hpc1 has (pre48 hpre hK a48 c)
    (X := AddScalars.Fr st1.data) (Rf := InRange (AddScalars.ptrM st1.data) (AddScalars.blkM st1.data))
    (fun _ hq => ⟨hq.1.2.2.2.2.2.2.1, hq.1.2.2.2.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (post48 hpre hK a48 c hpc2 hsp2 hq hcf2 hcs2)
  intro p hp j hj
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 224 + (p.1 + j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega), hB]
  refine miss48 hpre hK a48 c (.inl ⟨frame_stk hpre (o := p.1 + j) (n := 1) (by omega) (by decide) ?_, by omega⟩)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact SOCFresh.inR0 (by decide)

end

end

end X86.Pilot.SOCS48
