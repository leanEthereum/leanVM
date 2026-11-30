module

public import X86.Pilot.SOCS70d

/-!
# `stack_open::commit`: back from `add_scalar`, `A77`, and the step `S70`
-/

namespace X86.Pilot.SOCS70

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Pilot.StackOpenModel X86.Cfg
  X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt eAt)
open X86.Pilot.StackOpenHead (MkBytes)
open X86.Pilot.LeafBalanceModel (eqSumsV)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The sums' first element. -/
theorem x70 {K k : Nat} {m : MachineData} {st : MachineState} (a70 : A70 K k m st) :
    (eqSumsV (vecE st.data.dmem (at' (B m) 40)) [stackOf m]).headD 0 =
      pair (word st.data.dmem (sP m st.data.dmem + BitVec.ofNat 64 8)) (word st.data.dmem (sP m st.data.dmem)) := by
  rw [← a70.smV]
  unfold vecE esAt
  rw [len70 a70]
  show eAt st.data.dmem (sP m st.data.dmem) 0 = _
  unfold eAt
  simp only [Nat.mul_zero, Nat.zero_add, add_ofNat_zero]

/-- **The run** after `add_scalar`. -/
theorem run70 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState}
    (a70 : A70 K k m st) {d d' : MachineData} (c : C70 m st d) (hq : AddScalar.Post d d')
    (hmkE : ∀ q, MkBytes m.dmem (psA m) q → d'.dmem.get? q = m.dmem.get? q)
    (hv40 : vecE d'.dmem (at' (B m) 40) = vecE st.data.dmem (at' (B m) 40)) :
    Runs (commitM (rootM m) (lnOf m) (stackOf m)) (s0 m) (vecE d'.dmem (at' (B m) 40)) (psOf d'.dmem (psA m)) := by
  have bd := a70.bd
  have hsel : AddScalar.selfOf d = psA m := c.rdi
  have hd := psd70 hpre bd c
  have hmk : ∀ q, MkBytes d.dmem (psA m) q → d'.dmem.get? q = d.dmem.get? q := by
    have h1 : ∀ q, MkBytes m.dmem (psA m) q → d.dmem.get? q = m.dmem.get? q := fun q hq2 =>
      (c.fr q fun h => (hpre.psR q (SOCKit.mk_sub hq2)).2.1 (frame_stk hpre (by decide) (by decide) h)).trans
        (bd.mkE q hq2)
    intro q hq2
    have hm := (mk_congr h1 q).mp hq2
    rw [hmkE q hm, h1 q hm]
  have hn4 : (psOf d.dmem (psA m)).t.n ≤ 4 := by rw [hd, a70.n0]; decide
  have hps := StackOpenHead.addScalar_ps hsel hn4 hq
    (x := (eqSumsV (vecE st.data.dmem (at' (B m) 40)) [stackOf m]).headD 0)
    (by rw [x70 a70, fp_lo]; exact c.rsi.symm) (by rw [x70 a70, fp_hi]; exact c.rdx.symm)
    (fun q hq2 => h24_70 hpre hK bd c hq hq2) hmk
  rw [hd] at hps
  have hg : (psOf st.data.dmem (psA m)).ground = none :=
    StackOpenHead.ground_none (fun i hi => ps_data hpre bd.cf (inR (by omega))) a70.g0
  obtain ⟨s1, s2, h1, h2, h3⟩ := a70.run
  refine StackOpenSpec.Runs.bind_of h1 (StackOpenSpec.Runs.bind_of h2 (StackOpenSpec.Runs.bind_of h3 ?_))
  rw [hv40, hps]
  exact StackOpenSpec.Runs.bind_of (StackOpenSpec.runs_sendE hg) .ret

/-- **Back from `add_scalar`**: `A77`. -/
theorem post70 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState}
    (a70 : A70 K k m st) {st1 : MachineState} (c : C70 m st st1.data) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 77)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : AddScalar.Post st1.data st2.data)
    (hcf2 : CallFrameOut st.data (B m) (ws m) (InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data))
      st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) : A77 K k m st2 := by
  have bd := a70.bd
  have hq' := hq
  obtain ⟨-, -, hvec, hel, hre, -, -⟩ := hq'
  obtain ⟨hpt, hcap, hln⟩ := hdr70 hpre c
  have hsel : AddScalar.selfOf st1.data = psA m := c.rdi
  have hv : AddScalar.vOf st1.data = strV m := by unfold AddScalar.vOf; rw [hsel]; rfl
  have hR := blk70 hpre c
  have hf : SameOutside st.data.dmem st2.data.dmem (TX K m st.data.dmem) :=
    (c.fr.trans (fr70 hq)).mono fun q h => (tx70 hpre hK bd c h).1
  have hlen' : lenAt st2.data.dmem (strV m) = lenAt m.dmem (strV m) + 4 := by
    have := congrArg List.length hel
    simp only [elems, List.length_map, List.length_range, List.length_append, List.length_cons,
      List.length_nil] at this
    rw [hv] at this
    unfold AddScalar.xsOf AddScalar.lenM at this
    simp only [elems, List.length_map, List.length_range] at this
    rw [hv, hln, a70.ln] at this
    omega
  have hN : ∀ q, SB m st2.data.dmem q → SB m st.data.dmem q ∨ st.data.dmem.get? q = none := fun q hq2 => by
    refine new70 hpre c hq ?_
    unfold SB at hq2
    have := AddScalars.blk_le st2.data.dmem (strV m)
    unfold InRange at hq2 ⊢
    omega
  have hc0 : capAt st2.data.dmem (strV m) ≠ 0 := fun h0 => by
    have := (hv ▸ hvec).le
    rw [h0, hlen'] at this
    omega
  have hlv : ∀ q, (st.data.dmem.get? q).isSome → ¬SB m st.data.dmem q →
      live st2.data.dmem q = live st.data.dmem q := fun q hq2 hb => by
    rw [← c.lv q]
    refine hre.2.2 q (fun hn0 he => hb ?_) (fun he => ?_)
    · rw [← hR, he]
      exact SOCFresh.inR0 (Nat.pos_of_ne_zero hn0)
    · have hin : InRange (ptrAt st2.data.dmem (strV m)) (capAt st2.data.dmem (strV m) * 16) q := by
        rw [he, hv]; exact SOCFresh.inR0 (Nat.mul_pos (Nat.pos_of_ne_zero (hv ▸ hc0)) (by decide))
      rcases new70 hpre c hq hin with h | h
      · exact hb h
      · rw [h] at hq2; exact absurd hq2 (by decide)
  have kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r14, .r15],
      calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr hc => (hcs2 r hc).trans (c.kr r hr)
  have hcf' : CallFrameOut st.data (B m) (ws m) (SB m st.data.dmem) st2.data := hR ▸ hcf2
  have bd2 := Body.keepT hpre bd hcf' hf hN hlv (hv ▸ hvec) (by rw [hlen']; exact Nat.le_refl _)
    (kr .r12 (by simp) rfl) (kr .r14 (by simp) rfl) (kr .r15 (by simp) rfl) (kr .rbx (by simp) rfl)
  have hk' : ∀ q, ¬SB m st.data.dmem q → (st.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome :=
    fun q h1 h2 => hcf'.kept q h1 h2
  obtain ⟨pt2, hp40, hb40, hl40, hv40⟩ := nvk70 hpre hK bd c hq (o := 40) (by decide) (by decide) a70.pt
    (fun q h hb => a70.ptS q h hb) hlv hk'
  obtain ⟨sm2, hp64, hb64, hl64, -⟩ := nvk70 hpre hK bd c hq (o := 64) (by decide) (by decide) a70.sm
    (fun q h hb => a70.smS q h hb) hlv hk'
  have hV40 : ∀ q, VBlk m st2.data.dmem 40 q → VBlk m st.data.dmem 40 q := fun q h => by
    unfold VBlk at h ⊢; rwa [hp40, hb40] at h
  have hV64 : ∀ q, VBlk m st2.data.dmem 64 q → VBlk m st.data.dmem 64 q := fun q h => by
    unfold VBlk at h ⊢; rwa [hp64, hb64] at h
  have hpd := pdbT hpre bd hcf' hf hlv
  refine ⟨hpc2, by rw [hsp2, c.rsp, BitVec.add_assoc]; rfl, bd2, (hcs2 .r13 rfl).trans (c.r13.trans hp64.symm),
    (hcs2 .rbp rfl).trans c.rbp, pt2, by rw [hl40]; exact a70.ptN, sm2, by rw [hl64]; exact len70 a70,
    fun q h hb => ?_, fun q h hb => a70.smP q (hV64 q h) (hV40 q hb), fun q h hb => a70.smD q (hV64 q h)
      ((hpd q).mp hb), run70 hpre hK a70 c hq bd2.mkE hv40⟩
  rcases hN q hb with h2 | h2
  · exact a70.smS q (hV64 q h) h2
  · have := newv_data a70.sm (hV64 q h)
    rw [h2] at this
    exact absurd this (by decide)

/-- **The sums' first element sent.** -/
theorem s70 {K k : Nat} (hp : Placed code k) (hK : 1128 ≤ K)
    (has : Spec (Labels.label asL) AddScalar.Pre AddScalar.Post) : S70 K k := by
  intro m hpre st a70
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  refine walk70 hp hpre a70 fun st1 c hpc1 => ?_
  refine CallFrame.free (env := Env.ofMachine st1.data [] (fun _ => 0) 0) c.cf hpc1 has (pre70 hpre hK a70 c)
    (X := X70 st1.data) (Rf := InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data))
    (fun _ hq => ⟨fr70 hq, hq.2.2.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (post70 hpre hK a70 c hpc2 hsp2 hq hcf2 hcs2)
  intro p hp j hj hx
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 224 + (p.1 + j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega), hB]
  refine (tx70 hpre hK a70.bd c (.inr hx)).2 (frame_stk hpre (o := p.1 + j) (n := 1) (by omega) (by decide) ?_)
    (by omega)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact SOCFresh.inR0 (by decide)

end

end

end X86.Pilot.SOCS70
