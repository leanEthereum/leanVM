module

public import X86.Pilot.SOCS52d

/-!
# `stack_open::commit`: back from `grind(15)`, `A55`, and the step `S52`
-/

namespace X86.Pilot.SOCS52

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.StackOpenModel X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `grind`**: `A55`. -/
theorem post52 {K KG k : Nat} {m : MachineData} (hpre : Pre K m) (hK : KG + 16 ≤ K) {st : MachineState}
    (a52 : A52 K k m st) {st1 : MachineState} (c : C52 m st st1.data) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 55)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : GrindN.Post KG st1.data st2.data)
    (hcf2 : CallFrameOut st.data (B m) (ws m) (InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data))
      st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) : A55 K k m st2 := by
  have bd := a52.bd
  have hq' := hq
  obtain ⟨n, -, -, hvec, hel, hre, -, -⟩ := hq'
  obtain ⟨hpt, hcap, hln, -⟩ := hdr52 hpre c
  have hsel : AddScalar.selfOf st1.data = psA m := c.rdi
  have hv : AddScalar.vOf st1.data = strV m := by unfold AddScalar.vOf; rw [hsel]; rfl
  have hR := blk52 hpre c
  have hf : SameOutside st.data.dmem st2.data.dmem (TX K m st.data.dmem) :=
    (c.fr.trans (fr52 hq)).mono fun q h => (tx52 hpre hK bd c h).1
  have hlen' : lenAt st2.data.dmem (strV m) = lenAt m.dmem (strV m) + 3 := by
    have := congrArg List.length hel
    simp only [elems, List.length_map, List.length_range, List.length_append, List.length_cons,
      List.length_nil] at this
    rw [hv] at this
    unfold AddScalar.xsOf AddScalar.lenM at this
    simp only [elems, List.length_map, List.length_range] at this
    rw [hv, hln, a52.ln] at this
    omega
  have hN : ∀ q, SB m st2.data.dmem q → SB m st.data.dmem q ∨ st.data.dmem.get? q = none := fun q hq2 => by
    refine new52 hpre c hq ?_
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
      rcases new52 hpre c hq hin with h | h
      · exact hb h
      · rw [h] at hq2; exact absurd hq2 (by decide)
  have kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr hc => (hcs2 r hc).trans (c.kr r hr)
  have bd2 := Body.keepT hpre bd (hR ▸ hcf2) hf hN hlv (hv ▸ hvec) (by rw [hlen']; omega)
    (kr .r12 (by simp) rfl) (kr .r14 (by simp) rfl) (kr .r15 (by simp) rfl) (kr .rbx (by simp) rfl)
  have hd := psd52 hpre bd c
  have hmk : ∀ q, MkBytes st1.data.dmem (psA m) q → st2.data.dmem.get? q = st1.data.dmem.get? q := by
    have h1 : ∀ q, MkBytes m.dmem (psA m) q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq2 =>
      (c.fr q fun h => (hpre.psR q (SOCKit.mk_sub hq2)).2.1 (frame_stk hpre (by decide) (by decide) h)).trans
        (bd.mkE q hq2)
    intro q hq2
    have hm := (mk_congr h1 q).mp hq2
    rw [bd2.mkE q hm, h1 q hm]
  have hw0 : word st1.data.dmem (psA m) = 0 := by
    have := word_in (a := psA m) (o := 0) (by decide) (ps52c hpre c)
    simp only [at', BitVec.add_zero] at this
    rw [this]; exact a52.g0
  have hm8 : Mapped st1.data.dmem (psA m) 8 := fun i hi => c.cf.kept _ (ps_data hpre bd.cf (inR (by omega)))
  have hrun := StackOpenHead.grind_runs hsel (fun i hi => ps_data hpre bd2.cf (inR (by omega))) hq hmk
    (by rw [bits52 c]; decide) (by rw [bits52 c]; decide) (StackOpenHead.ground_none hm8 hw0)
  rw [bits52 c, hd] at hrun
  obtain ⟨hB, -, -, -, -⟩ := geo hpre
  exact ⟨hpc2, by rw [hsp2, c.rsp, BitVec.add_assoc]; rfl, bd2, (kr .r13 (by simp) rfl).trans a52.r13,
    ⟨_, a52.run, hrun⟩, hlen', (hcs2 .rbp rfl).trans c.rbp⟩

/-- **`grind(15)`.** -/
theorem s52 {K KG D k : Nat} (hp : Placed code k) (hK : KG + 16 ≤ K) (hD : D + 3696 ≤ KG)
    (hgr : Spec (Labels.label grL) (GrindN.Pre' KG D) (GrindN.Post KG)) : S52 K k := by
  intro m hpre st a52
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  refine walk52 hp hpre a52 fun st1 c hpc1 => ?_
  refine CallFrame.free (env := Env.ofMachine st1.data [] (fun _ => 0) 0) c.cf hpc1 hgr (pre52 hpre hK hD a52 c)
    (X := X52 KG st1.data) (Rf := InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data))
    (fun _ hq => ⟨fr52 hq, by obtain ⟨_, -, -, -, -, -, -, hsv⟩ := hq; exact hsv⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (post52 hpre hK a52 c hpc2 hsp2 hq hcf2 hcs2)
  intro p hp j hj hx
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 224 + (p.1 + j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega), hB]
  refine (tx52 hpre hK a52.bd c (.inr hx)).2 (frame_stk hpre (o := p.1 + j) (n := 1) (by omega) (by decide) ?_)
    (by omega)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact SOCFresh.inR0 (by decide)

end

end

end X86.Pilot.SOCS52
