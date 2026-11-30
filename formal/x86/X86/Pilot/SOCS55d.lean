module

public import X86.Pilot.SOCS55c

/-!
# `stack_open::commit`: back from `sample_vec`, `A60`, and the step `S55`
-/

namespace X86.Pilot.SOCS55

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.RustAllocKit X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `sample_vec`**: `A60`. -/
theorem post55 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState}
    (a55 : A55 K k m st) {st1 : MachineState} (c : C55 m st st1.data) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 60)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : SVz.PostZ st1.data st2.data) (hcf2 : CallFrame st.data (B m) (ws m) st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) : A60 K k m st2 := by
  have bd := a55.bd
  have l7 := hpre.ln7
  have hs : SampleVec.sfOf st1.data = psA m := c.rsi
  have hln : SampleVec.nOf st1.data = lnOf m := by unfold SampleVec.nOf lnOf; rw [c.rdx]
  have hfx : SameOutside st.data.dmem st2.data.dmem
      (fun q => InRange (B m + BitVec.ofNat 64 16) 8 q ∨ X55 st1.data q) := c.fr.trans (fr55 hq)
  have hf : SameOutside st.data.dmem st2.data.dmem (TX K m st.data.dmem) :=
    hfx.mono fun q h => (tx55 hpre hK a55 c h).1
  have h24 : ∀ q, InRange (strV m) 24 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q h =>
    hfx q (st55 hpre hK a55 c (.inl h))
  have hdr := hdr_in (a := strV m) (o := 0) (by decide) h24
  have hc := word_in (a := strV m) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at hdr hc
  have hcap : capAt st2.data.dmem (strV m) = capAt st.data.dmem (strV m) := by unfold capAt; rw [hc]
  have hSB : ∀ q, SB m st2.data.dmem q ↔ SB m st.data.dmem q := fun q => by
    unfold SB blkAt; rw [hdr.1, hcap]
  obtain ⟨hpt, hptN, hptr, hnew, hblk⟩ := pt55 hpre a55 c hq
  have hlv0 : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q h => by
    rw [← c.lv q]
    obtain ⟨-, -, -, -, hA⟩ := hq.1.2.2.2.2.1 (by rw [hln]; omega)
    refine hA.2 q fun he => ?_
    have h1 := c.cf.kept q h
    rw [he] at h1
    have := hnew 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this] at h1
    exact absurd h1 (by decide)
  have hvec : VecAt st2.data.dmem (strV m) 16 := by
    refine vecAt_keepR bd.psOk.stream h24 (fun h0 => hlv0 _ ?_) fun h0 => ?_
    · obtain ⟨-, -, hM, -⟩ := bd.psOk.stream.own h0
      exact mapped_q hM (inR0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide))) (Nat.le_refl _)
    · obtain ⟨-, -, hM, -⟩ := bd.psOk.stream.own h0
      exact hM.of_kept hcf2.kept
  have kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr hc => (hcs2 r hc).trans (c.kr r hr)
  have bd2 := Body.keepT hpre bd ⟨hcf2.words, hcf2.df, fun q _ hm => hcf2.kept q hm⟩ hf
    (fun q h => .inl ((hSB q).mp h)) (fun q h _ => hlv0 q h) hvec (by rw [hdr.2]; exact bd.len)
    (kr .r12 (by simp) rfl) (kr .r14 (by simp) rfl) (kr .r15 (by simp) rfl) (kr .rbx (by simp) rfl)
  refine ⟨hpc2, by rw [hsp2, c.rsp, BitVec.add_assoc]; rfl, bd2, (kr .r13 (by simp) rfl).trans a55.r13,
    (hcs2 .rbp rfl).trans c.rbp, hpt, hptN, ?_, run55 hpre hK a55 c hq, by rw [hdr.2]; exact a55.ln,
    fun q hv hb => ?_, n055 hpre c hq⟩
  · have := hq.2 (by rw [hln]; omega)
    rwa [hs] at this
  · have hb' := (hSB q).mp hb
    have hc0 : capAt st.data.dmem (strV m) ≠ 0 := fun h0 => by
      unfold SB blkAt InRange at hb'; simp only [h0, ite_true] at hb'; omega
    obtain ⟨-, -, hM, -⟩ := bd.psOk.stream.own hc0
    have hd := c.cf.kept q (mapped_q hM (by unfold SB blkAt at hb'; simp only [hc0, ite_false] at hb'; exact hb')
      (Nat.le_refl _))
    unfold VBlk at hv
    rw [hptr, hblk] at hv
    have e := add_sub_q (SampleVec.blk st1.data st2.data) q
    have := hnew _ hv
    rw [e] at this
    rw [this] at hd
    exact absurd hd (by decide)

/-- **`sample_vec(log_n)`.** -/
theorem s55 {K k : Nat} (hp : Placed code k) (hK : 1128 ≤ K)
    (hsv : Spec (Labels.label svL) SampleVec.Pre SVz.PostZ) : S55 K k := by
  intro m hpre st a55
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  refine walk55 hp hpre a55 fun st1 c hpc1 => ?_
  refine CallFrame.step (env := Env.ofMachine st1.data [] (fun _ => 0) 0) c.cf hpc1 hsv (pre55 hpre hK a55 c)
    (X := X55 st1.data) (fun _ hq => ⟨fr55 hq, hq.1.2.2.2.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 =>
      .done _ (post55 hpre hK a55 c hpc2 hsp2 hq hcf2 hcs2)
  intro p hp j hj hx
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 224 + (p.1 + j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega), hB]
  refine (tx55 hpre hK a55 c (.inr hx)).2 (frame_stk hpre (o := p.1 + j) (n := 1) (by omega) (by decide) ?_)
    (by omega)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact SOCFresh.inR0 (by decide)

end

end

end X86.Pilot.SOCS55
