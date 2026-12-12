module

public import NativeRustcVmArm.Code.Vm.BitLength.Names
public import NativeRustcVmArm.Code.Vm.TStateGrind.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exit
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Model

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript (tstateBytes TStateAt)

@[expose] public section

abbrev OpenGoal [Host] (a : Region) (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (iw : Array EW) (m0 : MachineData) (z : MachineState) :=
  z.pc = retOf m0 ∧ KeccakOpenPost a s inst first claim iw m0 z.data

/-- The prologue's copies of the register arguments, before squeezing the transcript. -/
structure EntryRegs (m0 st : MachineData) : Prop where
  x19 : st.regs.X19 = m0.regs.X2
  x20 : st.regs.X20 = m0.regs.X1
  x21 : st.regs.X21 = m0.regs.X3
  x23 : st.regs.X23 = m0.regs.X4
  x24 : st.regs.X24 = m0.regs.X6
  x25 : st.regs.X25 = m0.regs.X0
  x26 : st.regs.X26 = m0.regs.X5
  x27 : st.regs.X27 = m0.regs.X7

end

public section

variable {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

/-- The current transcript survives a change confined to the opening's stack. -/
theorem ts_stack [Labels] (h : KeccakOpenPre a s inst first claim iw m0)
    {d d' : DataMem} {t : TState} (ht : TStateAt d (tA m0) a t) (hk : Kept d d')
    (hs : SameOutside d d' (InRange (stackBelow m0 keccakOpenStack) keccakOpenStack)) :
    TStateAt d' (tA m0) a t := by
  have ha := pre_areas h
  have hns := noWrap_stackBelow h.1
  exact ht.frame hk (fun q hq ↦ ⟨
    NativeRustcVm.Apart.not_inRange (Areas.apart_stack ha mem_ts).symm hns ht.footprint.1.2 hq,
    NativeRustcVm.Apart.not_inRange (Areas.stack_rs ha (r := a) (by simp)) hns ht.footprint.2.1.2 hq⟩) hs

variable [Host] {k : Nat}

/-- The prologue, `bit_length(1)`, and `grind(0)`, up to the squeeze on success. -/
theorem grind_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hbl : Spec (Labels.label NativeRustcVmArm.Vm.BitLength.entryLabel) BitLengthPre BitLengthPost)
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (cont : ∀ st t, st.pc = Host.addrOf (k + b3Offset) → Body m0 st.data → EntryRegs m0 st.data →
      (grind 0).run s = some ((), t) → TStateAt st.data.dmem (tA m0) a t →
      Eventually (step1 Host.exe) (OpenGoal a s inst first claim iw m0) st) :
    Eventually (step1 Host.exe) (OpenGoal a s inst first claim iw m0)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hc := ctx h
  obtain ⟨hmap, hn, _⟩ := frame_ok h.1 frame_le
  have hwf0 := wf_one hmap hn
  have hm0 : Match (Env.ofMachine m0 [(fbA m0, 272)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, trivial⟩
      (show _ = fbA m0 + 272#64 from (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) e0 hwf0 hm0 fun z0 hz0 pc0 ↦ ?_
  have hb0 : Body m0 z0.data := Frame.of_entry h.1 frame_le hz0 rfl (by decide +kernel)
    (fun r hr hnot ↦ False.elim (hnot (by cases r <;> simp_all [calleeRegs, slots]))) (by decide +kernel)
  have hregs0 : EntryRegs m0 z0.data := by
    exact ⟨UInt64.toBitVec_inj.mp (hz0.regs .X19 _ rfl), UInt64.toBitVec_inj.mp (hz0.regs .X20 _ rfl),
      UInt64.toBitVec_inj.mp (hz0.regs .X21 _ rfl), UInt64.toBitVec_inj.mp (hz0.regs .X23 _ rfl),
      UInt64.toBitVec_inj.mp (hz0.regs .X24 _ rfl), UInt64.toBitVec_inj.mp (hz0.regs .X25 _ rfl),
      UInt64.toBitVec_inj.mp (hz0.regs .X26 _ rfl), UInt64.toBitVec_inj.mp (hz0.regs .X27 _ rfl)⟩
  have ts0 := ts_stack h (pre_ts h) (hz0.kept hwf0)
    (fun q hq ↦ hz0.sameOutside hwf0 q fun hwr ↦ hq (hc.inRange_frame
      (Written.inRange_le (r := 0) rfl hn (by decide) (by decide +kernel) hwr)))
  refine call_then pc0 hbl trivial fun z1 pc1 hpost1 ↦ ?_
  obtain ⟨hx, hsame, hsave⟩ := hpost1
  have hb1 := hb0.call h.1 (show 272 + bitLengthStack ≤ keccakOpenStack by decide)
    (fun p hp ↦ (slots_le p hp).2) (wsOff_of_areas (pre_areas h) h.1) hsame
    (fun _ hq ↦ Or.inl hq) hsave
  have ts1 := ts_stack h ts0 hsave.2.2 (fun q hq ↦ hsame q fun hq' ↦ hq
    (hb0.stack_in h.1 (by decide) hq'))
  have hx1 : z1.data.regs.X0 = 1 := by
    apply UInt64.toNat_inj.mp
    rw [hx, show z0.data.regs.X0 = 1 from UInt64.toBitVec_inj.mp (hz0.regs .X0 _ rfl)]
    rfl
  have pc1' : z1.pc = Host.addrOf (k + b1Offset) := pc1.trans (by rw [Nat.add_assoc, b0_next])
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) e1 (Env.wf_nil _) pc1' (match_nil _)
    fun z2 hz2 pc2 ↦ ?_
  have hb2 := hb1.of_block (match_nil _) hz2 (Env.wf_nil _) rfl all_slots (by decide)
  have dm2 := hz2.dmem_eq (Env.wf_nil _) rfl
  have z20 : z2.data.regs.X0.toBitVec = tA m0 :=
    (hz2.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec ((hsave.1 .X25 rfl).trans hregs0.x25))
  have bits2 : grindBits z2.data = 0 := by
    unfold grindBits
    rw [show z2.data.regs.X1.toNat = (z2.data.regs.getXReg .X1).toBitVec.toNat from rfl,
      hz2.regs .X1 _ rfl]
    sym_simp
    rw [show (Env.ofMachine z1.data []).regs .X0 = 1#64 from congrArg UInt64.toBitVec hx1]
    rfl
  have hAt := atBody h hb2
  have hle : 272 + grindStack ≤ keccakOpenStack := by decide
  refine call_then pc2 (hgr a s) ⟨hc.stackOk hAt hle, hc.rcAt hAt hle, ?_, ?_, by rw [bits2]; decide⟩
    fun z3 pc3 hpost3 ↦ ?_
  · rw [z20, dm2]; exact ts1
  · rw [z20]; exact hc.tstateOk hAt hle
  obtain ⟨hx3, hnext3, hsame3, hsave3⟩ := hpost3
  rw [z20, bits2] at hnext3
  rw [bits2] at hx3
  have hb3 := hb2.call h.1 hle (fun p hp ↦ (slots_le p hp).2)
    (wsOff_of_areas (pre_areas h) h.1) hsame3 (fun _ hp ↦ hp.elim
      (fun hp ↦ Or.inr (writes_ts (z20 ▸ hp))) Or.inl) hsave3
  have pc3' : z3.pc = Host.addrOf (k + b2Offset) := pc3.trans (by rw [Nat.add_assoc, b1_next])
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) e2 (Env.wf_nil _) pc3' (match_nil _)
    fun z4 hz4 pc4 ↦ ?_
  have hb4 := hb3.of_block (match_nil _) hz4 (Env.wf_nil _) rfl all_slots (by decide)
  have dm4 := hz4.dmem_eq (Env.wf_nil _) rfl
  have keep2 := KeccakGkr.Match.regs_keep (match_nil _) hz2 [.X19,.X20,.X21,.X23,.X24,.X25,.X26,.X27]
    (by decide)
  have keep4 := KeccakGkr.Match.regs_keep (match_nil _) hz4 [.X19,.X20,.X21,.X23,.X24,.X25,.X26,.X27]
    (by decide)
  have keep (r : XReg) (hr : r ∈ [XReg.X19,.X20,.X21,.X23,.X24,.X25,.X26,.X27])
      (hc : calleeSaved r = true) : z4.data.regs.getXReg r = z0.data.regs.getXReg r := by
    rw [keep4 r hr, hsave3.1 r hc, keep2 r hr, hsave.1 r hc]
  cases hr : (grind 0).run s with
  | none =>
    have hx : z3.data.regs.X0 = 0 := by rw [hx3, hr]; rfl
    have pc : z4.pc = Host.addrOf (k + b21Offset) := by
      simp only [PcOk] at pc4
      sym_simp at pc4
      rw [show (Env.ofMachine z3.data []).regs .X0 = 0#64 from congrArg UInt64.toBitVec hx] at pc4
      exact pc4.trans (label_at hp b21_in_code rfl)
    have hn' : runOpen s inst first claim iw m0 = none := by rw [runOpen_eq, hr]; rfl
    refine return_run hp h pc hb4 ?_ (by simp [hn'])
    rw [hn', show z4.data.regs.X0 = z3.data.regs.X0 from UInt64.toBitVec_inj.mp
      (hz4.regs .X0 _ rfl), hx]
    rfl
  | some r =>
    obtain ⟨u, t⟩ := r
    cases u
    have hx : z3.data.regs.X0 = 1 := by rw [hx3, hr]; rfl
    have pc : z4.pc = Host.addrOf (k + b3Offset) := by
      simp only [PcOk] at pc4
      sym_simp at pc4
      rw [show (Env.ofMachine z3.data []).regs .X0 = 1#64 from congrArg UInt64.toBitVec hx] at pc4
      exact pc4.trans (by rw [Nat.add_assoc, b2_next]; rfl)
    refine cont z4 t pc hb4 ?_ hr (by rw [dm4]; exact hnext3 _ _ hr)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (keep .X19 (by simp) rfl).trans hregs0.x19
    · exact (keep .X20 (by simp) rfl).trans hregs0.x20
    · exact (keep .X21 (by simp) rfl).trans hregs0.x21
    · exact (keep .X23 (by simp) rfl).trans hregs0.x23
    · exact (keep .X24 (by simp) rfl).trans hregs0.x24
    · exact (keep .X25 (by simp) rfl).trans hregs0.x25
    · exact (keep .X26 (by simp) rfl).trans hregs0.x26
    · exact (keep .X27 (by simp) rfl).trans hregs0.x27

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
