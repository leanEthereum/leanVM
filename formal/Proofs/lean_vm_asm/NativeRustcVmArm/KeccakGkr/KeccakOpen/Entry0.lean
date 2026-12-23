module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exit

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region InAny EWAt WordAt)
open NativeRustcVm.Transcript (spongeBytes tstateBytes TStateAt)

@[expose] public section

abbrev OpenGoal [Host] (a : Region) (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (iw : Array EW) (m0 : MachineData) (z : MachineState) :=
  z.pc = retOf m0 ∧ KeccakOpenPost a s inst first claim iw m0 z.data

/-- The prologue's register arguments and incoming result pointer. -/
structure EntryRegs (m0 st : MachineData) : Prop where
  x21 : st.regs.X21 = m0.regs.X4
  x22 : st.regs.X22 = m0.regs.X2
  x23 : st.regs.X23.toBitVec = oA m0
  x24 : st.regs.X24 = m0.regs.X0
  x25 : st.regs.X25 = m0.regs.X5
  x26 : st.regs.X26 = m0.regs.X6
  x29 : st.regs.X29 = m0.regs.X7

/-- The entry at the first product: the cubic challenge is returned in a local slot. -/
structure SqueezedAt (a : Region) (m0 : MachineData) (s : TState) (st : MachineData) : Prop where
  body : Body m0 st
  regs : EntryRegs m0 st
  ts : TStateAt st.dmem (tA m0) a (squeezed s)
  gamma : EWAt st.dmem (loc m0 328) (challenge s)
  instPtr : WordAt st.dmem (loc m0 128) m0.regs.X1
  firstPtr : WordAt st.dmem (loc m0 144) m0.regs.X3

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

/-- The prologue calls `squeeze` directly and preserves the three pointer arguments. -/
theorem squeeze_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp)) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + b1Offset) ∧ SqueezedAt a m0 s z.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hc := ctx h
  obtain ⟨hmap, hn⟩ := frame_args h
  have hwf := wf_one hmap hn
  have hm : Match (Env.ofMachine m0 [(fbA m0, 456)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, trivial⟩
      (show _ = fbA m0 + 448#64 from (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) e0 hwf hm fun z hz pc ↦ ?_
  have hs : SameOutside m0.dmem z.data.dmem (InRange (stackBelow m0 keccakOpenStack) keccakOpenStack) :=
    fun p hp' ↦ hz.sameOutside hwf p fun hw ↦ hp' (hc.inRange_frame
      (Written.inRange_le (r := 0) rfl hn (by decide : 448 ≤ 456) (by native_decide) hw))
  have hb : Body m0 z.data := ⟨by
    rw [hz.sp]
    change fbA m0 + 0#64 = fbA m0
    exact BitVec.add_zero _,
    slotsAt_of_writes hz (by native_decide),
    fun r hr hnot ↦ False.elim (by simpa using all_slots r hr hnot),
    fun p hp' ↦ hs p fun hq ↦ hp' ⟨_, List.mem_cons_self, hq⟩, hz.kept hwf⟩
  have ht := ts_stack h (pre_ts h) hb.kept hs
  have hAt := atBody h hb
  have hle : 448 + squeezeStack ≤ keccakOpenStack := by native_decide
  have ho : z.data.regs.X0.toBitVec = loc m0 328 := hz.regs .X0 _ rfl
  have htr : z.data.regs.X1.toBitVec = tA m0 := hz.regs .X1 _ rfl
  have hout := hc.outOk hAt hle (by decide : 328 + 24 ≤ 448)
  have hsp : spongeBytes ≤ tstateBytes := by native_decide
  have hpre : SqueezePre s.sponge z.data := by
    unfold SqueezePre
    rw [ho, htr]
    exact ⟨hc.stackOk hAt hle, hc.rcAt hAt hle, hc.spongeOk hAt hle, ht.sponge,
      hout.1, hout.2.1, NativeRustcVm.Apart.mono hout.2.2.1 le_rfl le_rfl le_rfl
        (Nat.add_le_add_left hsp _), hout.2.2.2.2.1, hout.2.2.2.2.2⟩
  refine call_then pc (hsq s.sponge) hpre fun y pcy hy ↦ ?_
  obtain ⟨hg, hsp', hsame, hsv⟩ := hy
  rw [ho] at hg hsame
  rw [htr] at hsp' hsame
  have hR : ∀ q, InRange (loc m0 328) 24 q ∨ InRange (tA m0) spongeBytes q ∨
      InRange (stackBelow z.data squeezeStack) squeezeStack q →
      InRange (stackBelow z.data squeezeStack) squeezeStack q ∨ InAny (wsOf m0) q ∨ InRange (fbA m0) 352 q := by
    rintro q (hq | hq | hq)
    · exact .inr (.inr (inRange_mono hq (by native_decide)))
    · exact .inr (.inl (writes_ts (Nat.lt_of_lt_of_le hq hsp)))
    · exact .inl hq
  have hby := hb.call_local h.1 hle slots_le (by native_decide) (wsOff_of_areas (pre_areas h) h.1) hsame hR hsv
  have hty : TStateAt y.data.dmem (tA m0) a (squeezed s) := by
    have htOk := hc.tstateOk hAt hle
    have hns := noWrap_stackBelow (hc.stackOk hAt hle)
    refine ht.with_sponge (R := fun q ↦ InRange (loc m0 328) 24 q ∨
      InRange (stackBelow z.data squeezeStack) squeezeStack q) hsv.2.2 ?_ ?_ hsp'
    · rintro q (hq | hq)
      · exact ⟨NativeRustcVm.Apart.not_inRange hout.2.2.1 hout.2.1 ht.footprint.1.2 hq,
          NativeRustcVm.Apart.not_inRange hout.2.2.2.1 hout.2.1 ht.footprint.2.1.2 hq⟩
      · exact ⟨NativeRustcVm.Apart.not_inRange htOk.1.symm hns ht.footprint.1.2 hq,
          NativeRustcVm.Apart.not_inRange htOk.2.1.symm hns ht.footprint.2.1.2 hq⟩
    · apply NativeRustcVm.SameOutside.mono hsame
      rintro q (hq | hq | hq)
      · exact .inr (.inl hq)
      · obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
        exact .inl ⟨i, Nat.lt_of_lt_of_le hi hsp, hi, rfl⟩
      · exact .inr (.inr hq)
  have keep {o : Nat} {v : UInt64} (hword : WordAt z.data.dmem (loc m0 o) v) (hle' : o + 8 ≤ 328) :
      WordAt y.data.dmem (loc m0 o) v := by
    refine NativeRustcVm.BytesAt.of_sameOutside hword hsame fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    change (InRange (loc m0 328) 24 _ ∨ _ ∨ _) at hq
    rw [NativeRustcVm.addr_add_add] at hq
    rcases hq with hq | hq | hq
    · exact not_inRange_off (by omega) (by native_decide) (.inl (by omega)) hq
    · exact slot_not h.1 frame_le (wsOff_of_areas (pre_areas h) h.1) (by omega : o + i < 448)
        (writes_ts (Nat.lt_of_lt_of_le hq hsp))
    · unfold stackBelow at hq
      rw [hb.sp] at hq
      exact not_inRange_below (by
        have hN : squeezeStack < 1024 := by native_decide
        omega) hq
  have cp (r : XReg) (hcal : calleeSaved r = true) {v : UInt64}
      (hr : z.data.regs.getXReg r = v) : y.data.regs.getXReg r = v :=
    (hsv.1 r hcal).trans hr
  have harg : WordAt m0.dmem (loc m0 448) (NativeRustcVm.wordOf m0.dmem m0.regs.SP.toBitVec) := by
    rw [show loc m0 448 = m0.regs.SP.toBitVec from BitVec.sub_add_cancel _ _]
    exact NativeRustcVm.wordAt_of_mapped (Areas.ok (pre_areas h) (.inr mem_args)).1
  have hOut : z.data.regs.X23.toBitVec = oA m0 :=
    (hz.regs .X23 _ rfl).trans (Sumcheck.load_word
      (env := Env.ofMachine m0 [(fbA m0, 456)]) (r := 0) (off := 448) harg)
  refine .done _ ⟨pcy.trans (by rw [Nat.add_assoc, b0_next]), hby,
    ⟨cp .X21 rfl (UInt64.toBitVec_inj.mp (hz.regs .X21 _ rfl)),
      cp .X22 rfl (UInt64.toBitVec_inj.mp (hz.regs .X22 _ rfl)),
      (congrArg UInt64.toBitVec (hsv.1 .X23 rfl)).trans hOut,
      cp .X24 rfl (UInt64.toBitVec_inj.mp (hz.regs .X24 _ rfl)),
      cp .X25 rfl (UInt64.toBitVec_inj.mp (hz.regs .X25 _ rfl)),
      cp .X26 rfl (UInt64.toBitVec_inj.mp (hz.regs .X26 _ rfl)),
      cp .X29 rfl (UInt64.toBitVec_inj.mp (hz.regs .X29 _ rfl))⟩, hty, hg,
    keep (Sumcheck.Match.wordAt_write hz (r := 0) (o := 128) (v := .reg .X1) rfl (by native_decide) (by native_decide))
      (by native_decide),
    keep (Sumcheck.Match.wordAt_write hz (r := 0) (o := 144) (v := .reg .X3) rfl (by native_decide) (by native_decide))
      (by native_decide)⟩

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
