module

public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.EntryFrame
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.ReadData

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript (tstateBytes spongeBytes TStateAt)
open NativeRustcVm.KeccakGkr (ClaimAt claimBytes)

@[expose] public section

/-- `b6` receives the product to be added to the reduced claim. -/
structure BatchAt (a : Region) (m0 : MachineData) (t : TState) (gamma : EW) (claim : KeccakClaimW)
    (st : MachineData) : Prop where
  body : Body m0 st
  ts : TStateAt st.dmem (tA m0) a t
  words : BatchWords m0 gamma st
  product : (⟨st.regs.X0, st.regs.X1⟩ : EW) = gamma * (committed m0 + gamma * openInputValue m0)
  x19 : st.regs.X19 = m0.regs.X2
  x20 : st.regs.X20 = claim.value.c1
  x21 : st.regs.X21 = claim.value.c0
  x22 : st.regs.X22.toBitVec = oA m0
  x23 : st.regs.X23 = m0.regs.X2
  x25 : st.regs.X25 = m0.regs.X0
  x28 : st.regs.X28.toBitVec = oA m0

/-- The saved arguments and transcript passed to the sponge. -/
structure SqueezeArgs (a : Region) (m0 : MachineData) (t : TState) (st : MachineData) : Prop where
  body : Body m0 st
  ts : TStateAt st.dmem (tA m0) a t
  args : EntryRegs m0 st
  w112 : NativeRustcVm.WordAt st.dmem (loc m0 112) m0.regs.X1
  w120 : NativeRustcVm.WordAt st.dmem (loc m0 120) m0.regs.X3
  x0 : st.regs.X0.toBitVec = tA m0
  x28 : st.regs.X28.toBitVec = oA m0
  x29 : st.regs.X29 = (openInputValue m0).c1

/-- `b4` receives the challenge returned by the sponge, with the original arguments still live. -/
structure SqueezedAt (a : Region) (m0 : MachineData) (t : TState) (st : MachineData) : Prop where
  body : Body m0 st
  ts : TStateAt st.dmem (tA m0) a (squeezed t)
  args : EntryRegs m0 st
  w112 : NativeRustcVm.WordAt st.dmem (loc m0 112) m0.regs.X1
  w120 : NativeRustcVm.WordAt st.dmem (loc m0 120) m0.regs.X3
  x0 : st.regs.X0 = (challenge t).c0
  x1 : st.regs.X1 = (challenge t).c1
  x28 : st.regs.X28.toBitVec = oA m0
  x29 : st.regs.X29 = (openInputValue m0).c1

/-- `b5` receives the challenge times the original input claim. -/
structure InputProductAt (a : Region) (m0 : MachineData) (t : TState) (claim : KeccakClaimW)
    (st : MachineData) : Prop where
  body : Body m0 st
  ts : TStateAt st.dmem (tA m0) a (squeezed t)
  w112 : NativeRustcVm.WordAt st.dmem (loc m0 112) m0.regs.X1
  w120 : NativeRustcVm.WordAt st.dmem (loc m0 120) m0.regs.X3
  w144 : NativeRustcVm.WordAt st.dmem (loc m0 144) m0.regs.X4
  x0 : st.regs.X0 = (challenge t * openInputValue m0).c0
  x1 : st.regs.X1 = (challenge t * openInputValue m0).c1
  x19 : st.regs.X19 = (challenge t).c1
  x20 : st.regs.X20 = claim.value.c1
  x21 : st.regs.X21 = claim.value.c0
  x22 : st.regs.X22 = (challenge t).c0
  x23 : st.regs.X23 = m0.regs.X2
  x24 : st.regs.X24 = m0.regs.X6
  x25 : st.regs.X25 = m0.regs.X0
  x26 : st.regs.X26 = m0.regs.X5
  x28 : st.regs.X28.toBitVec = oA m0

end

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

/-- The multiplication's two outputs, with the opening's frame preserved. -/
theorem mul_call (h : KeccakOpenPre a s inst first claim iw m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (hb : Body m0 st.data)
    {env : Env} (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) next st)
    (cont : ∀ z, z.pc = next → Body m0 z.data → EWMulPost st.data z.data →
      Eventually (step1 Host.exe) R z) : Eventually (step1 Host.exe) R st := by
  have hle : 272 + ewMulStack ≤ keccakOpenStack := by decide
  refine call_then hpc hmul (hb.stackOk h.1 (by decide) hle) fun z hpc' hpost ↦ ?_
  exact cont z hpc' (hb.call h.1 hle (fun p hp ↦ (slots_le p hp).2)
    (wsOff_of_areas (pre_areas h) h.1) hpost.2.2.1 (fun _ hw ↦ Or.inl hw) hpost.2.2.2) hpost

/-- Save the instance and initial claim addresses and load the stack arguments. -/
private theorem squeeze_setup (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    {st : MachineState} {t : TState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hb : Body m0 st.data) (hr : EntryRegs m0 st.data) (ht : TStateAt st.data.dmem (tA m0) a t) :
    Eventually (step1 Host.exe) (fun z ↦
      PcOk (Env.ofMachine st.data [(fbA m0, 296)]) (.call NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel)
        (Host.addrOf (k + b4Offset)) z ∧ SqueezeArgs a m0 t z.data) st := by
  have hA := pre_areas h
  have hws := wsOff_of_areas hA h.1
  have hf := (frame_args h).2
  obtain ⟨hwf, hm⟩ := match_body h hb
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) e3 hwf hpc hm fun z3 hm3 pc3 ↦ ?_
  have hb3 := hb.write_local (lo := 176) h.1 frame_le slots_le (by decide) hws hm hm3 hwf rfl
    all_slots (by decide) fun _ hh ↦ Or.inr (Written.inRange_le (r := 0) rfl hf (by decide) (by decide +kernel) hh)
  have ts3 := ts_frame h (by decide : 112 + 16 ≤ 272) ht (hm3.kept hwf)
    (local_change hm3 hwf hf (lo := 112) (hi := 128) (by decide) (by decide +kernel))
  have w112 : NativeRustcVm.WordAt z3.data.dmem (loc m0 112) m0.regs.X1 := by
    rw [← hr.x20]
    exact Sumcheck.Match.wordAt_write hm3 (r := 0) (o := 112) (v := .reg .X20) rfl (by decide) (by decide +kernel)
  have w120 : NativeRustcVm.WordAt z3.data.dmem (loc m0 120) m0.regs.X3 := by
    rw [← hr.x21]
    exact Sumcheck.Match.wordAt_write hm3 (r := 0) (o := 120) (v := .reg .X21) rfl (by decide) (by decide +kernel)
  have x28 : z3.data.regs.X28.toBitVec = oA m0 :=
    (hm3.regs .X28 _ rfl).trans (Sumcheck.load_word
      (env := Env.ofMachine st.data [(fbA m0, 296)]) (r := 0) (off := 288) (arg_word h hb (o := 16) (by decide)))
  have hhi : NativeRustcVm.WordAt st.data.dmem (loc m0 272) (openInputValue m0).c1 := by
    have hw := arg_word h hb (o := 0) (by decide)
    change NativeRustcVm.WordAt st.data.dmem (loc m0 272)
      (NativeRustcVm.wordOf m0.dmem (m0.regs.SP.toBitVec + 0#64)) at hw
    rwa [BitVec.add_zero] at hw
  have x29 : z3.data.regs.X29 = (openInputValue m0).c1 := valueReg hm3 .X29 rfl
    (Sumcheck.load_word (env := Env.ofMachine st.data [(fbA m0, 296)]) (r := 0) (off := 272) hhi)
  have x30 : z3.data.regs.X0.toBitVec = tA m0 :=
    congrArg UInt64.toBitVec ((copyReg hm3 .X0 .X25 rfl).trans hr.x25)
  have pc3' : PcOk (Env.ofMachine st.data [(fbA m0, 296)]) (.call NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel)
      (Host.addrOf (k + b4Offset)) z3 := by
    rw [← b3_next, ← Nat.add_assoc]
    exact pc3
  exact .done _ ⟨pc3', hb3, ts3,
    ⟨(copyReg hm3 .X19 .X19 rfl).trans hr.x19, (copyReg hm3 .X20 .X20 rfl).trans hr.x20,
      (copyReg hm3 .X21 .X21 rfl).trans hr.x21, (copyReg hm3 .X23 .X23 rfl).trans hr.x23,
      (copyReg hm3 .X24 .X24 rfl).trans hr.x24, (copyReg hm3 .X25 .X25 rfl).trans hr.x25,
      (copyReg hm3 .X26 .X26 rfl).trans hr.x26, (copyReg hm3 .X27 .X27 rfl).trans hr.x27⟩,
    w112, w120, x30, x28, x29⟩

/-- Call the sponge and keep the rest of the transcript and the opening's saved arguments. -/
private theorem squeeze_run (h : KeccakOpenPre a s inst first claim iw m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    {z3 : MachineState} {t : TState} {env : Env} {next : Int64}
    (pc3 : PcOk env (.call NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) next z3)
    (B : SqueezeArgs a m0 t z3.data) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = next ∧ SqueezedAt a m0 t z.data) z3 := by
  have hc := ctx h
  have hws := wsOff_of_areas (pre_areas h) h.1
  obtain ⟨hb3, ts3, hr, w112, w120, x30, x28, x29⟩ := B
  have hAt := atBody h hb3
  have hsqle : 272 + squeezeStack ≤ keccakOpenStack := by decide
  have hsp : SqueezePre t.sponge z3.data := by
    unfold SqueezePre
    rw [x30]
    exact ⟨hc.stackOk hAt hsqle, hc.rcAt hAt hsqle, hc.spongeOk hAt hsqle, ts3.sponge⟩
  refine call_then pc3 (hsq t.sponge) hsp fun z4 pc4 hq4 ↦ ?_
  obtain ⟨x40, x41, hsp4, hs4, hsv4⟩ := hq4
  rw [x30] at hsp4 hs4
  have hsp_le : spongeBytes ≤ tstateBytes := by decide
  have hs4' : ∀ q, InRange (tA m0) spongeBytes q ∨
      InRange (stackBelow z3.data squeezeStack) squeezeStack q →
      InRange (stackBelow z3.data squeezeStack) squeezeStack q ∨ InAny (wsOf m0) q := by
    intro q hq
    rcases hq with hq | hq
    · exact .inr (writes_ts (range_mono hq hsp_le))
    · exact .inl hq
  have hb4 := hb3.call h.1 hsqle (fun p hp ↦ (slots_le p hp).2) hws hs4 hs4' hsv4
  have ts4 : TStateAt z4.data.dmem (tA m0) a (squeezed t) := by
    have htOk := hc.tstateOk hAt hsqle
    have hn := noWrap_stackBelow (hc.stackOk hAt hsqle)
    refine ts3.with_sponge (R := fun q ↦ InRange (stackBelow z3.data squeezeStack) squeezeStack q) hsv4.2.2
      (fun q hq ↦ ⟨NativeRustcVm.Apart.not_inRange htOk.1.symm hn ts3.footprint.1.2 hq,
        NativeRustcVm.Apart.not_inRange htOk.2.1.symm hn ts3.footprint.2.1.2 hq⟩)
      (fun q hq ↦ hs4 q ?_) hsp4
    intro hh
    rcases hh with hh | hh
    · obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hh
      exact hq (.inl ⟨i, lt_of_lt_of_le hi hsp_le, hi, rfl⟩)
    · exact hq (.inr hh)
  have w112 := local_call_keep hb3 w112 (by decide) (by decide) hs4 hs4' h
  have w120 := local_call_keep hb3 w120 (by decide) (by decide) hs4 hs4' h
  have ks4 (r : XReg) (hcal : calleeSaved r = true) {v : UInt64}
      (hv : z3.data.regs.getXReg r = v) : z4.data.regs.getXReg r = v :=
    (hsv4.1 r hcal).trans hv
  exact .done _ ⟨pc4, hb4, ts4,
    ⟨ks4 .X19 rfl hr.x19, ks4 .X20 rfl hr.x20, ks4 .X21 rfl hr.x21,
      ks4 .X23 rfl hr.x23, ks4 .X24 rfl hr.x24, ks4 .X25 rfl hr.x25,
      ks4 .X26 rfl hr.x26, ks4 .X27 rfl hr.x27⟩, w112, w120, x40, x41,
    (congrArg UInt64.toBitVec (hsv4.1 .X28 rfl)).trans x28, (hsv4.1 .X29 rfl).trans x29⟩

/-- Load the reduced claim and multiply the original input claim by the challenge. -/
private theorem input_product (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {z4 : MachineState} {t : TState} (pc4' : z4.pc = Host.addrOf (k + b4Offset))
    (S : SqueezedAt a m0 t z4.data) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + b5Offset) ∧
      InputProductAt a m0 t claim z.data) z4 := by
  have hc := ctx h
  have hA := pre_areas h
  have hws := wsOff_of_areas hA h.1
  have hb4 := S.body
  have hr := S.args
  let cp := m0.regs.X4.toBitVec
  have hcMem : (⟨cp, claimBytes⟩ : Region) ∈ rsOf a inst.size m0 := by simp [cp]
  have hok := Areas.ok hA (.inr hcMem)
  have hcv : NativeRustcVm.EWAt z4.data.dmem cp claim.value := by
    have hclaim : ClaimAt m0.dmem cp claim := h.2.2.2.2.2.2.2.2.2.1
    have hv := hb4.bytesAt hA h.1 hcMem (o := 0) (bs := NativeRustcVm.ewBytes claim.value)
      (by rw [NativeRustcVm.length_ewBytes]; change 16 ≤ claimBytes; decide)
      (by rw [NativeRustcVm.addr_add_zero]; exact hclaim.1)
    rwa [NativeRustcVm.addr_add_zero] at hv
  have h16 : 16 ≤ claimBytes := by decide
  have hok16 : Region.Ok m0.dmem ⟨cp, 16⟩ :=
    ⟨fun i hi ↦ hok.1 i (Nat.lt_of_lt_of_le hi h16), NativeRustcVm.NoWrap.mono hok.2 h16⟩
  have hap16 : Apart cp 16 (stackBelow m0 keccakOpenStack) keccakOpenStack :=
    NativeRustcVm.Apart.mono (Areas.stack_rs hA hcMem).symm (Nat.le_refl _) (Nat.add_le_add_left h16 _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hwf4 := wf_frame_extra h hb4 hok16 hap16
  have hm4 : Match (Env.ofMachine z4.data [(fbA m0, 272), (cp, 16)]) claimValueS z4.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by rw [hb4.sp]; simp [Sym.eval])
      ⟨by change z4.data.regs.X23.toBitVec = cp + 0#64
          rw [BitVec.add_zero]
          exact congrArg UInt64.toBitVec hr.x23, trivial⟩
      trivial trivial trivial
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) e4 hwf4 pc4' hm4 fun z5 hm5 pc5 ↦ ?_
  have hnF := hc.noWrap_fr
  have hb5 := hb4.write_local (lo := 176) h.1 frame_le slots_le (by decide) hws hm4 hm5 hwf4 rfl
    all_slots (by decide) fun _ hh ↦ Or.inr (Written.inRange_le (r := 0) rfl hnF (by decide) (by decide +kernel) hh)
  have hs5 := local_change hm5 hwf4 hnF (lo := 144) (hi := 152) (by decide) (by decide +kernel)
  have ts5 := ts_frame h (by decide : 144 + 8 ≤ 272) S.ts (hm5.kept hwf4) hs5
  have w112 := local_block_keep S.w112 hs5 (by decide) (by decide) (by decide)
  have w120 := local_block_keep S.w120 hs5 (by decide) (by decide) (by decide)
  have w144 : NativeRustcVm.WordAt z5.data.dmem (loc m0 144) m0.regs.X4 := by
    have hw := Sumcheck.Match.wordAt_write hm5 (r := 0) (o := 144) (v := .ptr 1 0) rfl (by decide) (by decide +kernel)
    change NativeRustcVm.WordAt z5.data.dmem (loc m0 144) (UInt64.ofBitVec (cp + 0#64)) at hw
    rwa [BitVec.add_zero, UInt64.ofBitVec_toBitVec] at hw
  have hcv' : NativeRustcVm.EWAt z4.data.dmem (cp + BitVec.ofNat 64 0) claim.value := by
    simpa only [NativeRustcVm.addr_add_zero] using hcv
  have hld := load_ew (env := Env.ofMachine z4.data [(fbA m0, 272), (cp, 16)]) (r := 1) (o := 0) hcv'
  have x521 : z5.data.regs.X21 = claim.value.c0 := valueReg hm5 .X21 rfl hld.1
  have x520 : z5.data.regs.X20 = claim.value.c1 := valueReg hm5 .X20 rfl hld.2
  have hinput : (⟨z5.data.regs.X2, z5.data.regs.X3⟩ : EW) = openInputValue m0 := by
    have x2 : z5.data.regs.X2 = m0.regs.X7 := (copyReg hm5 .X2 .X27 rfl).trans hr.x27
    have x3 : z5.data.regs.X3 = (openInputValue m0).c1 := (copyReg hm5 .X3 .X29 rfl).trans S.x29
    rw [x2, x3]
    rfl
  have hgam : (⟨z5.data.regs.X0, z5.data.regs.X1⟩ : EW) = challenge t := by
    have x0 : z5.data.regs.X0 = (challenge t).c0 := (copyReg hm5 .X0 .X0 rfl).trans S.x0
    have x1 : z5.data.regs.X1 = (challenge t).c1 := (copyReg hm5 .X1 .X1 rfl).trans S.x1
    exact ew_eq x0 x1
  refine mul_call h hmul hb5 pc5 fun z6 pc6 hb6 hq6 ↦ ?_
  obtain ⟨x60, x61, hs6, hsv6⟩ := hq6
  rw [hinput, hgam] at x60 x61
  have hmul_le : 272 + ewMulStack ≤ keccakOpenStack := by decide
  have ts6 := ts_below h hb5 hmul_le ts5 hsv6.2.2 hs6
  have w112 := local_call_keep hb5 w112 (by decide) (by decide) hs6 (fun _ hh ↦ Or.inl hh) h
  have w120 := local_call_keep hb5 w120 (by decide) (by decide) hs6 (fun _ hh ↦ Or.inl hh) h
  have w144 := local_call_keep hb5 w144 (by decide) (by decide) hs6 (fun _ hh ↦ Or.inl hh) h
  have ks6 (r : XReg) (hcal : calleeSaved r = true) {v : UInt64}
      (hv : z5.data.regs.getXReg r = v) : z6.data.regs.getXReg r = v :=
    (hsv6.1 r hcal).trans hv
  have pc6' : z6.pc = Host.addrOf (k + b5Offset) := pc6.trans (by rw [Nat.add_assoc, b4_next])
  exact .done _ ⟨pc6', hb6, ts6, w112, w120, w144, x60, x61,
    ks6 .X19 rfl ((copyReg hm5 .X19 .X1 rfl).trans S.x1),
    ks6 .X20 rfl x520, ks6 .X21 rfl x521,
    ks6 .X22 rfl ((copyReg hm5 .X22 .X0 rfl).trans S.x0),
    ks6 .X23 rfl ((copyReg hm5 .X23 .X19 rfl).trans hr.x19),
    ks6 .X24 rfl ((copyReg hm5 .X24 .X24 rfl).trans hr.x24),
    ks6 .X25 rfl ((copyReg hm5 .X25 .X25 rfl).trans hr.x25),
    ks6 .X26 rfl ((copyReg hm5 .X26 .X26 rfl).trans hr.x26),
    (congrArg UInt64.toBitVec (ks6 .X28 rfl (copyReg hm5 .X28 .X28 rfl))).trans S.x28⟩

/-- Multiply the sum of the committed claim and the first product by the challenge. -/
private theorem batch_product (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {z6 : MachineState} {t : TState} (pc6' : z6.pc = Host.addrOf (k + b5Offset))
    (I : InputProductAt a m0 t claim z6.data) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + b6Offset) ∧
      BatchAt a m0 (squeezed t) (challenge t) claim z.data) z6 := by
  have hws := wsOff_of_areas (pre_areas h) h.1
  have hf := (frame_args h).2
  have hb6 := I.body
  have hmul_le : 272 + ewMulStack ≤ keccakOpenStack := by decide
  obtain ⟨hwf6, hm6⟩ := match_body h hb6
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) e5 hwf6 pc6' hm6 fun z7 hm7 pc7 ↦ ?_
  have hb7 := hb6.write_local (lo := 176) h.1 frame_le slots_le (by decide) hws hm6 hm7 hwf6 rfl
    all_slots (by decide) fun _ hh ↦ Or.inr (Written.inRange_le (r := 0) rfl hf (by decide) (by decide +kernel) hh)
  have hs7 := local_change hm7 hwf6 hf (lo := 128) (hi := 144) (by decide) (by decide +kernel)
  have ts7 := ts_frame h (by decide : 128 + 16 ≤ 272) I.ts (hm7.kept hwf6) hs7
  have w112 := local_block_keep I.w112 hs7 (by decide) (by decide) (by decide)
  have w120 := local_block_keep I.w120 hs7 (by decide) (by decide) (by decide)
  have w144 := local_block_keep I.w144 hs7 (by decide) (by decide) (by decide)
  have w128 : NativeRustcVm.WordAt z7.data.dmem (loc m0 128) (challenge t).c1 := by
    rw [← I.x19]
    exact Sumcheck.Match.wordAt_write hm7 (r := 0) (o := 128) (v := .reg .X19) rfl (by decide) (by decide +kernel)
  have w136 : NativeRustcVm.WordAt z7.data.dmem (loc m0 136) (challenge t).c0 := by
    rw [← I.x22]
    exact Sumcheck.Match.wordAt_write hm7 (r := 0) (o := 136) (v := .reg .X22) rfl (by decide) (by decide +kernel)
  have g7 : (⟨z7.data.regs.X0, z7.data.regs.X1⟩ : EW) = challenge t := by
    exact ew_eq ((copyReg hm7 .X0 .X22 rfl).trans I.x22) ((copyReg hm7 .X1 .X19 rfl).trans I.x19)
  have in7 : (⟨z7.data.regs.X2, z7.data.regs.X3⟩ : EW) = committed m0 + challenge t * openInputValue m0 := by
    have hx2 := hm7.regs .X2 _ rfl
    have hx3 := hm7.regs .X3 _ rfl
    sym_simp at hx2 hx3
    rw [show (Env.ofMachine z6.data [(fbA m0, 296)]).regs .X0 = _ from congrArg UInt64.toBitVec I.x0,
      show (Env.ofMachine z6.data [(fbA m0, 296)]).regs .X26 = _ from congrArg UInt64.toBitVec I.x26] at hx2
    rw [show (Env.ofMachine z6.data [(fbA m0, 296)]).regs .X1 = _ from congrArg UInt64.toBitVec I.x1,
      show (Env.ofMachine z6.data [(fbA m0, 296)]).regs .X24 = _ from congrArg UInt64.toBitVec I.x24] at hx3
    apply ew_eq
    · apply UInt64.toBitVec_inj.mp
      exact hx2.trans (BitVec.xor_comm _ _)
    · apply UInt64.toBitVec_inj.mp
      exact hx3.trans (BitVec.xor_comm _ _)
  refine mul_call h hmul hb7 pc7 fun z8 pc8 hb8 hq8 ↦ ?_
  obtain ⟨x80, x81, hs8, hsv8⟩ := hq8
  rw [g7, in7] at x80 x81
  have ts8 := ts_below h hb7 hmul_le ts7 hsv8.2.2 hs8
  have keepWord {o : Nat} {v : UInt64} (hw : NativeRustcVm.WordAt z7.data.dmem (loc m0 o) v)
      (ho : o + 8 ≤ 272) : NativeRustcVm.WordAt z8.data.dmem (loc m0 o) v :=
    local_call_keep hb7 hw ho (by decide) hs8 (fun _ hh ↦ Or.inl hh) h
  refine .done _ ⟨pc8.trans (by rw [Nat.add_assoc, b5_next]), hb8, ts8,
    ⟨keepWord w112 (by decide), keepWord w120 (by decide), keepWord w128 (by decide),
      keepWord w136 (by decide), keepWord w144 (by decide)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ew_eq x80 x81
  · exact (hsv8.1 .X19 rfl).trans ((copyReg hm7 .X19 .X23 rfl).trans I.x23)
  · exact (hsv8.1 .X20 rfl).trans ((copyReg hm7 .X20 .X20 rfl).trans I.x20)
  · exact (hsv8.1 .X21 rfl).trans ((copyReg hm7 .X21 .X21 rfl).trans I.x21)
  · exact (congrArg UInt64.toBitVec ((hsv8.1 .X22 rfl).trans (copyReg hm7 .X22 .X28 rfl))).trans I.x28
  · exact (hsv8.1 .X23 rfl).trans ((copyReg hm7 .X23 .X23 rfl).trans I.x23)
  · exact (hsv8.1 .X25 rfl).trans ((copyReg hm7 .X25 .X25 rfl).trans I.x25)
  · exact (congrArg UInt64.toBitVec ((hsv8.1 .X28 rfl).trans (copyReg hm7 .X28 .X28 rfl))).trans I.x28

/-- Sample and combine the three initial values before the sumcheck. -/
theorem batch_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {t : TState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hb : Body m0 st.data) (hr : EntryRegs m0 st.data) (ht : TStateAt st.data.dmem (tA m0) a t) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + b6Offset) ∧
      BatchAt a m0 (squeezed t) (challenge t) claim z.data) st :=
  (squeeze_setup hp h hpc hb hr ht).bind fun _ ⟨pc, hs⟩ ↦
    (squeeze_run h hsq pc hs).bind fun _ ⟨pc, hs⟩ ↦
      (input_product hp h hmul pc hs).bind fun _ ⟨pc, hi⟩ ↦ batch_product hp h hmul pc hi

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
