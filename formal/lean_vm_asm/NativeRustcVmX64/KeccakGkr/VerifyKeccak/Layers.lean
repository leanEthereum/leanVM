module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.LayerExec
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.LayerGeometry
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontRun
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Model
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Grind

/-! One checked call to `verify_layer` together with its rejecting branch. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak
open NativeVm.Model
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt claimBytes weightsBytes weightsOff scratchBytes)
open NativeRustcVm (Region InAny)
open NativeRustcVm.Layout (Same)
open NativeRustcVm.Transcript (TStateAt off toNat_off inRange_iff')
open LeanVM.Protocol.Verifier (keccakDepth)

public section

variable {m d : MachineData} {a : Region} {s tr : TState} {inst values : Array EW}
variable {first claim : KeccakClaimW} {committed : EW} {inputs : Array EW × EW}

private theorem layer_call_stack : frameSize - 48 + verifyLayerStack ≤ verifyKeccakStack := by decide

private theorem setup_unchanged (hS : StackOk m verifyKeccakStack) {d' : MachineData}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (off (frontBase m) 48) 8))
    {r : Region} {p : Region} (hw : Within r p) (hno : NativeRustcVm.NoWrap p.addr p.size)
    (ha : NativeRustcVm.Apart p.addr p.size (frontBase m) (frameSize + 8)) :
    Same d.dmem d'.dmem r.addr r.size := by
  have hn := frontNoWrap hS
  have hp := within_apart hw (within_self ⟨frontBase m, frameSize + 8⟩) ha
  have hno' : NativeRustcVm.NoWrap r.addr r.size := by
    have := hw.2
    unfold NativeRustcVm.NoWrap at *
    omega
  refine Same.of_sameOutside hs fun i hi hq ↦ ?_
  exact hp.not_inRange_add hno' hn hi (off_in hn (o := 48) (n := 8) (by change 56 ≤ 2600; decide) hq)

private theorem setup_active (hS : StackOk m verifyKeccakStack) {d' : MachineData}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (off (frontBase m) 48) 8))
    {j n : Nat} (hj : 56 ≤ j) (hn : j + n ≤ frameSize + 8) :
    Same d.dmem d'.dmem (off (frontBase m) j) n := by
  have hfn : (frontBase m).toNat + 2600 ≤ 2 ^ 64 := frontNoWrap hS
  have h48 : (off (frontBase m) 48).toNat = (frontBase m).toNat + 48 := toNat_off (by omega)
  have hn48 : NativeRustcVm.NoWrap (off (frontBase m) 48) 8 := by
    unfold NativeRustcVm.NoWrap
    rw [h48]
    omega
  change j + n ≤ 2600 at hn
  refine Same.of_sameOutside hs fun i hi hq ↦ ?_
  have hJ : (off (frontBase m) (j + i)).toNat = (frontBase m).toNat + (j + i) := toNat_off (by omega)
  rw [NativeRustcVm.Transcript.off_add, inRange_iff' hn48, h48, hJ] at hq
  omega

private theorem claim_transport {d' : MachineData} {p : BitVec 64}
    (h : ClaimAt d.dmem p claim) (hs : Same d.dmem d'.dmem p claimBytes) : ClaimAt d'.dmem p claim :=
  ⟨NativeRustcVm.Layout.EWAt.of_same h.1 hs (by decide),
    NativeRustcVm.Layout.BufEWAt.of_same h.2.1 (hs.sub (o := 16) (k := 264) (by decide)) (by decide),
    NativeRustcVm.Layout.BufEWAt.of_same h.2.2 (hs.sub (o := 280) (k := 488) (by decide)) (by decide)⟩

section
variable [Labels]


private theorem layerFixed_setup (hpre : VerifyKeccakPre a s inst values m) {d' : MachineData}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (off (frontBase m) 48) 8))
    (h : LayerFixed m first committed inputs d.dmem) : LayerFixed m first committed inputs d'.dmem := by
  have hS := hpre.1
  have ha := outer_areas hpre
  have hm : scratchRegion m ∈ frontWrites m := by simp [keccakWrites]
  have hn : NativeRustcVm.NoWrap (keccakScratch m) scratchBytes :=
    (Areas.ok ha (List.mem_append_left _ hm)).2
  have hc := apart_frame (Areas.apart_stack ha hm) hS.1 front_frame_le
  have hwi : Same d.dmem d'.dmem (off (keccakScratch m) 143104) 336 :=
    setup_unchanged (m := m) (r := ⟨off (keccakScratch m) 143104, 336⟩) (p := scratchRegion m) hS hs
    (within_off hn (o := 143104) (k := 336) (by decide) (by decide)) hn hc
  have hwsc : Same d.dmem d'.dmem (keccakScratch m) weightsBytes := setup_unchanged hS hs
    (show Within (⟨keccakScratch m, weightsBytes⟩ : Region) (scratchRegion m) from
      ⟨le_rfl, Nat.add_le_add_left (show weightsBytes ≤ scratchBytes by decide) _⟩)
    hn hc
  have keepWord {j : Nat} {w : UInt64} (hj : 56 ≤ j) (hle : j + 8 ≤ frameSize + 8)
      (hw : NativeRustcVm.WordAt d.dmem (off (frontBase m) j) w) :
      NativeRustcVm.WordAt d'.dmem (off (frontBase m) j) w :=
    NativeRustcVm.Layout.WordAt.of_same hw (setup_active hS hs hj hle) le_rfl
  exact ⟨claim_transport h.initialClaim (setup_active hS hs (j := 1008) (by decide) (by decide)),
    ⟨h.initialWeights.1, NativeRustcVm.Layout.BytesAt.of_same h.initialWeights.2 hwsc (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.initialWeights.1]; decide)⟩,
    NativeRustcVm.Layout.BytesAt.of_same h.inputWeights hwi (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.inputWeightsLen]; decide),
    h.inputWeightsLen, keepWord (by decide) (by decide) h.log, keepWord (by decide) (by decide) h.instAddr,
    keepWord (by decide) (by decide) h.committedLo, keepWord (by decide) (by decide) h.committedHi,
    keepWord (by decide) (by decide) h.inputValueLo⟩
private theorem fit_of_point (hpre : VerifyKeccakPre a s inst values m)
    (hpt : claim.point.size = inst.size - 4 + 1) : SegmentsFit (reg m .rsi).toNat claim := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hlog, hlo, _, _, _, _, _, _, _⟩ := hpre
  unfold SegmentsFit
  rw [hpt, ← hlog]
  omega

private theorem layer_project (hpre : VerifyKeccakPre a s inst values m) {d' : MachineData}
    (hb : FrontBody m 48 d') : ProjectAt d' := by
  have hs := front_read hpre hb (r := projectRegion) (by simp [outerReads, keccakTables])
  exact NativeRustcVm.Layout.BytesAt.of_same hpre.2.2.2.1 hs (by change _ ≤ 128; decide +kernel)

private theorem layer_rho (hpre : VerifyKeccakPre a s inst values m) {d' : MachineData}
    (hb : FrontBody m 48 d') : RhoAt d' := by
  have hs := front_read hpre hb (r := rhoRegion) (by simp [outerReads, keccakTables])
  exact NativeRustcVm.Layout.BytesAt.of_same hpre.2.2.2.2.1 hs (by change _ ≤ 100; decide +kernel)

end

variable [Host] {k : Nat}

/-- The placed block pair for layer `j` either rejects or updates exactly the running claim. -/
theorem layerStep (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (hvl : ∀ tr c, Spec (Labels.label NativeRustcVmX64.Vm.VerifyLayer.entryLabel)
      (VerifyLayerPre a tr c) (VerifyLayerPost a tr c))
    (j : Fin 12) (h : LayerCarry m a tr first claim committed inputs j d)
    (hfirst : first.point.size = inst.size - 4 + 1)
    (hmod : run s inst values m = (afterLayers (reg m .rsi).toNat j inst first claim committed inputs).run tr)
    (cont : ∀ tr' c' d', LayerCarry m a tr' first c' committed inputs (j.val + 1) d' →
      run s inst values m = (afterLayers (reg m .rsi).toNat (j.val + 1) inst first c' committed inputs).run tr' →
      Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d', Host.addrOf (k + layerOffset (j.val + 1))⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m) ⟨d, Host.addrOf (k + layerOffset j)⟩ := by
  obtain ⟨cert⟩ := layerCertificate j
  have hS := hpre.1
  have ha := outer_areas hpre
  have hF := frontNoWrap hS
  let rret := (Host.addrOf (k + verdictOffset j)).toBitVec
  let E := frontEnv m d (argRest m) rret
  have hwf : E.WF := frontWfArgs hpre h.frame
  have hw : ∀ w ∈ cert.callState.mem, w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 56 := by
    rw [cert.callWrites]
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    decide
  refine frontBlock hp hS h.frame cert.callPlace cert.callNonempty cert.callRun hwf (frontMatchArgs h.frame)
    (fun _ _ ↦ by rw [cert.callNext]) cert.callFrame (fun w hw' ↦
      ⟨(hw w hw').1, (hw w hw').2.2.trans (by decide)⟩) fun st hb hm hpc ↦ ?_
  have g : LayerGeometry m st.data a s inst values := geom hpre hb (by decide) layer_call_stack
  have hso := frontBlockSame hwf hm (lo := 48) (hi := 56) (by decide) (by decide) hw
  have hdi : reg st.data .rdi = reg m .rdi := (hm.regs _ _ cert.callRdi).trans h.transcriptReg
  have hsi : reg st.data .rsi = reg m .rsi := by
    rw [show reg st.data .rsi = _ from hm.regs _ _ cert.callRsi]
    exact load_of_wordAt h.fixed.log
  have hdx : (reg st.data .rdx).toNat = j.val := by
    rw [show reg st.data .rdx = _ from hm.regs _ _ cert.callRdx]
    exact toNat_ofNat_lt (by have := j.isLt; omega)
  have hcx : reg st.data .rcx = off (frontBase m) 232 := by
    rw [show reg st.data .rcx = _ from hm.regs _ _ cert.callRcx]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]; exact h.runningReg
    · simp only [hj, ↓reduceIte]; exact eval_ptr0 232
  have hbx : reg st.data .rbx = keccakScratch m := by
    rw [show reg st.data .rbx = _ from hm.regs _ _ cert.callRbx]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      exact frontLoadArg hpre h.frame (i := 0) (by decide)
    · simp only [hj, ↓reduceIte]; exact h.scratchReg (by omega)
  have h8 : reg st.data .r8 = keccakScratch m :=
    (hm.regs .r8 _ (cert.callR8.trans cert.callRbx)).trans ((hm.regs .rbx _ cert.callRbx).symm.trans hbx)
  have h9 : reg st.data .r9 = keccakScaled m := (hm.regs _ _ cert.callR9).trans h.scaledReg
  have hTSMem : trRegion m ∈ frontWrites m := by simp [keccakWrites]
  have hScMem : scratchRegion m ∈ frontWrites m := by simp [keccakWrites]
  have hT := Areas.ok ha (List.mem_append_left _ hTSMem)
  have hA := Areas.ok ha (List.mem_append_right _ (show a ∈ outerReads m a inst values by simp [outerReads]))
  have hSc : NativeRustcVm.NoWrap (keccakScratch m) scratchBytes :=
    (Areas.ok ha (List.mem_append_left _ hScMem)).2
  have ht' : TStateAt st.data.dmem (reg m .rdi) a tr := by
    have htAp := apart_frame (Areas.apart_stack ha hTSMem) hS.1 front_frame_le
    have hReadAp := apart_frame (Apart.symm' (Areas.stack_read ha
      (show a ∈ outerReads m a inst values by simp [outerReads]))) hS.1 front_frame_le
    refine h.transcript.frame (hm.kept hwf) (fun q hq ↦ ?_) hso
    have hh := off_in hF (o := 48) (n := 8) (by decide) hq
    exact ⟨fun ht ↦ htAp.not_inRange hT.2 hF ht hh, fun ht ↦ hReadAp.not_inRange hA.2 hF ht hh⟩
  have hc : ClaimAt st.data.dmem (off (frontBase m) 232) claim :=
    claim_transport h.runningClaim (setup_active hS hso (j := 232) (by decide) (by decide))
  have hWSame : Same d.dmem st.data.dmem (off (keccakScratch m) weightsOff) weightsBytes :=
    setup_unchanged (m := m) (r := ⟨off (keccakScratch m) weightsOff, weightsBytes⟩) (p := scratchRegion m)
      hS hso (within_off hSc (o := weightsOff) (k := weightsBytes) (by decide) (by decide))
      hSc (apart_frame (Areas.apart_stack ha hScMem) hS.1 front_frame_le)
  have hwc : WeightsAt st.data.dmem (off (keccakScratch m) weightsOff) claim :=
    ⟨h.runningWeights.1, NativeRustcVm.Layout.BytesAt.of_same h.runningWeights.2 hWSame (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.runningWeights.1]
      decide)⟩
  have hj : j.val < keccakDepth := j.isLt
  have hPre : VerifyLayerPre a tr claim st.data := by
    unfold VerifyLayerPre
    dsimp only
    rw [hdi, hsi, hdx, hcx, h8, h9]
    exact ⟨g.stack, g.rc, layer_project hpre hb, layer_rho hpre hb, ht', hc, hwc, hj,
      fit_of_point hpre (h.pointLen.trans hfirst), g.areas, g.got⟩
  refine call_then hpc (hvl tr claim) hPre fun st' hpc' hsp' hpost ↦ ?_
  unfold VerifyLayerPost at hpost
  dsimp only at hpost
  rw [hdi, hsi, hdx, hcx, h8, h9] at hpost
  obtain ⟨hAl, hRes, hWrites, hSaved⟩ := hpost
  have hb' := g.returnFrame hWrites hSaved hsp'
  have hm' : Match (frontEnv m st'.data []) bodyS st'.data := frontMatchBody hb'
  have hwf' := fr_wf0 (vars := fun _ ↦ 0) (ret := 0) hb' hS front_frame_le
  refine exec_at (infix_of cert.testPlace cert.testNonempty hp) cert.testRun hwf' nofun
    (hpc'.trans (by rw [cert.callNext])) hm' fun st'' hm'' hpc'' ↦ ?_
  have hb'' := hb'.of_read hwf' hm'' cert.testFrame front_slots_le cert.testWrites
  have hd'' := hm''.dmem_eq hwf' cert.testWrites
  simp only [PcOk] at hpc''
  rw [show (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (frontEnv m st'.data []) = !((verifyKeccakLayer (reg m .rsi).toNat j claim).run tr).isSome
    from VerifyLayer.okAl_test hAl] at hpc''
  cases hr : (verifyKeccakLayer (reg m .rsi).toNat j claim).run tr with
  | none =>
    rw [hr] at hpc''
    simp only [Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc''
    have he := label_of_infix hp b46_in_code rfl
    obtain ⟨d'', pc''⟩ := st''
    simp only at hpc'' hb''
    subst pc''
    rw [he]
    exact fail hp hS hb'' (hmod.trans (afterLayers_none hj hr))
  | some out =>
    obtain ⟨c', tr'⟩ := out
    rw [hr] at hpc''
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc''
    have ⟨hts, hcl, hwt⟩ := hRes c' tr' hr
    have hfixed : LayerFixed m first committed inputs st.data.dmem := by
      -- The argument setup only pushes the return address below all the fixed fields.
      exact layerFixed_setup hpre hso h.fixed
    have hf' := g.fixedAfter hWrites hfixed
    have hreg (r : Reg64) (hr : calleeSaved r = true)
        (h₁ : r ∈ [.rbp, .r12, .r14, .r15]) (h₂ : r ∈ [.rbp, .r12, .r14, .r15, .rbx]) :
        reg st''.data r = reg d r :=
      (keeps_reg hm'' cert.preserved.2 h₂).trans ((hSaved.1 r hr).trans (keeps_reg hm cert.preserved.1 h₁))
    have hscr := (keeps_reg hm'' cert.preserved.2 (r := .rbx) (by simp)).trans ((hSaved.1 .rbx rfl).trans hbx)
    have hz := (NativeRustcVm.KeccakGkr.keccakLayer_point_size hr).trans h.pointLen
    rw [Nat.add_assoc, cert.testNext] at hpc''
    obtain ⟨d'', pc''⟩ := st''
    simp only at hpc'' hb'' hd'' hreg hscr
    subst pc''
    exact cont tr' c' d'' ⟨hb'', by rw [hd'']; exact hts, by rw [hd'']; exact hcl,
      by rw [hd'']; exact hwt, by rw [hd'']; exact hf', hz,
      (hreg .rbp rfl (by simp) (by simp)).trans h.inputValueHi,
      (hreg .r12 rfl (by simp) (by simp)).trans h.transcriptReg,
      (hreg .r14 rfl (by simp) (by simp)).trans h.runningReg,
      (hreg .r15 rfl (by simp) (by simp)).trans h.scaledReg, fun _ ↦ hscr⟩
      (hmod.trans (afterLayers_some hj hr))

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
