module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.LayerExec
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.LayerGeometry
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontRun
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Model
public import NativeRustcVm.Transcript.Update

/-! Each unrolled layer call either rejects or advances the model by one layer. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak
open NativeVm.Model
open NativeRustcVm (Region InAny)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt weightsBytes firstWeightsOff weightsOff scratchBytes claimBytes muOff pointOff)
open NativeRustcVm.Layout (Same)
open NativeRustcVm.Transcript (TStateAt off toNat_off inRange_iff')
open LeanVM.Protocol.Verifier (keccakDepth keccakInputWords)

public section

variable {m d d' : MachineData} {a : Region} {s tr : TState} {inst values : Array EW}
variable {first claim : KeccakClaimW} {committed : EW} {inputs : Array EW × EW}

abbrev PushOnly (m d d' : MachineData) :=
  NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (off (frontBase m) callOff) 8)

/-- The caller's locals all start above the ordinary call slot. -/
theorem push_local (hS : StackOk m verifyKeccakStack) (hs : PushOnly m d d')
    {j n : Nat} (hj : bodyOff ≤ j) (hn : j + n ≤ frameSize + 8) :
    Same d.dmem d'.dmem (off (frontBase m) j) n := by
  have hw : (frontBase m).toNat + 3672 ≤ 2 ^ 64 := frontNoWrap hS
  refine Same.of_sameOutside hs fun i hi hq ↦ ?_
  have ho : callOff + 8 ≤ 2 ^ 64 := by native_decide
  have hi' : j + i < 2 ^ 64 := by change j + n ≤ 3672 at hn; omega
  rw [NativeRustcVm.Transcript.off_add, NativeRustcVm.Transcript.inRange_off_iff hi' ho] at hq
  change 40 ≤ j at hj
  change 32 ≤ j + i ∧ j + i < 32 + 8 at hq
  omega

/-- The callee's return-address write misses every external area. -/
theorem push_external (hS : StackOk m verifyKeccakStack) (hs : PushOnly m d d')
    {r p : Region} (hw : Within r p) (hno : NativeRustcVm.NoWrap p.addr p.size)
    (ha : NativeRustcVm.Apart p.addr p.size (frontBase m) (frameSize + 8)) :
    Same d.dmem d'.dmem r.addr r.size := by
  have hn := frontNoWrap hS
  have ap := within_apart hw (within_self ⟨frontBase m, frameSize + 8⟩) ha
  have nr : NativeRustcVm.NoWrap r.addr r.size := by
    have := hw.2
    unfold NativeRustcVm.NoWrap at *
    omega
  refine Same.of_sameOutside hs fun i hi hq ↦ ?_
  exact ap.not_inRange_add nr hn hi (off_in hn (o := callOff) (n := 8) (by change 32 + 8 ≤ 3672; native_decide) hq)

/-- Refinement of a cubic claim across a byte-preserving range. -/
theorem claim_of_same {p : BitVec 64} {c : KeccakClaimW}
    (h : ClaimAt d.dmem p c) (hs : Same d.dmem d'.dmem p claimBytes) : ClaimAt d'.dmem p c :=
  ⟨NativeRustcVm.Layout.EWAt.of_same h.1 hs (by native_decide),
    NativeRustcVm.Layout.BufEWAt.of_same h.2.1 (hs.sub (o := muOff) (k := 392) (by native_decide)) (by native_decide),
    NativeRustcVm.Layout.BufEWAt.of_same h.2.2 (hs.sub (o := pointOff) (k := 728) (by native_decide)) (by native_decide)⟩

section
variable [Labels]

private theorem weight_push (hpre : VerifyKeccakPre a s inst values m) (hs : PushOnly m d d')
    {j n : Nat} (hj : j < scratchBytes) (hn : j + n ≤ scratchBytes) :
    Same d.dmem d'.dmem (off (keccakScratch m) j) n := by
  have hA := outer_areas hpre
  have hmem : scratchRegion m ∈ frontWrites m := by simp [keccakWrites]
  have nw : NativeRustcVm.NoWrap (keccakScratch m) scratchBytes :=
    (Areas.ok hA (List.mem_append_left _ hmem)).2
  exact push_external hpre.1 hs (within_off nw hj hn) nw
    (apart_frame (Areas.apart_stack hA hmem) hpre.1.1 front_frame_le)

private theorem first_weights_push (hpre : VerifyKeccakPre a s inst values m) (hs : PushOnly m d d')
    (h : WeightsAt d.dmem (keccakScratch m) first) : WeightsAt d'.dmem (keccakScratch m) first := by
  have hw := weight_push hpre hs (j := 0) (n := weightsBytes) (by native_decide) (by native_decide)
  rw [NativeRustcVm.Transcript.off_zero] at hw
  exact ⟨h.1, NativeRustcVm.Layout.BytesAt.of_same h.2 hw (by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.1]; native_decide)⟩

private theorem fixed_push (hpre : VerifyKeccakPre a s inst values m) (hs : PushOnly m d d')
    (h : LayerFixed m first committed inputs d.dmem) : LayerFixed m first committed inputs d'.dmem := by
  have hw := weight_push hpre hs (j := inputWeightsOff) (n := 24 * keccakInputWords) (by native_decide) (by native_decide)
  refine ⟨claim_of_same h.initialClaim (push_local hpre.1 hs (by native_decide) (by native_decide)),
    first_weights_push hpre hs h.initialWeights, NativeRustcVm.Layout.BytesAt.of_same h.inputWeights hw ?_,
    h.inputWeightsLen,
    NativeRustcVm.Layout.WordAt.of_same h.log (push_local hpre.1 hs (by native_decide) (by native_decide)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same h.instAddr (push_local hpre.1 hs (by native_decide) (by native_decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.committedAt (push_local hpre.1 hs (by native_decide) (by native_decide)) le_rfl,
    NativeRustcVm.Layout.EWAt.of_same h.inputAt (push_local hpre.1 hs (by native_decide) (by native_decide)) le_rfl⟩
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.inputWeightsLen]

private theorem fit_of_point (hpre : VerifyKeccakPre a s inst values m)
    (hpt : claim.point.size = inst.size - 4 + 1) : SegmentsFit (reg m .rsi).toNat claim := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlog, hlo, _, _, _, _, _, _, _⟩ := hpre
  unfold SegmentsFit
  rw [hpt, ← hlog]
  omega

/-- The four layer-specific rodata regions keep their contents throughout verification. -/
theorem layer_rodata (hpre : VerifyKeccakPre a s inst values m) {o : Nat} (hb : FrontBody m o d) :
    ProjectAt d ∧ RhoAt d ∧ EmbedAt d ∧ YInvAt d := by
  have hp := hpre.2.2.2.1
  have hh := hpre.2.2.2.2.1
  have he := hpre.2.2.2.2.2.1
  have hy := hpre.2.2.2.2.2.2.1
  exact ⟨NativeRustcVm.Layout.BytesAt.of_same hp
      (front_read hpre hb (r := projectRegion) (by simp [outerReads, keccakTables]))
      (by change _ ≤ 128; native_decide),
    NativeRustcVm.Layout.BytesAt.of_same hh
      (front_read hpre hb (r := rhoRegion) (by simp [outerReads, keccakTables]))
      (by change _ ≤ 100; native_decide),
    NativeRustcVm.Layout.BytesAt.of_same he
      (front_read hpre hb (r := embedRegion) (by simp [outerReads, keccakTables]))
      (by change _ ≤ 128; native_decide),
    NativeRustcVm.Layout.BytesAt.of_same hy
      (front_read hpre hb (r := yInvRegion) (by simp [outerReads, keccakTables]))
      (by change _ ≤ 24; native_decide)⟩

/-- The zero test of an `Option<()>`'s return register. -/
theorem ok_al_test {b : Bool} (hok : OkAl d b) {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (frontEnv m d rs ret) = !b := by
  have ht (x : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) 0#64 =
      decide (x.toNat % 256 = 0) := by
    simp only [CmpOp.apply, BinOp.apply]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low,
      toNat_ext, BitVec.toNat_and, toNat_low, Nat.and_self]
    simp [Width.bits]
  simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, ht]
  change decide (boolRet d = 0) = !b
  change boolRet d = (okWord b).toNat at hok
  rw [hok]
  cases b <;> native_decide

end

variable [Host] {k : Nat}

/-- The placed pair for layer `j` either rejects or updates exactly the running claim. -/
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
  let E := frontEnv m d [] rret
  have hwf : E.WF := fr_wf0 h.frame hS front_frame_le
  have hm₀ : Match E layerS d := match_ofMachine ⟨rfl, trivial⟩
    ⟨h.frame.fr.rsp_eval, h.runningReg.trans (eval_ptr0 runningOff).symm, trivial⟩ trivial trivial trivial
  have hw : ∀ w ∈ cert.callState.mem, w.r = 0 ∧ callOff ≤ w.off ∧ w.off + w.n ≤ bodyOff := by
    rw [cert.callWrites]
    intro w hmem
    obtain rfl := List.mem_singleton.mp hmem
    native_decide
  refine frontBlock hp hS h.frame cert.callPlace cert.callNonempty cert.callRun hwf hm₀
    (fun _ _ ↦ by rw [cert.callNext]) cert.callFrame (fun w hmem ↦
      ⟨(hw w hmem).1, (hw w hmem).2.2.trans (by native_decide)⟩) fun st hb hm hpc ↦ ?_
  have g : LayerGeometry m st.data a s inst values := geom hpre hb (by native_decide) (by native_decide)
  have hso : PushOnly m d st.data := frontBlockSame hwf hm (by native_decide) (by native_decide) hw
  have hdi : reg st.data .rdi = reg m .rdi := (hm.regs _ _ cert.callRdi).trans h.transcriptReg
  have hsi : reg st.data .rsi = reg m .rsi := by
    rw [show reg st.data .rsi = _ from hm.regs _ _ cert.callRsi]
    exact load_of_wordAt h.fixed.log
  have hdx : (reg st.data .rdx).toNat = j.val := by
    rw [show reg st.data .rdx = _ from hm.regs _ _ cert.callRdx]
    exact toNat_ofNat_lt (by have := j.isLt; omega)
  have step_zero : reg st.data .rdx = 0 ↔ j.val = 0 := by
    rw [← BitVec.toNat_inj, hdx]
    rfl
  have hcx : reg st.data .rcx = off (frontBase m) runningOff :=
    (hm.regs _ _ cert.callRcx).trans (eval_ptr0 runningOff)
  have h8 : reg st.data .r8 = keccakScratch m := (hm.regs _ _ cert.callR8).trans h.scratchReg
  have ht' : TStateAt st.data.dmem (reg m .rdi) a tr := by
    have htm : trRegion m ∈ frontWrites m := by simp [keccakWrites]
    have ham : a ∈ outerReads m a inst values := by simp [outerReads]
    have hT := Areas.ok ha (List.mem_append_left _ htm)
    have hA := Areas.ok ha (List.mem_append_right _ ham)
    have htAp := apart_frame (Areas.apart_stack ha htm) hS.1 front_frame_le
    have hReadAp := apart_frame (Apart.symm' (Areas.stack_read ha ham)) hS.1 front_frame_le
    refine h.transcript.frame (hm.kept hwf) (fun q hq ↦ ?_) hso
    have hh := off_in hF (o := callOff) (n := 8) (by native_decide) hq
    exact ⟨fun ht ↦ htAp.not_inRange hT.2 hF ht hh, fun ht ↦ hReadAp.not_inRange hA.2 hF ht hh⟩
  have hc := claim_of_same h.runningClaim (push_local hS hso (by native_decide) (by native_decide))
  have hwc : WeightsAt st.data.dmem
      (off (keccakScratch m) (if j.val = 0 then firstWeightsOff else weightsOff)) claim := by
    refine ⟨h.runningWeights.1, NativeRustcVm.Layout.BytesAt.of_same h.runningWeights.2
      (weight_push hpre hso (n := weightsBytes) ?_ ?_) ?_⟩
    · split <;> native_decide
    · split <;> native_decide
    · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.runningWeights.1]
      native_decide
  have hj : j.val < keccakDepth := j.isLt
  have hPre : VerifyLayerPre a tr claim st.data := by
    unfold VerifyLayerPre
    dsimp only
    rw [hdi, hsi, hdx, hcx, h8]
    simp only [step_zero]
    obtain ⟨hpj, hrh, he, hy⟩ := layer_rodata hpre hb
    exact ⟨g.stack, g.rc, hpj, hrh, he, hy, ht', hc, hwc, hj,
      fit_of_point hpre (h.pointLen.trans hfirst), g.areas, g.got⟩
  refine call_then hpc (hvl tr claim) hPre fun st' hpc' hsp' hpost ↦ ?_
  unfold VerifyLayerPost at hpost
  dsimp only at hpost
  rw [hdi, hsi, hdx, hcx, h8] at hpost
  obtain ⟨hAl, hRes, hWrites, hSaved⟩ := hpost
  have hb' := g.returnFrame hWrites hSaved hsp'
  have hwf' := fr_wf0 (vars := fun _ ↦ 0) (ret := 0) hb' hS front_frame_le
  refine exec_at (infix_of cert.testPlace cert.testNonempty hp) cert.testRun hwf' nofun
    (hpc'.trans (by rw [cert.callNext])) (frontMatchBody hb') fun st'' hm'' hpc'' ↦ ?_
  have hb'' := hb'.of_read hwf' hm'' cert.testFrame front_slots_le cert.testWrites
  have hd'' := hm''.dmem_eq hwf' cert.testWrites
  simp only [PcOk] at hpc''
  rw [ok_al_test hAl] at hpc''
  cases hr : (verifyKeccakLayer (reg m .rsi).toNat j claim).run tr with
  | none =>
    simp only [hr, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc''
    have he := label_of_infix hp b42_in_code rfl
    obtain ⟨d'', pc''⟩ := st''
    simp only at hpc'' hb''
    subst pc''
    rw [he]
    exact fail hp hS hb'' (hmod.trans (afterLayers_none hj hr))
  | some out =>
    obtain ⟨c', tr'⟩ := out
    simp only [hr, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc''
    have ⟨hts, hcl, hwt⟩ := hRes c' tr' hr
    have hf' := g.fixedAfter hWrites (fixed_push hpre hso h.fixed)
    have hreg (r : Reg64) (hr : calleeSaved r = true)
        (h₁ : r ∈ [.rbx, .rbp, .r15]) (h₂ : r ∈ [.rbx, .rbp, .r15, .r12]) :
        reg st''.data r = reg d r :=
      (keeps_reg hm'' cert.preserved.2 h₂).trans ((hSaved.1 r hr).trans (keeps_reg hm cert.preserved.1 h₁))
    have hr15 : reg st''.data .r12 = off (frontBase m) runningOff :=
      (keeps_reg hm'' cert.preserved.2 (r := .r12) (by simp)).trans
      ((hSaved.1 .r12 rfl).trans ((hm.regs _ _ cert.callR12).trans (eval_ptr0 runningOff)))
    have hz := (NativeRustcVm.KeccakGkr.keccakLayer_point_size hr).trans h.pointLen
    rw [Nat.add_assoc, cert.testNext] at hpc''
    obtain ⟨d'', pc''⟩ := st''
    simp only at hpc'' hb'' hd'' hreg hr15
    subst pc''
    exact cont tr' c' d'' ⟨hb'', by rw [hd'']; exact hts, by rw [hd'']; exact hcl,
      by rw [hd'']; exact hwt, by rw [hd'']; exact hf', hz,
      (hreg .rbx rfl (by simp) (by simp)).trans h.transcriptReg,
      (hreg .rbp rfl (by simp) (by simp)).trans h.inputReg,
      (hreg .r15 rfl (by simp) (by simp)).trans h.scratchReg, hr15⟩
      (hmod.trans (afterLayers_some hj hr))

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
