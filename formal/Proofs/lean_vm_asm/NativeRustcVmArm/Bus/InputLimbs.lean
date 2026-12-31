module

public import NativeRustcVmArm.Bus.InputLimbs.Exec
public import NativeRustcVmArm.Bus.Frame
public import NativeRustcVmArm.Bus.GkrCommon
public import NativeRustcVmArm.Field.EWMem
public import Bridge.NativeRustcVmArm.Code.Vm.MultilinearEvalByOfMultilinearEval.Names

/-!
# `input_limbs`

Two calls of `multilinear_eval`, on the public input's low and high halves' limbs at the challenge,
write the first two value limbs; the third is stored as zero.
-/

namespace NativeRustcVmArm.Bus.InputLimbs

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.InputLimbs
open NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVmArm.Layout (infix_of)
open NativeRustcVmArm.Bus.Gkr (at_pc keep_block)
open NativeRustcVm (EWAt EWsAt WordAt ewOf wordOf ewsOf)

public section

abbrev slots : List (Nat × XReg) := [(48, .X30), (64, .X22), (72, .X21), (80, .X20), (88, .X19)]
abbrev keep : List XReg := [.X23, .X24, .X25, .X26, .X27, .X28, .X29]
abbrev N := inputLimbsStack
abbrev fb (m0 : MachineData) := base m0 96
abbrev loc (m0 : MachineData) (o : Nat) := fb m0 + BitVec.ofNat 64 o
abbrev out (m0 : MachineData) (o : Nat) := m0.regs.X0.toBitVec + BitVec.ofNat 64 o
abbrev Frame (m0 m : MachineData) := Fr m0 96 N slots keep (InRange m0.regs.X0.toBitVec 72) m

theorem frame_le : 96 ≤ N := by unfold N inputLimbsStack; omega

theorem mle_le : 96 + mleStack ≤ N := Nat.le_refl _

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 96 := by decide

theorem hcallee : ∀ r ∈ keep, calleeSaved r = true := by decide

variable {pub : Vector UInt64 4} {m0 : MachineData}

theorem outputApart (h : InputLimbsPre pub m0) {q : BitVec 64}
    (hq : InRange m0.regs.X0.toBitVec 72 q) : ¬ InRange (fb m0) 96 q := by
  obtain ⟨hS, ⟨hr, ho⟩, -⟩ := h
  exact fun hs ↦ NativeRustcVm.Apart.not_inRange ho hr.2 (Bus.stack_noWrap hS) hq
    (Bus.frame_inRange hS.2.1 frame_le hs)

theorem out_toNat (h : InputLimbsPre pub m0) {i : Nat} (hi : i < 72) :
    (out m0 i).toNat = m0.regs.X0.toBitVec.toNat + i := by
  have hn : NoWrap m0.regs.X0.toBitVec 72 := h.2.1.1.2
  exact NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)

abbrev MleSpec [Host] : Prop :=
  Spec (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
    MleOfMultilinearEvalPre MleOfMultilinearEvalPost

variable [Host] {k : Nat}

/-- One interpolation: the two inputs in the frame, evaluated at the challenge into the output's
limb at `o`. -/
theorem line (h : InputLimbsPre pub m0) (hmle : MleSpec) {o : Nat} (ho : o + 24 ≤ 48)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} {x y : EW}
    (hf : Frame m0 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel ∧
      retOf st.data = next)
    (h0 : st.data.regs.X0.toBitVec = out m0 o) (h1 : st.data.regs.X1.toNat = 2)
    (h2 : st.data.regs.X2.toBitVec = loc m0 0) (h3 : st.data.regs.X3.toNat = 2)
    (h4 : st.data.regs.X4.toBitVec = m0.regs.X2.toBitVec) (h5 : st.data.regs.X5.toNat = 1)
    (hxy : EWsAt st.data.dmem (loc m0 0) [x, y])
    (cont : ∀ m', Frame m0 m' →
      EWAt m'.dmem (out m0 o) (multilinearEval #[x, y] #[ewOf m0.dmem m0.regs.X2.toBitVec]) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Changes st.data m' mleStack (out m0 o) 24 → Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := h.1
  obtain ⟨⟨hor, hos⟩, -, -, -, ⟨hzr, hzs⟩, -, hoz⟩ := h.2
  have hN := hS.2.1
  have hon := hor.2
  have hout : Readable m0 (out m0 o) 24 ∧ OffStack m0 (out m0 o) 24 N := by
    have e := out_toNat h (i := o) (by omega)
    refine ⟨⟨fun j hj ↦ ?_, ?_⟩, ?_⟩
    · rw [NativeRustcVm.addr_add_add]; exact hor.1 _ (by omega)
    · unfold NoWrap at hon ⊢; omega
    · unfold OffStack Apart at hos ⊢
      simp only [show N = inputLimbsStack from rfl] at hos ⊢
      omega
  have hz : ∀ j < 24, ¬ InRange m0.regs.X0.toBitVec 72
      (m0.regs.X2.toBitVec + BitVec.ofNat 64 j) := fun j hj ↦
    Bus.not_inRange_of_apart hoz.symm hzr.2 hon (by omega)
  have hl0 := Bus.local_ok (o := 0) (n := 48) hS mle_le (by decide) hf.kept hf.sp
  have hpre : MleOfMultilinearEvalPre st.data := by
    refine ⟨hf.stackOk hS rfl mle_le, UInt64.toNat_inj.mp (h1.trans h3.symm), by rw [h5]; decide,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SliceOk; rw [h2, h3]; exact hl0
    · unfold SliceOk; rw [h4, h5]
      exact ⟨Bus.Fr.readable hf hzr, Bus.Fr.offStack hf hS hzs mle_le⟩
    · rw [h0]; exact Bus.Fr.readable hf hout.1
    · rw [h0]; exact Bus.Fr.offStack hf hS hout.2 mle_le
    · rw [h0, h2, h3, loc, NativeRustcVm.addr_add_zero]
      have e := out_toNat h (i := o) (by omega)
      have hF := Nat.le_trans frame_le hN
      have eb := base_toNat (m0 := m0) (F := 96) hF
      have es : (stackBelow m0 N).toNat = m0.regs.SP.toNat - N := base_toNat hN
      unfold OffStack Apart at hos
      unfold Apart
      have := frame_le
      simp only [show fb m0 = base m0 96 from rfl, show N = inputLimbsStack from rfl] at hos es this ⊢
      omega
    · rw [h0, h4, h5]
      have e := out_toNat h (i := o) (by omega)
      unfold Apart at hoz ⊢
      omega
  have hsub : ∀ q, InRange (out m0 o) 24 q → InRange m0.regs.X0.toBitVec 72 q := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := NativeRustcVm.InRange.exists hq
    rw [NativeRustcVm.addr_add_add]
    exact NativeRustcVm.inRange_add (by omega) (by decide)
  refine Bus.Gkr.Fr.callSpec hf hN mle_le hcallee slots_le (fun _ hq ↦ outputApart h hq) hmle hpc hpre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq ↦ ?_, hq.2.2⟩)
    fun m' hf' hq cs ↦ cont m' hf' ?_ cs (by have c := hq.2.1; rwa [h0] at c)
  · rw [h0] at hq; exact hq.elim (.inr ∘ hsub _) .inl
  · have ez : ewsOf st.data.dmem m0.regs.X2.toBitVec 1 = [ewOf m0.dmem m0.regs.X2.toBitVec] := by
      rw [Bus.Fr.ewsOf_eq hf hS (n := 1) hzr.2 hzs hz]
      change [ewOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 0)] = _
      rw [NativeRustcVm.addr_add_zero]
    have exy : ewsOf st.data.dmem (loc m0 0) 2 = [x, y] := NativeRustcVm.ewsOf_of_ewsAt hxy
    have ans := hq.1
    unfold slice at ans
    rwa [h0, h2, h3, h4, h5, exy, ez] at ans

/-- **`input_limbs` meets its contract.** -/
theorem inputLimbs_spec (hp : Placed code k) (hmle : MleSpec) (pub : Vector UInt64 4) :
    Spec (Labels.label entryLabel) (InputLimbsPre pub) (InputLimbsPost pub) := by
  intro m0 h
  have hS := h.1
  obtain ⟨⟨hor, hos⟩, hpr, hps, hpub, -⟩ := h.2
  have hN := hS.2.1
  have hon := hor.2
  have hwf := Bus.wf_frame2 hS frame_le (m := m0) (fun _ h ↦ h) hpr hps
  have hm : Match (Env.ofMachine m0 [(fb m0, 96), (m0.regs.X1.toBitVec, 32)]) entryS m0 :=
    match_ofMachine (sregions := [(96, true), (32, false)])
      (regions := [(fb m0, 96), (m0.regs.X1.toBitVec, 32)])
      ⟨rfl, fun _ ↦ Bus.base_aligned hS frame_le rfl, rfl, nofun, trivial⟩
      (by simp [Sym.eval, base]) ⟨by simp [Sym.eval, Env.base_ofMachine_eq]; rfl, trivial⟩ trivial
      trivial trivial
  have hb0 : b0.IsInfixAt Host.prog (k + b0Offset) := infix_of b0_in_code (by simp [b0]) hp
  have hb1 : b1.IsInfixAt Host.prog (k + b1Offset) := infix_of b1_in_code (by simp [b1]) hp
  have hb2 : b2.IsInfixAt Host.prog (k + b2Offset) := infix_of b2_in_code (by simp [b2]) hp
  rw [hp.label entry_at]
  refine exec_then hb0 run_b0 hwf hm fun st1 hm1 pc1 ↦ ?_
  have f1 : Frame m0 st1.data :=
    Fr.ofPrologue hN frame_le hm1 hwf rfl (by decide) slots_le (by decide) (by decide)
  -- The public input's words, as the first block reads them.
  have pw (i : Nat) (hi : i < 4) :
      (Sym.load 1 (8 * i) 8).eval (Env.ofMachine m0 [(fb m0, 96), (m0.regs.X1.toBitVec, 32)]) =
        (pub[i]'hi).toBitVec := by
    rw [Bus.load_r1, NativeRustcVm.wordOf_of_wordAt
      (NativeRustcVm.wordsAt_getElem hpub (i := i) (by simpa using hi))]
    simp
  have w0 := Bus.wordAt_write hm1 (r := 0) (o := 0) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .load 1 0 8) (by decide)
  have w8 := Bus.wordAt_write hm1 (r := 0) (o := 8) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .lit 0) (by decide)
  have w16 := Bus.wordAt_write hm1 (r := 0) (o := 16) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .lit 0) (by decide)
  have w24 := Bus.wordAt_write hm1 (r := 0) (o := 24) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .load 1 16 8) (by decide)
  have w32 := Bus.wordAt_write hm1 (r := 0) (o := 32) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .lit 0) (by decide)
  have w40 := Bus.wordAt_write hm1 (r := 0) (o := 40) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .lit 0) (by decide)
  rw [pw 0 (by decide), UInt64.ofBitVec_toBitVec] at w0
  rw [show (16 : Nat) = 8 * 2 from rfl, pw 2 (by decide), UInt64.ofBitVec_toBitVec] at w24
  simp only [Sym.eval, show UInt64.ofBitVec 0#64 = 0 by decide] at w8 w16 w32 w40
  have hxy : EWsAt st1.data.dmem (loc m0 0) [EW.ofK pub[0], EW.ofK pub[2]] := by
    refine Bus.ewsAt_of_words _ fun i hi ↦ ?_
    change i < 2 at hi
    simp only [loc, NativeRustcVm.addr_add_add]
    match i, hi with
    | 0, _ => exact ⟨w0, w8, w16⟩
    | 1, _ => exact ⟨w24, w32, w40⟩
  have h19 : st1.data.regs.getXReg .X19 = m0.regs.X2 := Bus.mov_reg hm1 (r := .X19) (r' := .X2) rfl
  have h20 : st1.data.regs.getXReg .X20 = m0.regs.X0 := Bus.mov_reg hm1 (r := .X20) (r' := .X0) rfl
  have h21 : st1.data.regs.getXReg .X21 = pub[1] :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X21 (.load 1 (8 * 1) 8) rfl).trans (pw 1 (by decide)))
  have h22 : st1.data.regs.getXReg .X22 = pub[3] :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X22 (.load 1 (8 * 3) 8) rfl).trans (pw 3 (by decide)))
  refine line h hmle (o := 0) (by decide) f1 pc1 ?_ ?_ ?_ ?_ ?_ ?_ hxy fun m2 f2 e0 cs2 _ ↦ ?_
  · change (st1.data.regs.getXReg .X0).toBitVec = _
    rw [Bus.mov_reg hm1 (r := .X0) (r' := .X0) rfl]
    exact (NativeRustcVm.addr_add_zero _).symm
  · exact congrArg BitVec.toNat (hm1.regs .X1 (.lit 2) rfl)
  · exact hm1.regs .X2 (.ptr 0 0) rfl
  · exact congrArg BitVec.toNat (hm1.regs .X3 (.lit 2) rfl)
  · exact congrArg UInt64.toBitVec (Bus.mov_reg hm1 (r := .X4) (r' := .X2) rfl)
  · exact congrArg BitVec.toNat (hm1.regs .X5 (.lit 1) rfl)
  -- The second interpolation, on the limbs the first block saved.
  have hwf2 := Bus.wf_frame hS frame_le f2.kept
  have hm2 := Bus.match_frame hS frame_le rfl f2.sp
  refine exec_then hb1 run_b1 hwf2 hm2 fun st3 hm3 pc3 ↦ ?_
  have f3 : Frame m0 st3.data :=
    Bus.Fr.block f2 hN frame_le hm3 hwf2 rfl (by decide) (by decide) slots_le
  have v19 : m2.regs.getXReg .X19 = m0.regs.X2 := (cs2 .X19 rfl).trans h19
  have v20 : m2.regs.getXReg .X20 = m0.regs.X0 := (cs2 .X20 rfl).trans h20
  have v21 : m2.regs.getXReg .X21 = pub[1] := (cs2 .X21 rfl).trans h21
  have v22 : m2.regs.getXReg .X22 = pub[3] := (cs2 .X22 rfl).trans h22
  have q0 := Bus.wordAt_write hm3 (r := 0) (o := 0) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .reg .X21) (by decide)
  have q8 := Bus.wordAt_write hm3 (r := 0) (o := 8) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .lit 0) (by decide)
  have q16 := Bus.wordAt_write hm3 (r := 0) (o := 16) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .lit 0) (by decide)
  have q24 := Bus.wordAt_write hm3 (r := 0) (o := 24) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .reg .X22) (by decide)
  have q32 := Bus.wordAt_write hm3 (r := 0) (o := 32) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .lit 0) (by decide)
  have q40 := Bus.wordAt_write hm3 (r := 0) (o := 40) (b := fb m0) (sz := 96) rfl (by decide)
    (v := .lit 0) (by decide)
  simp only [Sym.eval, Env.ofMachine_regs, v21, v22, UInt64.ofBitVec_toBitVec,
    show UInt64.ofBitVec 0#64 = 0 by decide] at q0 q8 q16 q24 q32 q40
  have hxy' : EWsAt st3.data.dmem (loc m0 0) [EW.ofK pub[1], EW.ofK pub[3]] := by
    refine Bus.ewsAt_of_words _ fun i hi ↦ ?_
    change i < 2 at hi
    simp only [loc, NativeRustcVm.addr_add_add]
    match i, hi with
    | 0, _ => exact ⟨q0, q8, q16⟩
    | 1, _ => exact ⟨q24, q32, q40⟩
  have e0' : EWAt st3.data.dmem (out m0 0)
      (multilinearEval #[EW.ofK pub[0], EW.ofK pub[2]] #[ewOf m0.dmem m0.regs.X2.toBitVec]) :=
    NativeRustcVm.BytesAt.of_sameOutside e0 (hm3.sameOutside hwf2) fun i hi hq ↦ by
      rw [NativeRustcVm.length_ewBytes] at hi
      rw [NativeRustcVm.addr_add_add] at hq
      refine outputApart h (q := out m0 (0 + i)) (NativeRustcVm.inRange_add (by omega) (by decide)) ?_
      exact Written.inRange (r := 0) rfl (base_noWrap (Nat.le_trans frame_le hN))
        (show ∀ w ∈ (Bus.after b1 sF).mem, w.r = 0 ∧ w.off + w.n ≤ 96 by
          rw [Bus.after_eq run_b1]; decide) (by rw [Bus.after_eq run_b1]; exact hq)
  refine line h hmle (o := 24) (by decide) f3 pc3 ?_ ?_ ?_ ?_ ?_ ?_ hxy' fun m4 f4 e1 cs4 ch4 ↦ ?_
  · change (st3.data.regs.getXReg .X0).toBitVec = _
    have e := hm3.regs .X0 (.bin .add .W64 (.reg .X20) (.lit 24)) rfl
    simpa [Sym.eval, BinOp.apply, Env.ofMachine_regs, v20, out] using e
  · exact congrArg BitVec.toNat (hm3.regs .X1 (.lit 2) rfl)
  · exact hm3.regs .X2 (.ptr 0 0) rfl
  · exact congrArg BitVec.toNat (hm3.regs .X3 (.lit 2) rfl)
  · exact congrArg UInt64.toBitVec ((Bus.mov_reg hm3 (r := .X4) (r' := .X19) rfl).trans v19)
  · exact congrArg BitVec.toNat (hm3.regs .X5 (.lit 1) rfl)
  have v20' : m4.regs.getXReg .X20 = m0.regs.X0 :=
    (cs4 .X20 rfl).trans ((Bus.mov_reg hm3 rfl).trans v20)
  have e0'' : EWAt m4.dmem (out m0 0)
      (multilinearEval #[EW.ofK pub[0], EW.ofK pub[2]] #[ewOf m0.dmem m0.regs.X2.toBitVec]) :=
    NativeRustcVm.BytesAt.of_sameOutside e0' ch4 fun i hi hq ↦ by
      rw [NativeRustcVm.length_ewBytes] at hi
      rw [NativeRustcVm.addr_add_add] at hq
      rcases hq with hq | hq
      · have e24 := out_toNat h (i := 24) (by decide)
        have ei := out_toNat h (i := 0 + i) (by omega)
        rw [Sym.inRange_iff (by unfold NoWrap at hon; rw [e24]; omega), e24, ei] at hq
        omega
      · rw [stackBelow_eq f3.sp (N' := mleStack) (by unfold inputLimbsStack at hN; omega)] at hq
        obtain ⟨j, hj, hq⟩ := NativeRustcVm.InRange.exists hq
        have hin : InRange (stackBelow m0 N) N (m0.regs.X0.toBitVec + BitVec.ofNat 64 (0 + i)) := by
          rw [hq]
          exact NativeRustcVm.inRange_add (by unfold N inputLimbsStack; omega)
            (by have := m0.regs.SP.toNat_lt; simp only [show N = inputLimbsStack from rfl]; omega)
        exact Bus.not_inRange_of_apart hos hon (Bus.stack_noWrap hS) (by omega) hin
  -- The third limb, zero, and the return.
  have hwf4 := Bus.wf_frame2 hS frame_le f4.kept hor hos
  have hm4 := Bus.match_frame2 (r := .X20) (n := 72) hS frame_le rfl f4.sp
  rw [v20'] at hm4
  refine exec_then hb2 run_b2 hwf4 hm4 fun st5 hm5 pc5 ↦ ?_
  have hW : ∀ w ∈ (Bus.after b2 outS).mem, w.r = 1 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 72 := by
    rw [Bus.after_eq run_b2]; decide
  rw [Bus.after_eq run_b2] at hW
  have sw : SameOutside m4.dmem st5.data.dmem (InRange m0.regs.X0.toBitVec 72) :=
    NativeRustcVm.SameOutside.mono (hm5.sameOutside hwf4) fun _ hq ↦
      Written.inRange (r := 1) rfl hon (fun w hw ↦ ⟨(hW w hw).1, (hW w hw).2.2⟩) hq
  have z0 := Bus.wordAt_write hm5 (r := 1) (o := 48) (b := m0.regs.X0.toBitVec) (sz := 72) rfl
    (by decide) (v := .lit 0) (by decide)
  have z1 := Bus.wordAt_write hm5 (r := 1) (o := 56) (b := m0.regs.X0.toBitVec) (sz := 72) rfl
    (by decide) (v := .lit 0) (by decide)
  have z2 := Bus.wordAt_write hm5 (r := 1) (o := 64) (b := m0.regs.X0.toBitVec) (sz := 72) rfl
    (by decide) (v := .lit 0) (by decide)
  simp only [Sym.eval, show UInt64.ofBitVec 0#64 = 0 by decide] at z0 z1 z2
  have third : EWAt st5.data.dmem (out m0 48) 0 := by
    rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
    exact ⟨z0, z1, z2⟩
  have kept {o : Nat} {e : EW} (ho : o + 24 ≤ 48) (he : EWAt m4.dmem (out m0 o) e) :
      EWAt st5.data.dmem (out m0 o) e := by
    refine keep_block hm5 hwf4 (sizes := [96, 72]) rfl (r := 1) rfl (by omega : o + 24 ≤ 72)
      ?_ (by rw [NativeRustcVm.length_ewBytes]) he
    intro w hw
    exact .inl ⟨(hW w hw).1, .inr (by have := (hW w hw).2.1; omega)⟩
  have hret := f4.exit hm5 hwf4 (by decide)
  simp only [PcOk] at pc5
  refine .done _ ⟨pc5.trans hret.1, ?_, ?_, hret.2⟩
  · have hres : EWsAt st5.data.dmem m0.regs.X0.toBitVec
        [multilinearEval #[EW.ofK pub[0], EW.ofK pub[2]] #[ewOf m0.dmem m0.regs.X2.toBitVec],
          multilinearEval #[EW.ofK pub[1], EW.ofK pub[3]] #[ewOf m0.dmem m0.regs.X2.toBitVec],
          0] := by
      rw [show ∀ a b c : EW, [a, b, c] = [a] ++ [b] ++ [c] from fun _ _ _ ↦ rfl, List.append_assoc,
        NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_append]
      simp only [List.length_singleton, Nat.mul_one, NativeRustcVm.ewsAt_singleton,
        NativeRustcVm.addr_add_add]
      exact ⟨by simpa only [out, NativeRustcVm.addr_add_zero] using kept (by decide : 0 + 24 ≤ 48) e0'',
        kept (by decide : 24 + 24 ≤ 48) e1, third⟩
    simpa only [inputLimbs] using hres
  · intro q hq
    rw [sw q (fun h' ↦ hq (.inl h')), Bus.Fr.changes f4 (fun _ hq ↦ hq) q hq]

end

end NativeRustcVmArm.Bus.InputLimbs
