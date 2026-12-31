module

public import NativeRustcVmX64.Bus.InputLimbs.Exec
public import NativeRustcVmX64.Bus.Fingerprints.Frame
public import NativeRustcVmX64.Bus.Fingerprints.Dot
public import NativeRustcVmX64.Bus.Common
public import NativeRustcVmX64.Spec.Bus

/-!
# `input_limbs` on x86-64

Each of the two value limbs of the public input's reads is `multilinear_eval` of the two halves'
words at `z`, written at `out` and `out + 24`; the third is zero. The frame holds the two words
read before the first call (`r15`, `r12`), `out` (`rbx`) and `z`'s address (`r14`).
-/

namespace NativeRustcVmX64.Bus.InputLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.InputLimbs
open NativeRustcVmX64.Transcript NativeRustcVmX64.Bus NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVmX64.Bus.Fingerprints (words append_ew empty_ews apart_sub_left sub_readable
  write_ew)
open NativeRustcVm (EWAt EWsAt ewOf ewsOf WordAt)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable [Host]

private abbrev N := inputLimbsStack
private abbrev base (m : MachineData) := stackBelow m F
private abbrev out (m : MachineData) := reg m .rdi

private abbrev Goal (pub : Vector UInt64 4) (m : MachineData) (st : MachineState) :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ InputLimbsPost pub m st.data

abbrev MleSpec := Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
  MleOfMultilinearEvalPre MleOfMultilinearEvalPost

private theorem frame_le : F ≤ N := by decide
private theorem mle_le : F + mleStack ≤ N := by decide
private theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by decide
private theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide
private theorem slots_hi : ∀ p ∈ slots, 64 ≤ p.1 := by decide

private theorem slice_one {m : MachineData} {b : BitVec 64} {x : EW} (h : EWAt m.dmem b x) :
    slice m b 1#64 = #[x] := by
  have he : EWsAt m.dmem b [x] := by
    rw [← off_zero (b := b)] at h ⊢
    exact append_ew h (empty_ews _ _)
  exact congrArg List.toArray (NativeRustcVm.ewsOf_of_ewsAt he)

private theorem slice_two {m : MachineData} {b : BitVec 64} {x y : EW} (hx : EWAt m.dmem b x)
    (hy : EWAt m.dmem (off b 24) y) : slice m b 2#64 = #[x, y] := by
  have he : EWsAt m.dmem b [x, y] := by
    rw [← off_zero (b := b)] at hx ⊢
    exact append_ew hx (append_ew hy (empty_ews _ _))
  exact congrArg List.toArray (NativeRustcVm.ewsOf_of_ewsAt he)

/-- The inputs and outputs of `input_limbs`, apart from its stack. -/
private structure Areas (m : MachineData) : Prop where
  st : StackOk m N
  out : EWsOk m (out m) 3 N
  z : EWArgOk m (reg m .rdx) N
  apart : NativeRustcVm.Apart (InputLimbs.out m) 72 (reg m .rdx) 24

/-- A limb of `out` is writable and apart from the callee's stack. -/
private theorem limb_ok {m d : MachineData} (a : Areas m) (hf : Frame m F slots 0 d) {j : Nat}
    (hj : j + 24 ≤ 72) :
    Readable d (off (out m) j) 24 ∧ OffStack d (off (out m) j) 24 mleStack :=
  ⟨sub_readable ⟨Mapped.keeps a.out.1.1 hf.kept, a.out.1.2⟩ hj (by decide),
    apart_callee (apart_sub_left a.out.2 a.out.1.2 hj (by decide)) (by rw [hf.sp, off_zero]) a.st.1
      mle_le⟩

private theorem locals_noWrap {m : MachineData} (a : Areas m) :
    NativeRustcVm.NoWrap (base m) (F + 8) := frame_noWrap a.st frame_le

/-- **A call of `multilinear_eval`** on the two values in the frame and `z`, its result at
`out + j`. -/
private theorem callMle {m : MachineData} (a : Areas m) (hmle : MleSpec) {st : MachineState}
    {ev : Env} {next : Int64} {R : MachineState → Prop} {j : Nat} (hj : j + 24 ≤ 72)
    (hpc : PcOk ev (.call NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) next st)
    (hf : Frame m F slots 0 st.data) {x y z : EW}
    (hx : EWAt st.data.dmem (off (base m) 16) x) (hy : EWAt st.data.dmem (off (base m) 40) y)
    (hz : EWAt st.data.dmem (reg m .rdx) z)
    (e1 : reg st.data .rdi = off (out m) j) (e2 : reg st.data .rsi = 2#64)
    (e3 : reg st.data .rdx = off (base m) 16) (e4 : reg st.data .rcx = 2#64)
    (e5 : reg st.data .r8 = reg m .rdx) (e6 : reg st.data .r9 = 1#64)
    (cont : ∀ st' : MachineState, st'.pc = next → Frame m F slots 8 st'.data →
      EWAt st'.data.dmem (off (out m) j) (multilinearEval #[x, y] #[z]) →
      (∀ q, ¬NativeRustcVm.InRange (off (out m) j) 24 q →
        ¬NativeRustcVm.InRange (stackBelow st.data mleStack) mleStack q →
        st'.data.dmem.get? q = st.data.dmem.get? q) →
      Saved st.data st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hsp : rspOf st.data = base m := by rw [hf.sp, off_zero]
  have hnw := locals_noWrap a
  have hread : Readable st.data (base m) (F + 8) :=
    ⟨Mapped.keeps (frame_mapped a.st frame_le) hf.kept, hnw⟩
  have hvals : Readable st.data (off (base m) 16) 48 ∧ OffStack st.data (off (base m) 16) 48 mleStack := by
    refine ⟨sub_readable hread (by decide) (by decide), ?_⟩
    have hs := a.st.1
    have hsN : F + mleStack ≤ (rspOf m).toNat := a.st.1
    unfold OffStack NativeRustcX64.Apart
    rw [stackBelow_callee hsp hsN]
    unfold NativeRustcVm.NoWrap at hnw
    rw [toNat_off (by unfold F at hnw; omega),
      stackBelow_toNat hsN]
    have hb : (base m).toNat = (rspOf m).toNat - F := stackBelow_toNat (by omega)
    rw [hb]
    right
    omega
  have hzr : Readable st.data (reg m .rdx) 24 ∧ OffStack st.data (reg m .rdx) 24 mleStack :=
    ⟨⟨Mapped.keeps a.z.1 hf.kept, a.z.2.1⟩, apart_callee a.z.2.2 hsp a.st.1 mle_le⟩
  have hout := limb_ok a hf hj
  have hap : NativeRustcVm.Apart (off (out m) j) 24 (off (base m) 16) 48 :=
    apart_sub_left (Arrays.apart_symm (apart_sub_left
      (Arrays.apart_symm (apart_frame a.out.2 a.st.1 frame_le)) hnw (by decide) (by decide)))
      a.out.1.2 hj (by decide)
  have hapz : NativeRustcVm.Apart (off (out m) j) 24 (reg m .rdx) 24 :=
    apart_sub_left a.apart a.out.1.2 hj (by decide)
  have hpre : MleOfMultilinearEvalPre st.data := by
    unfold MleOfMultilinearEvalPre SliceOk EWResultOk EWResultApart
    rw [e1, e2, e3, e4, e5, e6]
    exact ⟨stackOk_callee a.st hf.kept hsp mle_le, rfl, by decide, hvals, hzr, hout, hap, hapz⟩
  refine call_then hpc hmle hpre fun st' hp hr ⟨hd, hc, hsv⟩ ↦ ?_
  rw [e1, e3, e4, e5, e6, slice_two hx (by rw [off_off]; exact hy), slice_one hz] at hd
  rw [e1] at hc
  refine cont st' hp (Frame.call_slots hf hsv hr hc (fun p hp i hi hq ↦ ?_) (fun i hi hq ↦ ?_)) hd
    (fun q h1 h2 ↦ hc q fun h ↦ h.elim h1 h2) hsv
  all_goals
    have keep : ∀ o < F + 8, ¬(NativeRustcVm.InRange (off (out m) j) 24 (off (base m) o) ∨
        NativeRustcVm.InRange (stackBelow st.data mleStack) mleStack (off (base m) o)) := by
      intro o ho h
      rcases h with h | h
      · exact not_inRange_of_apart (apart_frame a.out.2 a.st.1 frame_le) a.out.1.2 hnw
          (inRange_of_off a.out.1.2 hj h) (inRange_off_self ho (by decide))
      · exact (inRange_callee hsp a.st.2.1 a.st.1 mle_le h).2 (inRange_off_self ho (by decide))
  · exact keep (p.1 + i) (by have := slots_le p hp; omega) hq
  · exact keep (F + i) (by omega) hq

/-- The two words of a line, written at offsets `16` and `40` of the frame. -/
private theorem line_written {m d : MachineData} {ev : Env} {S : SState}
    (hm : Match ev S d) (hr : ev.regions[0]? = some (base m, F + 8)) {x y : Sym}
    (hw : Wrote 0 (lineWords x y) S) {a b : UInt64} (hx : x.eval ev = a.toBitVec)
    (hy : y.eval ev = b.toBitVec) :
    EWAt d.dmem (off (base m) 16) (EW.ofK a) ∧ EWAt d.dmem (off (base m) 40) (EW.ofK b) := by
  have h1 := write_ew (r := 0) (a := base m) (n := F + 8) (j := 16) (x := x) (y := .lit 0)
    (z := .lit 0) hm hr (by decide) hw (fun _ h ↦ List.mem_append_left _ h)
  have h2 := write_ew (r := 0) (a := base m) (n := F + 8) (j := 40) (x := y) (y := .lit 0)
    (z := .lit 0) hm hr (by decide) hw (fun _ h ↦ List.mem_append_right _ h)
  rw [hx] at h1
  rw [hy] at h2
  exact ⟨h1, h2⟩

public theorem inputLimbs_spec {k : Nat} (hp : Placed code k)
    (hmle : Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (pub : Vector UInt64 4) :
    Spec (Labels.label NativeRustcVmX64.Vm.InputLimbs.entryLabel) (InputLimbsPre pub)
      (InputLimbsPost pub) := by
  rintro m ⟨hst, ho, hread, hoff, hw, hz, hap⟩
  have a : Areas m := ⟨hst, ho, hz, hap⟩
  have hnw := locals_noWrap a
  have hword : ∀ (i : Nat) (hi : i < 4), WordAt m.dmem (off (reg m .rsi) (8 * i)) pub[i] := by
    intro i hi
    have h := hw.getElem (i := i) (by simpa using hi)
    rw [Vector.getElem_toList] at h
    exact h
  have hpa : NativeRustcVm.Apart (reg m .rsi) 32 (base m) (F + 8) :=
    apart_frame hoff hst.1 frame_le
  let rest := [(reg m .rsi, 32)]
  have hwf : (frameEnv m m F rest (fun _ ↦ 0) (Host.addrOf (k + b1Offset)).toBitVec).WF :=
    frame_wf ⟨frame_mapped hst frame_le, hnw⟩
      (fun p hh ↦ by
        rw [List.mem_singleton] at hh; subst p; exact ⟨hread.1, hread.2⟩)
      (List.pairwise_pair.mpr (Arrays.apart_symm hpa))
  have hm0 : Match (frameEnv m m F rest (fun _ ↦ 0) (Host.addrOf (k + b1Offset)).toBitVec)
      entryS m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, known_ptr rfl rfl, trivial⟩ trivial trivial trivial
  unfold NativeRustcVmX64.Vm.InputLimbs.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.InputLimbs.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf
    (fun _ _ ↦ rfl)
    hm0 fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hpro, -, hwr, hdi, hsi, hdx, hcx, h8, h9, hbx, h14, h15, h12⟩ := ok_b0
  have f1 : Frame m F slots 0 st1.data :=
    Frame.of_prologue Frame.entry hwf hm1 hpro slots_le slots_cs
  have hload : ∀ (i : Nat) (hi : i < 4),
      (frameEnv m m F rest (fun _ ↦ 0) (Host.addrOf (k + b1Offset)).toBitVec).load 1 (8 * i) 8 =
        pub[i].toBitVec := fun i hi ↦ Arrays.load_word (hword i hi)
  have hv := line_written (m := m) hm1 rfl hwr (hload 0 (by decide)) (hload 2 (by decide))
  have kz : ∀ {d d' : MachineData}, (∀ i < 24, d'.dmem.get? (reg m .rdx + BitVec.ofNat 64 i) =
      d.dmem.get? (reg m .rdx + BitVec.ofNat 64 i)) → EWAt d.dmem (reg m .rdx) (ewOf m.dmem (reg m .rdx)) →
      EWAt d'.dmem (reg m .rdx) (ewOf m.dmem (reg m .rdx)) := fun h hz' ↦
    bytesAt_congr hz' fun i hi ↦ h i (by simpa [NativeRustcVm.length_ewBytes] using hi)
  have hz1 : EWAt st1.data.dmem (reg m .rdx) (ewOf m.dmem (reg m .rdx)) := by
    refine kz (fun i hi ↦ ?_) (NativeRustcVm.ewAt_of_mapped hz.1)
    refine hm1.get?_mem0 hwf fun hwri ↦ ?_
    have hlow := written_low hwf (fun w hw' ↦ ((ok_b0).2.1 w hw'))
      (belowRet_of_pro hpro) hwri
    exact not_inRange_of_apart (apart_frame hz.2.2 hst.1 frame_le) hz.2.1 hnw
      (inRange_off_self hi (by decide)) (inRange_le hlow (by omega))
  have r15 : reg st1.data .r15 = pub[1].toBitVec := (hm1.regs _ _ h15).trans (hload 1 (by decide))
  have r12 : reg st1.data .r12 = pub[3].toBitVec := (hm1.regs _ _ h12).trans (hload 3 (by decide))
  have rbx : reg st1.data .rbx = out m := hm1.regs _ _ hbx
  have r14 : reg st1.data .r14 = reg m .rdx := hm1.regs _ _ h14
  refine callMle a hmle (j := 0) (by decide) hp1 f1 hv.1 hv.2 hz1
    ((hm1.regs _ _ hdi).trans (off_zero (b := out m)).symm) (hm1.regs _ _ hsi)
    ((hm1.regs _ _ hdx).trans (eval_ptr0 16)) (hm1.regs _ _ hcx) (hm1.regs _ _ h8)
    (hm1.regs _ _ h9) fun st2 hp2 f2 h0 hc2 hs2 ↦ ?_
  have hz2 : EWAt st2.data.dmem (reg m .rdx) (ewOf m.dmem (reg m .rdx)) := by
    refine kz (fun i hi ↦ hc2 _ (fun hq ↦ ?_) (fun hq ↦ ?_)) hz1
    · exact not_inRange_of_apart (apart_sub_left a.apart a.out.1.2 (off' := 0) (len := 24)
        (by decide) (by decide)) (by
          rw [off_zero]
          exact NativeRustcVm.NoWrap.mono a.out.1.2 (by decide)) a.z.2.1 hq (inRange_off_self hi (by decide))
    · have hz' := apart_callee (n' := mleStack) a.z.2.2 (show rspOf st1.data = base m by
        rw [f1.sp, off_zero]) a.st.1 mle_le
      exact not_inRange_of_apart hz' a.z.2.1
        (noWrap_stackBelow (stackOk_callee a.st f1.kept (by rw [f1.sp, off_zero]) mle_le))
        (inRange_off_self hi (by decide)) (inRange_mono hq (by omega))
  have rbx2 : reg st2.data .rbx = out m := (hs2.1 .rbx rfl).trans rbx
  have r142 : reg st2.data .r14 = reg m .rdx := (hs2.1 .r14 rfl).trans r14
  have r152 : reg st2.data .r15 = pub[1].toBitVec := (hs2.1 .r15 rfl).trans r15
  have r122 : reg st2.data .r12 = pub[3].toBitVec := (hs2.1 .r12 rfl).trans r12
  have hwf2 : (frameEnv m st2.data F [] (fun _ ↦ 0) (Host.addrOf (k + b2Offset)).toBitVec).WF :=
    frame_wf ⟨Mapped.keeps (frame_mapped hst frame_le) f2.kept, hnw⟩ (by simp)
      (List.pairwise_singleton _ _)
  have hm2 : Match (frameEnv m st2.data F [] (fun _ ↦ 0) (Host.addrOf (k + b2Offset)).toBitVec)
      secondS st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨f2.rsp_eval, trivial⟩ trivial trivial trivial
  obtain ⟨hmid, -, hwr1, hdi1, hsi1, hdx1, hcx1, h81, h91, hbx1⟩ := ok_b1
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf2
    (fun _ _ ↦ rfl) (hp2.trans rfl) hm2 fun st3 hm3 hp3 ↦ ?_
  have f3 : Frame m F slots 0 st3.data := Frame.of_block f2 hwf2 hm3 hmid slots_le
  have hv1 := line_written (m := m) hm3 rfl hwr1 (a := pub[1]) (b := pub[3])
    (by exact r152) (by exact r122)
  have hz3 : EWAt st3.data.dmem (reg m .rdx) (ewOf m.dmem (reg m .rdx)) := by
    refine kz (fun i hi ↦ ?_) hz2
    refine hm3.get?_mem0 hwf2 fun hwri ↦ ?_
    have hlow := written_low hwf2 (fun w hw' ↦ ((ok_b1).2.1 w hw')) (belowRet_of_mid hmid) hwri
    exact not_inRange_of_apart (apart_frame hz.2.2 hst.1 frame_le) hz.2.1 hnw
      (inRange_off_self hi (by decide)) (inRange_le hlow (by omega))
  have h03 : EWAt st3.data.dmem (off (out m) 0) (multilinearEval #[EW.ofK pub[0], EW.ofK pub[2]]
      #[ewOf m.dmem (reg m .rdx)]) := by
    refine bytesAt_congr h0 fun i hi ↦ ?_
    have hi' : i < 24 := by simpa [NativeRustcVm.length_ewBytes] using hi
    refine hm3.get?_mem0 hwf2 fun hwri ↦ ?_
    have hlow := written_low hwf2 (fun w hw' ↦ ((ok_b1).2.1 w hw')) (belowRet_of_mid hmid) hwri
    rw [off_zero] at hlow
    exact not_inRange_of_apart (apart_frame a.out.2 hst.1 frame_le) a.out.1.2 hnw
      (inRange_off_self (b := out m) (N := 72) (by omega) (by decide)) (inRange_le hlow (by omega))
  refine callMle a hmle (j := 24) (by decide) hp3 f3 hv1.1 hv1.2 hz3
    ((hm3.regs _ _ hdi1).trans (by
      change BinOp.add.apply .W64 (reg st2.data .rbx) 24#64 = _
      simp [BinOp.apply, low_W64, ext_W64, rbx2, off]))
    (hm3.regs _ _ hsi1) ((hm3.regs _ _ hdx1).trans (eval_ptr0 16)) (hm3.regs _ _ hcx1)
    ((hm3.regs _ _ h81).trans r142) (hm3.regs _ _ h91) fun st4 hp4 f4 h24 hc4 hs4 ↦ ?_
  have hsp3 : rspOf st3.data = base m := by rw [f3.sp, off_zero]
  have h04 : EWAt st4.data.dmem (off (out m) 0) (multilinearEval #[EW.ofK pub[0], EW.ofK pub[2]]
      #[ewOf m.dmem (reg m .rdx)]) := by
    refine bytesAt_congr h03 fun i hi ↦ hc4 _ (fun hq ↦ ?_) (fun hq ↦ ?_)
    all_goals
      have hi' : i < 24 := by simpa [NativeRustcVm.length_ewBytes] using hi
      rw [off_zero] at hq
    · have hn : (out m).toNat + 72 ≤ 2 ^ 64 := a.out.1.2
      rw [inRange_off_iff (by omega) (by decide)] at hq
      omega
    · have h' := apart_callee (n' := mleStack) a.out.2 hsp3 hst.1 mle_le
      exact not_inRange_of_apart h' a.out.1.2
        (noWrap_stackBelow (stackOk_callee hst f3.kept hsp3 mle_le))
        (inRange_off_self (b := out m) (N := 72) (by omega) (by decide)) (inRange_mono hq (by omega))
  have rbx4 : reg st4.data .rbx = out m := (hs4.1 .rbx rfl).trans ((hm3.regs _ _ hbx1).trans rbx2)
  -- The third element and the epilogue.
  have hwf3 : (frameEnv m st4.data F [(out m, 72)] (fun _ ↦ 0) 0).WF :=
    frame_wf ⟨Mapped.keeps (frame_mapped hst frame_le) f4.kept, hnw⟩
      (fun p hh ↦ by
        rw [List.mem_singleton] at hh; subst p
        exact ⟨Mapped.keeps a.out.1.1 f4.kept, a.out.1.2⟩)
      (List.pairwise_pair.mpr (Arrays.apart_symm (apart_frame a.out.2 hst.1 frame_le)))
  have hm4 : Match (frameEnv m st4.data F [(out m, 72)] (fun _ ↦ 0) 0) finalS st4.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨f4.rsp_eval, known_ptr rfl rbx4, trivial⟩ trivial trivial
      trivial
  obtain ⟨hepi, hmem, hwr2⟩ := ok_b2
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf3 nofun
    (hp4.trans (congrArg Host.addrOf (by
      rw [Nat.add_assoc]; exact congrArg (k + ·) NativeRustcVmX64.Vm.InputLimbs.b1_next))) hm4 fun st5 hm5 hp5 ↦ ?_
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue f4 hwf3 hm5 hepi
  have hlim : ∀ q, Written (frameEnv m st4.data F [(out m, 72)] (fun _ ↦ 0) 0) (after b2 finalS) q →
      ∃ i, 48 ≤ i ∧ i < 72 ∧ q = off (out m) i := by
    intro q hq
    obtain ⟨w, hw', b, sz, hb, j, hj1, hj2, rfl⟩ := written_off hwf3 hq
    obtain ⟨h1, h2, h3⟩ := hmem w hw'
    rw [h1] at hb
    have hb' : ((frameEnv m st4.data F [(out m, 72)] (fun _ ↦ 0) 0).regions[1]? :
        Option (BitVec 64 × Nat)) = some (out m, 72) := rfl
    rw [hb'] at hb
    cases hb
    exact ⟨j, by omega, by omega, rfl⟩
  have keep5 : ∀ {j : Nat} {x : EW}, j + 24 ≤ 48 → EWAt st4.data.dmem (off (out m) j) x →
      EWAt st5.data.dmem (off (out m) j) x := by
    intro j x hj h
    refine bytesAt_congr h fun i hi ↦ ?_
    have hi' : i < 24 := by simpa [NativeRustcVm.length_ewBytes] using hi
    rw [off_add]
    refine hm5.get?_mem0 hwf3 fun hwri ↦ ?_
    obtain ⟨t, ht, ht', e⟩ := hlim _ hwri
    have hn : (out m).toNat + 72 ≤ 2 ^ 64 := a.out.1.2
    have e' := congrArg BitVec.toNat e
    rw [toNat_off (by omega), toNat_off (by omega)] at e'
    omega
  have h48 := write_ew (r := 1) (a := out m) (n := 72) (j := 48) (x := .lit 0) (y := .lit 0)
    (z := .lit 0) hm5 rfl (by decide) hwr2 (fun _ h ↦ h)
  have hres : EWsAt st5.data.dmem (out m) (inputLimbs pub (ewOf m.dmem (reg m .rdx))).toList := by
    have h24' : EWAt st4.data.dmem (off (out m) 24) (multilinearEval #[EW.ofK pub[1], EW.ofK pub[3]]
        #[ewOf m.dmem (reg m .rdx)]) := h24
    have e : (inputLimbs pub (ewOf m.dmem (reg m .rdx))).toList =
        [multilinearEval #[EW.ofK pub[0], EW.ofK pub[2]] #[ewOf m.dmem (reg m .rdx)],
          multilinearEval #[EW.ofK pub[1], EW.ofK pub[3]] #[ewOf m.dmem (reg m .rdx)], 0] := by
      simp [inputLimbs]
    rw [e, ← off_zero (b := out m)]
    exact append_ew (keep5 (by decide) h04) (append_ew (j := 24) (keep5 (by decide) h24')
      (append_ew h48 (empty_ews _ _)))
  simp only [PcOk, Sym.eval] at hp5
  refine .done _ ⟨hp5.trans (f4.load_ret hst frame_le), hrsp, hres, ?_, hsv⟩
  intro q hq
  have hcallee : ∀ {d : MachineData}, rspOf d = base m →
      ¬NativeRustcVm.InRange (stackBelow d mleStack) mleStack q := fun hsp h ↦
    hq (.inr (inRange_callee hsp hst.2.1 hst.1 mle_le h).1)
  have hout : ∀ {j : Nat}, j + 24 ≤ 72 → ¬NativeRustcVm.InRange (off (out m) j) 24 q :=
    fun hj h ↦ hq (.inl (inRange_of_off a.out.1.2 hj h))
  have hframe : ¬NativeRustcVm.InRange (base m) F q := fun h ↦
    hq (.inr (inRange_frame_stack hst.2.1 hst.1 frame_le h))
  have h5 : st5.data.dmem.get? q = st4.data.dmem.get? q :=
    hm5.get?_mem0 hwf3 fun hwri ↦ by
      obtain ⟨t, ht, ht', e⟩ := hlim _ hwri
      exact hq (.inl (e ▸ inRange_off_self ht' (by decide)))
  have h3 : st3.data.dmem.get? q = st2.data.dmem.get? q :=
    hm3.get?_mem0 hwf2 fun hwri ↦
      hframe (written_low hwf2 (fun w hw' ↦ ((ok_b1).2.1 w hw')) (belowRet_of_mid hmid) hwri)
  have h1 : st1.data.dmem.get? q = m.dmem.get? q :=
    hm1.get?_mem0 hwf fun hwri ↦
      hframe (written_low hwf (fun w hw' ↦ ((ok_b0).2.1 w hw')) (belowRet_of_pro hpro) hwri)
  rw [h5, hc4 q (hout (by decide)) (hcallee hsp3), h3,
    hc2 q (hout (by decide)) (hcallee (by rw [f1.sp, off_zero])), h1]

end NativeRustcVmX64.Bus.InputLimbs
