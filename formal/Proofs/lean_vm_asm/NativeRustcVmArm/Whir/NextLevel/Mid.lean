module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateGrind.Names
public import NativeRustcVmArm.Whir.NextLevel.Core

/-! Read the cubic out-of-domain scalar, copy its three limbs, and grind exactly 17 bits. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel
open NativeRustcVm (EWAt BufEWAt WordAt)
open NativeRustcVmArm.Arrays (add_ofNat_zero pc_cond)

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat}

/-- Change machine and transcript states, keeping the represented workspace and sampled point. -/
theorem AtPoint.step {m n : MachineData} {point : Array EW} {s₂ s₃ : TState}
    (h : NextLevelPre a s level w m0) (hs : AtPoint a w m0 m point s₂)
    (hf : NFr m0 n) (hr : ∀ r, calleeSaved r = true → n.regs.getXReg r = m.regs.getXReg r)
    (hp : Agree m.dmem n.dmem (pA m0) whirBytes fun _ ↦ False)
    (ht : TStateAt n.dmem (tA m0) a s₃) (ho : OpenOk a s₃) : AtPoint a w m0 n point s₃ := by
  have sub (i len : Nat) (hle : i + len ≤ whirBytes) :
      Agree m.dmem n.dmem (off (pA m0) i) len (fun _ ↦ False) :=
    agree_sub hp hle fun _ _ ↦ id
  refine ⟨hf, hs.regs.of_cs hr, (congrArg UInt64.toBitVec (hr .X20 rfl)).trans hs.workspace,
    (congrArg UInt64.toBitVec (hr .X26 rfl)).trans hs.slot, ?_, ?_, ht, ho⟩
  · exact hs.state.agree (by simpa only [off_zero] using sub 0 stateBytes (by native_decide))
  · have hb := slot_bound h
    have he := sub (760 + 2576 * w.glued.size + 32) 728 (by omega)
    have hp' : Agree m.dmem n.dmem (off (gA m0 w) 32) 728 (fun _ ↦ False) := by
      rw [gA, off_off]
      exact he
    exact bufEWAt_of_agree hp' (by native_decide) hs.point

/-- A write confined outside the workspace supplies agreement for a live point. -/
theorem workspace_agree {d d' : Mem 64} {R : BitVec 64 → Prop}
    (_h : NextLevelPre a s level w m0) (hs : SameOutside d d' R)
    (hR : ∀ q, InRange (pA m0) whirBytes q → ¬R q) : Agree d d' (pA m0) whirBytes fun _ ↦ False :=
  fun j hj _ ↦ hs _ (hR _ (NativeRustcVm.inRange_add hj (by native_decide)))

/-- `read_scalar`, followed by its option-tag test. -/
theorem scalar (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    {st : MachineState} {point : Array EW} {s2 : TState} (hpc : st.pc = Host.addrOf (k + b5Offset))
    (hs : AtPoint a w m0 st.data point s2) (hr : runN level w m0 s = (scalarM m0 level w point).run s2)
    (cont : ∀ st v s3, st.pc = Host.addrOf (k + b7Offset) → AtPoint a w m0 st.data point s3 →
      EWAt st.data.dmem (loc m0 104) v → runN level w m0 s = (grindM m0 level w point v).run s3 →
      Eventually (step1 Host.exe) (Goal a s level w m0) st) :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  have c := ctx h
  have hle : 272 + readScalarStack ≤ nextLevelStack := by native_decide
  refine blk hp h b5_in_code (by simp [b5]) run_b5 (wfF h hs.frame) (mF h hs.frame)
    (by native_decide) rfl (by native_decide) hs.frame hpc fun st5 hm5 hpc5 hf5 _ ↦ ?_
  have hd5 := hm5.dmem_eq (wfF h hs.frame) rfl
  have eq5 (r : XReg) (hr : calleeSaved r = true) : st5.data.regs.getXReg r = st.data.regs.getXReg r := by
    cases r <;> first | contradiction | exact Match.reg_eq (mF h hs.frame) hm5 rfl rfl
  have hx0 : st5.data.regs.X0.toBitVec = loc m0 96 := hm5.regs .X0 _ rfl
  have hx1 : st5.data.regs.X1.toBitVec = tA m0 := (hm5.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hs.regs.x22)
  simp only [b5_length, b5Length] at hpc5
  refine ncall c hf5 hle (o := 96) (n := 32) (by native_decide) (hrs a s2) hpc5 ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ ?_, hq.2.2.2⟩)
    fun m6 hf6 hq hsame hcs ↦ ?_
  · exact ⟨c.stackOk hf5 hle, c.rcAt hf5 hle, hx1.symm ▸ hd5.symm ▸ hs.ts,
      hx1.symm ▸ c.tstateOk hf5 hle, by rw [hx0, hx1]; exact c.localOk hf5 hle (by native_decide)⟩
  · rcases hq' with hq' | hq' | hq'
    · exact .inr (.inl (hx0 ▸ hq'))
    · exact .inr (.inr (.inl (hx1 ▸ hq')))
    · exact .inl hq'
  · obtain ⟨hv, ht, hchange, -⟩ := hq
    rw [hx0] at hv
    rw [hx1] at ht
    have hkeep := workspace_agree h hchange fun q hp hq ↦ by
      rcases hq with hq | hq | hq
      · rw [hx0] at hq
        exact workspace_not_frame h hp (NativeRustcVm.InRange.of_sub hq (frNoWrap h) (by decide : 96 + 32 ≤ 272))
      · exact workspace_not_t h hp (hx1 ▸ hq)
      · exact workspace_not_callee h hf5 hle hp hq
    refine blk hp h b6_in_code (by simp [b6]) run_b6 (wfF h hf6) (mF h hf6)
      (by native_decide) rfl (by native_decide) hf6 rfl fun st6 hm6 hpc6 hf6' _ ↦ ?_
    have hd6 : st6.data.dmem = m6.dmem := hm6.dmem_eq (wfF h hf6) rfl
    have eq6 (r : XReg) (hr : calleeSaved r = true) : st6.data.regs.getXReg r = m6.regs.getXReg r := by
      cases r <;> first | contradiction | exact Match.reg_eq (mF h hf6) hm6 rfl rfl
    simp only [PcOk, b6_length, b6Length] at hpc6
    sym_simp at hpc6
    cases he : readScalar.run s2 with
    | none =>
      have htag : WordAt m6.dmem (loc m0 96) 0 := by simpa only [he, Option.map_none, OptEWAt] using hv
      have hl : (envF m0 m6).load 0 96 8 = 0#64 := load_word htag
      have hn := (pc_cond hpc6).1 (by change ((envF m0 m6).load 0 96 8 == 0#64) = true; rw [hl]; native_decide)
      exact none_exit hp h hf6' (hn.trans (lbl_10 hp)) (hr.trans (after_scalar he))
    | some res =>
      obtain ⟨v, s3⟩ := res
      have hv' : WordAt m6.dmem (loc m0 96) 1 ∧ EWAt m6.dmem (loc m0 104) v := by
        simpa only [he, Option.map_some, OptEWAt, off_off] using hv
      have hl : (envF m0 m6).load 0 96 8 = 1#64 := load_word hv'.1
      have hn := (pc_cond hpc6).2 (by change ¬((envF m0 m6).load 0 96 8 == 0#64) = true; rw [hl]; native_decide)
      have hg := OpenOk.keep NativeVm.Math.KeepsRoots.readScalar he hs.openings
      exact cont st6 v s3 hn (hs.step h hf6' (fun r hr ↦ (eq6 r hr).trans ((hcs r hr).trans (eq5 r hr)))
        (by rw [hd6]; exact (show st5.data.dmem = st.data.dmem from hd5) ▸ hkeep)
        (hd6.symm ▸ ht v s3 he) hg)
        (hd6.symm ▸ hv'.2) (hr.trans (after_scalar he))

/-- Stage the scalar in the outgoing argument slot and call the fixed query grinder. -/
theorem grind_step (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (hg : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    {st : MachineState} {point : Array EW} {v : EW} {s3 : TState} (hpc : st.pc = Host.addrOf (k + b7Offset))
    (hs : AtPoint a w m0 st.data point s3) (hv : EWAt st.data.dmem (loc m0 104) v)
    (hr : runN level w m0 s = (grindM m0 level w point v).run s3)
    (cont : ∀ st s4, st.pc = Host.addrOf (k + b9Offset) → AtPoint a w m0 st.data point s4 →
      EWAt st.data.dmem (loc m0 0) v → runN level w m0 s = (queryM m0 level w point v).run s4 →
      Eventually (step1 Host.exe) (Goal a s level w m0) st) :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  have c := ctx h
  have hle : 272 + grindStack ≤ nextLevelStack := by native_decide
  refine blk hp h b7_in_code (by simp [b7]) run_b7 (wfF h hs.frame) (mF h hs.frame)
    (by native_decide) rfl (by native_decide) hs.frame hpc fun st7 hm7 hpc7 hf7 hsame7 ↦ ?_
  have eq7 (r : XReg) (hr : calleeSaved r = true) : st7.data.regs.getXReg r = st.data.regs.getXReg r := by
    cases r <;> first | contradiction | exact Match.reg_eq (mF h hs.frame) hm7 rfl rfl
  have hx0 : st7.data.regs.X0.toBitVec = tA m0 := (hm7.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec hs.regs.x22)
  have ht7 := tsB h (hm7.kept (wfF h hs.frame)) hsame7 hs.ts
  have hv7 : EWAt st7.data.dmem (loc m0 0) v := by
    obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp hv
    have l0 : (envF m0 st.data).load 0 104 8 = v.c0.toBitVec := load_word h0
    have l1 : (envF m0 st.data).load 0 112 8 = v.c1.toBitVec := load_word (by
      change WordAt st.data.dmem (off (base m0 272) (104 + 8)) _
      rw [← off_off]; exact h1)
    have l2 : (envF m0 st.data).load 0 120 8 = v.c2.toBitVec := load_word (by
      change WordAt st.data.dmem (off (base m0 272) (104 + 16)) _
      rw [← off_off]; exact h2)
    rw [NativeRustcVm.ewAt_iff]
    have b0 := NativeRustcVmArm.Layout.Match.wordAt_write hm7 (r := 0) (o := 0) rfl (by native_decide)
      (v := .load 0 104 8) (by native_decide)
    have b1 := NativeRustcVmArm.Layout.Match.wordAt_write hm7 (r := 0) (o := 8) rfl (by native_decide)
      (v := .load 0 112 8) (by native_decide)
    have b2 := NativeRustcVmArm.Layout.Match.wordAt_write hm7 (r := 0) (o := 16) rfl (by native_decide)
      (v := .load 0 120 8) (by native_decide)
    simp only [Sym.eval, l0, l1, l2, UInt64.ofBitVec_toBitVec, add_ofNat_zero] at b0 b1 b2
    change WordAt st7.data.dmem (base m0 272 + BitVec.ofNat 64 0) v.c0 ∧
      WordAt st7.data.dmem (base m0 272 + BitVec.ofNat 64 0 + 8#64) v.c1 ∧
      WordAt st7.data.dmem (base m0 272 + BitVec.ofNat 64 0 + 16#64) v.c2
    rw [add_ofNat_zero]
    exact ⟨b0, b1, b2⟩
  simp only [b7_length, b7Length] at hpc7
  refine ncall c hf7 hle (o := 0) (n := 0) (by native_decide) (hg a s3) hpc7
    ⟨c.stackOk hf7 hle, c.rcAt hf7 hle, hx0.symm ▸ ht7, hx0.symm ▸ c.tstateOk hf7 hle⟩
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ ?_, hq.2.2.2⟩)
    fun m8 hf8 hq hsame hcs ↦ ?_
  · rcases hq' with ht | hst
    · exact .inr (.inr (.inl (hx0 ▸ ht)))
    · exact .inl hst
  · obtain ⟨h0, ht, hchange, -⟩ := hq
    rw [hx0] at ht
    have hkeep7 := workspace_agree h hsame7 fun q hp ↦ workspace_not_frame h hp
    have hkeep8 := workspace_agree h hchange fun q hp hq ↦ by
      rcases hq with ht | hst
      · exact workspace_not_t h hp (hx0 ▸ ht)
      · exact workspace_not_callee h hf7 hle hp hst
    have hv8 : EWAt m8.dmem (loc m0 0) v :=
      keepC c hf7 hle (by native_decide) hsame (by rw [NativeRustcVm.length_ewBytes]; native_decide)
        (Or.inr (by native_decide)) hv7
    refine blk hp h b8_in_code (by simp [b8]) run_b8 (wfF h hf8) (mF h hf8)
      (by native_decide) rfl (by native_decide) hf8 rfl fun st8 hm8 hpc8 hf8' _ ↦ ?_
    have hd8 := hm8.dmem_eq (wfF h hf8) rfl
    have eq8 (r : XReg) (hr : calleeSaved r = true) : st8.data.regs.getXReg r = m8.regs.getXReg r := by
      cases r <;> first | contradiction | exact Match.reg_eq (mF h hf8) hm8 rfl rfl
    simp only [PcOk, b8_length, b8Length] at hpc8
    sym_simp at hpc8
    cases he : (grind 17).run s3 with
    | none =>
      have hx : m8.regs.getXReg .X0 = 0 := by change m8.regs.X0 = 0; simpa [he, okWord] using h0
      exact none_exit hp h hf8' ((pc_cond hpc8).1 (by simp [Env.ofMachine_regs, hx]) |>.trans (lbl_10 hp))
        (hr.trans (after_grind he))
    | some res =>
      obtain ⟨⟨⟩, s4⟩ := res
      have hx : m8.regs.getXReg .X0 = 1 := by change m8.regs.X0 = 1; simpa [he, okWord] using h0
      have hp8 := (pc_cond hpc8).2 (by simp [Env.ofMachine_regs, hx])
      have hkeep : Agree st.data.dmem st8.data.dmem (pA m0) whirBytes (fun _ ↦ False) := by
        intro j hj hj'
        rw [show st8.data.dmem = m8.dmem from hd8, hkeep8 j hj hj', hkeep7 j hj hj']
      exact cont st8 s4 hp8 (hs.step h hf8' (fun r hr ↦ (eq8 r hr).trans ((hcs r hr).trans (eq7 r hr)))
        hkeep (hd8.symm ▸ ht () s4 he) (OpenOk.keep (NativeVm.Math.KeepsRoots.grind _) he hs.openings))
        (hd8.symm ▸ hv8) (hr.trans (after_grind he))

end

end NativeRustcVmArm.Whir.NextLevel
