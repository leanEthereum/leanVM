module

public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.Sumcheck.QueryOpenings.Frame
public import NativeRustcVmArm.Whir.RowsMove
public import NativeRustcVm.Layout.RepLemmas

/-! The two returns of `query_openings`: the `None` word, or the copied `Rows`. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt)

public section

section
variable [Labels] {a : Region} {s : TState} {Q : Array UInt64} {m0 d : MachineData}

/-- The frame alone, for a block with no external memory access. -/
theorem wfFrame (hpre : QueryOpeningsPre a s Q m0) (hd : BodyAt m0 d) :
    (frameEnv m0 d frameBytes []).WF :=
  Env.wf_of ⟨⟨frame_mapped_at hpre hd, frame_no_wrap hpre⟩, trivial⟩ (List.pairwise_singleton _ _)

/-- The frame at SP. -/
theorem matchFrame (hpre : QueryOpeningsPre a s Q m0)
    (hf : Frame m0 frameBytes slots d) : Match (frameEnv m0 d frameBytes []) frameS d :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hpre.1 frame_le (by native_decide), trivial⟩
    (hf.sp.trans (eval_ptr rfl).symm) trivial trivial trivial trivial

/-- The external result is apart from the local frame. -/
theorem result_apart_frame (hpre : QueryOpeningsPre a s Q m0) :
    Apart (result m0) rowsBytes (fb m0) frameBytes :=
  apart_frame (pre_result hpre).2.2.2.2.1 hpre.1.2.1 frame_le

/-- Any write to the result misses the local frame. -/
theorem result_not_frame (hpre : QueryOpeningsPre a s Q m0) {q : BitVec 64}
    (hq : InRange (result m0) rowsBytes q) : ¬InRange (fb m0) frameBytes q :=
  not_inRange_of_apart (result_apart_frame hpre) (pre_result hpre).2.1 (frame_no_wrap hpre) hq

end

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData} {k : Nat}

/-- The epilogue at `.L22`, after the result has been stored. -/
theorem ret26 (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b26Offset)) (hf : Frame m0 frameBytes slots st.data)
    (hs : SameOutside m0.dmem st.data.dmem (Out m0))
    (hrows : OptRowsAt st.data.dmem (result m0) a (merkle m0)
      (((queryOpenings m0.regs.X2.toNat Q).run s).map (·.1)))
    (hts : NextAt st.data.dmem (transcript m0) a ((queryOpenings m0.regs.X2.toNat Q).run s)) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hwf : (frameEnv m0 st.data frameBytes []).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (frame_mapped hpre.1 frame_le) hf.kept, frame_no_wrap hpre⟩, trivial⟩
      (List.pairwise_singleton _ _)
  refine exec_at (infix_of b26_in_code (by simp [b26]) hp) run_b26 hwf hpc (matchFrame hpre hf)
    fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hsv, hsl⟩ := Frame.epilogue hf hwf hm' (by native_decide)
  have hx30 : st'.data.regs.X30 = m0.regs.X30 := hsl (120, .X30) (by simp [slots])
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  refine ⟨by simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, hx30], ?_⟩
  change OptRowsAt st'.data.dmem (result m0) a (merkle m0) _ ∧
    NextAt st'.data.dmem (transcript m0) a _ ∧ SameOutside m0.dmem st'.data.dmem (Out m0) ∧ Saved m0 st'.data
  rw [hd]
  exact ⟨hrows, hts, hs, hsv⟩

/-- The rejection at `.L21` writes `None` and returns. -/
theorem reject25 (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b25Offset)) (hf : BodyAt m0 st.data)
    (hx0 : st.data.regs.X0.toBitVec = result m0) (hr : (queryOpenings m0.regs.X2.toNat Q).run s = none) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hout := pre_result hpre
  have hmap : Mapped st.data.dmem (result m0) 8 := fun i hi ↦
    hf.frame.kept _ (hout.1 i (hi.trans_le (by native_decide)))
  let env := Env.ofMachine st.data [(result m0, 8)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨hmap, NativeRustcVm.NoWrap.mono hout.2.1 (by decide : 8 ≤ rowsBytes)⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm : Match env rejectS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨known_ptr rfl hx0, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b25_in_code (by simp [b25]) hp) run_b25 hwf hpc hm fun st' hm' hpc' ↦ ?_
  have hz : WordAt st'.data.dmem (result m0) 0 := by
    have hw := wordAt_write hm' (r := 0) (o := 0) (b := result m0) (sz := 8) rfl (by native_decide)
      (v := .lit 0) (by native_decide)
    rwa [off_zero] at hw
  have hsw : SameOutside st.data.dmem st'.data.dmem (InRange (result m0) rowsBytes) :=
    NativeRustcVm.SameOutside.mono (sameOutside_region hwf hm' (r := 0) rfl (by native_decide))
      fun _ hq ↦ inRange_mono hq (by native_decide)
  have hsv := hm.saved hm' hwf rfl (by native_decide)
  have hf' := hf.frame.call hsv hsw (fun _ ↦ result_not_frame hpre) (frame_no_wrap hpre) slots_le
  have hs : SameOutside m0.dmem st'.data.dmem (Out m0) :=
    fun q hq ↦ (hsw q (hq ∘ Or.inl)).trans (hf.same q (hq ∘ Work.out))
  simp only [PcOk] at hpc'
  refine ret26 hp hpre (hpc'.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b25_next]))) hf' hs ?_ ?_
  · rw [hr]; exact hz
  · rw [hr]; exact fun _ _ he ↦ nomatch he

/-- At `.L31` all top nodes matched; copy the six-word descriptor and return. -/
theorem accept35 (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {st : MachineState} {rows : RowsW} {sh : TState}
    (hpc : st.pc = Host.addrOf (k + b35Offset)) (hf : BodyAt m0 st.data)
    (hx0 : st.data.regs.X0.toBitVec = result m0)
    (hrows : RowsAt st.data.dmem (off (fb m0) 32) a (merkle m0) rows)
    (hts : TStateAt st.data.dmem (transcript m0) a sh)
    (hr : (queryOpenings m0.regs.X2.toNat Q).run s = some (rows, sh)) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hwf := wfFrame hpre hf
  have hm := matchFrame hpre hf.frame
  refine exec_at (infix_of b35_in_code (by simp [b35]) hp) run_b35 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have dx : st1.data.regs.X0.toBitVec = result m0 :=
    (hm1.regs .X0 (.reg .X0) rfl).trans hx0
  have sx : st1.data.regs.X1.toBitVec = off (fb m0) 32 :=
    (hm1.regs .X1 (.ptr 0 32) rfl).trans (by rfl)
  have nx : st1.data.regs.X2.toNat = rowsBytes := by
    rw [← UInt64.toNat_toBitVec]
    change (st1.data.regs.getXReg .X2).toBitVec.toNat = rowsBytes
    rw [hm1.regs .X2 (.lit 48) rfl]
    rfl
  have hz := pre_result hpre
  have src : Mapped st1.data.dmem (off (fb m0) 32) rowsBytes :=
    hd1.symm ▸ mapped_off (frame_mapped_at hpre hf) (by native_decide)
  have snw : NoWrap (off (fb m0) 32) rowsBytes := NativeRustcVm.NoWrap.sub (frame_no_wrap hpre) (by native_decide)
  have hmcPre : MemcpyPre st1.data := by
    unfold MemcpyPre
    rw [dx, sx, nx]
    have hfn : (fb m0).toNat + frameBytes ≤ 2 ^ 64 := frame_no_wrap hpre
    have hsrc : (off (fb m0) 32).toNat = (fb m0).toNat + 32 := toNat_off (by
      have hF : frameBytes = 208 := rfl
      omega)
    refine ⟨hd1.symm ▸ Mapped.keeps hz.1 hf.frame.kept, src, hz.2.1, snw,
      NativeRustcVm.Apart.mono_right (result_apart_frame hpre) ?_ ?_⟩ <;> rw [hsrc]
    · omega
    · have hsize : 32 + rowsBytes ≤ frameBytes := by native_decide
      omega
  change Eventually (step1 Host.exe) (Fin a s Q m0) ⟨st1.data, st1.pc⟩
  rw [hpc1.1]
  refine Eventually.bind (hmc st1.data hmcPre) fun st2 ⟨hret2, hpost⟩ ↦ ?_
  obtain ⟨-, hcp, hs2, hsv⟩ := hpost
  have hcopy : NativeRustcVm.BytesAt st2.data.dmem (result m0)
      (NativeRustcArm.bytesOf st.data.dmem (off (fb m0) 32) rowsBytes) := by
    change NativeRustcVm.BytesAt _ st1.data.regs.X0.toBitVec
      (NativeRustcArm.bytesOf st1.data.dmem st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat) at hcp
    rwa [dx, sx, nx, hd1] at hcp
  have hs' : SameOutside st.data.dmem st2.data.dmem (InRange (result m0) rowsBytes) := by
    change SameOutside st1.data.dmem st2.data.dmem (InRange st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat) at hs2
    rwa [dx, nx, hd1] at hs2
  have hkept : Kept st.data.dmem st2.data.dmem := hd1 ▸ hsv.2.2
  have hf1 : Frame m0 frameBytes slots st1.data := Frame.of_block hf.frame hwf hm1 (by native_decide) slots_le
  have hf2 := hf1.call hsv (hd1.symm ▸ hs') (fun _ ↦ result_not_frame hpre) (frame_no_wrap hpre) slots_le
  have hA := hts.footprint.2.1.2
  have hT := hts.footprint.1.2
  have hM := (pre_merkle hpre).2.1
  have hOM : Apart (result m0) rowsBytes (merkle m0) merkleBytes := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hpos : NativeRustcVm.Layout.Same st.data.dmem st2.data.dmem (merkle m0) (8 * queryCap) :=
    NativeRustcVm.Layout.Same.of_sameOutside hs' fun _ hi hq ↦
      NativeRustcVm.Apart.not_inRange_add hOM.symm hM hz.2.1 (hi.trans_le (by decide : 8 * queryCap ≤ merkleBytes)) hq
  have hout2 : RowsAt st2.data.dmem (result m0) a (merkle m0) rows :=
    Whir.Levels.rowsAt_move hrows (fun i hi _ hw ↦ Whir.Levels.copy_bytes hcopy hw (by
      rw [NativeRustcVm.length_wordBytes]; unfold rowsBytes; omega))
      (NativeRustcVm.Layout.Same.of_sameOutside hs' fun _ hi hq ↦
        NativeRustcVm.Apart.not_inRange_add hz.2.2.2.1.symm hA hz.2.1 hi hq) hpos
  have ht2 := hts.frame hkept (fun _ hq ↦
    ⟨not_inRange_of_apart hz.2.2.1 hz.2.1 hT hq, not_inRange_of_apart hz.2.2.2.1 hz.2.1 hA hq⟩) hs'
  have hsFin : SameOutside m0.dmem st2.data.dmem (Out m0) :=
    fun q hq ↦ (hs' q (hq ∘ Or.inl)).trans (hf.same q (hq ∘ Work.out))
  have hpc2 := hret2.trans (hpc1.2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b35_next])))
  let env := Env.ofMachine st2.data []
  have hm2 : Match env regsS st2.data := match_ofMachine trivial rfl trivial trivial trivial trivial
  have hwf2 : env.WF := Env.wf_of trivial .nil
  refine exec_at (infix_of b36_in_code (by simp [b36]) hp) run_b36 hwf2 hpc2 hm2 fun st3 hm3 hpc3 ↦ ?_
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 rfl
  have hf3 := hf2.call (hm2.saved hm3 hwf2 rfl (by native_decide))
    (R := fun _ ↦ False) (by rw [hd3]; exact fun _ _ ↦ rfl) (fun _ h ↦ False.elim h) (frame_no_wrap hpre) slots_le
  simp only [PcOk] at hpc3
  refine ret26 hp hpre (hpc3.trans (hp.label label_22_at)) hf3 (hd3.symm ▸ hsFin) ?_ ?_
  · rw [hr, hd3]; exact hout2
  · rw [hr, hd3]; intro _ _ he; cases he; exact ht2

end

end NativeRustcVmArm.Sumcheck.QueryOpenings
