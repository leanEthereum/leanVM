module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Check.Calls

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region EWsAt)
open NativeRustcVm.KeccakGkr (claimBytes outBytes slicesOff rowsBytes)

@[expose] public section

abbrev stepPoint (x : OpenData) (inst : Array EW) := x.pt.extract 0 inst.size
abbrev claimPack (claim : KeccakClaimW) (inst : Array EW) := claim.point.extract 0 (inst.size - 4)
abbrev stepPack (x : OpenData) (inst : Array EW) := (stepPoint x inst).extract 4 (stepPoint x inst).size
abbrev stepInst (x : OpenData) (inst : Array EW) := (stepPoint x inst).extract 0 4
abbrev eqPack (x : OpenData) (inst : Array EW) (claim : KeccakClaimW) := eqEval (claimPack claim inst) (stepPack x inst)
abbrev mleInst (x : OpenData) (inst : Array EW) (claim : KeccakClaimW) := multilinearEval claim.mu (stepInst x inst)

structure CheckPieces (m0 d : MachineData) (x : OpenData) (inst : Array EW) (first claim : KeccakClaimW)
    (iw : Array EW) : Prop where
  instAt : CheckArray m0 d (reg m0 .rsi) (BitVec.ofNat 64 inst.size) inst
  instPoint : CheckArray m0 d (off (oA m0) 8) (BitVec.ofNat 64 inst.size) (stepPoint x inst)
  pointLow : CheckArray m0 d (off (oA m0) 8) 4#64 (stepInst x inst)
  pointHigh : CheckArray m0 d (off (oA m0) 72) (BitVec.ofNat 64 (inst.size - 4)) (stepPack x inst)
  claimHigh : CheckArray m0 d (off (reg m0 .r8) 288) (BitVec.ofNat 64 (inst.size - 4)) (claimPack claim inst)
  mu : CheckArray m0 d (off (reg m0 .r8) 24) claim.mu.size.toUInt64.toBitVec claim.mu
  muWord : NativeRustcVm.WordAt d.dmem (off (reg m0 .r8) 16) claim.mu.size.toUInt64
  muSize : claim.mu.size ≤ 16
  rowI : CheckArray m0 d (inputsA m0) 64#64 (x.inputsRow inst claim)
  rowC : CheckArray m0 d (committedA m0) 64#64 (x.windowed inst first iw)
  slices : CheckArray m0 d (off (oA m0) 584) 64#64 x.sl

end

public section

variable [Host] {m0 d : MachineData} {a : Region} {s : TState} {inst iw : Array EW}
  {first claim : KeccakClaimW} {x : OpenData} {k : Nat}

theorem check_pieces (h : PreOk a s inst first claim iw m0) (hI : CheckInput a inst first claim iw x m0 d) :
    CheckPieces m0 d x inst first claim iw := by
  have hR := hI.ready
  have hmin := h.instMin
  have hmax := h.instMax
  have hpt : inst.size ≤ x.pt.size := by rw [hR.ptSize]; omega
  have hsz : (stepPoint x inst).size = inst.size := by simp [stepPoint, Array.size_extract, hpt]
  have hrow : (⟨inputsA m0, NativeRustcVm.KeccakGkr.rowsBytes⟩ : Region) ∈ openWrites m0 :=
    .tail _ (.tail _ (.tail _ (.head _)))
  obtain ⟨_, ⟨hmn, hmw, hma⟩, ⟨_, _, hpa⟩⟩ := check_claim h hR.body
  have hm : claim.mu.size ≤ 16 := by simpa [NativeRustcVm.KeccakGkr.muCap] using hmn
  have hmn' : claim.mu.size.toUInt64.toBitVec = BitVec.ofNat 64 claim.mu.size := rfl
  have hmw' : NativeRustcVm.WordAt d.dmem (off (reg m0 .r8) 16) claim.mu.size.toUInt64 := by
    change NativeRustcVm.WordAt _ (off (reg m0 .r8) 16) claim.mu.toList.length.toUInt64 at hmw
    simpa only [Array.length_toList] using hmw
  have hl : stepInst x inst = x.pt.extract 0 4 := by
    simp only [stepInst, stepPoint, Array.extract_extract, Nat.zero_add, min_eq_left hmin]
  have hh : stepPack x inst = x.pt.extract 4 inst.size := by
    simp only [stepPack, stepPoint, Array.extract_extract, Nat.zero_add, hsz, min_self]
  have his : (x.inputsRow inst claim).size = 64 := NativeVm.Math.Keccak.slotRow_size ..
  have hcs : (x.windowed inst first iw).size = 64 := by
    rw [OpenData.windowed, NativeRustcVm.KeccakGkr.addInputWindows_size]
    exact NativeVm.Math.Keccak.slotRow_size ..
  refine ⟨check_inst h hR.body, check_out_slice h hR (l := 0) (r := inst.size) (Nat.zero_le _) hpt,
    ?_, ?_, ?_, ?_, hmw', hm, ?_, ?_, ?_⟩
  · rw [hl]
    exact check_out_slice h hR (l := 0) (r := 4) (by decide) (hmin.trans hpt)
  · rw [hh]
    exact check_out_slice h hR (l := 4) (r := inst.size) hmin hpt
  · have hcap : inst.size - 4 ≤ claim.point.size := by rw [h.claimSize]; omega
    change EWsAt _ (off (off (reg m0 .r8) 280) 8) _ at hpa
    rw [off_off] at hpa
    refine ⟨check_region h.areas (.inr check_claim_region) (p := 288) (n := inst.size - 4)
      (by change 288 + 16 * _ ≤ 768; omega)
      (by omega), check_take _ hpa, ?_⟩
    rw [toNat_ofNat_lt (by omega), claimPack, Array.size_extract, Nat.min_eq_left hcap, Nat.sub_zero]
  · rw [hmn']
    change EWsAt _ (off (off (reg m0 .r8) 16) 8) _ at hma
    rw [off_off] at hma
    exact ⟨check_region h.areas (.inr check_claim_region) (p := 24) (n := claim.mu.size)
      (by change 24 + 16 * _ ≤ 768; omega)
      (by omega), hma, toNat_ofNat_lt (by omega)⟩
  · refine ⟨?_, hR.inputs, his.symm⟩
    simpa only [off_zero] using check_region h.areas (.inl hrow) (p := 0) (n := 64) (by decide) (by decide)
  · refine ⟨?_, hI.committed, hcs.symm⟩
    have he := check_region h.areas (.inl hrow) (p := 1024) (n := 64) (by decide) (by decide)
    simpa only [off_off] using he
  · exact ⟨check_region h.areas (.inl check_output_region) (p := 584) (n := 64) (by decide) (by decide),
      hR.out.2.2, hR.out.2.1.symm⟩

private theorem claimEnv_wf {ret : BitVec 64} (h : PreOk a s inst first claim iw m0) (hb : Body m0 d) :
    (checkEnv m0 d [(reg m0 .r8, 768)] ret).WF := by
  have ha := Areas.stack_read h.areas check_claim_region
  have ho := Areas.ok h.areas (List.mem_append_right _ check_claim_region)
  have hst := h.stack
  have h256 := hst.1
  have hF : F ≤ N := by decide
  have hs : NativeRustcVm.Apart (fbA m0) (F + 8) (reg m0 .r8) 768 := by
    change (stackBelow m0 N).toNat + (N + 8) ≤ (reg m0 .r8).toNat ∨
      (reg m0 .r8).toNat + 768 ≤ (stackBelow m0 N).toNat at ha
    change (stackBelow m0 F).toNat + (F + 8) ≤ (reg m0 .r8).toNat ∨
      (reg m0 .r8).toNat + 768 ≤ (stackBelow m0 F).toNat
    rw [stackBelow_toNat h256] at ha
    rw [stackBelow_toNat (hF.trans h256)]
    omega
  refine frame_wf ⟨Mapped.keeps (frame_mapped hst hF) hb.fr.kept, frame_noWrap hst hF⟩ ?_ ?_
  · intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact ⟨Mapped.keeps ho.1 hb.fr.kept, ho.2⟩
  · exact List.pairwise_cons.mpr ⟨fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hs,
      List.pairwise_singleton _ _⟩

private theorem claimEnv_match {ret : BitVec 64} (hb : Body m0 d)
    (hp : frameWord m0 d 96 (reg m0 .r8)) : Match (checkEnv m0 d [(reg m0 .r8, 768)] ret) claimS d := by
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
  show (checkEnv m0 d [(reg m0 .r8, 768)] ret).load 0 104 8 = reg m0 .r8 + BitVec.ofInt 64 0
  rw [check_load hp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The guarded `mu` slice and the opening's first four point coordinates feed the MLE. -/
theorem check_mle_step (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hmle : Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + b36Offset))
    (hI : CheckInput a inst first claim iw x m0 st.data) (args : CheckPieces m0 st.data x inst first claim iw)
    (cont : ∀ st', st'.pc = Host.addrOf (k + b37Offset) → Body m0 st'.data →
      CheckKeep m0 8 st.data st'.data → ewRet st'.data = mleInst x inst claim →
      reg st'.data .rbx = off (oA m0) 8 →
      (∀ r ∈ [.rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hmid, hw, hdi, hsi, hdx, hcx, h8, hbx, hkr⟩ := check_ok36
  let rest : List (BitVec 64 × Nat) := [(reg m0 .r8, 768)]
  have hsize := args.muSize
  have hnat : claim.mu.size.toUInt64.toBitVec.toNat = claim.mu.size := by
    change (BitVec.ofNat 64 claim.mu.size).toNat = claim.mu.size
    exact toNat_ofNat_lt (by omega)
  have hle : F + mleStack ≤ N := by decide
  let ret := (Host.addrOf (k + b36Offset + b36.length)).toBitVec
  let e := checkEnv m0 st.data rest ret
  have hload : e.load 1 16 8 = claim.mu.size.toUInt64.toBitVec :=
    load_ofMachine (r := 1) (n := 768) (b := reg m0 .r8) rfl args.muWord
  have hcond : muLt.eval e = true := by
    simp only [muLt, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hload]
    change BitVec.ult claim.mu.size.toUInt64.toBitVec 17#64 = true
    rw [BitVec.ult, decide_eq_true_eq, hnat, show (17#64).toNat = 17 from rfl]
    omega
  refine check_call h.stack hI.ready.body hle (infix_of b36_in_code (by simp [b36]) hp) hpc
    check_exit36 hmid (by decide) hw (claimEnv_wf h hI.ready.body)
    (claimEnv_match hI.ready.body hI.ready.claimPtr) (check_mle_spec hmle claim.mu (stepInst x inst))
    ?_ (fun _ _ hq ↦ hq.2) ?_
  · intro mc hm hb hk
    have di : reg mc .rdi = claim.mu.size.toUInt64.toBitVec := by
      rw [show reg mc .rdi = _ from hm.regs _ _ hdi]
      change (if muLt.eval e then e.load 1 16 8 else 0#64) = _
      rw [ite_eq_left hcond, hload]
    have si : reg mc .rsi = off (reg m0 .r8) 24 := by
      rw [show reg mc .rsi = _ from hm.regs _ _ hsi]
      change (Sym.ite muLt (.bin .add .W64 (.lit 24) (.load 0 104 8)) (.lit 8)).eval e = _
      simp only [Sym.eval, hcond, ite_true, BinOp.apply, low_W64, ext_W64]
      have hcp : e.load 0 104 8 = reg m0 .r8 := check_load hI.ready.claimPtr
      rw [hcp]
      exact BitVec.add_comm _ _
    have dx : reg mc .rdx = claim.mu.size.toUInt64.toBitVec := by
      rw [show reg mc .rdx = _ from hm.regs _ _ hdx]
      change (if muLt.eval e then e.load 1 16 8 else 0#64) = _
      rw [ite_eq_left hcond, hload]
    have cx : reg mc .rcx = off (oA m0) 8 := (hm.regs _ _ hcx).trans (check_load hI.ready.ptPtr)
    have r8 : reg mc .r8 = 4#64 := hm.regs _ _ h8
    refine ⟨⟨hb.callStack h.stack hle, di.trans dx.symm, by rw [r8]; decide, ?_, ?_⟩, ?_, ?_⟩
    · rw [si, dx]; exact check_sliceOk h.stack hb hle args.mu.ok
    · rw [cx, r8]; exact check_sliceOk h.stack hb hle args.pointLow.ok
    · rw [si, dx]; exact (args.mu.keep h.stack hk).slice
    · rw [cx, r8]; exact (args.pointLow.keep h.stack hk).slice
  · intro mc st' hpc' hb' hm hk _ hsv hq
    refine cont st' (by rwa [Nat.add_assoc, b36_next] at hpc') hb' hk hq.1
      ((hsv.1 .rbx rfl).trans ((hm.regs _ _ hbx).trans (check_load hI.ready.ptPtr))) ?_
    intro r hr
    have hcs : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hsv.1 r hcs).trans (check_saved hm hkr hr)

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
