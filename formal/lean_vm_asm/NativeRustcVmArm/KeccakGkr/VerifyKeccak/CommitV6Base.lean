module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers.Basis
public import NativeRustcVmArm.Code.Vm.BitLength.Names
public import NativeRustcVmArm.Code.Vm.TStateGrind.Names
public import NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import NativeRustcVmArm.Code.Vm.FirstClaim.Names
public import NativeRustcVmArm.Spec.Field
public import NativeRustcVmArm.Tables.Frame

public import NativeRustcVmArm.Transcript.Glue
public import NativeRustcVmArm.Bus.Frame

/-! Model and framing facts for the commitment prefix of `verify_keccak`. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVmArm.Sumcheck (Ctx At)
open NativeRustcVm.Transcript NativeRustcVm.Layout NativeVm.Model
open LeanVM.Protocol.Verifier (keccakSegmentBits keccakOutputWords keccakInputWords)
open NativeRustcVm (Region InAny EWsAt Apart NoWrap)
open NativeRustcVm.KeccakGkr (scratchBytes weightsBytes claimBytes)

@[expose] public section

abbrev owAddr (m0 : MachineData) := off (scA m0) 142336

def CommitRun (s : TState) (inst values : Array EW) (m0 : MachineData) (sj : TState)
    (first : KeccakClaimW) (inputWeights : Array EW) (inputValue committed : EW) : Prop :=
  (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
    (layersFrom inst.size 0 first >>= fun claim =>
      keccakOpen inst.size inst first claim committed (inputWeights, inputValue)).run sj

structure AfterDots (a : Region) (s : TState) (inst values : Array EW) (m0 m : MachineData)
    (sj : TState) (outputWeights inputWeights : Array EW) (outValue inputValue : EW) : Prop where
  body : Body m0 m
  x19 : m.regs.X19 = m0.regs.X6
  x20 : m.regs.X20 = m0.regs.X3
  x21 : m.regs.X21 = m0.regs.X2
  x22 : m.regs.X22 = m0.regs.X0
  x23 : m.regs.X23 = m0.regs.X7
  x27 : m.regs.X27 = 142336
  x0 : m.regs.X0 = inputValue.c0
  x1 : m.regs.X1 = inputValue.c1
  x29 : m.regs.X29 = outValue.c0
  x28 : m.regs.X28 = outValue.c1
  ts : TStateAt m.dmem (tA m0) a sj
  outputsAt : EWsAt m.dmem (owAddr m0) outputWeights.toList
  outputSize : outputWeights.size = keccakOutputWords
  inputsAt : EWsAt m.dmem (iwAddr m0) inputWeights.toList
  inputSize : inputWeights.size = keccakInputWords
  run : (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
    (verifyKeccak inst.size inst (keccakOutputWeights outputWeights, outValue)
      (inputWeights, inputValue)).run sj

structure CommitRegs (m0 m : MachineData) (output input : EW) : Prop where
  x19 : m.regs.X19 = m0.regs.X6
  x20 : m.regs.X20 = m0.regs.X3
  x21 : m.regs.X21 = m0.regs.X2
  x22 : m.regs.X22 = m0.regs.X0
  x23 : m.regs.X23 = m0.regs.X7
  x24 : m.regs.X24 = input.c0
  x25 : m.regs.X25 = input.c1
  x27 : m.regs.X27 = 142336
  x28 : m.regs.X28 = output.c1
  x29 : m.regs.X29 = output.c0

def commitRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X27, .X28, .X29]

structure CommitRows (m0 m : MachineData) (ow iw : Array EW) : Prop where
  outputsAt : EWsAt m.dmem (owAddr m0) ow.toList
  outputSize : ow.size = keccakOutputWords
  inputsAt : EWsAt m.dmem (iwAddr m0) iw.toList
  inputSize : iw.size = keccakInputWords

end

public section

variable [Labels] {m0 m m' : MachineData} {a : Region} {s : TState} {inst values : Array EW}

omit [Labels] in
theorem commit_regs_callee : ∀ r ∈ commitRegs, calleeSaved r = true := by decide

omit [Labels] in
theorem CommitRegs.mono {output input : EW} (h : CommitRegs m0 m output input)
    (hk : ∀ r ∈ commitRegs, m'.regs.getXReg r = m.regs.getXReg r) : CommitRegs m0 m' output input := by
  exact ⟨(hk .X19 (by simp [commitRegs])).trans h.x19, (hk .X20 (by simp [commitRegs])).trans h.x20,
    (hk .X21 (by simp [commitRegs])).trans h.x21, (hk .X22 (by simp [commitRegs])).trans h.x22,
    (hk .X23 (by simp [commitRegs])).trans h.x23, (hk .X24 (by simp [commitRegs])).trans h.x24,
    (hk .X25 (by simp [commitRegs])).trans h.x25, (hk .X27 (by simp [commitRegs])).trans h.x27,
    (hk .X28 (by simp [commitRegs])).trans h.x28, (hk .X29 (by simp [commitRegs])).trans h.x29⟩

theorem commit_kept {env : Env} {S S' : SState} (hm : Match env S m) (hm' : Match env S' m')
    (h : commitRegs.all (fun r ↦ S.reg r == some (.reg r) && S'.reg r == some (.reg r)) = true) :
    ∀ r ∈ commitRegs, m'.regs.getXReg r = m.regs.getXReg r := by
  intro r hr
  have hr' := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hr'
  obtain ⟨hl, hr⟩ := hr'
  exact Match.reg_eq hm hm' hl hr

theorem commit_ctx (h : VerifyKeccakPre a s inst values m0) :
    Ctx m0 (tA m0) a verifyKeccakStack 2576 := by
  have ha := mainAreas h
  have ht : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hap : a ∈ inputs a inst values m0 := by simp [inputs]
  have hrc : rcRegion ∈ inputs a inst values m0 := by simp [inputs]
  obtain ⟨hs, hc, _, _, _, _, ht0, _⟩ := h
  exact ⟨hs, hc, ⟨Areas.apart_stack ha ht, (Areas.stack_rs ha hap).symm,
    Areas.apart_rs ha ht hrc⟩, ht0.footprint, frame_le, by decide⟩

theorem commit_at (h : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) : At m0 2576 m :=
  ⟨hb.sp, hb.kept, fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
    exact body_read h.1 (mainAreas h) hb (r := rcRegion) (by simp [inputs]) i hi⟩

omit [Labels] in
theorem commit_tout (m0 : MachineData) {q : BitVec 64} (h : InRange (tA m0) tstateBytes q) :
    InAny (outputs m0) q := ⟨⟨tA m0, tstateBytes⟩, by simp [outputs], h⟩

theorem commit_ptr {S : SState} (hm : Match (bodyEnv m0 m) S m') {r : XReg} {o : Nat}
    (hr : S.reg r = some (.ptr 0 (o : Int))) : (m'.regs.getXReg r).toBitVec = loc m0 o := by
  rw [hm.regs r _ hr]
  change base m0 2576 + BitVec.ofInt 64 (o : Int) = base m0 2576 + BitVec.ofNat 64 o
  rw [BitVec.ofInt_natCast]

theorem block_same {S : SState}
    (hwf : (bodyEnv m0 m).WF) (hm : Match (bodyEnv m0 m) S m')
    (hw : S.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 2576)) = true) :
    SameOutside m.dmem m'.dmem (InRange (base m0 2576) 2576) :=
  NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun _ hq ↦
    Written.inRange_le (r := 0) (sz := 2584) rfl (hwf.noWrap 0 _ _ rfl) (by decide)
      (fun w hw' ↦ by
        have h := List.all_eq_true.mp hw w hw'
        simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h) hq

theorem scratch_row_keep (h : VerifyKeccakPre a s inst values m0) {o : Nat} {xs : Array EW}
    (hle : o + 16 * xs.size ≤ scratchBytes) (hx : EWsAt m.dmem (off (scA m0) o) xs.toList)
    {R : BitVec 64 → Prop} (hm : SameOutside m.dmem m'.dmem R)
    (hR : ∀ q, R q → InRange (stackBelow m0 verifyKeccakStack) verifyKeccakStack q ∨
      InRange (tA m0) tstateBytes q) : EWsAt m'.dmem (off (scA m0) o) xs.toList := by
  have ha := mainAreas h
  have hw : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have ht : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hn := (Areas.ok ha (.inl hw)).2
  refine NativeRustcVm.BytesAt.of_sameOutside hx hm fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList] at hi
  have hp : InRange (scA m0) scratchBytes (off (scA m0) o + BitVec.ofNat 64 i) := by
    change InRange _ _ (scA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [NativeRustcVm.addr_add_add]
    exact NativeRustcVm.inRange_add (by omega) (by decide)
  rcases hR _ hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange (Areas.apart_stack ha hw) hn (noWrap_stackBelow h.1) hp hq
  · exact NativeRustcVm.Apart.not_inRange (Areas.apart_ws ha (i := 1) (j := 0)
      (by simp [outputs]) (by simp [outputs]) (by decide)) hn (Areas.ok ha (.inl ht)).2 hp hq

theorem CommitRows.keep (h : VerifyKeccakPre a s inst values m0) {ow iw : Array EW}
    (rows : CommitRows m0 m ow iw) {R : BitVec 64 → Prop} (hm : SameOutside m.dmem m'.dmem R)
    (hR : ∀ q, R q → InRange (stackBelow m0 verifyKeccakStack) verifyKeccakStack q ∨
      InRange (tA m0) tstateBytes q) : CommitRows m0 m' ow iw :=
  ⟨scratch_row_keep h (by rw [rows.outputSize]; decide) rows.outputsAt hm hR, rows.outputSize,
    scratch_row_keep h (by rw [rows.inputSize]; decide) rows.inputsAt hm hR, rows.inputSize⟩

theorem CommitRows.frame (h : VerifyKeccakPre a s inst values m0) {ow iw : Array EW}
    (rows : CommitRows m0 m ow iw) (hm : SameOutside m.dmem m'.dmem (InRange (base m0 2576) 2576)) :
    CommitRows m0 m' ow iw :=
  rows.keep h hm fun _ hq ↦ .inl ((commit_ctx h).inRange_frame hq)

theorem commit_local_or_ts (h : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    {N o n : Nat} (hN : 2576 + N ≤ verifyKeccakStack) (hon : o + n ≤ 2576) {q : BitVec 64}
    (hq : InRange (stackBelow m N) N q ∨ (InRange (loc m0 o) n q ∨ InRange (tA m0) tstateBytes q)) :
    InRange (stackBelow m0 verifyKeccakStack) verifyKeccakStack q ∨ InRange (tA m0) tstateBytes q := by
  have c := commit_ctx h
  rcases hq with hq | hq | hq
  · exact .inl (c.inRange_stack (commit_at h hb) hN hq)
  · exact .inl (c.inRange_frame (NativeRustcVm.InRange.of_sub hq c.noWrap_fr hon))
  · exact .inr hq

omit [Labels] in
theorem commit_model {output inputs : Array EW × EW} {sj sj' : TState} {seg : Array EW}
    (hseg : (sampleChallenges keccakSegmentBits).run sj = some (seg, sj')) :
    (verifyKeccak inst.size inst output inputs).run sj =
      (readScalar >>= fun c =>
        let first := keccakFirstClaim inst seg output c
        layersFrom inst.size 0 first >>= fun claim => keccakOpen inst.size inst first claim c inputs).run sj' := by
  have hz : grindingBits keccakSegmentBits = 0 := by decide
  unfold verifyKeccak
  rw [hz, run_bind_some (NativeRustcVmArm.Bus.Gkr.grind_zero_run sj), run_bind_some hseg]
  simp only [keccakLayers_eq]

omit [Labels] in
theorem commit_point_size {seg : Array EW} (hs : seg.size = keccakSegmentBits)
    (output : Array EW × EW) (c : EW) :
    (keccakFirstClaim inst seg output c).point.size = inst.size - 4 + 1 := by
  have hb : keccakSegmentBits = 1 := by decide
  simp [keccakFirstClaim, Array.size_extract, hs, hb]

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
