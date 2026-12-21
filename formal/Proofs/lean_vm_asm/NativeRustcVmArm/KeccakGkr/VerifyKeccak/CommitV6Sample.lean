module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.BatchDots

/-! Sample the segment coordinate into its local extension word. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm (Region EWsAt EWAt InAny)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.KeccakGkr (wordEqOff)
open LeanVM.Protocol.Verifier (keccakSegmentBits)

@[expose] public section

abbrev afterSample (inst seg ow iw : Array EW) (output input : EW) : VM (Array EW × Array EW) := do
  let committed ← readScalar
  let first := keccakFirstClaim inst seg (keccakOutputWeights ow, output) committed
  let claim ← layersFrom inst.size 0 first
  keccakOpen inst.size inst first claim committed (iw, input)

structure AfterSegment (a : Region) (s : TState) (inst values : Array EW) (m0 m : MachineData)
    (sj : TState) (ow iw segment : Array EW) (output input : EW) : Prop where
  body : Body m0 m
  regs : BatchRegs m0 m
  x26 : m.regs.X26.toNat = wordEqOff
  ts : TStateAt m.dmem (tA m0) a sj
  rows : CommitRows m0 m ow iw
  outAt : EWAt m.dmem (loc m0 176) output
  inputAt : EWAt m.dmem (loc m0 200) input
  segmentAt : EWsAt m.dmem (loc m0 224) segment.toList
  segmentSize : segment.size = keccakSegmentBits
  run : (verifyKeccakWords m0.regs.X1.toNat inst values).run s = (afterSample inst segment ow iw output input).run sj

end

private theorem segment_model {inst seg ow iw : Array EW} {output input : EW} {s s' : TState}
    (hseg : (sampleChallenges keccakSegmentBits).run s = some (seg, s')) :
    (verifyKeccak inst.size inst (keccakOutputWeights ow, output) (iw, input)).run s =
      (afterSample inst seg ow iw output input).run s' := by
  unfold verifyKeccak
  rw [run_bind_some hseg]
  simp only [keccakLayers_eq]

/-- The guarded call samples one cubic value at SP+224. -/
public theorem runSegment [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState}
    {inst values ow iw : Array EW} {output input : EW}
    (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hsc : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hd : AfterDots a s inst values m0 m sj ow iw output input) {R : MachineState → Prop}
    (cont : ∀ z seg s', AfterSegment a s inst values m0 z s' ow iw seg output input →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b10Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  have hwf := body_wf hpre.1 hd.body
  have hm := body_match hpre.1 hd.body
  refine exec_then (b9_in_code.trans hp.1 (by simp [b9])) e9 hwf hm fun st hm' hpc ↦ ?_
  have hf := body_step hpre.1 hd.body hwf hm' rfl (by decide) (by decide)
  have hr := batch_kept hd.regs hm hm' (by decide)
  have hs₁ := block_localSame hpre.1 hm' hwf (o := 224) (n := 24) (by decide) (by decide +kernel)
  have hN : 3792 + sampleChallengesStack ≤ verifyKeccakStack := by decide
  have h26 : st.data.regs.getXReg .X26 = m.regs.getXReg .X26 := UInt64.toBitVec_inj.mp (hm'.regs .X26 _ rfl)
  have ht := frame_keeps_t hpre hd.ts (hm'.kept hwf) hs₁
    (fun _ q => NativeRustcVm.InRange.of_sub q (base_noWrap (frame_le.trans hpre.1.2.1)) (by decide : 224 + 24 ≤ 3792))
  have h0 : st.data.regs.X0.toBitVec = tA m0 :=
    (hm'.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec hd.regs.x20)
  simp only [PcOk, Nat.add_assoc, b9_next] at hpc
  refine sampleLocal hpre hsc hf hr ht (o := 224) (n := 1) (by decide) h0 (framePtr hm' (r := .X1) rfl)
    (congrArg BitVec.toNat (hm'.regs .X2 _ rfl)) hpc fun z seg s' hz regs hrun hsz hseg hts hsv hs₂ ↦ ?_
  have he : ∀ q, InRange (loc m0 224) 24 q ∨ InRange (tA m0) tstateBytes q ∨
      InRange (stackBelow st.data sampleChallengesStack) sampleChallengesStack q →
      InRange (loc m0 224) 24 q ∨ InRange (stackBelow st.data sampleChallengesStack) sampleChallengesStack q ∨
        InAny (outputs m0) q := by
    rintro q (h | h | h)
    · exact .inl h
    · exact .inr (.inr ⟨⟨tA m0, tstateBytes⟩, by simp [outputs], h⟩)
    · exact .inr (.inl h)
  have rows₁ := hd.rows.keep hpre hs₁ (fun _ h => .inl (local_in hpre.1 (by decide : 224 + 24 ≤ 3792) h))
  have rows₂ := rows₁.keep hpre hs₂ (fun _ h => h.elim
    (fun h => .inl (local_in hpre.1 (by decide : 224 + 24 ≤ 3792) h))
    (fun h => h.elim Or.inr (fun h => .inl (callee_in hpre.1 hf hN h))))
  have out₁ := local_ew_keep hpre hd.body (by decide : 176 + 24 ≤ 3792) (by decide : 224 + 24 ≤ 3792)
    (N := sampleChallengesStack) hN (.inl (by decide)) hd.outAt hs₁ (fun _ h => Or.inl h)
  have inp₁ := local_ew_keep hpre hd.body (by decide : 200 + 24 ≤ 3792) (by decide : 224 + 24 ≤ 3792)
    (N := sampleChallengesStack) hN (.inl (by decide)) hd.inputAt hs₁ (fun _ h => Or.inl h)
  have out₂ := local_ew_keep hpre hf (by decide : 176 + 24 ≤ 3792) (by decide : 224 + 24 ≤ 3792)
    hN (.inl (by decide)) out₁ hs₂ he
  have inp₂ := local_ew_keep hpre hf (by decide : 200 + 24 ≤ 3792) (by decide : 224 + 24 ≤ 3792)
    hN (.inl (by decide)) inp₁ hs₂ he
  have hr26 := (congrArg UInt64.toNat ((hsv.1 .X26 rfl).trans h26)).trans hd.x26
  refine cont z seg s' ⟨hz, regs, hr26, hts, rows₂, out₂, inp₂, hseg, hsz, hd.run.trans ?_⟩
  exact segment_model hrun

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
