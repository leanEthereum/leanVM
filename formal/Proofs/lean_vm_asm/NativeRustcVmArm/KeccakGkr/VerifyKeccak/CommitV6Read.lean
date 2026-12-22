module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Sample
public import NativeRustcVmArm.Field.EWMem

/-! Read the committed scalar and reject a short proof. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm.Transcript NativeVm.Model
open LeanVM.Protocol.Verifier (keccakSegmentBits)
open NativeRustcVm (Region InAny EWsAt EWAt)
open NativeRustcVm.KeccakGkr (wordWeightsOff)
open NativeRustcVmArm.Field (load_word)

@[expose] public section

structure AtCommitted (a : Region) (s : TState) (inst values : Array EW) (m0 m : MachineData)
    (sj : TState) (ow iw segment : Array EW) (output input committed : EW) : Prop where
  body : Body m0 m
  regs : BatchRegs m0 m
  x26 : m.regs.X26.toNat = wordWeightsOff
  rows : CommitRows m0 m ow iw
  segmentAt : EWsAt m.dmem (loc m0 80) segment.toList
  segmentSize : segment.size = keccakSegmentBits
  ts : TStateAt m.dmem (tA m0) a sj
  outAt : EWAt m.dmem (loc m0 32) output
  inputAt : EWAt m.dmem (loc m0 56) input
  scalar : EWAt m.dmem (loc m0 1256) committed
  run : CommitRun s inst values m0 sj (keccakFirstClaim inst segment (keccakOutputWeights ow, output) committed)
    iw input committed

end

private theorem read_flag [Labels] {m0 m : MachineData} {x : Option EW}
    (h : OptEWAt m.dmem (loc m0 1248) x) :
    SBool.eval (bodyEnv m0 m) (.cmp .eq .W64 (.load 0 1248 8) (.lit 0)) = x.isNone := by
  change CmpOp.eq.apply .W64 ((bodyEnv m0 m).load 0 1248 8) (BitVec.ofNat 64 0) = _
  cases x with
  | none => rw [load_word (env := bodyEnv m0 m) (r := 0) (o := 1248) h]; rfl
  | some _ => rw [load_word (env := bodyEnv m0 m) (r := 0) (o := 1248) h.1]; rfl

/-- Read the commitment through the `Option<EW>` slot at SP+1248. -/
public theorem runReadCommit [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState}
    {inst values ow iw segment : Array EW} {output input : EW}
    (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hread : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hseg : AfterSegment a s inst values m0 m sj ow iw segment output input)
    (cont : ∀ m' sj' committed, AtCommitted a s inst values m0 m' sj' ow iw segment output input committed →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf (k + b10Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  have ha := mainAreas hpre
  have hwf := body_wf hpre.1 hseg.body
  have hm := body_match hpre.1 hseg.body
  have hN : 3648 + readScalarStack ≤ verifyKeccakStack := by native_decide
  refine exec_then (b8_in_code.trans hp.1 (by simp [b8])) e8 hwf hm fun st hm' hpc ↦ ?_
  have hf := body_step hpre.1 hseg.body hwf hm' rfl rfl (by native_decide)
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf rfl
  have hr := batch_kept hseg.regs hm hm' (by native_decide)
  have h26 : st.data.regs.getXReg .X26 = m.regs.getXReg .X26 := UInt64.toBitVec_inj.mp (hm'.regs .X26 _ rfl)
  have h0 : st.data.regs.X0.toBitVec = loc m0 1248 := framePtr hm' (r := .X0) rfl
  have h1 : st.data.regs.X1.toBitVec = tA m0 :=
    (hm'.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hseg.regs.x20)
  simp only [PcOk, Nat.add_assoc, b8_next] at hpc
  refine hf.leafIn hpre.1.2.1 (N' := readScalarStack) (lo := 1248) (n := 32) hN (by native_decide) keep_cs
    (fun p hp ↦ ⟨slots_fit p hp, .inr ((by decide : 1248 + 32 ≤ 3568).trans (slots_lower p hp))⟩)
    (fun _ q ↦ body_outside hpre.1 ha q) (hread a sj) hpc ?_ ?_ ?_
  · unfold ReadScalarPre
    rw [h0, h1]
    exact ⟨body_stack hpre.1 hf hN, callRc hpre hf hN, (by rw [hd]; exact hseg.ts), callT hpre hf hN,
      local_out hpre hf (by native_decide) hN⟩
  · intro z ⟨_, _, hs, hsv⟩
    rw [h0, h1] at hs
    exact ⟨NativeRustcVm.SameOutside.mono hs fun _ hh ↦
      hh.elim (fun h => .inr (.inl h)) (fun h => h.elim
        (fun h => .inr (.inr ⟨⟨tA m0, tstateBytes⟩, by simp [outputs], h⟩)) Or.inl), hsv⟩
  · intro z hb ⟨hop, ht, hsame, hsv⟩ hcs
    rw [h0] at hop
    rw [h1] at ht
    rw [h0, h1] at hsame
    have he : ∀ q, InRange (loc m0 1248) 32 q ∨ InRange (tA m0) tstateBytes q ∨
        InRange (stackBelow st.data readScalarStack) readScalarStack q →
        InRange (loc m0 1248) 32 q ∨ InRange (stackBelow st.data readScalarStack) readScalarStack q ∨
          InAny (outputs m0) q := by
      rintro q (h | h | h)
      · exact .inl h
      · exact .inr (.inr ⟨⟨tA m0, tstateBytes⟩, by simp [outputs], h⟩)
      · exact .inr (.inl h)
    have hl : (segment.toList.flatMap NativeRustcVm.ewBytes).length = 24 := by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hseg.segmentSize]; native_decide
    have hseg' := local_bytes_keep hpre hf (by rw [hl]; decide : 80 + (segment.toList.flatMap NativeRustcVm.ewBytes).length ≤ 3648)
      (by decide : 1248 + 32 ≤ 3648) hN (.inl (by rw [hl]; native_decide))
      (by rw [hd]; exact hseg.segmentAt) hsame he
    have hout := local_ew_keep hpre hf (by decide : 32 + 24 ≤ 3648) (by decide : 1248 + 32 ≤ 3648) hN
      (.inl (by native_decide)) (by rw [hd]; exact hseg.outAt) hsame he
    have hinp := local_ew_keep hpre hf (by decide : 56 + 24 ≤ 3648) (by decide : 1248 + 32 ≤ 3648) hN
      (.inl (by native_decide)) (by rw [hd]; exact hseg.inputAt) hsame he
    have hrows : CommitRows m0 z ow iw :=
      hseg.rows.keep hpre (R := fun q => InRange (loc m0 1248) 32 q ∨
        InRange (tA m0) tstateBytes q ∨ InRange (stackBelow st.data readScalarStack) readScalarStack q)
        (by rw [← hd]; exact hsame) (fun _ h => h.elim
        (fun h => .inl (local_in hpre.1 (by decide : 1248 + 32 ≤ 3648) h))
        (fun h => h.elim Or.inr (fun h => .inl (callee_in hpre.1 hf hN h))))
    have hregs := hr.kept hcs
    have hwfz := body_wf hpre.1 hb
    have hmz := body_match hpre.1 hb
    refine exec_then (b9_in_code.trans hp.1 (by simp [b9])) e9 hwfz hmz fun br hmb hpcb ↦ ?_
    have hbody := body_step hpre.1 hb hwfz hmb rfl rfl (by native_decide)
    have hdb : br.data.dmem = z.dmem := hmb.dmem_eq hwfz rfl
    have hrg := batch_kept hregs hmz hmb (by native_decide)
    have h26b : br.data.regs.getXReg .X26 = z.regs.getXReg .X26 := UInt64.toBitVec_inj.mp (hmb.regs .X26 _ rfl)
    have h26' := (congrArg UInt64.toNat ((h26b.trans (hsv.1 .X26 rfl)).trans h26)).trans hseg.x26
    have hc := read_flag hop
    cases hr : readScalar.run sj with
    | none =>
      have hn := hseg.run.trans (run_bind_none hr)
      rw [hr] at hc
      simp only [Option.map_none, Option.isNone_none, PcOk, hc, ite_true] at hpcb
      obtain ⟨d, pc⟩ := br
      have he : pc = Host.addrOf (k + b42Offset) := hpcb.trans (hp.label label_19_at)
      subst pc
      exact runFail hp hpre hbody hn
    | some res =>
      obtain ⟨val, sk⟩ := res
      have hrn := hseg.run.trans (run_bind_some hr)
      have hts' := ht val sk hr
      rw [hr] at hc hop
      simp only [Option.map_some, Option.isNone_some, PcOk, hc, Bool.false_eq_true, ite_false,
        Nat.add_assoc, b9_next] at hpcb
      obtain ⟨d, pc⟩ := br
      have he : pc = Host.addrOf (k + b10Offset) := hpcb
      subst pc
      refine cont d sk val ⟨hbody, hrg, h26', ?_, ?_, hseg.segmentSize, ?_, ?_, ?_, ?_, hrn⟩
      · exact ⟨by rw [hdb]; exact hrows.outputsAt, hrows.outputSize,
          by rw [hdb]; exact hrows.inputsAt, hrows.inputSize⟩
      · rw [hdb]; exact hseg'
      · rw [hdb]; exact hts'
      · rw [hdb]; exact hout
      · rw [hdb]; exact hinp
      · rw [hdb]
        have h := hop.2
        change EWAt z.dmem (base m0 3648 + BitVec.ofNat 64 1248 + BitVec.ofNat 64 8) val at h
        rw [NativeRustcVm.addr_add_add] at h
        exact h

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
