module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Base

/-! Read the committed scalar and stop at the `first_claim` call setup. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVmArm.Bus NativeRustcVmArm.Bus.Gkr
open NativeRustcVm.Transcript NativeRustcVm.Layout NativeVm.Model
open LeanVM.Protocol.Verifier (keccakSegmentBits)
open NativeRustcVm (Region InAny EWsAt)

@[expose] public section

structure AtCommitted (a : Region) (s : TState) (inst values : Array EW) (m0 m : MachineData)
    (sj : TState) (ow iw segment : Array EW) (output input committed : EW) : Prop where
  body : Body m0 m
  regs : CommitRegs m0 m output input
  rows : CommitRows m0 m ow iw
  segmentAt : EWsAt m.dmem (loc m0 152) segment.toList
  segmentSize : segment.size = keccakSegmentBits
  ts : TStateAt m.dmem (tA m0) a sj
  scalar : NativeRustcVm.EWAt m.dmem (loc m0 944) committed
  run : CommitRun s inst values m0 sj (keccakFirstClaim inst segment (keccakOutputWeights ow, output) committed)
    iw input committed

end

public section

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState} {inst values ow iw : Array EW}
  {output input : EW}

private theorem segment_keep (h : VerifyKeccakPre a s inst values m0) {m' : MachineData}
    (hb : Body m0 m) {seg : Array EW} (hz : seg.size = keccakSegmentBits)
    (hseg : EWsAt m.dmem (loc m0 152) seg.toList)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m readScalarStack) readScalarStack q ∨
      (InRange (loc m0 936) 24 q ∨ InRange (tA m0) tstateBytes q))) :
    EWsAt m'.dmem (loc m0 152) seg.toList := by
  have c := commit_ctx h
  have hlen : (seg.toList.flatMap NativeRustcVm.ewBytes).length = 16 := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hz]; decide
  have hk : NoWrap (loc m0 152) 16 := (loc_ok (o := 152) (n := 16) h.1 hb (by decide)).2
  refine NativeRustcVm.BytesAt.of_sameOutside hseg hs fun i hi ho ↦ ?_
  rw [hlen] at hi
  have hin := NativeRustcVm.inRange_add (a := loc m0 152) hi (by decide)
  rcases ho with ho | ho | ho
  · exact NativeRustcVm.Apart.not_inRange (stack_apart_loc h.1 hb (by decide) (by decide)).symm
      hk (noWrap_stackBelow (body_stack (n := readScalarStack) h.1 hb (by decide))) hin ho
  · have hap : Apart (loc m0 152) 16 (loc m0 936) 24 := by
      unfold Apart
      rw [loc_nat h.1 (by decide), loc_nat h.1 (by decide)]
      omega
    exact NativeRustcVm.Apart.not_inRange hap hk (loc_ok (o := 936) (n := 24) h.1 hb (by decide)).2 hin ho
  · have hap := c.apart_of_stack (o := 152) (k := 16) (by decide) c.tok.1
    exact NativeRustcVm.Apart.not_inRange hap hk c.fp.1.2 hin ho

private theorem read_flag {m : MachineData} {x : Option EW}
    (h : OptEWAt m.dmem (loc m0 936) x) :
    SBool.eval (bodyEnv m0 m) (.cmp .eq .W64 (.load 0 936 8) (.lit 0)) = x.isNone := by
  change CmpOp.eq.apply .W64 ((bodyEnv m0 m).load 0 936 8) (BitVec.ofNat 64 0) = _
  cases x with
  | none => rw [Sumcheck.load_word (env := bodyEnv m0 m) (r := 0) (off := 936) h]; rfl
  | some _ => rw [Sumcheck.load_word (env := bodyEnv m0 m) (r := 0) (off := 936) h.1]; rfl

/-- `read_scalar` rejects a missing commitment; otherwise its two limbs feed `first_claim`. -/
theorem runReadCommit (hp : Placed code k) (h : VerifyKeccakPre a s inst values m0)
    (hread : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hb : Body m0 m) (regs : CommitRegs m0 m output input) (rows : CommitRows m0 m ow iw)
    (hts : TStateAt m.dmem (tA m0) a sj) {segment : Array EW}
    (hseg : EWsAt m.dmem (loc m0 152) segment.toList) (hz : segment.size = keccakSegmentBits)
    (hrun : (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
      (readScalar >>= fun c =>
        let first := keccakFirstClaim inst segment (keccakOutputWeights ow, output) c
        layersFrom inst.size 0 first >>= fun claim => keccakOpen inst.size inst first claim c (iw, input)).run sj)
    (cont : ∀ m' sj' committed, AtCommitted a s inst values m0 m' sj' ow iw segment output input committed →
      Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m', Host.addrOf (k + b14Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b12Offset)⟩ := by
  have c := commit_ctx h
  have ha := mainAreas h
  have hwf := body_wf h.1 ha hb
  have hm := body_match h.1 hb
  refine exec_then (b12_in_code.trans hp.1 (by simp [b12])) e12 hwf hm fun st hm' hpc ↦ ?_
  have hb' := body_step h.1 hb hwf hm' rfl (by decide)
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf rfl
  have h0 : st.data.regs.X0.toBitVec = loc m0 936 := commit_ptr hm' (r := .X0) (o := 936) rfl
  have h1 : st.data.regs.X1 = m0.regs.X0 := (reg_of hm' (r := .X1) (r' := .X22) rfl).trans regs.x22
  have hr' := regs.mono (commit_kept hm hm' (by decide))
  have hat := commit_at h hb'
  have hle : 2576 + readScalarStack ≤ verifyKeccakStack := by decide
  simp only [PcOk, Nat.add_assoc, b12_next] at hpc
  refine Fr.callLocal (o := 936) (n := 24) (X := fun q ↦ InRange (loc m0 936) 24 q ∨ InRange (tA m0) tstateBytes q)
    hb' c.spN hle (by simp) (by decide) (by decide) (fun _ q ↦ body_outside h.1 ha q)
    (fun q hq ↦ hq.elim Or.inr fun ht ↦ .inl (commit_tout m0 ht)) (hread a sj) hpc ?_ ?_ ?_
  · unfold ReadScalarPre
    rw [h0, h1, hd]
    exact ⟨c.stackOk hat hle, c.rcAt hat hle, hts, c.tstateOk hat hle, c.outOk hat hle (by decide)⟩
  · intro d q
    obtain ⟨_, _, hs, hsv⟩ := q
    rw [h0, h1] at hs
    exact ⟨NativeRustcVm.SameOutside.mono hs fun _ hh ↦
      hh.elim (fun hq ↦ .inr (.inl hq)) (fun hq ↦ hq.elim (fun ht ↦ .inr (.inr ht)) Or.inl), hsv⟩
  · intro mr hbr hq hcs hs
    obtain ⟨hopt, hnext, _, _⟩ := hq
    rw [h0] at hopt
    rw [h1] at hnext
    rw [hd] at hs
    have hs' : SameOutside m.dmem mr.dmem (fun q ↦ InRange (stackBelow st.data readScalarStack) readScalarStack q ∨
        (InRange (loc m0 936) 24 q ∨ InRange (tA m0) tstateBytes q)) := hs
    have hrows : CommitRows m0 mr ow iw := rows.keep h hs' fun _ hq ↦
      commit_local_or_ts h hb' hle (by decide) hq
    have hsegment := segment_keep h (m' := mr) hb' hz (by rw [hd]; exact hseg) (by rw [hd]; exact hs')
    have hregs := hr'.mono fun r hr ↦ hcs r (commit_regs_callee r hr)
    have hwfr := body_wf h.1 ha hbr
    have hmr := body_match h.1 hbr
    refine exec_then (b13_in_code.trans hp.1 (by simp [b13])) e13 hwfr hmr fun br hmb hpcb ↦ ?_
    have hbody := body_step h.1 hbr hwfr hmb rfl (by decide)
    have hdb : br.data.dmem = mr.dmem := hmb.dmem_eq hwfr rfl
    have hrg := hregs.mono (commit_kept hmr hmb (by decide))
    have hc := read_flag hopt
    cases hr : readScalar.run sj with
    | none =>
      have hn := hrun.trans (run_bind_none hr)
      rw [hr] at hc
      have ht : br.pc = Labels.label label_21 := (pc_of_cond hpcb).1 (hc.trans rfl)
      have hlabel : NativeRustcVmArm.Vm.VerifyKeccak.code[b47Offset]? = some (.label label_21) := by
        obtain ⟨suffix, hsuffix⟩ := b47_in_code
        rw [← Nat.add_zero b47Offset, ← List.getElem?_drop, ← hsuffix]
        rfl
      exact at_pc (ht.trans (hp.label hlabel)) (runFail hp h hbody hn)
    | some res =>
      obtain ⟨val, sk⟩ := res
      have hrn := hrun.trans (run_bind_some hr)
      have hts' := hnext val sk hr
      rw [hr] at hc hopt
      have hpass := (pc_of_cond hpcb).2 (hc.trans rfl)
      rw [Nat.add_assoc, b13_next] at hpass
      refine at_pc hpass (cont br.data sk val ⟨hbody, hrg, ?_, ?_, hz, ?_, ?_, hrn⟩)
      · exact ⟨hdb ▸ hrows.outputsAt, hrows.outputSize, hdb ▸ hrows.inputsAt, hrows.inputSize⟩
      · rw [hdb]; exact hsegment
      · rw [hdb]; exact hts'
      · have hv : NativeRustcVm.EWAt mr.dmem (off (loc m0 936) 8) val := hopt.2
        rw [show off (loc m0 936) 8 = loc m0 944 from NativeRustcVm.addr_add_add _ _ _] at hv
        rw [hdb]; exact hv

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
