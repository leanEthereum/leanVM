module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Check
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names

/-! After the second check, spill the two values and sample beta directly into a cubic local. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (TStateAt tstateBytes off)
open NativeRustcVm (EWAt EWsAt WordAt)

@[expose] public section

structure C6 (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch b : EW)
    (pt lp t : Array EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (wFront m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  live : BackLive m c ch pt d.dmem
  lsz : lp.size = 11
  beta : EWAt d.dmem (backLoc m 552) b
  lanes : EWsAt d.dmem (backLoc m 576) (laneEq lp).toList
  slices : EWsAt d.dmem (sliceAddr m) (sliceEq lp).toList
  slicePtr : WordAt d.dmem (backLoc m 64) (.ofBitVec (sliceAddr m))
  t0Lo : WordAt d.dmem (backLoc m 184) (t.getD 0 0).c0
  t0Mid : WordAt d.dmem (backLoc m 176) (t.getD 0 0).c1
  t0Hi : WordAt d.dmem (backLoc m 168) (t.getD 0 0).c2
  t1Lo : WordAt d.dmem (backLoc m 160) (t.getD 1 0).c0
  t1Mid : WordAt d.dmem (backLoc m 152) (t.getD 1 0).c1
  t1Hi : WordAt d.dmem (backLoc m 144) (t.getD 1 0).c2
  t2 : EWAt d.dmem (backLoc m 264) (t.getD 2 0)

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m : MachineData} {k : Nat}

private theorem keep_squeeze_slices (hpre : VerifyLayerPre a s c m) {d d' : MachineData} {ss : TState}
    (hb : Body m (wFront m) 0 d) {lp : Array EW} (hlsz : lp.size = 11)
    (h : EWsAt d.dmem (sliceAddr m) (sliceEq lp).toList)
    (hdi : reg d .rdi = backLoc m 552) (hsi : reg d .rsi = tA m)
    (hs : SqueezePost ss.sponge d d') : EWsAt d'.dmem (sliceAddr m) (sliceEq lp).toList := by
  have g := geo_of hpre
  have hW := front_outs hpre
  have cx := ctx hpre (F := 3920) (by native_decide)
  have hat := hb.at_ hpre hW (by native_decide)
  have hso := hs.2.2.1
  rw [hdi, hsi] at hso
  have hcap : (sliceEq lp).size = 64 := by simp [sliceEq, NativeVm.Math.Keccak.eqKernel_size, hlsz]
  refine NativeRustcVm.BytesAt.of_sameOutside h hso fun i hi hh ↦ ?_
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hcap] at hi
  have hp := inRange_of_off g.hs (show 161280 + 1536 ≤ 167400 by native_decide)
    (NativeRustcVm.inRange_add hi (by decide : 1536 ≤ 2 ^ 64))
  change InRange (sA m) 167400 (sliceAddr m + BitVec.ofNat 64 i) at hp
  have hstack : ¬InRange (stackBelow m verifyLayerStack) verifyLayerStack
      (sliceAddr m + BitVec.ofNat 64 i) := by
    have hsep := g.hss
    have hbase := g.hN
    have htop := g.top
    have hpn := (Sym.inRange_iff g.hs).mp hp
    rw [Sym.inRange_iff (by rw [g.sbN, stack_eq]; omega), g.sbN, stack_eq]
    omega
  rcases hh with hh | hh | hh
  · exact hstack (back_stack hpre (o := 552) (n := 24) (by native_decide) hh)
  · exact (scratch_not_t hpre hp).1 (inRange_mono hh (by native_decide))
  · exact hstack (cx.inRange_callee hat (by decide : 3920 + squeezeStack ≤ verifyLayerStack) hh).1

/-- The placed squeeze consumes no proof word and writes the beta value at offset 552. -/
theorem beta (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {ch : EW} {pt lp t : Array EW} {ss : TState} {d : MachineData}
    (h : C5 m a c ch pt lp t ss d) (hrun : runL s c m = rest6 ch pt lp t ss)
    (cont : ∀ b s' d', C6 m a c ch b pt lp t s' d' →
      runL s c m = some (newClaim ch pt lp t b, s') →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b65Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b64Offset)⟩ := by
  have g := geo_of hpre
  have hS := pre_stack hpre
  have hW := front_outs hpre
  refine back_block (o := 0) g hS h.body (blk hp b64_in_code (by simp [b64])) e64
    (by native_decide) (by native_decide) fun st hm hpc hb ↦ ?_
  have hwf := wf0 hS h.body (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b64Offset + b64.length)).toBitVec)
  have hflo := frSame_blk (o := 48) (n := 88) hwf hm (by native_decide) (by native_decide) (by native_decide)
  have hfhi := frSame_blk (o := 192) (n := 2552) hwf hm (by native_decide) (by native_decide) (by native_decide)
  have ht := back_tape_blk hpre hwf hm (by native_decide) (by native_decide) h.tape
  have hsl : 161280 + 24 * (sliceEq lp).size ≤ 167400 := by simp [sliceEq, NativeVm.Math.Keccak.eqKernel_size, h.lsz]
  have hslice := keep_scratch hpre (fun _ hw ↦ (written_chg (W := fun _ ↦ False) g
    (by native_decide) (hex0 (by native_decide)) hw).elim id False.elim) (hm.sameOutside hwf) hsl h.slices
  have hdi : reg st.data .rdi = backLoc m 552 := (hm.regs .rdi _ rfl).trans (eval_ptr0 552)
  have hsi : reg st.data .rsi = tA m := (hm.regs .rsi _ rfl).trans (back_load h.live.args.tape)
  refine call_then hpc (hsq ss.sponge) (localSqueezePre hpre hW hb ht (by native_decide) (by native_decide) hdi hsi)
    fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hb', ht', hbeta, -, hfr⟩ := localSqueezePost hpre hW (fun _ hq ↦ .inl hq) hb ht
    (by native_decide) (by native_decide) hdi hsi hsp' hpost
  have frlo := hflo.trans (hfr 48 88 (by native_decide) (by native_decide) (.inl (by native_decide)))
  have frmid := (hfhi.sub (o' := 192) (n' := 360) (by native_decide) (by native_decide)).trans
    (hfr 192 360 (by native_decide) (by native_decide) (.inl (by native_decide)))
  have frhi := (hfhi.sub (o' := 576) (n' := 2168) (by native_decide) (by native_decide)).trans
    (hfr 576 2168 (by native_decide) (by native_decide) (.inr (by native_decide)))
  have hkeep {o : Nat} {w : UInt64} (hroom : o + 8 ≤ 3928) {r : Reg64}
      (hs : ∀ j < 8, findWrite 0 (o + j) (after b64 bodyS).mem = some (.reg r, j))
      (hr : reg d r = w.toBitVec) (hle : 8 ≤ o) (hhi : o + 8 ≤ 552) :
      WordAt st'.data.dmem (backLoc m o) w := by
    apply (hfr o 8 hle (hhi.trans (by native_decide)) (.inl hhi)).word _ (by native_decide)
    rw [after_eq e64] at hs
    simpa only [Sym.eval, Env.ofMachine_regs, hr, UInt64.ofBitVec_toBitVec] using back_store hm hroom hs
  have args := h.live.args
  have live : BackLive m c ch pt st'.data.dmem :=
    ⟨⟨frlo.word args.oldWeights (by native_decide), (frlo.sub (n' := 8) (by native_decide) (by native_decide)).word args.tape (by native_decide),
      (frlo.sub (n' := 8) (by native_decide) (by native_decide)).word args.scratch (by native_decide),
      (frlo.sub (n' := 8) (by native_decide) (by native_decide)).word args.claim (by native_decide),
      frmid.word args.weights (by native_decide), (frmid.sub (n' := 8) (by native_decide) (by native_decide)).word args.point (by native_decide),
      (frmid.sub (n' := 8) (by native_decide) (by native_decide)).word args.mu (by native_decide)⟩,
      (frhi.sub (by native_decide) (by native_decide)).buf h.live.mu, (frmid.sub (by native_decide) (by native_decide)).ew h.live.kappa,
      (frhi.sub (o' := 1368) (n' := 720) (by native_decide) (by native_decide)).ews h.live.point
        (by simpa only [Array.length_toList] using Nat.mul_le_mul_left 24 h.live.cap),
      h.live.psz, h.live.cap, (frlo.sub (n' := 8) (by native_decide) (by native_decide)).word h.live.pointCount (by native_decide)⟩
  have final : C6 m a c ch (sqS ss).1 pt lp t (sqS ss).2 st'.data :=
    ⟨hb', ht', live, h.lsz, hbeta, (frhi.sub (n' := 768) (by native_decide) (by native_decide)).ews h.lanes
      (by simp [laneEq, NativeVm.Math.Keccak.eqKernel_size, h.lsz]),
      keep_squeeze_slices hpre hb h.lsz hslice hdi hsi hpost,
      (frlo.sub (n' := 8) (by native_decide) (by native_decide)).word h.slicePtr (by native_decide),
      hkeep (by native_decide) (by native_decide) h.vals.t00 (by native_decide) (by native_decide),
      hkeep (by native_decide) (by native_decide) h.vals.t01 (by native_decide) (by native_decide),
      hkeep (by native_decide) (by native_decide) h.vals.t02 (by native_decide) (by native_decide),
      hkeep (by native_decide) (by native_decide) h.vals.t10 (by native_decide) (by native_decide),
      hkeep (by native_decide) (by native_decide) h.vals.t11 (by native_decide) (by native_decide),
      hkeep (by native_decide) (by native_decide) h.vals.t12 (by native_decide) (by native_decide),
      (frmid.sub (by native_decide) (by native_decide)).ew h.t2⟩
  exact back_at_pc (hpc'.trans (by rw [Nat.add_assoc, b64_next])) (cont _ _ _ final hrun)

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
