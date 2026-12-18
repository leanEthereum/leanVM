module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmArm.Tables.TablePhase.Tail

/-! `table_phase` samples the challenge directly, without a grinding call. -/

namespace NativeRustcVmArm.Tables.TablePhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TablePhase
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables
open NativeRustcVmArm.Sumcheck (Ctx)

public section

variable [Host] {k : Nat}

/-- `table_phase` meets its contract. -/
theorem tablePhase_spec (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpow : Spec (Labels.label NativeRustcVmArm.Vm.Powers.entryLabel) PowersPre PowersPost)
    (hdot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hsum : ∀ a s heights bus, Spec (Labels.label NativeRustcVmArm.Vm.TableSumcheck.entryLabel)
      (TableSumcheckPre a s heights bus) (TableSumcheckPost a s heights bus))
    {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {bus : BusResultW} :
    Spec (Labels.label NativeRustcVmArm.Vm.TablePhase.entryLabel) (TablePhasePre a s L bus) (TablePhasePost a s L bus) := by
  intro m0 hpre
  rw [show Labels.label NativeRustcVmArm.Vm.TablePhase.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label (j := entryOffset) entry_at]
  have hpre' := hpre
  obtain ⟨hS, hrc, -, hts0, htok, heo, -, -, -, -, -, -⟩ := hpre'
  have hN := hS.2.1
  have c : Ctx m0 m0.regs.X0.toBitVec a tablePhaseStack 224 := Bus.Gkr.ctx_of hS hrc hts0 htok N_ge rfl
  have hor : ∀ q, outs m0 q → ¬InRange rcAddr 192 q := fun _ h ↦
    h.elim c.not_rc_tstate (Bus.Gkr.out_not_rc c heo)
  have hof : ∀ q, outs m0 q → ¬InRange (base m0 224) 224 q := fun _ h ↦
    h.elim (Bus.Gkr.tstate_not_frame c) (Bus.Gkr.out_not_frame c heo)
  have hwf := Bus.wf_env0 hS (F := 224) N_ge
  have hm : Match (Bus.env0 m0 224) entryS m0 := Bus.match_entry hS N_ge rfl
  -- The prologue gives `squeeze` a 24-byte result slot disjoint from the transcript.
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf hm fun st hm0 hpc ↦ ?_
  obtain ⟨hsp0, hsl0, hmem0, hk0, g0, g1, g19, g20, g21, g22⟩ := ok_b0
  rw [Bus.after_eq run_b0] at hsp0 hsl0 hmem0 hk0 g0 g1 g19 g20 g21 g22
  have hf0 : PhaseFrame m0 st.data :=
    Fr.ofPrologue hN N_ge hm0 hwf hsp0 hsl0 slots_le hmem0 hk0
  have hts1 : TStateAt st.data.dmem m0.regs.X0.toBitVec a s :=
    tstate_keep c (fun _ h ↦ c.inRange_frame (Bus.Written.inRange rfl c.noWrap_fr hmem0 h))
      hts0 (hm0.kept hwf) (hm0.sameOutside hwf)
  have hle_q : 224 + squeezeStack ≤ tablePhaseStack := by unfold tablePhaseStack; omega
  refine squeeze_call (o := 8) c hsq hf0 hor hle_q keep_callee (by decide) (by decide) hof
    (fun _ h ↦ .inl h) hpc (reg_ptr hm0 g0) (congrArg UInt64.toBitVec (Bus.Gkr.reg_of hm0 g1)) hts1
    fun mq hfq htsq hξ hcsq _ ↦ ?_
  have hxq : Args m0 mq := ⟨(hcsq .X19 rfl).trans (Bus.Gkr.reg_of hm0 g19),
    (hcsq .X20 rfl).trans (Bus.Gkr.reg_of hm0 g20), (hcsq .X21 rfl).trans (Bus.Gkr.reg_of hm0 g21),
    (hcsq .X22 rfl).trans (Bus.Gkr.reg_of hm0 g22)⟩
  -- The powers buffer is initialized without changing the saved challenge or transcript.
  refine Bus.Gkr.Fr.runBlock hS N_ge rfl hfq (b1_in_code.trans hp.1 (by simp [b1])) run_b1 rfl rfl
    (by decide) (by decide) fun stz hfz hdz hmz hpcz ↦ ?_
  obtain ⟨hkz, gz0, gz2, gz23⟩ := ok_b1
  rw [Bus.after_eq run_b1] at hkz gz0 gz2 gz23
  refine memset_call (o := 32) (n := 120) hms hS hfz N_ge keep_callee (by decide) (by decide)
    hof hpcz (reg_ptr hmz gz0) (congrArg BitVec.toNat (Bus.Gkr.reg_lit hmz gz2))
    fun mz hfrz _ hcsz hsz hkzmem ↦ ?_
  have hx : Args m0 mz := ⟨
    (hcsz .X19 rfl).trans ((Bus.Gkr.reg_of hmz (reg_keep hkz (by simp))).trans hxq.out),
    (hcsz .X20 rfl).trans ((Bus.Gkr.reg_of hmz (reg_keep hkz (by simp))).trans hxq.bus),
    (hcsz .X21 rfl).trans ((Bus.Gkr.reg_of hmz (reg_keep hkz (by simp))).trans hxq.layout),
    (hcsz .X22 rfl).trans ((Bus.Gkr.reg_of hmz (reg_keep hkz (by simp))).trans hxq.transcript)⟩
  have hx23 : (mz.regs.getXReg .X23).toBitVec = loc m0 32 :=
    (congrArg UInt64.toBitVec (hcsz .X23 rfl)).trans (reg_ptr hmz gz23)
  have hξz : NativeRustcVm.EWAt mz.dmem (loc m0 8) s.sponge.squeeze.1 := by
    refine NativeRustcVm.BytesAt.of_sameOutside (by rw [hdz]; exact hξ) hsz fun i hi ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    rw [loc, NativeRustcVm.addr_add_add]
    exact Bus.Gkr.not_loc (by omega) (by decide) (show 8 + i < 224 by omega) (.inl (by omega))
  have htsz : TStateAt mz.dmem m0.regs.X0.toBitVec a { s with sponge := s.sponge.squeeze.2 } :=
    tstate_keep c (fun _ h ↦ local_in_stack c (by decide) h) (by rwa [hdz])
      hkzmem hsz
  exact tail hp hpow hdot hsum hpre hfrz hx hx23 hξz htsz

end

end NativeRustcVmArm.Tables.TablePhase
