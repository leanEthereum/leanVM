module

public import Bridge.NativeRustcVmArm.Code.Vm.GlueLevel.Names
public import NativeRustcVmArm.Whir.NextLevel.Rows
public meta import Bridge.NativeRustcVmArm.Code.Vm.NextLevel
public meta import NativeRustcVmArm.Whir.NextLevel.Exec

/-! Commit the completed glue slot, then return through the common epilogue. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel
open NativeRustcVm (EWAt BufEWAt BufWordsAt)

set_option Elab.async false
sym_block suffix_b18 := exec b18 fS
sym_block suffix_b19 := exec b19 fS

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat} {point : Array EW} {qs : Array UInt64} {v lam : EW}

/-- The final call updates only the workspace state and its own stack. -/
theorem glue_suffix (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (hgl : ∀ w p qs, Spec (Labels.label NativeRustcVmArm.Vm.GlueLevel.entryLabel)
      (GlueLevelPre w p qs) (GlueLevelPost w p qs))
    {st : MachineState} {s' : TState} {batched : EW}
    (hpc : st.pc = Host.addrOf (k + b18Offset)) (ho : Batch a m0 w point v lam qs batched s' st.data)
    (hres : runN level w m0 s = some (glueLevel w lam point v qs batched, s')) :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  have c := ctx h
  have hm := mF (rs := []) h ho.fr
  have hwf := wfF h ho.fr
  refine blk hp h b18_in_code (by simp [b18]) suffix_b18 hwf hm
    (by native_decide) rfl (by native_decide) ho.fr hpc fun st1 hm1 hpc1 hf1 _ ↦ ?_
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have h0 : st1.data.regs.X0.toBitVec = pA m0 := (hm1.regs .X0 (.reg .X20) rfl).trans ho.work
  have h1 : st1.data.regs.X1.toBitVec = loc m0 24 := hm1.regs .X1 (.ptr 0 24) rfl
  have h2 : st1.data.regs.X2.toBitVec = loc m0 0 := hm1.regs .X2 (.ptr 0 0) rfl
  have h3 : st1.data.regs.X3.toBitVec = loc m0 144 := hm1.regs .X3 (.ptr 0 144) rfl
  have hle : 272 + glueLevelStack ≤ nextLevelStack := by native_decide
  have hstate := whirIn_sub (pIn h) (o := 0) (k := stateBytes) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hstate
  have hpre : GlueLevelPre w point qs st1.data := by
    unfold GlueLevelPre
    rw [h0]
    refine ⟨c.stackOk hf1 hle, hd ▸ ho.payload.state, (input h).glued, hd ▸ ho.payload.point,
      hd ▸ ho.payload.queries, whirIn' h hf1 hle hstate, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [h1]; exact ⟨locIn h hf1 hle (by native_decide), (localExternal h (by native_decide) hstate.2).symm⟩
    · rw [h2]; exact ⟨locIn h hf1 hle (by native_decide), (localExternal h (by native_decide) hstate.2).symm⟩
    · rw [h3]; exact ⟨locIn h hf1 hle (by native_decide), (localExternal h (by native_decide) hstate.2).symm⟩
  simp only [PcOk] at hpc1
  rw [Nat.add_assoc, b18_next] at hpc1
  have hC : ∀ m2, GlueLevelPost w point qs st1.data m2 →
      SameOutside st1.data.dmem m2.dmem (fun q ↦ InRange (pA m0) stateBytes q ∨
        InRange (stackBelow st1.data glueLevelStack) glueLevelStack q) := by
    intro m2 hpost
    have hs := hpost.2.2.1
    change ChangesIn st1.data m2 glueLevelStack [⟨st1.data.regs.X0.toBitVec, stateBytes⟩] at hs
    rw [h0] at hs
    refine NativeRustcVm.SameOutside.mono hs fun q hq ↦ ?_
    rcases hq with hq | hq
    · left
      simp only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
        NativeRustcVm.Region.Holds] at hq
      exact hq
    · exact .inr hq
  have hin : ∀ q, InRange (pA m0) stateBytes q → InRange (pA m0) whirBytes q := by
    intro q hq
    have he := inWhir h (by decide : 0 + stateBytes ≤ whirBytes) (o := 0) (q := q)
    rw [off_zero] at he
    exact he hq
  refine ncall c hf1 (N' := glueLevelStack) (o := 0) (n := 0) hle (by native_decide) (hgl w point qs)
    hpc1 hpre (fun m2 hpost ↦ ⟨NativeRustcVm.SameOutside.mono (hC m2 hpost)
      (fun q hq ↦ hq.elim (fun hq ↦ .inr (.inr (.inr (hin q hq)))) .inl), hpost.2.2.2⟩)
    fun m2 hf2 hpost _ _ ↦ ?_
  have ht1 : TStateAt st1.data.dmem (tA m0) a s' := hd ▸ ho.ts
  have ht2 : TStateAt m2.dmem (tA m0) a s' := by
    refine ht1.frame hpost.2.2.2.2.2 (fun p hp ↦ ?_) (hC m2 hpost)
    rcases hp with hp | hp
    · exact ⟨NativeRustcVm.Apart.not_inRange (whirOut h).1.2.2.1 (whirOut h).1.2.1 c.fp.1.2 (hin p hp),
        NativeRustcVm.Apart.not_inRange (whirOut h).1.2.2.2.1 (whirOut h).1.2.1 c.fp.2.1.2 (hin p hp)⟩
    · exact stackAway h (suffixStack h hf1 hle hp)
  have hw2 := hpost.2.1
  change WhirStateAt m2.dmem st1.data.regs.X0.toBitVec (glueLevel w
    (NativeRustcVm.ewOf st1.data.dmem st1.data.regs.X1.toBitVec) point
    (NativeRustcVm.ewOf st1.data.dmem st1.data.regs.X2.toBitVec) qs
    (NativeRustcVm.ewOf st1.data.dmem st1.data.regs.X3.toBitVec)) at hw2
  rw [h0, h1, h2, h3, hd, NativeRustcVm.ewOf_of_ewAt ho.lambda, NativeRustcVm.ewOf_of_ewAt ho.ood,
    NativeRustcVm.ewOf_of_ewAt ho.value] at hw2
  have hm2 := mF (rs := []) h hf2
  refine blk hp h b19_in_code (by simp [b19]) suffix_b19 (wfF h hf2) hm2
    (by native_decide) rfl (by native_decide) hf2 rfl fun st3 hm3 hpc3 hf3 _ ↦ ?_
  have hd3 := hm3.dmem_eq (wfF h hf2) rfl
  have h03 : st3.data.regs.X0 = 1 :=
    (Match.reg_eq hm2 hm3 (r := .X0) (v := .reg .X0) rfl rfl).trans hpost.1
  refine finish hp h hf3 (hpc3.trans (lbl_11 hp)) hres h03 ?_ ?_
  · intro x ts he; cases he; exact hd3 ▸ ht2
  · intro x ts he; cases he; exact hd3 ▸ hw2

/-- Everything after the successful query sampler: squeeze, authenticate, batch and glue. -/
theorem suffix (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (her : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel)
      (EachRowNextPre a q rows) (EachRowNextPost rows))
    (hgl : ∀ w p qs, Spec (Labels.label NativeRustcVmArm.Vm.GlueLevel.entryLabel)
      (GlueLevelPre w p qs) (GlueLevelPost w p qs))
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hsqz : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hqo : ∀ a s Q, Spec (Labels.label NativeRustcVmArm.Vm.TStateQueryOpenings.entryLabel)
      (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q))
    {st : MachineState} {s8 : TState} (hpc : st.pc = Host.addrOf (k + b11Offset))
    (hf : NFr m0 st.data) (h19 : st.data.regs.X19 = m0.regs.X1)
    (h20 : st.data.regs.X20.toBitVec = pA m0) (h21 : st.data.regs.X21 = m0.regs.X6)
    (h22 : st.data.regs.X22 = m0.regs.X0) (h26 : st.data.regs.X26.toBitVec = gA m0 w)
    (hstate : WhirStateAt st.data.dmem (pA m0) w)
    (hpoint : BufEWAt st.data.dmem (off (gA m0 w) 32) stackCap point.toList)
    (hv : EWAt st.data.dmem (loc m0 0) v)
    (hqs : BufWordsAt st.data.dmem (off (gA m0 w) 760) queryCap qs.toList)
    (hts : TStateAt st.data.dmem (tA m0) a s8) (hoo : OpenOk a s8)
    (hr : runN level w m0 s = tailSample m0 point v qs w s8) :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  have hr' : runN level w m0 s = ((queryOpenings m0.regs.X1.toNat qs).run (sq s8).2).bind
      fun (rws, s') ↦ rowTail m0 w point v (sq s8).1 qs rws s' := by
    rw [hr]
    unfold tailSample suffixM
    rw [StateT.run_bind, NativeRustcVm.Whir.sampleChallenge_run]
    simp only [Option.bind_eq_bind, Option.bind_some]
    change (StateT.run (queryOpenings m0.regs.X1.toNat qs >>= _) (sq s8).2) = _
    rw [StateT.run_bind]
    cases he : (queryOpenings m0.regs.X1.toNat qs).run (sq s8).2 with
    | none => rfl
    | some p =>
      obtain ⟨rws, s'⟩ := p
      simp only [Option.bind_eq_bind, Option.bind_some, rowTail]
      cases hwords : qs.mapM rws.leaf <;> rfl
  refine squeeze_suffix hp h hsqz hpc hf ⟨h19, h20, h21, h22, h26⟩ ⟨hstate, hpoint, hqs⟩ hv hts
    fun st12 hpc12 hf12 hr12 hp12 hv12 hlam12 ht12 ↦ ?_
  refine openRows hp h hqo hpc12 hf12 hr12 hp12 hv12 hlam12 ht12 hoo hr' fun st14 rws s' hpc14 ho14 hr14 ↦ ?_
  refine copyRows hp h hmc hpc14 ho14 fun st15 hpc15 ho15 ↦ ?_
  refine alpha_guard hp h hpc15 ho15 fun st16 hpc16 ho16 ha8 ha5 ↦ ?_
  refine init_rows hp h hpc16 ho16 ha8 ha5 fun st17 hpc17 ho17 ↦ ?_
  exact batchRows hp h her hpc17 ho17 hr14 fun st18 _ hpc18 ho18 hr18 ↦ glue_suffix hp h hgl hpc18 ho18 hr18

end

end NativeRustcVmArm.Whir.NextLevel
