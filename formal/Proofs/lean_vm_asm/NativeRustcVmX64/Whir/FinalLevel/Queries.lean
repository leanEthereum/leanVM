module

public import NativeRustcVmX64.Whir.FinalLevel.Entry
public import Bridge.NativeRustcVmX64.Code.Vm.SampleQueries.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateGrind.Names

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel

@[expose] public section

private def six : List Reg64 := [.r12, .r13, .r14, .r15, .rbp, .rbx]
private def keeps (S : SState) : Prop := ∀ r ∈ six, S.reg r = some (.reg r)
private instance (S : SState) : Decidable (keeps S) := by unfold keeps; infer_instance

private theorem queryWithin : 13640 + queryBufBytes ≤ whirBytes := by native_decide

private theorem runGrind : exec b5 body = some (after b5 body, .call NativeRustcVmX64.Vm.TStateGrind.entryLabel) :=
  run_b5.trans (by rw [after_eq run_b5])

private theorem grindBlock : MidOk 2256 0 slots (after b5 body) = true ∧
    (∀ x ∈ (after b5 body).mem, x.r = 0 ∧ x.off + x.n ≤ 8) ∧
    (after b5 body).reg .rdi = some (.reg .r12) ∧ keeps (after b5 body) := by native_decide

private theorem grindTest : exec b6 body = some (after b6 body, .cond cAl label_25) :=
  run_b6.trans (by rw [after_eq run_b6])

private theorem runQueries : exec b7 body = some (after b7 body, .call NativeRustcVmX64.Vm.SampleQueries.entryLabel) :=
  run_b7.trans (by rw [after_eq run_b7])

private theorem queriesBlock : MidOk 2256 0 slots (after b7 body) = true ∧
    (∀ x ∈ (after b7 body).mem, x.r = 0 ∧ x.off + x.n ≤ 8) ∧
    (after b7 body).reg .rdi = some (.reg .r12) ∧
    (after b7 body).reg .rsi = some (.bin .add .W64 (.reg .rbx) (.reg .r13)) ∧
    (after b7 body).reg .rdx = some (.reg .r14) ∧
    (after b7 body).reg .rcx = some (.bin .add .W64 (.load 0 2280 8) (.lit 13640)) ∧
    (∀ r ∈ [.r12, .r14, .r15, .rbp, .rbx], (after b7 body).reg r = some (.reg r)) := by native_decide

private theorem queryTest : exec b8 body = some (after b8 body, .cond cAl label_25) :=
  run_b8.trans (by rw [after_eq run_b8])

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {alphas : Array EW} {m : MachineData} {k : Nat}

private theorem afterGrind (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    {st : MachineState} {folded : Array EW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (h : Reading m st.data)
    (hw : WhirAt st.data.dmem (pA m) w) (ht : TStateAt st.data.dmem (tA m) a t) (hoo : OpenOk a t)
    (hfsize : folded.size = 2 ^ mu m) (hfold : NativeRustcVm.EWsAt st.data.dmem (loc m 936) folded.toList)
    (hrun : runF level b w alphas m s = (C1 (reg m .rsi).toNat level (mu m) (laneFolds m) b w alphas folded).run t)
    (cont : ∀ st' t', st'.pc = Host.addrOf (k + b7Offset) → Reading m st'.data →
      WhirAt st'.data.dmem (pA m) w → TStateAt st'.data.dmem (tA m) a t' → OpenOk a t' →
      NativeRustcVm.EWsAt st'.data.dmem (loc m 936) folded.toList →
      runF level b w alphas m s = (C2 (reg m .rsi).toNat level (mu m) (laneFolds m) b w alphas folded).run t' →
      Eventually (step1 Host.exe) (Goal a s level b w alphas m) st') :
    Eventually (step1 Host.exe) (Goal a s level b w alphas m) st := by
  let E := argEnv m st.data 2256 24 [] (fun _ ↦ 0) (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have hwf : E.WF := c.wf0 h.frame.frame.kept
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) runGrind hwf (fun _ _ ↦ rfl)
    hpc (match_body h.frame) fun st1 hm1 hc1 ↦ ?_
  obtain ⟨hmid, hmem, hrdi, hkeep⟩ := grindBlock
  obtain ⟨hf1, hs1⟩ := c.blk h.frame hwf hm1 hmid (by native_decide) hmem
  have hrdi1 : reg st1.data .rdi = tA m := (hm1.regs .rdi _ hrdi).trans h.t
  have ht1 := c.ts_frame (by native_decide) (hm1.kept hwf) hs1 ht
  have hw1 := c.work_frame (by native_decide) hs1 hw
  have hi1 := c.keepAbove hs1 (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) h.index
  have hfbl : 936 + (folded.toList.flatMap NativeRustcVm.ewBytes).length ≤ 2208 := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hfsize]
    have hb := c.folded
    unfold foldedCap at hb
    omega
  have hfold1 := c.keepAbove hs1 (by native_decide) (by omega) hfold
  have hle : 2256 + grindStack ≤ finalLevelStack := by native_decide
  have htr := c.whirT (c.at_call (by native_decide) hf1) hf1.same hle
  have hpre : GrindPre a t st1.data := by
    dsimp only [GrindPre]
    rw [hrdi1]
    refine ⟨htr.1, htr.2.1, ht1, htr.2.2.2.1, c.got_call hf1 (by native_decide) hle (by native_decide) ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · exact c.got_rc
  refine call_then hc1 (hgr a t) hpre fun st2 hc2 hs2 hpost ↦ ?_
  dsimp only [GrindPost] at hpost
  rw [hrdi1] at hpost
  obtain ⟨hal, hnext, hch, hsv⟩ := hpost
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      NativeRustcVm.InRange (tA m) tstateBytes q ∨ NativeRustcVm.InRange (stackBelow st1.data grindStack) grindStack q) :=
    sameOutside_iff.mp hch
  obtain ⟨hf2, hk2⟩ := c.call (by native_decide) hf1 hle hsv hs2 (lo := 2208) (n := 0)
    (by native_decide) (by native_decide) (fun _ ht' ↦ .inl (.inr ht')) hch'
  have hw2 := c.work_call (by native_decide) hf1 hle hch' (fun q h' h'' ↦
    c.work_not_t h' (inRange_mono h'' (by native_decide))) hw1
  have hi2 := bytes_call hk2 (j := 32) (by native_decide) (by simp [NativeRustcVm.length_wordBytes])
    (by simp [NativeRustcVm.length_wordBytes]) hi1
  have hfold2 := bytes_call hk2 (j := 936) (by native_decide) (by omega) (by omega) hfold1
  have hc6 : st2.pc = Host.addrOf (k + b6Offset) := hc2.trans (by rw [Nat.add_assoc]; rfl)
  refine Eventually.bind (test_spec hp c b6_in_code (by native_decide) grindTest (by native_decide) hf2 hc6 hal)
    fun st3 ⟨hr3, hd3, hc3⟩ ↦ ?_
  have hf3 := hf2.congr hr3 hd3
  change runF level b w alphas m s = (grind Whir.queryGrindingBits >>= fun _ ↦
    C2 (reg m .rsi).toNat level (mu m) (laneFolds m) b w alphas folded).run t at hrun
  cases hg : (grind Whir.queryGrindingBits).run t with
  | none =>
    simp only [hg, Option.isSome_none, Bool.false_eq_true, ite_false] at hc3
    exact none41 hp c hf3 (hc3.trans (l25 hp)) (hrun.trans (run_bind_none hg))
  | some p =>
    obtain ⟨u, t'⟩ := p
    simp only [hg, Option.isSome_some, ite_true] at hc3
    have hc7 : st3.pc = Host.addrOf (k + b7Offset) := hc3.trans (by rw [Nat.add_assoc]; rfl)
    have hk (r : Reg64) (hr : r ∈ six) (hs : calleeSaved r = true) : reg st3.data r = reg st.data r :=
      (hr3 r).trans ((hsv.1 r hs).trans (hm1.regs r _ (hkeep r hr)))
    have hR : Reading m st3.data := ⟨hf3, by rw [hd3]; exact hi2,
      (hk .r12 (by simp [six]) rfl).trans h.t, (hk .r13 (by simp [six]) rfl).trans h.rate,
      (hk .r14 (by simp [six]) rfl).trans h.count, (hk .rbp (by simp [six]) rfl).trans h.start,
      (hk .rbx (by simp [six]) rfl).trans h.residual,
      (congrArg BitVec.toNat (hk .r15 (by simp [six]) rfl)).trans h.len⟩
    have hroots := (NativeVm.Math.KeepsRoots.grind Whir.queryGrindingBits).keeps t u t' hg
    have hoo' : OpenOk a t' := ⟨by rw [hroots]; exact hoo.1, hoo.2⟩
    exact cont st3 t' hc7 hR (by rw [hd3]; exact hw2) (by rw [hd3]; exact hnext _ _ hg) hoo'
      (by rw [hd3]; exact hfold2) (hrun.trans (run_bind_some hg))

/-- The only proof-of-work check has a specialized 17-bit callee; sample exactly the level's queries. -/
theorem queries (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hsq : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.SampleQueries.entryLabel)
      (SampleQueriesPre a s) (SampleQueriesPost a s))
    {st : MachineState} {folded : Array EW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (h : Reading m st.data)
    (hw : WhirAt st.data.dmem (pA m) w) (ht : TStateAt st.data.dmem (tA m) a t) (hoo : OpenOk a t)
    (hfsize : folded.size = 2 ^ mu m) (hfold : NativeRustcVm.EWsAt st.data.dmem (loc m 936) folded.toList)
    (hrun : runF level b w alphas m s = (C1 (reg m .rsi).toNat level (mu m) (laneFolds m) b w alphas folded).run t)
    (cont : ∀ st' qs t', st'.pc = Host.addrOf (k + b9Offset) → Queried a m st'.data w folded qs t' →
      runF level b w alphas m s = (C3 (reg m .rsi).toNat (mu m) (laneFolds m) b w alphas folded qs).run t' →
      Eventually (step1 Host.exe) (Goal a s level b w alphas m) st') :
    Eventually (step1 Host.exe) (Goal a s level b w alphas m) st := by
  refine afterGrind hp c hgr hpc h hw ht hoo hfsize hfold hrun fun st' t' hpc' h' hw' ht' hoo' hfold' hrun' ↦ ?_
  let E := argEnv m st'.data 2256 24 [] (fun _ ↦ 0) (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  have hwf : E.WF := c.wf0 h'.frame.frame.kept
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) runQueries hwf (fun _ _ ↦ rfl)
    hpc' (match_body h'.frame) fun st1 hm1 hc1 ↦ ?_
  obtain ⟨hmid, hmem, hrdi, hrsi, hrdx, hrcx, hkeep⟩ := queriesBlock
  obtain ⟨hf1, hs1⟩ := c.blk h'.frame hwf hm1 hmid (by native_decide) hmem
  have hdi : reg st1.data .rdi = tA m := (hm1.regs .rdi _ hrdi).trans h'.t
  have hsi : (reg st1.data .rsi).toNat = mu m + level.logInvRate := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi]
    change (reg st'.data .rbx + reg st'.data .r13).toNat = _
    rw [h'.residual, h'.rate, BitVec.toNat_add, c.rate_reg]
    change (mu m + level.logInvRate) % 2 ^ 64 = mu m + level.logInvRate
    exact Nat.mod_eq_of_lt (by have := c.mu_le; have := c.rate; omega)
  have hdx : (reg st1.data .rdx).toNat = level.queries :=
    (congrArg BitVec.toNat ((hm1.regs .rdx _ hrdx).trans h'.count)).trans c.queries_reg
  have harr := c.arg_keep h'.frame.same (i := 2) (by native_decide)
  have hload : E.load 0 2280 8 = pA m := load_ofMachine (r := 0) (o := 2280) rfl harr
  have hcx : reg st1.data .rcx = qA m := by
    rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ hrcx]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hload]
    rfl
  have ht1 := c.ts_frame (by native_decide) (hm1.kept hwf) hs1 ht'
  have hw1 := c.work_frame (by native_decide) hs1 hw'
  have hi1 := c.keepAbove hs1 (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) h'.index
  have hfbl : 936 + (folded.toList.flatMap NativeRustcVm.ewBytes).length ≤ 2208 := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hfsize]
    have hb := c.folded
    unfold foldedCap at hb
    omega
  have hfold1 := c.keepAbove hs1 (by native_decide) (by omega) hfold'
  have hle : 2256 + sampleQueriesStack ≤ finalLevelStack := by native_decide
  have hat := c.at_call (by native_decide) hf1
  have hpre : SampleQueriesPre a t' st1.data := by
    dsimp only [SampleQueriesPre]
    rw [hdi, hdx, hcx]
    refine ⟨c.whirT hat hf1.same hle, ht1, c.qs,
      c.whirOut hat hle (WL.whirOut_sub c.pout (o := queriesOff) (k := queryBufBytes) (by native_decide)),
      c.got_call hf1 (by native_decide) hle (by native_decide) ?_⟩
    intro r hr
    simp only [List.cons_append, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hr
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · refine ⟨(pA m, whirBytes), by simp, ?_, ?_⟩
      · rw [c.qA_toNat]; exact Nat.le_add_right _ _
      · rw [c.qA_toNat]; change (pA m).toNat + 13640 + queryBufBytes ≤ (pA m).toNat + whirBytes
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left queryWithin _
    · refine ⟨r, ?_, le_rfl, le_rfl⟩
      simp only [List.cons_append, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))
  refine call_then hc1 (hsq a t') hpre fun st2 hc2 rsp2 hp2 ↦ ?_
  dsimp only [SampleQueriesPost] at hp2
  rw [hdi, hsi, hdx, hcx] at hp2
  obtain ⟨hal, ⟨qs, t'', hqs, hqa, hts⟩, hch, hsv⟩ := hp2
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      (NativeRustcVm.InRange (qA m) queryBufBytes q ∨ NativeRustcVm.InRange (tA m) tstateBytes q) ∨
        NativeRustcVm.InRange (stackBelow st1.data sampleQueriesStack) sampleQueriesStack q) := by
    apply (show NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem _ from hch).mono
    rintro q (⟨r, hr, hq⟩ | hq)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inl (.inl hq)
      · exact .inl (.inr hq)
    · exact .inr hq
  obtain ⟨hf2, hk2⟩ := c.call (by native_decide) hf1 hle hsv rsp2 (lo := 2208) (n := 0)
    (by native_decide) (by native_decide) (fun _ hq ↦ .inl (hq.elim c.q_outs Or.inr)) hch'
  have hw2 := c.work_call (by native_decide) hf1 hle hch' (fun q hq hstate ↦ by
    rcases hq with hq | hq
    · have hp := c.geo.pW
      rw [inRange_iff' (by unfold NativeRustcVm.NoWrap queryBufBytes queryCap; rw [c.qA_toNat]; omega),
        c.qA_toNat] at hq
      rw [inRange_iff' (by unfold NativeRustcVm.NoWrap stateBytes; omega)] at hstate
      unfold stateBytes at hstate
      omega
    · exact c.work_not_t hq (inRange_mono hstate (by native_decide))) hw1
  have hi2 := bytes_call hk2 (j := 32) (by native_decide) (by simp [NativeRustcVm.length_wordBytes])
    (by simp [NativeRustcVm.length_wordBytes]) hi1
  have hfold2 := bytes_call hk2 (j := 936) (by native_decide) (by omega) (by omega) hfold1
  have hc8 : st2.pc = Host.addrOf (k + b8Offset) := hc2.trans (by rw [Nat.add_assoc]; rfl)
  refine Eventually.bind (test_spec hp c b8_in_code (by native_decide) queryTest (by native_decide) hf2 hc8 hal)
    fun st3 ⟨hr3, hd3, hc3⟩ ↦ ?_
  have hc9 : st3.pc = Host.addrOf (k + b9Offset) := hc3.trans (by rw [Nat.add_assoc]; rfl)
  have hk (r : Reg64) (hr : r ∈ [.r12, .r14, .r15, .rbp, .rbx]) (hs : calleeSaved r = true) :
      reg st3.data r = reg st'.data r :=
    (hr3 r).trans ((hsv.1 r hs).trans (hm1.regs r _ (hkeep r hr)))
  have hroots := (NativeVm.Math.Whir.sampleQueries_keepsRoots _ _).keeps t' qs t'' hqs
  refine cont st3 qs t'' hc9 ⟨hf2.congr hr3 hd3, by rw [hd3]; exact hw2, by rw [hd3]; exact hi2,
    (hk .r12 (by simp) rfl).trans h'.t, (hk .rbx (by simp) rfl).trans h'.residual,
    (hk .rbp (by simp) rfl).trans h'.start, (congrArg BitVec.toNat (hk .r15 (by simp) rfl)).trans h'.len,
    hfsize, by rw [hd3]; exact hfold2, by rw [hd3]; exact hqa, by rw [hd3]; exact hts,
    ⟨by rw [hroots]; exact hoo'.1, hoo'.2⟩⟩ ?_
  exact hrun'.trans (run_bind_some hqs)

end
end NativeRustcVmX64.Whir.Levels.FL
