module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Start
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Mid

/-! Read the current query, authenticate its leaf, or take the reject edge. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (Region WordsAt)

open NativeRustcVmX64.Transcript (infix_of)
public section

set_option linter.concreteInstances false

variable [Host] {a : Region} {q : BitVec 64} {rows : RowsW} {mu k j : Nat} {m0 m : MachineData}

set_option maxHeartbeats 600000 in
/-- On success, the live leaf has the exact length and word contents returned by `Rows::leaf`. -/
theorem authenticate (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k)
    (hleaf : Spec (label NativeRustcVmX64.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows))
    (hf : FR m0 8 m) (low : Low m0 m.dmem) (h14 : reg m .r14 = qBytes j) (h15 : reg m .r15 = loc m0 1936)
    (hj : j < (qsOf m0).size)
    (cont : ∀ m' ws, FR m0 8 m' → Low m0 m'.dmem → rows.leaf (qsOf m0)[j] = some ws →
      WordsAt m'.dmem (loc m0 1936) ws.toList → reg m' .rdx = BitVec.ofNat 64 ws.size →
      reg m' .r15 = loc m0 1936 → reg m' .rbx = ((qsOf m0)[j]).toBitVec → reg m' .r14 = qBytes j →
      Eventually (step1 Host.exe) (Done rows mu m0) ⟨m', Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have hl := lay h
  obtain ⟨hwf, hm, hquery⟩ := query_env (ret := (Host.addrOf (k + b3Offset + b3.length)).toBitVec) h hf low h14 hj
  let env := EnvF m0 m [(off (reg m0 .rsi) (8 * j), 8)] (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have eqs {mc : MachineData} (hm' : Match env (after b3 queryS) mc) :
      reg mc .rdi = reg m0 .rcx ∧ reg mc .rsi = ((qsOf m0)[j]).toBitVec ∧ reg mc .rdx = loc m0 1936 := by
    refine ⟨reg_word hm' (o := 80) (by rw [after_eq run_b3]; rfl) (low (80, reg m0 .rcx) (by simp)), ?_, ?_⟩
    · exact (rv hm' (r := .rsi) (v := .load 1 0 8) (by rw [after_eq run_b3]; rfl)).trans hquery
    · exact (rv hm' (r := .rdx) (v := .reg .r15) (by rw [after_eq run_b3]; rfl)).trans h15
  refine direct_call (Sc := rowsLeafStack) hl hf low (by native_decide)
    (infix_of b3_in_code (by simp [b3]) hp) rfl (after_eq run_b3 ▸ run_b3)
    (by rw [after_eq run_b3]; rfl) (by rw [after_eq run_b3]; native_decide)
    hwf hm hleaf ?_ ?_ ?_
  · intro mc hm' hfr _
    obtain ⟨hdi, _, hdx⟩ := eqs hm'
    have hr := pre_rin h; have ha := pre_ain h; have hq := pre_qin h
    have ho := hfr.whirIn_frame hl (o := 1936) (c := 512) (N' := rowsLeafStack) (by native_decide) (by native_decide) (by native_decide)
    unfold RowsLeafPre
    simp only
    rw [hdi, hdx]
    exact ⟨hfr.stackOk hl (by native_decide), rowsAt_of_fr h hfr, hr.1.2, hq.1.2,
      NativeRustcVmX64.Transcript.apart_callee hr.2 hfr.rsp0 hl.sp (by native_decide),
      NativeRustcVmX64.Transcript.apart_callee ha.2 hfr.rsp0 hl.sp (by native_decide), ha.1.2,
      NativeRustcVmX64.Transcript.apart_callee hq.2 hfr.rsp0 hl.sp (by native_decide),
      ho.1.1, ho.1.2, ho.2, frame_apart hl hr (by native_decide), frame_apart hl ha (by native_decide), frame_apart hl hq (by native_decide)⟩
  · intro mc d hm' hfr hp'
    obtain ⟨_, _, hdx⟩ := eqs hm'
    obtain ⟨_, _, hso, hsv⟩ := hp'
    refine ⟨hsv, call_scratch hl hfr (N' := rowsLeafStack) (by native_decide) (rs := [⟨loc m0 1936, 512⟩]) (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact ⟨1936, rfl, by native_decide, by change 1936 + 512 ≤ 2448; decide⟩) ?_⟩
    rw [hdx] at hso
    exact fun p hp ↦ hso p fun he ↦ hp (he.elim
      (fun hR ↦ .inl ⟨⟨loc m0 1936, 512⟩, List.mem_singleton_self _, hR⟩) .inr)
  · intro mc d hpc hfr hlo hm' _ hsv hp' _
    obtain ⟨_, hsi, hdx⟩ := eqs hm'
    have keep (r : Reg64) (hc : calleeSaved r = true) (hr : (after b3 queryS).reg r = some (.reg r)) :
        reg d.data r = reg m r := (hsv.1 r hc).trans (rv hm' hr)
    have e14 := (keep .r14 rfl (by rw [after_eq run_b3]; rfl)).trans h14
    have e15 := (keep .r15 rfl (by rw [after_eq run_b3]; rfl)).trans h15
    have ebx : reg d.data .rbx = ((qsOf m0)[j]).toBitVec :=
      (hsv.1 .rbx rfl).trans ((rv hm' (v := .load 1 0 8) (by rw [after_eq run_b3]; rfl)).trans hquery)
    obtain ⟨ha, hout, _, _⟩ := hp'
    rw [hsi, UInt64.ofBitVec_toBitVec] at ha hout
    rw [hdx] at hout
    obtain ⟨dm, pc⟩ := d
    simp only [Nat.add_assoc, b3_next] at hpc
    change pc = _ at hpc
    subst pc
    have hex : exec b4 frameS = some (after b4 frameS,
        .cond (.not (.cmp .eq .W64 (.reg .rax) (.lit 1))) label_7) := after_eq run_b4 ▸ run_b4
    refine branch hl hfr (infix_of b4_in_code (by simp [b4]) hp) hex
      rfl rfl fun st hfr' hd hs hpc' ↦ ?_
    have hlo' : Low m0 st.data.dmem := hd.symm ▸ hlo
    have keep' (r : Reg64) (hr : (after b4 frameS).reg r = some (.reg r)) : reg st.data r = reg dm r := rv hs hr
    have e14' := (keep' .r14 (by rw [after_eq run_b4]; rfl)).trans e14
    have erax : (EnvF m0 dm [] 0).regs .rax = (okWord (rows.leaf (qsOf m0)[j]).isSome).toBitVec := ha
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, erax] at hpc'
    cases he : rows.leaf (qsOf m0)[j] with
    | none =>
      simp only [he, Option.isSome_none, show (okWord false).toBitVec = (0#64) by rfl, hp.label label_7_at] at hpc'
      obtain ⟨d', pc'⟩ := st
      change pc' = _ at hpc'
      subst pc'
      exact finish_bad h hp hfr' hlo' hj e14' (by simp [okOf, EachRow.leafOk, he])
    | some ws =>
      simp only [he, Option.isSome_some, show (okWord true).toBitVec = (1#64) by rfl,
        beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_assoc, b4_next] at hpc'
      obtain ⟨d', pc'⟩ := st
      change pc' = _ at hpc'
      subst pc'
      obtain ⟨hn, hw⟩ := hout ws he
      have hlen : reg dm .rdx = BitVec.ofNat 64 ws.size := by rw [← hn]; simp
      exact cont d' ws hfr' hlo' he (hd.symm ▸ hw)
        ((keep' .rdx (by rw [after_eq run_b4]; rfl)).trans hlen)
        ((keep' .r15 (by rw [after_eq run_b4]; rfl)).trans e15)
        ((keep' .rbx (by rw [after_eq run_b4]; rfl)).trans ebx) e14'

end
end NativeRustcVmX64.Whir.EachRowOfFinalLevel
