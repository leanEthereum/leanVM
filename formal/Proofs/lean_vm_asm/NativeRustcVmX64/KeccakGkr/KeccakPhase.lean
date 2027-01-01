module

public import NativeRustcVmX64.KeccakGkr.KeccakPhase.Call
import NativeRustcVm.Arrays.ReadLemmas
import all NativeRustcVm.Rodata

/-! `keccak_phase` forwards KECCAK's table evaluation to `verify_keccak` and preserves its
verdict. The phase changes no column claims. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakPhase NativeRustcVmX64.Transcript
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVm (Region InAny)
open NativeRustcVm.Layout (Same)
open LeanVM.Protocol.Verifier (opKeccak)
open NativeRustcVm.Tables (tableEvalBytes tableEvalsBytes valuesOff tableEvalsBytes_eq widthCap)

public section

private theorem cap_ok [Labels] {E : Env} {x : Sym} {n cap : Nat} (hx : (x.eval E).toNat = n)
    (hn : n ≤ cap) (hcap : cap + 1 < 2 ^ 64) :
    (SBool.cmp .ult .W64 x (.lit (cap + 1))).eval E = true := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult_eq_decide, hx,
    toNat_ofNat_lt hcap, decide_eq_true_eq]
  omega

private theorem count_at [Labels] {E : Env} {m : MachineData} {n o : Nat} {b : BitVec 64}
    (hm : E.mem0 = m.dmem) (hb : E.base 1 = b)
    (h : NativeRustcVm.WordAt m.dmem (off b o) n.toUInt64) (hlt : n < 2 ^ 64) :
    ((Sym.load 1 o 8).eval E).toNat = n := by
  simp only [Sym.eval]
  rw [load_of_wordAt (r := 1) (o := o) (by rwa [hb, hm])]
  simpa [Nat.toUInt64_eq, UInt64.toNat_ofNat'] using hlt

private theorem args_word [Labels] {m d : MachineData} {E : Env} {S : SState} {i : Nat} {v : Sym}
    (hm : Match E S d) (hb : E.regions[0]? = some (stackBelow m 48, 56))
    (hsp : rspOf d = stackBelow m 48) (hi : i < 2)
    (hw : ∀ j < 8, findWrite 0 (8 + 8 * i + j) S.mem = some (v, j)) : stackArg d i = v.eval E := by
  unfold stackArg
  rw [hsp, NativeRustcVm.wordOf_of_wordAt (wordAt_write hm hb (by omega) hw), UInt64.toBitVec_ofBitVec]

private theorem output_windows_length :
    (NativeRustcVm.Data.Item.bytes .keccakOutputWindows).length = 4096 := by decide +kernel

private theorem input_windows_length :
    (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length = 6400 := by decide +kernel

private theorem project_length : (rmfeProjectW.toList.flatMap NativeRustcVm.wordBytes).length = 128 := by
  rw [NativeRustcVm.length_wordsBytes]
  decide +kernel

private theorem rho_length : rhoBytes.length = 100 := by decide +kernel

private theorem embed_length : (rmfeEmbedW.toList.flatMap NativeRustcVm.wordBytes).length = 128 := by
  rw [NativeRustcVm.length_wordsBytes]
  decide +kernel

private theorem y_inv_length : (NativeRustcVm.Data.Item.bytes .yInv).length = 24 := by
  decide +kernel

variable [Host] {k : Nat}

/-- `keccak_phase` meets its contract given the contract of `verify_keccak`. -/
theorem keccakPhase_spec (hp : Placed code k)
    (hvk : ∀ a s inst values, Spec (Labels.label NativeRustcVmX64.Vm.VerifyKeccak.entryLabel)
      (VerifyKeccakPre a s inst values) (VerifyKeccakPost a s inst values))
    (a : Region) (s : TState) (layout : LayoutW) (evals : Array (Array EW × Array EW)) :
    Spec (Labels.label NativeRustcVmX64.Vm.KeccakPhase.entryLabel)
      (KeccakPhasePre a s layout evals) (KeccakPhasePost a s layout evals) := by
  intro m hpre
  rw [show Labels.label NativeRustcVmX64.Vm.KeccakPhase.entryLabel =
    Host.addrOf (k + NativeRustcVmX64.Vm.KeccakPhase.b0Offset) from
      hp.label NativeRustcVmX64.Vm.KeccakPhase.entry_at]
  obtain ⟨hS, hrc, hpj, hrh, hembed, hyinv, how, hiw, hts, hev, hlog, hpt, hmin, hval, hA, hgot⟩ := hpre
  change Areas m keccakPhaseStack (writes m)
    ([a, ⟨reg m .rdx, NativeRustcVm.Tables.tableEvalsBytes⟩] ++ keccakTables) at hA
  change GotAt m keccakPhaseStack
    ((writes m ++ ([a, ⟨reg m .rdx, NativeRustcVm.Tables.tableEvalsBytes⟩] ++ keccakTables)).map
      fun r ↦ (r.addr, r.size)) ["memcpy", "memset"] at hgot
  rw [tableEvalsBytes_eq] at hA hgot
  have hK : 5 < evals.size := by rw [hev.1]; decide +kernel
  have hget : evals.getD opKeccak (#[], #[]) = evals[5] := by
    rw [show opKeccak = 5 by decide, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hK,
      Option.getD_some]
  rw [hget] at hpt hval
  let inst := (evals[5]'hK).1
  let values := (evals[5]'hK).2
  have hKAt := hev.2 5 hK
  have hp0 : NativeRustcVm.BufEWAt m.dmem (off (reg m .rdx) lit% (5 * tableEvalBytes)) 30 inst.toList := hKAt.1
  have hv0 : NativeRustcVm.BufEWAt m.dmem (off (reg m .rdx) lit% (5 * tableEvalBytes + valuesOff)) lit% widthCap
    values.toList := by
    have h := hKAt.2
    rw [NativeRustcVm.addr_add_add] at h
    exact h
  have hi : inst.size ≤ 30 := by simpa only [Array.length_toList] using hp0.1
  have hv : values.size ≤ lit% widthCap := by simpa only [Array.length_toList] using hv0.1
  have hF : 48 ≤ keccakPhaseStack := by simp [keccakPhaseStack]
  have hFn := frame_noWrap hS hF
  have hFm := frame_mapped hS hF
  have hE := Areas.ok hA (r := evalRegion m) (by simp)
  have hEra := Areas.stack_read hA (r := evalRegion m) (by simp)
  let E := frameEnv m m 48 [(reg m .rdx, lit% tableEvalsBytes)] (fun _ ↦ 0)
    (Host.addrOf (k + NativeRustcVmX64.Vm.KeccakPhase.b0Offset + b0.length)).toBitVec
  have hwf : E.WF := frame_wf ⟨hFm, hFn⟩
    (fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact hE)
    (List.pairwise_pair.mpr (Apart.symm' (apart_frame (Apart.symm' hEra) hS.1 hF)))
  have hm : Match E entryS m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨match_rsp, known_ptr (i := 1) rfl rfl, trivial⟩ trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b0 hwf (fun _ _ ↦ rfl)
    hm fun st hm0 hpc ↦ ?_
  obtain ⟨hpro, hw, hrdi, hrsi, hrdx, hrcx, hr8, hr9, harg0, harg1⟩ := ok_b0
  have fr := Frame.of_prologue Frame.entry hwf hm0 hpro (by decide) (by decide)
  have hsp : rspOf st.data = stackBelow m 48 := by rw [fr.sp, off_zero]
  have hSame : NativeRustcVm.SameOutside m.dmem st.data.dmem ((frameR m).Holds) :=
    sameOutside_low hwf hm0 (r := 0) rfl (show 48 ≤ 56 by decide) hw
  have hpn : (pointLenS.eval E).toNat = inst.size := by
    exact count_at rfl (b := reg m .rdx) rfl
      (by simpa only [Array.length_toList] using hp0.2.1) (by omega)
  have hvn : (valuesLenS.eval E).toNat = values.size := by
    exact count_at rfl (b := reg m .rdx) rfl
      (by simpa only [Array.length_toList] using hv0.2.1) (by omega)
  have hcP := cap_ok hpn hi (by decide)
  have hcV := cap_ok hvn hv (by decide)
  have erdi : reg st.data .rdi = reg m .rdi := hm0.regs .rdi _ hrdi
  have ersi : reg st.data .rsi = reg m .rsi := hm0.regs .rsi _ hrsi
  have erdx : reg st.data .rdx = off (reg m .rdx) 26608 := by
    rw [NativeRustcX64.reg, hm0.regs .rdx _ hrdx, slicePtrS]
    change (if !(SBool.cmp .ult .W64 pointLenS (.lit 31)).eval E then 8#64 else _) = _
    rw [hcP]
    rfl
  have ercx : (reg st.data .rcx).toNat = inst.size := by
    rw [NativeRustcX64.reg, hm0.regs .rcx _ hrcx]
    change (if !(SBool.cmp .ult .W64 pointLenS (.lit 31)).eval E then 0#64 else _).toNat = _
    rw [hcP]
    exact hpn
  have er8 : reg st.data .r8 = off (reg m .rdx) 27336 := by
    rw [NativeRustcX64.reg, hm0.regs .r8 _ hr8, slicePtrS]
    change (if !(SBool.cmp .ult .W64 valuesLenS (.lit lit% (widthCap + 1))).eval E then 8#64 else _) = _
    rw [hcV]
    rfl
  have er9 : (reg st.data .r9).toNat = values.size := by
    rw [NativeRustcX64.reg, hm0.regs .r9 _ hr9, sliceLenS]
    change (if (SBool.cmp .ult .W64 valuesLenS (.lit lit% (widthCap + 1))).eval E then _ else 0#64).toNat = _
    rw [hcV]
    exact hvn
  have eSc : keccakScratch st.data = reg m .rcx := args_word hm0 rfl hsp (i := 0) (by decide) harg0
  have eOut : keccakOutArg st.data = reg m .r8 := args_word hm0 rfl hsp (i := 1) (by decide) harg1
  have keepR : ∀ r ∈ [a, evalRegion m] ++ keccakTables, Same m.dmem st.data.dmem r.addr r.size :=
    fun r hr ↦ frame_same hS hSame (Areas.ok hA (List.mem_append.mpr (.inr hr))).2
      (Apart.symm' (Areas.stack_read hA hr))
  have hEt := keepR (evalRegion m) (by simp)
  have hp1 := NativeRustcVm.Layout.BufEWAt.of_same hp0
    (hEt.sub (o := lit% (5 * tableEvalBytes)) (k := 728)
      (show lit% (5 * tableEvalBytes) + 728 ≤ lit% tableEvalsBytes by decide)) (by decide)
  have hv1 := NativeRustcVm.Layout.BufEWAt.of_same hv0
    (hEt.sub (o := lit% (5 * tableEvalBytes + valuesOff)) (k := lit% (tableEvalBytes - valuesOff))
      (show lit% (5 * tableEvalBytes + valuesOff) + lit% (tableEvalBytes - valuesOff) ≤ lit% tableEvalsBytes
        by decide)) (by decide)
  have ht1 : TStateAt st.data.dmem (reg m .rdi) a s := by
    apply hts.frame fr.kept _ hSame
    intro q hq
    let t : Region := ⟨reg m .rdi, tstateBytes⟩
    have htW : t ∈ writes m := by simp [t, writes, keccakWrites]
    have ht := (Areas.ok hA (List.mem_append.mpr (.inl htW))).2
    have ha := (Areas.ok hA (r := a) (by simp)).2
    have hf := hFn.mono (show 48 ≤ 56 by decide)
    exact ⟨NativeRustcVm.Apart.not_inRange
      (Apart.symm' (apart_frame_of hS (Areas.apart_stack hA htW))) hf ht hq,
      NativeRustcVm.Apart.not_inRange
        (Apart.symm' (apart_frame_of hS (Apart.symm' (Areas.stack_read hA (r := a) (by simp))))) hf ha hq⟩
  have hB := call_areas (inst := inst) (values := values) hS hA hgot fr.kept hsp hSame hi hv
  have hmin' : 4 ≤ inst.size := by simpa only [inst, hpt] using hmin
  have hCall : VerifyKeccakPre a s inst values st.data := by
    unfold VerifyKeccakPre
    dsimp only
    rw [erdi, ersi, erdx, er8, eSc, eOut]
    refine ⟨stackOk_callee hS fr.kept hsp le_rfl, hB.1,
      RcAt.callee hrc (keepR rcRegion (by simp [keccakTables])) hsp hS.1 le_rfl,
      NativeRustcVm.Layout.BytesAt.of_same hpj (keepR projectRegion (by simp [keccakTables]))
        (by rw [project_length]; exact le_rfl),
      NativeRustcVm.Layout.BytesAt.of_same hrh (keepR rhoRegion (by simp [keccakTables]))
        (by rw [rho_length]; exact le_rfl),
      NativeRustcVm.Layout.BytesAt.of_same hembed (keepR embedRegion (by simp [keccakTables]))
        (by rw [embed_length]; exact le_rfl),
      NativeRustcVm.Layout.BytesAt.of_same hyinv (keepR yInvRegion (by simp [keccakTables]))
        (by rw [y_inv_length]; exact le_rfl),
      NativeRustcVm.Layout.BytesAt.of_same how (keepR outputWindowsRegion (by simp [keccakTables]))
        (by rw [output_windows_length]; exact le_rfl),
      NativeRustcVm.Layout.BytesAt.of_same hiw (keepR inputWindowsRegion (by simp [keccakTables]))
        (by rw [input_windows_length]; exact le_rfl),
      ht1, ercx.symm, hpt, hmin', hi, ?_, er9.symm, hval, ?_, hB.2.1, hB.2.2⟩
    · simpa only [off, NativeRustcVm.addr_add_add] using hp1.2.2
    · simpa only [off, NativeRustcVm.addr_add_add] using hv1.2.2
  refine call_then hpc (hvk a s inst values) hCall fun st' hpc' hrsp' hpost ↦ ?_
  obtain ⟨hok, hR, hWR, hsv⟩ := hpost
  rw [ersi] at hok hR
  rw [erdi, eOut] at hR
  rw [erdi, eSc, eOut] at hWR
  have hCallWrites : ∀ q, InAny (⟨stackBelow st.data verifyKeccakStack, verifyKeccakStack⟩ :: writes m) q →
      InAny (⟨stackBelow m keccakPhaseStack, keccakPhaseStack⟩ :: writes m) q ∧
        ¬ NativeRustcVm.InRange (stackBelow m 48) 56 q := by
    rintro q ⟨r, hr, hq⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨hs, hf⟩ := inRange_callee hsp hS.2.1 hS.1 (n' := verifyKeccakStack) le_rfl hq
      exact ⟨⟨_, List.mem_cons_self, hs⟩, hf⟩
    · have hApart := apart_frame (Areas.apart_stack hA hr) hS.1 hF
      exact ⟨⟨r, List.mem_cons_of_mem _ hr, hq⟩,
        NativeRustcVm.Apart.not_inRange hApart (Areas.ok hA (List.mem_append.mpr (.inl hr))).2 hFn hq⟩
  have fr' := fr.call hsv hrsp' hWR (fun q hq ↦ (hCallWrites q hq).2) hFn (by decide)
  let E' := frameEnv m st'.data 48 [] (fun _ ↦ 0) 0
  have hwf' : E'.WF := frame_wf ⟨Mapped.keeps hFm fr'.kept, hFn⟩ nofun (List.pairwise_singleton _ _)
  have hm' : Match E' retS st'.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨fr'.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf' nofun
    (hpc'.trans (by rw [Nat.add_assoc]; rfl))
    hm' fun fin hfin hfinpc ↦ ?_
  obtain ⟨hepi, hax, hmem⟩ := ok_b1
  obtain ⟨hSaved, hRsp⟩ := Frame.epilogue fr' hwf' hfin hepi
  have hD := hfin.dmem_eq hwf' hmem
  have hAX : reg fin.data .rax = reg st'.data .rax := hfin.regs .rax _ hax
  have hRun : keccakPhase layout evals = verifyKeccakValues (reg m .rsi).toNat inst values := by
    unfold keccakPhase verifyKeccakValues
    rw [hget, ← hlog]
  simp only [PcOk, Sym.eval] at hfinpc
  refine .done _ ⟨hfinpc.trans (fr'.load_ret hS hF), hRsp, ?_⟩
  unfold KeccakPhasePost
  dsimp only
  rw [hRun]
  refine ⟨?_, by rw [hD]; exact hR, ?_, hSaved⟩
  · simpa only [OkAl, boolRet, hAX] using hok
  · unfold Writes
    rw [hD]
    apply NativeRustcVm.SameOutside.trans' (hSame.mono fun q hq ↦ ⟨_, List.mem_cons_self,
      inRange_frame_stack hS.2.1 hS.1 hF hq⟩)
    exact hWR.mono fun q hq ↦ (hCallWrites q hq).1

end

end NativeRustcVmX64.KeccakGkr.KeccakPhase
