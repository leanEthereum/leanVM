module

public import X86.Pilot.FvPGOpDisp

/-!
# `leanvm_fv_prove`'s guest: the dispatch's leaves and the step

`dStep`: a leaf of the case's walk; `opDisp`: from `A58` to `A92` or `Error::Guest` at 1102.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Pilot.FvPGuest
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **A leaf of the dispatch.** -/
theorem dStep (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat}
    {ops : List (List Nat)} {rest : List UInt8} {st : MachineState} (hA : A58 k K m i hd ops rest st) {t v : Nat}
    (hcs : Case rest.length (opW rest) t v) {lf : Leaf} (hdl : dLeaf t v lf = true) {st1 : MachineState}
    (hh : lf.Holds (E3 m st.data 0) k st1) {R : MachineState → Prop}
    (c92 : ∀ st', A92 k K m i hd ops rest st' → Eventually stepX R st')
    (cerr : ∀ st', At k K m 1102 (IErr M m .guest) st' → R st') : Eventually stepX R st1 := by
  obtain ⟨hm1, hcd, hpc1⟩ := hh
  have hB := hA.bd
  have hk := hB.kept
  have himg := FvPHd.img_at hpre hB.fr
  have hwf := E3_wf hpre hk himg 0
  have hE := envF hA 0
  unfold dLeaf at hdl
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hdl
  obtain ⟨⟨hsp, -⟩, hrest⟩ := hdl
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ hsp).trans ((E3_base _ _ _ 16).trans (BitVec.sub_add_cancel _ _))
  by_cases hs1 : lf.stop = .at 1094
  · rw [iteT hs1] at hrest
    simp only [Bool.and_eq_true] at hrest
    obtain ⟨⟨hww, -⟩, hf⟩ := hrest
    rw [hs1] at hpc1
    have hs : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 11808, 11816)]) := fw_of hm1 hwf hww rfl (by decide) rfl
    have hk1 := hm1.kept hwf
    have hB1 := bodyFW hpre hB st1.pc hsp1 hm1.df hs (by decide) hk1
    have hls1 := LS.keep hpre hA.ls hs (by decide) hk1
    have hown := own_ls (K := K) hpre hls1 (hk.trans hk1) (by rw [hm1.df]; exact hB.df.trans hpre.stk.df)
    have hfail : rest.length < 48 ∨ (48 ≤ rest.length ∧ opOk (opW rest) = false) := by
      rcases fails_sem hcs hE hcd hf with h | h
      · exact .inl h
      · by_cases h48 : rest.length < 48
        · exact .inl h48
        · exact .inr ⟨by omega, h⟩
    have hans : ans M m = .error .guest := FvPHd.ans_guest (ops_none hA.ls.run hA.ls.lt (opR_none hfail))
    exact Eventually.mono (errOp hp hpre (specs hc) (oc := word st1.data.dmem (fa m 480))
      (op := word st1.data.dmem (fa m 488)) ⟨hpc1, hB1, hown, wsO_at _⟩ hans) fun st' h => cerr st' h
  rw [iteF hs1] at hrest
  by_cases hs2 : lf.stop = .at 92
  · rw [iteT hs2] at hrest
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hrest
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmem, hrbp⟩, hr12⟩, hr13⟩, hregs⟩, ha⟩, h5⟩, h6⟩, hv⟩ := hrest
    rw [hs2] at hpc1
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
    obtain ⟨h48, hopok, ht, ht6, v3, v5, hv'⟩ := ok_sem hcs hE hcd ha h5 h6 hv
    have hregs' := regs_of hm1 hregs (opW_lt rest) (hE.ld h48) (ld8 hA h48 0) ht ht6 v3 v5 hv'
    exact c92 st1 ⟨hpc1, body_same hB st1.pc hd1 hsp1 hm1.df, hA.ls.dmem hd1,
      (hm1.regs .rbp _ hrbp).trans (hA.rbp.trans (by rw [hd1])), (hm1.regs .r12 _ hr12).trans hA.r12,
      (hm1.regs .r13 _ hr13).trans hA.r13, h48, hopok, by rw [hd1]; exact hA.rd h48, hregs'⟩
  · rw [iteF hs2] at hrest
    exact (ref_sem hcs hE hcd hrest).elim

/-- **An instruction's dispatch** (58 to 92 or the error). -/
theorem opDisp (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat}
    {ops : List (List Nat)} {rest : List UInt8} {st : MachineState} (hA : A58 k K m i hd ops rest st)
    {R : MachineState → Prop} (c92 : ∀ st', A92 k K m i hd ops rest st' → Eventually stepX R st')
    (cerr : ∀ st', At k K m 1102 (IErr M m .guest) st' → R st') : Eventually stepX R st := by
  obtain ⟨t, v, hcs⟩ := case_ex rest.length (opW rest)
  obtain ⟨hv4, htv⟩ := hcs.v4
  have hok := wd_ok t hcs.t7 v hv4 htv
  have hB := hA.bd
  have himg := FvPHd.img_at hpre hB.fr
  have hwf := E3_wf hpre hB.kept himg 0
  rcases hw0 : wd t v with _ | lv
  · rw [hw0] at hok; exact absurd hok Bool.false_ne_true
  rw [hw0] at hok
  have hall := List.all_eq_true.mp hok
  refine walk_cases hp hw0 hwf (fun lf hlf => ?_) hA.pc (mD hpre hA 0 hcs)
    fun lf hlf st1 hh => dStep hp hc hpre hA hcs (hall lf hlf) hh c92 cerr
  have hd := hall lf hlf
  cases hs : lf.stop with
  | call l j => simp [dLeaf, hs] at hd
  | _ => trivial

end

end

end X86.Pilot.FvPG
