module

public import X86.Pilot.RdStrGrow2

/-!
# `bytes::Reader::string`: the head's walk

`toStGrow`: the vector full, `grow_amortized`'s contract, then the walk back (`wG`, its trap refuted by `Ok`) to the
store. `headStep`: the head to `None`'s returns or the store.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

variable [AllocModel] [XHostV]

/-- The environment back from `grow_amortized`: the frame. -/
abbrev EG (m d : MachineData) : Env := Env.ofMachine d [(B m, 88)] (fun _ => 0) 0

/-- **The vector full**: `grow_amortized`, then the store. -/
theorem toStGrow {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN) {m : MachineData} (hpre : Pre m)
    {i : Nat} {st st1 : MachineState} (hH : H k m i st) (hm1 : Match (EH k m st.data i) wH.S2 st1.data)
    (hpc1 : Stop.Ok (EH k m st.data i) k st1 (.call gaL 49)) (hfull : i = capAt st.data.dmem (hv m))
    (hb : ¬128 ≤ (byteAt m i).toNat) : Eventually stepX (St k m i) st1 := by
  obtain ⟨hwf, -⟩ := EH_ok hpre hH
  have hM := hH.lp.mem
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  ok_split wH_ok with h0o h0pop h0sp h0ww h0rg h1o h1pop h1sp h1di h1ww h1rg h2di h2si h2dx h2cx h2r8 h2sp h2bp
    h2kp h2ret h2ww h2rg h3kp h3bp h3r15 h3sp h3mem
  have hr15 : wH.S2.reg .r15 = some (.ptr 0 8) := beq_iff_eq.mp wH_r15
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
    have h := hm1.sameOutside_range hwf h2ww (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl (hBn.mono (by decide))
      (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hrsp : rspOf st1.data = B m := (reg_of hm1 h2sp).trans ((eval_ptr rfl 0).trans (add_ofNat_zero _))
  have hdi : reg st1.data .rdi = hv m := (reg_of hm1 h2di).trans (eval_ptr rfl 8)
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 i := (reg_of hm1 h2si).trans hH.lp.r14
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 1 := reg_of hm1 h2dx
  have hcx : reg st1.data .rcx = BitVec.ofNat 64 1 := reg_of hm1 h2cx
  have hr8 : reg st1.data .r8 = BitVec.ofNat 64 1 := reg_of hm1 h2r8
  have hdf : st1.data.df = false := hm1.df.trans (hH.lp.df.trans hpre.stk.df)
  have hpreG := growPreG hpre hM hH.lp.lt hfull hrsp hdi hsi hdx hcx hr8 hf1 hk1 hdf
  refine call_leaf (env := EH k m st.data i) hpc1 hgr hpreG fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hM2, hws2, hroom, hsv⟩ := growMem hpre hM hfull hH.lp.words hrsp hdi hr8 hf1 hk1 hpreG hq2
  obtain ⟨hBm2, -⟩ := B_ok hpre hM2.kept
  have hwfG : (EG m st2.data).WF := Env.wf_of ⟨⟨hBm2, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have h15 : reg st2.data .r15 = B m + BitVec.ofNat 64 8 :=
    (hsv.1 .r15 rfl).trans ((reg_of hm1 hr15).trans (eval_ptr rfl 8))
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hrsp])
  have hmG : Match (EG m st2.data) RdStrWalks.SG st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨h15.trans (eval_ptr rfl 8).symm, hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hax : reg st2.data .rax = BitVec.allOnes 64 := hq2.2
  ok_split wG_ok with g1ax g1kp g1r15 g1sp g1mem
  refine walk_then hp RdStrWalks.wG hwfG (by walk_ret) hpc2 hmG ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h1 : (!(CmpOp.apply .eq .W64 (reg st2.data .rax) (BitVec.ofNat 64 18446744073709551615))) = true := hc.1
    rw [hax] at h1
    exact absurd h1 (by decide)
  have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwfG g1mem
  have hkp : ∀ q, q ∈ [Reg64.rbx, .r12, .r13, .r14] → reg st3.data q = reg st.data q := by
    intro q hq
    have h1 : q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl <;> simp
    have h2 : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl
    exact (reg_all hm3 g1kp h1).trans ((hsv.1 q h2).trans (reg_all hm1 h2kp hq))
  refine ⟨hpc3, ⟨hH.lp.lt, hH.lp.le, (reg_of hm3 g1sp).trans (eval_ptr rfl 8),
    (reg_of hm3 g1r15).trans (eval_ptr rfl 8), (hkp .rbx (by simp)).trans hH.lp.rbx,
    (hkp .r12 (by simp)).trans hH.lp.r12, (hkp .r13 (by simp)).trans hH.lp.r13, (hkp .r14 (by simp)).trans hH.lp.r14,
    by rw [hd3]; exact hws2, hm3.df.trans (hsv.2.2.trans (hm1.df.trans hH.lp.df)), by rw [hd3]; exact hM2⟩,
    ?_, ?_, u8_lt.mpr (by omega), by rw [hd3]; exact hroom⟩
  · rw [show reg st3.data .rax = _ from reg_of hm3 g1ax, hd3]
    show (EG m st2.data).load 0 16 8 = _
    rw [load_eq (r := 0) rfl hBm2 (by decide)]
    unfold ptrAt hv
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [show reg st3.data .rbp = _ from (reg_all hm3 g1kp (q := .rbp) (by simp)).trans
      ((hsv.1 .rbp rfl).trans (reg_of hm1 h2bp))]
    exact bS_low hpre hH

/-- **The head**: `None`'s returns, or the store. -/
theorem headStep {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN)
    (hfree : Spec (Labels.label freeL) FreePre FreePost) {m : MachineData} (hpre : Pre m) {i : Nat}
    {st : MachineState} (hH : H k m i st) : Eventually stepX (fun st' => Ret m st' ∨ St k m i st') st := by
  obtain ⟨hwf, hm⟩ := EH_ok hpre hH
  have e1 := cap_cmp hpre hH
  have e2 := msb_cmp hpre hH
  have e3 := full_cmp hpre hH
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have c1 : (SBool.cmp .eq .W64 (.load 0 8 8) (.lit 0)).eval (EH k m st.data i) = true := hc.1
    have c2 : (SBool.msb .W8 (.bin .and .W8 bS bS)).eval (EH k m st.data i) = true := hc.2.1
    rw [e1] at c1
    rw [e2] at c2
    simp only [decide_eq_true_eq] at c1 c2
    exact .done _ (.inl (retCap0 hpre hH hm' hpc' c1 c2))
  · have c1 : (SBool.cmp .eq .W64 (.load 0 8 8) (.lit 0)).eval (EH k m st.data i) = false := hc.1
    have c2 : (SBool.msb .W8 (.bin .and .W8 bS bS)).eval (EH k m st.data i) = true := hc.2.1
    rw [e1] at c1
    rw [e2] at c2
    simp only [decide_eq_false_iff_not] at c1
    simp only [decide_eq_true_eq] at c2
    exact Eventually.mono (retFree hfree hpre hH hm1 hpc1 c1 c2) fun _ h => .inl h
  · have c1 : (SBool.cmp .eq .W64 (.reg .r14) (.load 0 8 8)).eval (EH k m st.data i) = true := hc.1
    have c2 : (SBool.msb .W8 (.bin .and .W8 bS bS)).eval (EH k m st.data i) = false := hc.2.1
    rw [e3] at c1
    rw [e2] at c2
    simp only [decide_eq_true_eq] at c1
    simp only [decide_eq_false_iff_not] at c2
    exact Eventually.mono (toStGrow hp hgr hpre hH hm1 hpc1 c1 c2) fun _ h => .inr h
  · have c1 : (SBool.cmp .eq .W64 (.reg .r14) (.load 0 8 8)).eval (EH k m st.data i) = false := hc.1
    have c2 : (SBool.msb .W8 (.bin .and .W8 bS bS)).eval (EH k m st.data i) = false := hc.2.1
    rw [e3] at c1
    rw [e2] at c2
    simp only [decide_eq_false_iff_not] at c1 c2
    exact .done _ (.inr (toSt hpre hH hm' hpc' c1 c2))

end

end X86.Pilot.RdStr
