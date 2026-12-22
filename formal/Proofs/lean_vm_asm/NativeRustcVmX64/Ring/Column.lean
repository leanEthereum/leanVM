module

public import NativeRustcVmX64.Ring.Column.Exec
public import NativeRustcVmX64.Ring.Stack
public meta import NativeRustcVmX64.Ring.Column.Exec
public meta import NativeRustcVmX64.Spec.Ring

/-! # `column_weight` on x86-64

The function clears its 66 cubic stack-point slots and calls `stack_point`. On success, `eq_eval`
writes the 24-byte value directly into the option payload; both branches then store the tag.
-/

namespace NativeRustcVmX64.Ring.Column

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ColumnWeight NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (EWAt Mapped)

set_option linter.concreteInstances false

private abbrev fb (m : MachineData) := stackBelow m 1600
private abbrev out (m : MachineData) := reg m .rdi
private abbrev args (m : MachineData) := rspOf m + 8#64
private abbrev env (m d : MachineData) (ret : BitVec 64) :=
  frameEnv m d 1600 [(args m, 16), (out m, 32)] (ret := ret)
private abbrev CFrame (m : MachineData) (o : Nat) (d : MachineData) := Frame m 1600 slots o d

private theorem frame_le : 1600 ≤ columnWeightStack := Nat.le_add_right ..
private theorem sp_le : 1600 + stackPointStack ≤ columnWeightStack :=
  Nat.add_le_add_left (Nat.le_max_left ..) _
private theorem eq_le : 1600 + eqEvalStack ≤ columnWeightStack :=
  Nat.add_le_add_left (Nat.le_max_right ..) _
private theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 1600 := by native_decide

private theorem wf {m d : MachineData} {ret : BitVec 64} (h : ColumnWeightPre m)
    (hk : Kept m.dmem d.dmem) : (env m d ret).WF := by
  obtain ⟨hst, hargs, _, _, ⟨ho, hos, hoa⟩, _⟩ := h
  have hap := apart_frame hos hst.1 frame_le
  exact frame_wf ⟨Mapped.keeps (frame_mapped hst frame_le) hk, frame_noWrap hst frame_le⟩
    (rest2_ok (args_readable hargs (by native_decide)) ho hk)
    (pairwise3 (args_apart hst hargs (by native_decide) frame_le) hap.symm hoa.symm)

section
variable [Labels]

private theorem alias_arg {m d : MachineData} {ret : BitVec 64} (j : Nat) :
    (Sym.ptr 0 ((1608 + j : Nat) : Int)).eval (env m d ret) =
      (env m d ret).base 1 + BitVec.ofInt 64 (j : Int) := by
  rw [eval_ptr0, BitVec.ofInt_natCast,
    show 1608 + j = 1600 + (8 + j) by omega, frame_add, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

private theorem mid_match {m d : MachineData} {ret : BitVec 64} (hf : CFrame m 8 d)
    (hrbx : reg d .rbx = out m) : Match (env m d ret) midS d :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.rsp_eval, known_ptr rfl hrbx, trivial⟩
    trivial trivial ⟨alias_arg 8, alias_arg 0, trivial⟩

end

private theorem keep_tail {m d d' : MachineData} {R : BitVec 64 → Prop}
    (hf : CFrame m 0 d) (hs : Saved d d') (hrsp : rspOf d' = rspOf d + 8#64)
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem R)
    (miss : ∀ j, 1592 ≤ j → j < 1608 → ¬ R (off (fb m) j)) : CFrame m 8 d' := by
  refine Frame.call_slots hf hs hrsp hso (fun p hp i hi ↦ ?_) (fun j hj ↦ miss _ (by omega) (by omega))
  simp only [slots, List.mem_singleton] at hp
  subst p
  exact miss _ (by omega) (by omega)

private theorem keep_after_word {a : BitVec 64} {N : Nat} {d d' : DataMem} {bs : List UInt8}
    (hn : NativeRustcVm.NoWrap a N) (hlen : 8 + bs.length ≤ N)
    (h : NativeRustcVm.BytesAt d (off a 8) bs)
    (hs : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange a 8)) :
    NativeRustcVm.BytesAt d' (off a 8) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside h hs (fun i hi hr ↦ ?_)
  rw [off_add] at hr
  exact NativeRustcVm.not_inRange_sub hn (o := 0) (m := 8) (i := 8 + i) (by omega)
    (by omega) (.inr (by omega)) (by rw [BitVec.add_zero]; exact hr)

variable [Host]

private theorem return_tag {m d : MachineData} {st : MachineState} {S : SState} {next : Int64}
    {tag : Nat} {v : Option EW} (h : ColumnWeightPre m) (hf : CFrame m 8 d)
    (hmid : Changes m d columnWeightStack (out m) 32)
    (hm : Match (env m d 0) S st.data) (hpc : PcOk (env m d 0) (.ret (.load 0 1600 8)) next st)
    (he : EpiOk 1600 slots S = true)
    (ht : ∀ i < 8, findWrite 2 i S.mem = some (.lit tag, i))
    (hws : ∀ w ∈ S.mem, w.r = 2 ∧ w.off + w.n ≤ 8)
    (hv : ∀ d' : MachineData, NativeRustcVm.WordAt d'.dmem (out m) tag.toUInt64 →
      NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (out m) 8) →
      OptEWAt d'.dmem (out m) v)
    (hval : ∀ d' : MachineData, OptEWAt d'.dmem (out m) v →
      OptEWAt d'.dmem (out m)
        (if (reg m .r8).toNat + ((reg m .r9).toNat - (reg m .rsi).toNat) ≤ stackPointOut then
          some (StackWeight.eval (.eq (stackPoint (placementArg m) (slice m (reg m .rcx) (reg m .r8))
            (reg m .r9).toNat)) (slice m (stackArg m 0) (stackArg m 1))) else none)) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ColumnWeightPost m st.data := by
  have hwf := wf (ret := 0) h hf.kept
  obtain ⟨hsaved, hrsp⟩ := Frame.epilogue hf hwf hm he
  have htag := wordAt_write hm (r := 2) (o := 0) rfl (by native_decide)
    (fun i hi ↦ by rw [Nat.zero_add]; exact ht i hi)
  change NativeRustcVm.WordAt st.data.dmem (off (out m) 0) tag.toUInt64 at htag
  rw [off_zero] at htag
  have hs := sameOutside_low hwf hm (r := 2) rfl (by native_decide) hws
  refine ⟨hpc.trans (hf.load_ret h.1 frame_le), hrsp, hval _ (hv _ htag hs), ?_, hsaved⟩
  intro p hp
  exact (hs p (fun hr ↦ hp (.inl (inRange_le hr (by native_decide))))).trans (hmid p hp)

/-- `column_weight` meets its contract. The equality evaluator writes after reading both inputs,
so the output may overlap `x` just as permitted by the caller contract. -/
public theorem columnWeight_spec {k : Nat} (hp : Placed code k)
    (hsp : Spec (Labels.label NativeRustcVmX64.Vm.StackPoint.entryLabel) StackPointPre StackPointPost)
    (hee : Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel)
      (fun m ↦ StackOk m eqEvalStack ∧ SliceOk m (reg m .rsi) (reg m .rdx) eqEvalStack ∧
        SliceOk m (reg m .rcx) (reg m .r8) eqEvalStack ∧ EWResultOk m eqEvalStack) EqEvalPost) :
    Spec (Labels.label entryLabel) ColumnWeightPre ColumnWeightPost := by
  intro m h
  have hdata := h
  obtain ⟨hst, hargs, hpt, hx, ⟨ho, hos, _⟩, hlt⟩ := hdata
  have hn := hst.1
  have cap_bytes : 24 * stackPointOut = 1584 := rfl
  have hfb : (fb m).toNat = (rspOf m).toNat - 1600 :=
    stackBelow_toNat (Nat.le_trans frame_le hn)
  have hfb8 : (off (fb m) 8).toNat = (fb m).toNat + 8 := toNat_off (by
    have hb := frame_noWrap hst frame_le
    change (fb m).toNat + 1608 ≤ 2 ^ 64 at hb
    omega)
  have hfnw := frame_noWrap hst frame_le
  have hmapped := frame_mapped hst frame_le
  have hfBnd : (fb m).toNat + 1608 ≤ 2 ^ 64 := hfnw
  have hoBnd : (out m).toNat + 32 ≤ 2 ^ 64 := ho.2
  have hof := apart_frame hos hn frame_le
  let r0 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let r2 := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have hm0 : Match (env m m r0) entryS m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨match_rsp, known_ptr rfl rfl, trivial⟩
      trivial trivial trivial
  unfold entryLabel
  rw [hp.label entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 (wf h fun _ h ↦ h)
    (fun _ _ ↦ rfl) hm0 fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hw1, hdi, hsi, hdx, hcx, h8, h9, hb⟩ := prologue_facts
  have hf1 : CFrame m 0 s1.data := Frame.of_prologue Frame.entry (wf h fun _ h ↦ h) hm1 hpro slots_le (by native_decide)
  have hsp1 : rspOf s1.data = fb m := by rw [hf1.sp, off_zero]
  have hs1 : NativeRustcVm.SameOutside m.dmem s1.data.dmem
      (NativeRustcVm.InRange (stackBelow m columnWeightStack) columnWeightStack) :=
    (sameOutside_low (wf h fun _ h ↦ h) hm1 (r := 0) rfl (by native_decide) hw1).mono
      (fun _ hr ↦ frame_in hst frame_le hr)
  have e1di : reg s1.data .rdi = reg m .rsi := hm1.regs .rdi _ hdi
  have e1si : reg s1.data .rsi = reg m .rdx := hm1.regs .rsi _ hsi
  have e1dx : reg s1.data .rdx = reg m .rcx := hm1.regs .rdx _ hdx
  have e1cx : reg s1.data .rcx = reg m .r8 := hm1.regs .rcx _ hcx
  have e18 : reg s1.data .r8 = reg m .r9 := hm1.regs .r8 _ h8
  have e19 : reg s1.data .r9 = off (fb m) 8 := (hm1.regs .r9 _ h9).trans (eval_ptr0 8)
  have e1b : reg s1.data .rbx = out m := (hm1.regs .rbx _ hb).trans (eval_ptr rfl)
  have hpre1 : StackPointPre s1.data := by
    unfold StackPointPre
    rw [e1dx, e1cx, e19]
    refine ⟨stackOk_callee hst hf1.kept hsp1 sp_le,
      ⟨⟨Mapped.keeps hpt.1.1 hf1.kept, hpt.1.2⟩, apart_callee hpt.2 hsp1 hn sp_le⟩,
      ⟨Mapped.keeps (Mapped.sub hmapped (by native_decide)) hf1.kept, NativeRustcVm.NoWrap.sub hfnw (by native_decide)⟩,
      ?_, ?_, hlt⟩
    · unfold OffStack
      have hN := Nat.le_trans sp_le hn
      rw [stackBelow_callee hsp1 hN]
      have hb := stackBelow_toNat (m := m) hN
      unfold Apart
      rw [hb, hfb8, hfb, cap_bytes]
      omega
    · have hptf : Apart (reg m .rcx) (24 * (reg m .r8).toNat) (fb m) 1608 :=
        apart_frame hpt.2 hn frame_le
      exact (NativeRustcVm.Apart.mono_right hptf (by rw [hfb8]; omega)
        (by rw [hfb8, cap_bytes]; omega)).symm
  refine call_then hpc1 hsp hpre1 fun s2 hpc2 hrsp2 ⟨hres, hs2, hsv2⟩ ↦ ?_
  rw [e1di, e1si, e1dx, e1cx, e18, e19] at hres
  rw [e19] at hs2
  have hf2 : CFrame m 8 s2.data := keep_tail hf1 hsv2 hrsp2 hs2 (by
    intro j hj hj' hR
    rcases hR with hR | hR
    · exact NativeRustcVm.not_inRange_sub hfnw (by native_decide) hj' (.inr (by rw [cap_bytes]; omega)) hR
    · exact not_callee hst hsp1 sp_le hj' hR)
  have hs2' : NativeRustcVm.SameOutside m.dmem s2.data.dmem
      (NativeRustcVm.InRange (stackBelow m columnWeightStack) columnWeightStack) :=
    same_trans hs1 hs2 fun p hp ↦ hp.elim
      (fun hr ↦ frame_in hst frame_le (inRange_of_off (hfnw.mono (by native_decide)) (by native_decide) hr))
      (callee_in hst hsp1 sp_le)
  have e2b : reg s2.data .rbx = out m := (hsv2.1 .rbx rfl).trans e1b
  have hwf2 := wf (ret := r2) h hf2.kept
  have hb1 : s2.pc = Host.addrOf (k + b1Offset) := by
    change s2.pc = Host.addrOf (k + b0Offset + b0.length) at hpc2
    exact hpc2.trans (by rw [Nat.add_assoc, b0_next])
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf2 nofun hb1 (mid_match hf2 e2b)
    fun s3 hm3 hpc3 ↦ ?_
  have hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 1))).eval (env m s2.data r2) =
      !(reg s2.data .rax == 1#64) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs, low_W64]
  by_cases hfit : (reg m .r8).toNat + ((reg m .r9).toNat - (reg m .rsi).toNat) ≤ stackPointOut
  · rw [ite_eq_left hfit] at hres
    obtain ⟨hrax, hlen, hz⟩ := hres
    have hb2 : s3.pc = Host.addrOf (k + b2Offset) := by
      simpa only [PcOk, hc, hrax, show (!(1#64 == 1#64)) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, Nat.add_assoc, b1_next] using hpc3
    refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf2 (fun _ _ ↦ rfl) hb2 hm3
      fun s4 hm4 hpc4 ↦ ?_
    obtain ⟨hmid, hw4, hdi, hsi, hdx, hcx, h8, hb⟩ := eqCall_facts
    have hf4 : CFrame m 0 s4.data := Frame.of_block hf2 hwf2 hm4 hmid slots_le
    have hsp4 : rspOf s4.data = fb m := by rw [hf4.sp, off_zero]
    have hs4 := sameOutside_low hwf2 hm4 (r := 0) rfl (by native_decide) hw4
    have hs4' := same_trans hs2' hs4 (fun _ hr ↦ frame_in hst frame_le (inRange_le hr (by native_decide)))
    have e4di : reg s4.data .rdi = off (out m) 8 := hm4.regs .rdi _ hdi
    have e4si : reg s4.data .rsi = off (fb m) 8 := (hm4.regs .rsi _ hsi).trans (eval_ptr0 8)
    have e4dx : reg s4.data .rdx = reg s2.data .rdx := hm4.regs .rdx _ hdx
    have e4cx : reg s4.data .rcx = stackArg m 0 := (hm4.regs .rcx _ hcx).trans
      (argWord (env := env m s2.data r2) (i := 0) hst hargs (by native_decide) hs2' rfl rfl (by native_decide))
    have e48 : reg s4.data .r8 = stackArg m 1 := (hm4.regs .r8 _ h8).trans
      (argWord (env := env m s2.data r2) (i := 1) hst hargs (by native_decide) hs2' rfl rfl (by native_decide))
    have e4b : reg s4.data .rbx = out m := (hm4.regs .rbx _ hb).trans (eval_ptr rfl)
    have hlen' : 24 * (reg s2.data .rdx).toNat ≤ 1584 := by rw [hlen]; exact Nat.mul_le_mul_left 24 hfit
    have heqpre : StackOk s4.data eqEvalStack ∧ SliceOk s4.data (reg s4.data .rsi) (reg s4.data .rdx) eqEvalStack ∧
        SliceOk s4.data (reg s4.data .rcx) (reg s4.data .r8) eqEvalStack ∧ EWResultOk s4.data eqEvalStack := by
      unfold SliceOk Readable OffStack EWResultOk
      rw [e4di, e4si, e4dx, e4cx, e48]
      refine ⟨stackOk_callee hst hf4.kept hsp4 eq_le,
        ⟨⟨Mapped.keeps (Mapped.sub hmapped (by omega)) hf4.kept, NativeRustcVm.NoWrap.sub hfnw (by omega)⟩, ?_⟩,
        ⟨⟨Mapped.keeps hx.1.1 hf4.kept, hx.1.2⟩, apart_callee hx.2 hsp4 hn eq_le⟩,
        ⟨⟨Mapped.keeps (Mapped.sub ho.1 (by native_decide)) hf4.kept, NativeRustcVm.NoWrap.sub ho.2 (by native_decide)⟩, ?_⟩⟩
      · have hN := Nat.le_trans eq_le hn
        rw [stackBelow_callee hsp4 hN]
        have hb := stackBelow_toNat (m := m) hN
        unfold Apart
        rw [hb, hfb8, hfb]
        omega
      · have ho' : Apart (out m) 32 (stackBelow s4.data eqEvalStack) (eqEvalStack + 8) :=
          apart_callee hos hsp4 hn eq_le
        have hpN := toNat_off (b := out m) (j := 8) (by omega)
        exact NativeRustcVm.Apart.mono ho' (by rw [hpN]; omega) (by rw [hpN]) le_rfl le_rfl
    let z := stackPoint (placementArg m) (slice m (reg m .rcx) (reg m .r8)) (reg m .r9).toNat
    have hzn : z.toList.length = (reg s2.data .rdx).toNat := by
      rw [hlen]
      simp [z, stackPoint, selectorPoint, slice, placementArg]
    have hz2 : NativeRustcVm.EWsAt s2.data.dmem (off (fb m) 8) z.toList := by
      rwa [slice_keep hst hs1 hpt] at hz
    have hz4 : NativeRustcVm.EWsAt s4.data.dmem (off (fb m) 8) z.toList :=
      keep_after_word hfnw (by rw [NativeRustcVm.length_ewsBytes, hzn]; omega) hz2 hs4
    have hzs : slice s4.data (reg s4.data .rsi) (reg s4.data .rdx) = z := by
      unfold slice
      rw [e4si, e4dx, ← hzn, NativeRustcVm.ewsOf_of_ewsAt hz4]
    refine call_then hpc4 hee heqpre fun s5 hpc5 hrsp5 ⟨hval, hs5, hsv5⟩ ↦ ?_
    rw [e4di, hzs, e4cx, e48, slice_keep hst hs4' hx] at hval
    rw [e4di] at hs5
    have hsub : ∀ p, NativeRustcVm.InRange (off (out m) 8) 24 p → NativeRustcVm.InRange (out m) 32 p :=
      fun _ hp ↦ inRange_of_off ho.2 (by native_decide) hp
    have hf5 : CFrame m 8 s5.data := keep_tail hf4 hsv5 hrsp5 hs5 (by
      intro j _ hj hr
      rcases hr with hr | hr
      · exact hof.not_inRange ho.2 hfnw (hsub _ hr) (inRange_off_self hj (by native_decide))
      · exact not_callee hst hsp4 eq_le hj hr)
    have hs5' : Changes m s5.data columnWeightStack (out m) 32 := fun p hp ↦
      (hs5 p fun hr ↦ hp (hr.elim (fun hr ↦ .inl (hsub p hr)) (fun hr ↦ .inr (callee_in hst hsp4 eq_le hr)))).trans
      (hs4' p fun hr ↦ hp (.inr hr))
    have e5b := (hsv5.1 .rbx rfl).trans e4b
    have hb3 : s5.pc = Host.addrOf (k + b3Offset) := by simpa only [Nat.add_assoc, b2_next] using hpc5
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 (wf h hf5.kept) nofun hb3
      (mid_match (ret := 0) hf5 e5b) fun s6 hm6 hpc6 ↦ .done _ ?_
    obtain ⟨he, ht, hw⟩ := after_eq run_b3 ▸ some_facts
    refine return_tag h hf5 hs5' hm6 hpc6 he ht hw (v := some _) (fun _ htag hsame ↦ ⟨htag, ?_⟩)
      (fun _ hr ↦ by simpa only [ite_eq_left hfit] using hr)
    exact keep_after_word ho.2 (by rw [NativeRustcVm.length_ewBytes]) hval hsame
  · rw [ite_eq_right hfit] at hres
    have hb4 : s3.pc = Host.addrOf (k + b4Offset) := by
      simpa only [PcOk, hc, hres, show (!(0#64 == 1#64)) = true from rfl, ↓reduceIte,
        hp.label (j := b4Offset) label_1_at] using hpc3
    have hf3 : CFrame m 8 s3.data := Frame.of_block hf2 hwf2 hm3 (by native_decide) slots_le
    have hd3 := hm3.dmem_eq hwf2 (by native_decide)
    have hs3 : Changes m s3.data columnWeightStack (out m) 32 := fun p hp ↦ by
      rw [hd3]; exact hs2' p fun hr ↦ hp (.inr hr)
    have e3b : reg s3.data .rbx = out m := (hm3.regs .rbx (.ptr 2 0) rfl).trans (eval_ptr rfl)
    refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 (wf h hf3.kept) nofun hb4
      (mid_match (ret := 0) hf3 e3b) fun s4 hm4 hpc4 ↦ .done _ ?_
    obtain ⟨he, ht, hw⟩ := after_eq run_b4 ▸ none_facts
    exact return_tag h hf3 hs3 hm4 hpc4 he ht hw (v := none) (fun _ ht _ ↦ ht)
      (fun _ hr ↦ by simpa only [ite_eq_right hfit] using hr)

end NativeRustcVmX64.Ring.Column
