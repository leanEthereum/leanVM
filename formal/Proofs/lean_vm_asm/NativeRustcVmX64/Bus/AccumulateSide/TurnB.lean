module

public import NativeRustcVmX64.Bus.AccumulateSide.TPre
public import Bridge.NativeRustcVmX64.Code.Vm.BlockForm.Names
public import NativeRustcVmX64.Sumcheck.Plain.Exec
import NativeRustcVm.Bus.Tuples

/-! Read the current block and build its form in the caller's scratch buffer. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

abbrev tableAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

theorem tableAl_false [Labels] {env : Env} (h : (env.regs .rax).toNat % 256 = 1) :
    tableAl.eval env = false := by
  change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .rax) (env.regs .rax)) 0#64 = false
  rw [NativeRustcVmX64.Sumcheck.testAl_eq, h]
  rfl

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

omit [Host] in
private theorem owner_branch_false {x : BitVec 64} (hx : x.toNat < 6) :
    (!(CmpOp.apply .ult .W64 x 5#64) && !(CmpOp.apply .eq .W64 x 5#64)) = false := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h5 : x.toNat < 5
  · simp [h5]
  · have : x = 5#64 := BitVec.eq_of_toNat_eq (by simp; omega)
    simp [this]

abbrev blkT (m0 : MachineData) (j : Nat) := off (reg m0 .r8) (16*j)

theorem table_block_input (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length) :
    In m0 (blkT m0 j) 16 := In.sub h.blocksIn (by omega) (by native_decide)

private theorem block_alias (h : Pre L rows bl Fm SL m0) {j : Nat} {m : MachineData}
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {D : List (Sym × Nat)}
    (hs : St m0 (outs m0) (TV h j) D 8 m)
    (hb : (Lw 144, 7) ∈ D) (hi : (Rg .r15, 9) ∈ D) :
    BinOp.apply .add .W64 ((envRo m0 m rest ret).load 0 152 8) (m.regs.get64 .r15) = blkT m0 j := by
  rw [table_add64, table_load hs.hd hb, hs.hd.reg hi]
  rfl

/-- `b15` and `b18` share the AL failure check. -/
theorem table_pass (h : Pre L rows bl Fm SL m0) {ds : List Directive} {i : Nat}
    (hi : ds.IsInfixAt Host.prog i) {S : SState} {l : Label}
    (hrun : exec ds fS = some (S, .cond tableAl l))
    {j : Nat} {m : MachineData} {D : List (Sym × Nat)}
    (hs : St m0 (outs m0) (TV h j) D 8 m) (hal : boolRet m = 1)
    (hD : D.all (fun p ↦ loc0 p.1) = true)
    (hMid : MidOk F 8 slots S = true) (hW : S.mem.all (fun w ↦ w.r == 0) = true)
    (htr : trackOk [296] S D D = true)
    (hmem : S.mem = [])
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (outs m0) (TV h j) D 8 m' →
      (∀ q, m'.dmem.get? q = m.dmem.get? q) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  let e := envRo m0 m [] 0
  have hwf : e.WFRo := wfRo h hs.fr.kept (by simp)
  refine St.run h (rest := []) (sz := [296]) (ret := 0) (vs := fun _ ↦ 0) (o' := 8) rfl
    hi hrun nofun hs.fr hs.same hs.hd (all_isLoc hD) hwf hs.mt_frame hMid hW hD htr
    fun st hm hpc hs' _ ↦ ?_
  have hc : tableAl.eval e = false := tableAl_false hal
  change st.pc = (if tableAl.eval e then Labels.label l else Host.addrOf (i+ds.length)) at hpc
  rw [hc] at hpc
  obtain ⟨m', pc⟩ := st
  change pc = Host.addrOf (i+ds.length) at hpc
  subst pc
  exact cont m' hs' (table_no_store hm hwf hmem)

/-- **`b14`–`b16`**: update the ones accumulator, build the block's form, and pick its owner. -/
theorem turnB (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hbf : Spec (Labels.label NativeRustcVmX64.Vm.BlockForm.entryLabel) BlockFormPre BlockFormPost)
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hs : St m0 (outs m0) (TV h j) DSelector 8 m)
    (hx : NativeRustcVm.EWAt m.dmem (localAt m0 208) (tsel SL (ptA m0) j))
    (hG : FormsAt m.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 j).1) {R : MachineState → Prop}
    (cont : ∀ m', St m0 (outs m0) (TV h j) DOwner 8 m' →
      NativeRustcVm.EWAt m'.dmem (localAt m0 208) (tsel SL (ptA m0) j) →
      FB m0 m'.dmem (fmA L rows bl m0 j) →
      FormsAt m'.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 j).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b17Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b14Offset)⟩ := by
  let a := blkT m0 j
  let rest := [(rspOf m0 + 8#64, 80), (a, 16)]
  let ret := (Host.addrOf (k+b14Offset+b14.length)).toBitVec
  let e := envRo m0 m rest ret
  have hin := table_block_input h hj
  have hwf : e.WFRo := wfRo h hs.fr.kept fun p hp ↦ by
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h.argsIn.1
    · exact hin.1
  have hm : Match e tupleS m := hs.mt ⟨rfl,rfl,rfl,trivial⟩ trivial trivial
    (allOf_append argAliases_ok ⟨by
      change BinOp.apply .add .W64 (e.load 0 152 8) (m.regs.get64 .r15) = a + 0#64
      rw [BitVec.add_zero]
      exact block_alias h hs (by native_decide) (by native_decide), trivial⟩)
  let D := DTableCore ++ DTablePad ++ [(Rg .r15, 9), (Rg .r14, 16)]
  refine St.run h (rest := rest) (sz := [296,80,16]) (ret := ret) (vs := fun _ ↦ 0)
    (o' := 0) rfl (infix_of b14_in_code (by simp [b14]) hp) run_b14 (fun _ _ ↦ rfl)
    hs.fr hs.same (hs.hd.reg0 (by native_decide) rfl) (by native_decide) hwf hm (by native_decide) (by native_decide)
    (D' := D) (by native_decide) (by native_decide) fun st hm' hpc hs' _ ↦ ?_
  have l0 : e.load 0 216 8 = (tsel SL (ptA m0) j).c0.toBitVec :=
    load_ofMachine (r := 0) (vs := fun _ ↦ 0) (ret := ret) rfl hx.limb0
  have l1 : e.load 0 224 8 = (tsel SL (ptA m0) j).c1.toBitVec := load_ofMachine
    (r := 0) (vs := fun _ ↦ 0) (ret := ret) rfl
    (by simpa only [off_off] using hx.limb1)
  have l2 : e.load 0 232 8 = (tsel SL (ptA m0) j).c2.toBitVec := load_ofMachine
    (r := 0) (vs := fun _ ↦ 0) (ret := ret) rfl
    (by simpa only [off_off] using hx.limb2)
  have ones := onesT_succ SL (ptA m0) j
  have hr13 : st.data.regs.get64 .r13 = (TV h j 21).toBitVec := by
    rw [hm'.regs .r13 _ rfl]
    change BinOp.apply .xor .W64 (m.regs.get64 .r13) (e.load 0 216 8) = _
    rw [table_xor64, hs.hd.reg (i := 13) (by native_decide), l0]
    simp only [TV, ones, ew_add_words]; rfl
  have hrbp : st.data.regs.get64 .rbp = (TV h j 22).toBitVec := by
    rw [hm'.regs .rbp _ rfl]
    change BinOp.apply .xor .W64 (m.regs.get64 .rbp) (e.load 0 224 8) = _
    rw [table_xor64, hs.hd.reg (i := 14) (by native_decide), l1]
    simp only [TV, ones, ew_add_words]; rfl
  have hrbx : st.data.regs.get64 .rbx = (TV h j 23).toBitVec := by
    rw [hm'.regs .rbx _ rfl]
    change BinOp.apply .xor .W64 (m.regs.get64 .rbx) (e.load 0 232 8) = _
    rw [table_xor64, hs.hd.reg (i := 15) (by native_decide), l2]
    simp only [TV, ones, ew_add_words]; rfl
  have hsc : St m0 (outs m0) (TV h j) DBlockForm 0 st.data :=
    St.sub ⟨hs'.fr, hs'.same, table_holds_reg hr13 (table_holds_reg hrbp (table_holds_reg hrbx hs'.hd))⟩
      (by native_decide)
  have htup : e.load 2 8 8 = BitVec.ofNat 64 bl[j].tuple :=
    St.load h hs (fun _ q ↦ q) h.blocksIn (r := 2) (j := 16*j) rfl (by omega) (block_words h hj).2
  have hdi : reg st.data .rdi = BitVec.ofNat 64 bl[j].tuple := (hm'.regs .rdi _ rfl).trans htup
  have hsi : reg st.data .rsi = stackArg m0 4 :=
    (hm'.regs .rsi _ rfl).trans (St.arg h hs (fun _ q ↦ q) (i := 4) (by native_decide))
  have hdx : reg st.data .rdx = stackArg m0 5 :=
    (hm'.regs .rdx _ rfl).trans (St.arg h hs (fun _ q ↦ q) (i := 5) (by native_decide))
  have hcx : reg st.data .rcx = stackArg m0 6 :=
    (hm'.regs .rcx _ rfl).trans (St.arg h hs (fun _ q ↦ q) (i := 6) (by native_decide))
  have h8 : reg st.data .r8 = reg m0 .rdx := (hm'.regs .r8 _ rfl).trans
    (table_load hs.hd (o := 72) (i := 1) (by native_decide))
  have hlt := (h.bown _ (List.getElem_mem hj)).2
  have hlim : NativeRustcVm.Data.tuples.length < 2 ^ 64 := by rw [tuples_length]; native_decide
  have htn : (reg st.data .rdi).toNat = bl[j].tuple := by rw [hdi, table_u64 (by omega)]
  have hk := table_block_same h hm' hwf rfl (by native_decide)
  have hG' := forms_kept h (NativeRustcVm.SameOutside.mono hk (fun _ q ↦ Or.inl (b := False) q))
    (fun _ _ q ↦ q) hG
  have hsel : NativeRustcVm.EWAt st.data.dmem (localAt m0 208) (tsel SL (ptA m0) j) := by
    exact table_block_keep h hm' hwf rfl (o := 216)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hx
  have hPre : BlockFormPre st.data := by
    refine ⟨St.stackOk h hsc le_bf, table_rodata h hsc le_bf, htn.symm ▸ hlt, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsi, hdx]; exact St.sliceOk h hsc le_bf h.w.1
    · rw [hcx]; obtain ⟨q, r⟩ := hsc.inOk h le_bf h.beta.1; exact ⟨q.1,q.2,r⟩
    · rw [h8]; exact hsc.inOk h le_bf h.scratchOk
    · rw [h8]; exact h.scratchRo
    · rw [h8,hsi,hdx]; exact Apart.symm' h.w.2.2
  let W := ScratchWrites m0
  have hW : ∀ q, W q → outs m0 q ∧ ¬NativeRustcVm.InRange (fb m0) (F+8) q :=
    fun _ q ↦ ⟨.inr q, h.outs_frame (.inr q)⟩
  have hPost : ∀ d, BlockFormPost st.data d → NativeRustcVm.SameOutside st.data.dmem d.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow st.data blockFormStack) blockFormStack q ∨
        NativeRustcVm.InRange (fb m0) 0 q ∨ W q) ∧ Saved st.data d := by
    intro d hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 ?_, hq.2.2⟩
    intro q hq
    exact hq.elim (fun hq ↦ .inr (.inr (by unfold W ScratchWrites; rwa [← h8]))) .inl
  refine St.call h hsc le_bf (lo := 0) (n := 0) (by native_decide) (by native_decide) hbf hpc hPre
    (W := W) hW (by simpa only [off_zero] using hPost) fun d hd hq ↦ ?_
  have hsp : rspOf st.data = fb m0 := by rw [hsc.fr.sp, off_zero]
  have hchg := (by simpa only [off_zero] using (hPost d hq).1 : NativeRustcVm.SameOutside st.data.dmem d.dmem
    (fun q ↦ NativeRustcVm.InRange (stackBelow st.data blockFormStack) blockFormStack q ∨
      NativeRustcVm.InRange (off (fb m0) 0) 0 q ∨ W q))
  have hGd := forms_kept h (table_call_same h hsp le_bf (by native_decide) hchg)
    (fun _ hi hq ↦ NativeRustcVm.Apart.not_inRange_add h.formsScratch h.forms_nw h.scratchOk.1.2 hi hq) hG'
  have hsd := keep_local h hsp le_bf (by native_decide) (o := 216)
    (by rw [NativeRustcVm.length_ewBytes]; native_decide)
    (Or.inr (by native_decide)) (fun _ q ↦ (hW _ q).2) hchg hsel
  have hf : (fmA L rows bl m0 j).size ≤ formCap := form_fits h hj
  have heq : blockForm ⟨0, 0, tupleOf (reg st.data .rdi).toNat, 0⟩
      (slice st.data (reg st.data .rsi) (reg st.data .rdx)) (NativeRustcVm.ewOf st.data.dmem (reg st.data .rcx)) =
        fmA L rows bl m0 j := by
    rw [htn,hsi,hdx,hcx, St.slice_eq h hsc (fun _ q ↦ q) h.w,
      St.ew_eq h hsc (fun _ q ↦ q) h.beta]
    unfold fmA bkA
    rw [BA_getD L rows bl hj]
    exact blockForm_coords rfl _ _
  have hsucc := hq.1
  rw [heq, ite_eq_left hf] at hsucc
  have hfb : FB m0 d.dmem (fmA L rows bl m0 j) := by
    change FormBufAt d.dmem (reg m0 .rdx) _
    rw [← h8]; exact hsucc.2
  refine table_pass h (infix_of b15_in_code (by simp [b15]) hp) run_b15 hd hsucc.1
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) fun d' hd' hkeep ↦ ?_
  have hwf' : (envRo m0 d' [(a,16)] 0).WFRo := wfRo h hd'.fr.kept (by
    intro p hp; have he := List.mem_singleton.mp hp; cases he; exact hin.1)
  let e' := envRo m0 d' [(a,16)] 0
  have hm' : Match e' blockS d' := hd'.mt ⟨rfl,rfl,trivial⟩ trivial trivial ⟨by
    change BinOp.apply .add .W64 (e'.load 0 152 8) (d'.regs.get64 .r15) = a+0#64
    rw [BitVec.add_zero]
    exact block_alias h hd' (by native_decide) (by native_decide),trivial⟩
  let E := DTableCore ++ DTablePad ++ DTableOnes ++ [(Rg .r15,9),(Rg .rcx,16)]
  refine St.run h (rest := [(a,16)]) (sz := [296,16]) (ret := 0) (vs := fun _ ↦ 0)
    (o' := 8) rfl (infix_of (F := code) (k := k) (j := b16Offset) b16_in_code (by simp [b16]) hp)
    run_b16 nofun hd'.fr hd'.same
    (hd'.hd.reg0 (by native_decide) rfl) (by native_decide) hwf' hm' (by native_decide) (by native_decide)
    (D' := E) (by native_decide) (by native_decide) fun st' hm'' hpc' hs'' _ ↦ ?_
  have ho : e'.load 1 0 8 = BitVec.ofNat 64 bl[j].owner :=
    St.load h hd' (fun _ q ↦ q) h.blocksIn (r := 1) (j := 16*j) rfl (by omega)
      (by rw [Nat.add_zero]; exact (block_words h hj).1)
  have hown := table_owner h hj
  have hbr : (!(CmpOp.apply .ult .W64 (e'.load 1 0 8) 5#64) &&
      !(CmpOp.apply .eq .W64 (e'.load 1 0 8) 5#64)) = false := by
    rw [ho]; apply owner_branch_false
    rw [table_u64 (by omega), ← hown.1]; exact hown.2
  change st'.pc = (if (!(CmpOp.apply .ult .W64 (e'.load 1 0 8) 5#64) &&
    !(CmpOp.apply .eq .W64 (e'.load 1 0 8) 5#64)) then _ else _) at hpc'
  rw [hbr] at hpc'
  have hr14 : st'.data.regs.get64 .r14 = (TV h j 27).toBitVec := by
    rw [hm''.regs .r14 _ rfl]; change e'.load 1 0 8 = _
    rw [ho, ← hown.1]; rfl
  obtain ⟨m', pc⟩ := st'
  change pc = Host.addrOf (k+b17Offset) at hpc'
  subst pc
  have hsF : St m0 (outs m0) (TV h j) DOwner 8 m' :=
    St.sub ⟨hs''.fr, hs''.same, table_holds_reg hr14 hs''.hd⟩ (by native_decide)
  have hsame (q) : m'.dmem.get? q = d.dmem.get? q :=
    (table_no_store hm'' hwf' rfl q).trans (hkeep q)
  have hx' : NativeRustcVm.EWAt m'.dmem (localAt m0 208) (tsel SL (ptA m0) j) :=
    bytesAt_congr hsd fun _ _ ↦ hsame _
  exact cont m' hsF hx' (NativeRustcVm.Tables.FormBufAt.of_same hfb fun _ _ ↦ hsame _)
    (FormsAt.of_same hGd fun _ _ ↦ hsame _)

end
end NativeRustcVmX64.Bus.AccumulateSide
