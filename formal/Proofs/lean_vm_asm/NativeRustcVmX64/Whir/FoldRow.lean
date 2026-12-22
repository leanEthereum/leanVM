module

public import NativeRustcVmX64.Whir.FoldRow.Round
public import NativeRustcVmX64.Whir.SubspaceAtTable.Leaf
public import NativeRustcVmX64.Field.PtrFrame

/-! `fold_row`: in-place plain interpolation on 24-byte lanes, with a caller-owned result. -/

namespace NativeRustcVmX64.Whir.FoldRow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FoldRow NativeVm.Model
open NativeRustcVm (EWAt WordAt)
open NativeRustcVmX64.Whir.Leaf (apart_frame' get?_of_frame)
open NativeRustcVmX64.Field (frameEnv frame_wf match_frame knownWord)
open NativeRustcVmX64.Arrays (keepsAll keepsRegs freeRegs restores stackOk_mono wordAt_of_write
  ewAt_of_writes eval_reg eval_load eval_lit eval_add eval_mul eval_test load_word)

public section

abbrev Post (m : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ FoldRowPost m s.data

private theorem keep_b11 : keepsAll bodyS (after b11 bodyS) (freeRegs slots) = true := by native_decide
private theorem ret_b14 : restores slots frameBytes (after b14 bodyS) = true ∧
    (after b14 bodyS).mem = [] := by native_decide

private theorem copy_b12 :
    keepsRegs copyS (after b12 copyS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b12 copyS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b12 copyS).mem = some (.load 2 0 8, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b12 copyS).mem = some (.load 2 8 8, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b12 copyS).mem = some (.load 2 16 8, i)) := by native_decide

private theorem zero_b13 :
    keepsRegs zeroS (after b13 zeroS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b13 zeroS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b13 zeroS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b13 zeroS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b13 zeroS).mem = some (.lit 0, i)) := by native_decide

private theorem save_writes :
    keepsRegs bodyS (after saveArgs bodyS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after saveArgs bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after saveArgs bodyS).mem = some (.reg .rdi, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after saveArgs bodyS).mem = some (.reg .rsi, i)) := by native_decide

private def endExpr : Sym := .bin .add .W64 (.reg .rcx)
  (.bin .mul .W64 (.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .r8) (.lit 2))) (.lit 8))

private theorem end_write :
    keepsRegs bodyS (after b1 bodyS) (.rsp :: freeRegs slots) = true ∧
    (∀ w ∈ (after b1 bodyS).mem, w.r = 0 ∧ 24 ≤ w.off ∧ w.off + w.n ≤ 32) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b1 bodyS).mem = some (endExpr, i)) := by native_decide

variable [Host] {k : Nat} {m : MachineData}

private theorem spillResult {st d : MachineData} {S₀ S₁ : SState} {rs : List (BitVec 64 × Nat)}
    (h : Inputs m) (hf : Fr m st)
    (hwf : (Env.ofMachine st ((fb m, 152) :: (o m, 24) :: rs)).WF)
    (hm : Match (Env.ofMachine st ((fb m, 152) :: (o m, 24) :: rs)) S₀ st)
    (hm' : Match (Env.ofMachine st ((fb m, 152) :: (o m, 24) :: rs)) S₁ d)
    (hk : keepsRegs S₀ S₁ (.rsp :: freeRegs slots) = true)
    (hw : ∀ w ∈ S₁.mem, w.r = 1 ∧ w.off + w.n ≤ 24) : Fr m d := by
  refine hf.of_write hm hm' hwf rfl hk (r := 1) rfl (by native_decide) hw
    (fun p hp ↦ .inl ⟨⟨o m, 24⟩, by simp only [List.mem_cons, true_or], hp⟩) ?_
  intro q hq i hi hp
  rw [addr_add] at hp
  exact not_inRange_frame h.stk frame_le h.out.2 h.out.1.2
    (by change q.1 + i < 152; have hq' : q.1 + 8 ≤ 144 := (slots_ok q hq).2; omega) hp

private theorem epilogue (hp : Placed code k) (h : Inputs m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b14Offset)) (hf : Fr m st.data)
    (hv : EWAt st.data.dmem (o m) (foldRow (ewSlice m (a m) (n m)) (alphas m))) :
    Eventually (step1 Host.exe) (Post m) st := by
  refine exec_at (b14_in_code.trans hp.1 (by simp [b14])) run_b14
    (hf.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le) (by intro l h; cases h) hpc hf.mid_match
    fun s hm hr ↦ .done _ ?_
  obtain ⟨hc, hs, hd, hsave⟩ := hf.done h.stk frame_le h.outputs hm hr
    (after_eq run_b14 ▸ ret_b14).1 (after_eq run_b14 ▸ ret_b14).2
  exact ⟨hc, hs, hd ▸ hv, fun p hp ↦ by rw [hd]; exact hf.same p hp, hsave⟩

/-- Write zero if the fold exhausted the vector, otherwise copy the first full lane. -/
private theorem finish (hp : Placed code k) (h : Inputs m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b11Offset)) (hd : Done m st.data) :
    Eventually (step1 Host.exe) (Post m) st := by
  have hwf := hd.fr.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) run_b11 hwf
    (by intro l h; cases h) hpc hd.fr.mid_match fun s hm hpc' ↦ ?_
  have hf := hd.fr.of_block hd.fr.mid_match hm hwf rfl (after_eq run_b11 ▸ keep_b11)
  have he : s.data.dmem = st.data.dmem := hm.dmem_eq hwf rfl
  have hout : Local m s.data 8 (o m) := by simpa only [Local, he] using hd.out
  have hvec : Local m s.data 16 (a m) := by simpa only [Local, he] using hd.vec
  have hcnt := count_le h (rn m)
  simp only [PcOk, Nat.add_assoc, b11_next] at hpc'
  rw [eval_test, eval_reg, Env.ofMachine_regs, show st.data.regs.get64 .rdx = _ from hd.active,
    bv_beq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat] at hpc'
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc'
  obtain ⟨hfmap, hfnw, _⟩ := frame_ok h.stk frame_le
  have hrOut := hf.readable h.out.1
  have hnOut := apart_frame' h.stk frame_le h.out.2
  by_cases hz : count m (rn m) = 0
  · let e := Env.ofMachine s.data [(fb m, 152), (o m, 24)]
    have hw : e.WF := Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ (hfmap i hi), hfnw⟩,
      ⟨hrOut.1, hrOut.2⟩, trivial⟩ (List.pairwise_pair.mpr hnOut.symm)
    have hm0 : Match e (init [152, 24] [(.rsp, .ptr 0 8)]) s.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp, trivial⟩ trivial trivial trivial
    have hm0 : Match e zeroS s.data := by
      apply knownWord (r := 0) (o := 8) (v := .ptr 1 0) hm0
      have hptr : (Sym.ptr 1 0).eval e = o m := BitVec.add_zero _
      rw [hptr]; exact hout
    refine exec_at (b13_in_code.trans hp.1 (by simp [b13])) run_b13 hw (by intro l h; cases h)
      ((hT (by simp [hz])).trans (hp.label label_9_at)) hm0 fun s1 hm1 hc ↦ ?_
    obtain ⟨hkr, hwr, v0, v1, v2⟩ := after_eq run_b13 ▸ zero_b13
    have hv := ewAt_of_writes hm1 (r := 1) (o := 0) rfl (by native_decide) v0 v1 v2
    refine epilogue hp h (by simpa only [PcOk, Nat.add_assoc, b13_next] using hc)
      (spillResult h hf hw hm0 hm1 hkr hwr) ?_
    rw [result_eq h, hz, ite_eq_left rfl]
    simpa only [BitVec.add_zero, eval_lit, show ewArg 0#64 0#64 0#64 = 0 from rfl] using hv
  · let e := Env.ofMachine s.data [(fb m, 152), (o m, 24), (a m, 24)]
    have hrV := Readable.mono (hf.readable h.vec.1) (by decide : 24 ≤ NativeRustcVm.Whir.lanesBytes)
    have hV := apart_frame' h.stk frame_le (Arrays.apart_symm (Arrays.apart_mono h.vec.2.symm (by
      decide : 24 ≤ NativeRustcVm.Whir.lanesBytes)))
    have hw : e.WF := Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ (hfmap i hi), hfnw⟩,
      ⟨hrOut.1, hrOut.2⟩, ⟨hrV.1, hrV.2⟩, trivial⟩
      (List.pairwise_cons.mpr ⟨by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hnOut.symm
        · exact hV.symm,
        List.pairwise_pair.mpr (Arrays.apart_mono h.ov (by change 24 ≤ NativeRustcVm.Whir.lanesBytes; native_decide))⟩)
    have hm0 : Match e (init [152, 24, 24] [(.rsp, .ptr 0 8)]) s.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.rsp, trivial⟩ trivial trivial trivial
    have hmOut : Match e ((init [152, 24, 24] [(.rsp, .ptr 0 8)]).withKnownBytes 0 8 8 (.ptr 1 0)) s.data := by
      apply knownWord (r := 0) (o := 8) (v := .ptr 1 0) hm0
      have hptr : (Sym.ptr 1 0).eval e = o m := BitVec.add_zero _
      rw [hptr]; exact hout
    have hm0 : Match e copyS s.data := by
      apply knownWord (r := 0) (o := 16) (v := .ptr 2 0) hmOut
      have hptr : (Sym.ptr 2 0).eval e = a m := BitVec.add_zero _
      rw [hptr]; exact hvec
    refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) run_b12 hw (by intro l h; cases h)
      (hF (by simp [hz])) hm0 fun s1 hm1 hc ↦ ?_
    obtain ⟨hkr, hwr, w0, w1, w2⟩ := after_eq run_b12 ▸ copy_b12
    have hv := ewAt_of_writes hm1 (r := 1) (o := 0) rfl (by native_decide) w0 w1 w2
    have h0 : EWAt s.data.dmem (a m) (lanes m (rn m) 0) := by
      rw [he, ← BitVec.add_zero (a m)]
      exact hd.vecAt 0 (by native_decide)
    obtain ⟨c0, c1, c2⟩ := NativeRustcVm.ewAt_iff.mp h0
    have v0 : e.load 2 0 8 = _ := load_word (show WordAt s.data.dmem (a m + 0#64) _ by
      rw [BitVec.add_zero]; exact c0)
    have v1 : e.load 2 8 8 = _ := load_word c1
    have v2 : e.load 2 16 8 = _ := load_word c2
    rw [eval_load, eval_load, eval_load, v0, v1, v2, BitVec.add_zero] at hv
    refine epilogue hp h (hc.trans (hp.label label_10_at)) (spillResult h hf hw hm0 hm1 hkr hwr) ?_
    rw [result_eq h, ite_eq_right hz]
    exact hv

/-- The placed cubic row fold satisfies its buffer and frame contracts. -/
theorem foldRow_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label entryLabel) FoldRowPre FoldRowPost := by
  intro m hm0
  have h := inputs hm0
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  have hcode := b0_in_code.trans hp.1 (by simp [b0])
  rw [← List.take_append_drop 8 b0] at hcode
  have hparts := hcode.append
  have hwf0 := frame_wf (m := m) (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono h.stk frame_le)
    fun _ h ↦ h
  refine exec_then hparts.1 run_prologue hwf0 (by intro l h; cases h) match_frame fun s hm hs ↦ ?_
  obtain ⟨h0, h1, h2, h3⟩ := after_eq run_prologue ▸ entry_writes
  have hf : Fr m s.data := Frame.of_entry h.stk frame_le hm h3 h0 h1 h2
  have hkeep (r : Reg64) (hr : (after prologue entryS).reg r = some (.reg r)) :
      reg s.data r = reg m r := hm.regs r (.reg r) (after_eq run_prologue ▸ hr)
  have hkVec := get?_of_frame hm hwf0 rfl (fun w hw ↦ ⟨(h2 w hw).1, (h2 w hw).2.trans (by native_decide)⟩)
    h.stk frame_le h.vec.2 h.vec.1.2
  have hinit : LanesAt m m.dmem (lanes m 0) := by
    intro j hj
    exact NativeRustcVm.ewAt_of_mapped fun i hi ↦ by
      rw [addr_add]; exact h.vec.1.1 _ (by change j < 64 at hj; change _ < 1536; omega)
  have hlanes := hinit.congr hkVec
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  refine exec_at hparts.2 run_saveArgs hwf (by intro l h; cases h) hs hf.mid_match fun s1 hm1 hc1 ↦ ?_
  obtain ⟨hkr, hwr, w0, w1⟩ := after_eq run_saveArgs ▸ save_writes
  have hf1 := Fr.writeLocal h hf hm1 hkr (L := 24) (by native_decide) hwr
  have hl1 := LanesAt.frame h hf hlanes hm1 (L := 24) (by native_decide) hwr
  have ho : Local m s1.data 8 (o m) := by
    have hh := wordAt_of_write hm1 (r := 0) (o := 8) rfl (by native_decide) w0
    rwa [eval_reg, Env.ofMachine_regs, show s.data.regs.get64 .rdi = _ from hkeep .rdi rfl] at hh
  have hv : Local m s1.data 16 (a m) := by
    have hh := wordAt_of_write hm1 (r := 0) (o := 16) rfl (by native_decide) w1
    rwa [eval_reg, Env.ofMachine_regs, show s.data.regs.get64 .rsi = _ from hkeep .rsi rfl] at hh
  have hcnt : reg s1.data .rdx = reg m .rdx := (hm1.regs .rdx (.reg .rdx) rfl).trans (hkeep .rdx rfl)
  have ha := hkeep .r8 rfl
  simp only [PcOk, Nat.add_assoc, show (b0.take 8).length + (b0.drop 8).length = b0.length by native_decide, b0_next] at hc1
  rw [eval_test, eval_reg, Env.ofMachine_regs, show s.data.regs.get64 .r8 = _ from ha,
    bv_beq_toNat, BitVec.toNat_ofNat] at hc1
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hc1
  by_cases hz : rn m = 0
  · refine finish hp h ((hT (by simp [show (reg m .r8).toNat = 0 from hz])).trans (hp.label label_8_at))
      ⟨⟨hf1, ho, hv⟩, ?_, ?_⟩
    · rw [hz, hcnt]; change reg m .rdx = BitVec.ofNat 64 (reg m .rdx).toNat; simp
    · rw [hz]; exact hl1
  have hpc1 := hF (by simp [show (reg m .r8).toNat ≠ 0 from hz])
  have hwf1 := hf1.wf (vars := fun _ ↦ 0) (ret := 0) h.stk frame_le
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf1 (by intro l h; cases h) hpc1 hf1.mid_match
    fun s2 hm2 hc2 ↦ ?_
  obtain ⟨hkr, hwr, hw⟩ := after_eq run_b1 ▸ end_write
  have hf2 := Fr.writeLocal h hf1 hm2 hkr (L := 32) (by native_decide) (fun w hw ↦ ⟨(hwr w hw).1, (hwr w hw).2.2⟩)
  have hkeep' (r : Reg64) (hr : (after saveArgs bodyS).reg r = some (.reg r))
      (hs : (after prologue entryS).reg r = some (.reg r)) : reg s1.data r = reg m r :=
    (hm1.regs r (.reg r) (after_eq run_saveArgs ▸ hr)).trans (hkeep r hs)
  have hed : Local m s2.data 24 (challenge m (rn m)) := by
    have hh := wordAt_of_write hm2 (r := 0) (o := 24) rfl (by native_decide) hw
    simp only [endExpr, eval_add, eval_mul, eval_reg, eval_lit, Env.ofMachine_regs,
      show s1.data.regs.get64 .rcx = _ from hkeep' .rcx rfl rfl,
      show s1.data.regs.get64 .r8 = _ from hkeep' .r8 rfl rfl, Arrays.ewBytesIndex] at hh
    exact hh
  have hl {j : Nat} {w : BitVec 64} (hj : j + 8 ≤ 24) (hh : Local m s1.data j w) : Local m s2.data j w := by
    intro i hi
    rw [NativeRustcVm.length_wordBytes] at hi
    rw [addr_add, Match.keep hm2 hwf1 (r := 0) rfl (o := j) (len := 8) (by change j + 8 ≤ 152; omega)
      (fun w hw ↦ ⟨(hwr w hw).1, .inr (by have := (hwr w hw).2.1; omega)⟩) i hi, ← addr_add]
    exact hh i (by rw [NativeRustcVm.length_wordBytes]; exact hi)
  have hr14 : reg s2.data .r14 = a m := (hm2.regs .r14 (.load 0 16 8) rfl).trans hv.load
  have hrc : reg s2.data .r9 = challenge m 0 := by
    change s2.data.regs.get64 .r9 = _
    rw [hm2.regs .r9 (.reg .rcx) rfl, eval_reg, Env.ofMachine_regs,
      show s1.data.regs.get64 .rcx = _ from hkeep' .rcx rfl rfl]
    exact (BitVec.add_zero _).symm
  have hrn : reg s2.data .rdx = BitVec.ofNat 64 (count m 0) := by
    refine (hm2.regs .rdx (.reg .rdx) rfl).trans (hcnt.trans ?_)
    change reg m .rdx = BitVec.ofNat 64 (reg m .rdx).toNat
    simp
  have hi : RInv m 0 s2.data :=
    ⟨⟨⟨hf2, hl (by native_decide) ho, hl (by native_decide) hv⟩, hed, hr14⟩, Nat.pos_of_ne_zero hz, hrc, hrn,
      LanesAt.frame h hf1 hl1 hm2 (L := 32) (by native_decide) (fun w hw ↦ ⟨(hwr w hw).1, (hwr w hw).2.2⟩)⟩
  exact (rounds hp hmul h (hc2.trans (hp.label label_2_at)) hi).bind fun s3 ⟨hc3, hd⟩ ↦
    finish hp h hc3 hd

end
end NativeRustcVmX64.Whir.FoldRow
