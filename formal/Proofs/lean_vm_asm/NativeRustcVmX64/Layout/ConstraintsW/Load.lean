module

public import NativeRustcVmX64.Layout.ConstraintsW.Exec
public import NativeRustcVmX64.Field.PtrFrame

namespace NativeRustcVmX64.Layout.ConstraintsW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ConstraintsW NativeVm.Model
open NativeRustcVm (EWAt ewOf ewsOf)
open NativeRustcVmX64.Field (frameEnv frame_noWrap loadEW)
open NativeRustcVmX64.Arrays (Body keepsRegs regs_eq_of free_mem freeRegs written_region0
  after_eq ewAt_of_writes eval_reg eval_lit eval_load eval_cmp_eq)

@[expose] public section

abbrev row (m : MachineData) : Array EW := slice m (reg m .rsi) (reg m .rdx)
abbrev n (m : MachineData) : Nat := (reg m .rdx).toNat
abbrev value (m : MachineData) (i : Nat) : EW := (row m).getD i 0
abbrev fb (m : MachineData) := stackBelow m F
abbrev out (m : MachineData) := reg m .rcx
abbrev scratch (m : MachineData) (o : Nat) := fb m + BitVec.ofNat 64 o
abbrev S : Nat := constraintsWStack
abbrev InBody (m st : MachineData) := Body m F S slots 0 0 st
abbrev OutBody (m st : MachineData) := Body m F S slots (out m) 48 st
abbrev addr (m : MachineData) (i : Nat) := reg m .rsi + BitVec.ofNat 64 (24 * i)
abbrev flagRegs (st : MachineData) := ewArg (reg st .r15) (reg st .r12) (reg st .r13)

structure InputRegs (m st : MachineData) : Prop where
  outReg : reg st .rbx = out m
  rowReg : reg st .rsi = reg m .rsi
  lenReg : reg st .rdx = reg m .rdx

structure At9 (m st : MachineData) : Prop where
  body : InBody m st
  outReg : reg st .rbx = out m
  condition : EWAt st.dmem (scratch m 56) (value m 5)
  inverse : EWAt st.dmem (scratch m 32) (value m 12)
  flag : flagRegs st = value m 13

end

public section

variable {m : MachineData}

theorem frame_le : F ≤ S := by decide

theorem arg_out_frame (h : ConstraintsWPre m) :
    ∀ j < F + 8, ¬InRange (out m) 48 (fb m + BitVec.ofNat 64 j) :=
  Arrays.offStack_frame h.1 frame_le h.2.2.1.2 h.2.2.2

theorem beq_ofNat (x : BitVec 64) {i : Nat} (hi : i < 2 ^ 64) :
    (x == BitVec.ofNat 64 i) = decide (x.toNat = i) := by
  by_cases h : x.toNat = i
  · have hx : x = BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
    rw [decide_eq_true h, hx, beq_self_eq_true]
  · have hx : x ≠ BitVec.ofNat 64 i := fun e ↦ h (by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi])
    rw [decide_eq_false h]
    simpa using hx

private theorem or_le (a b : Nat) : (decide (a < b) || decide (a = b)) = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rcases Nat.lt_or_eq_of_le h with hlt | he
    · simp [hlt, h]
    · simp [he]
  · simp [h, show ¬a < b by omega, show a ≠ b by omega]

theorem ew_zero : ewArg 0#64 0#64 0#64 = 0 := rfl

private theorem absent {i : Nat} (hi : n m ≤ i) : value m i = 0 := by
  simp [row, slice, NativeRustcVm.ewsOf, Nat.not_lt_of_ge hi]

private theorem present {i : Nat} (h : ConstraintsWPre m) {st : MachineData} (hf : InBody m st)
    (hi : i < n m) : ewOf st.dmem (addr m i) = value m i := by
  rw [show value m i = (ewsOf m.dmem (reg m .rsi) (n m))[i]'(by simpa using hi) by
    simp [row, slice, hi]]
  exact Arrays.elem_of_apart hf.same h.1 h.2.1.1.2 h.2.1.2 (Arrays.apart_zero _ _) Arrays.noWrap_zero hi

private abbrev rowEnv (m st : MachineData) (i : Nat) := Env.ofMachine st [(fb m, 152), (addr m i, 24)]

private theorem row_operand [Labels] {st : MachineData} (h : ConstraintsWPre m)
    (hf : InBody m st) (ha : reg st .rsi = reg m .rsi) {i : Nat} (hi : i < n m) :
    (rowEnv m st i).WF ∧ Match (rowEnv m st i) (rowS (24 * i)) st ∧
      EWAt st.dmem (addr m i) (value m i) := by
  have hS := Arrays.stackOk_mono h.1 frame_le
  change i < (reg m .rdx).toNat at hi
  obtain ⟨hmap, hn⟩ := h.2.1.1
  have haMap : Mapped st.dmem (addr m i) 24 := fun j hj ↦ by
    rw [addr_add]
    exact hf.kept _ (hmap _ (by omega))
  have hap := Arrays.offStack_apart_frame h.1 frame_le (Arrays.elem_offStack h.2.1.1 h.2.1.2 hi)
  have hwf : (rowEnv m st i).WF := Env.wf_of ⟨⟨fun j hj ↦ hf.kept _ (hS.2.2 j hj),
    frame_noWrap hS⟩, ⟨haMap, NativeRustcVm.NoWrap.sub hn (by omega)⟩, trivial⟩
    (List.pairwise_pair.mpr hap)
  refine ⟨hwf, match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp, ?_, trivial⟩ trivial trivial trivial, ?_⟩
  · change reg st .rsi = addr m i + BitVec.ofInt 64 (-(Int.ofNat (24 * i)))
    rw [ha, BitVec.ofInt_neg]
    rw [show Int.ofNat (24 * i) = ((24 * i : Nat) : Int) from rfl, BitVec.ofInt_natCast]
    unfold addr
    bv_omega
  · rw [← present h hf hi]
    exact NativeRustcVm.ewAt_of_mapped haMap

/-- The prologue's data writes are confined to its locals, before either output is written. -/
private theorem writeLocal [Labels] {st d : MachineData} {env : Env} {T U : SState} {L : Nat}
    (h : StackOk m S) (hf : InBody m st) (hm : Match env T st) (hd : Match env U d)
    (hwf : env.WF) (hmem : env.mem0 = st.dmem) {rs : List (BitVec 64 × Nat)}
    (hregions : env.regions = (fb m, 152) :: rs)
    (hk : keepsRegs T U (.rsp :: freeRegs slots) = true) (hle : L ≤ 104)
    (hw : ∀ w ∈ U.mem, w.r = 0 ∧ w.off + w.n ≤ L) : InBody m d := by
  have hsame : SameOutside st.dmem d.dmem (InRange (fb m) L) := by
    intro p hp
    rw [hd.get?_mem0 hwf (fun hw' ↦ hp (written_region0 hregions hwf (by omega) hw hw')), hmem]
  have hreg := regs_eq_of hm hd hk
  refine ⟨(hreg .rsp (by simp)).trans hf.rsp, ?_,
    fun r hr hn ↦ (hreg r (List.mem_cons_of_mem _ (free_mem hr hn))).trans (hf.regs r hr hn),
    ?_, fun p hp ↦ hd.kept hwf p (hmem ▸ hf.kept p hp)⟩
  · intro p hp j hj
    change j < 8 at hj
    rw [addr_add, hsame _ ?_, ← addr_add]
    · exact hf.frame p hp j (by simp [hj])
    · have hF := slots_ok p hp
      change 104 ≤ p.1 ∧ p.1 + 8 ≤ 144 at hF
      have hn : (fb m).toNat + 152 ≤ 2 ^ 64 := frame_noWrap (Arrays.stackOk_mono h frame_le)
      exact Arrays.not_inRange_above (by omega) (by omega)
  · intro p hp
    rw [hsame _ (fun hpr ↦ hp (.inr (Arrays.inRange_stack (F := F) (n := 0) h.1
      (by simpa using frame_le) (by change L ≤ 144; omega) (by simpa using hpr))))]
    exact hf.same p hp

/-- An `EW` in the frame is preserved by writes to lower offsets. -/
theorem keepLocal [Labels] {st d : MachineData} {env : Env} {U : SState}
    (hd : Match env U d) (hwf : env.WF) (hmem : env.mem0 = st.dmem)
    (hbase : env.regions[0]? = some (fb m, 152)) {o L : Nat} {v : EW}
    (hlo : L ≤ o) (hi : o + 24 ≤ 152) (h : EWAt st.dmem (scratch m o) v)
    (hw : ∀ w ∈ U.mem, w.r = 0 ∧ w.off + w.n ≤ L) : EWAt d.dmem (scratch m o) v := by
  intro j hj
  rw [NativeRustcVm.length_ewBytes] at hj
  rw [addr_add, hd.get?_mem0 hwf (fun hw' ↦ ?_), hmem, ← addr_add]
  · exact h j (by rw [NativeRustcVm.length_ewBytes]; exact hj)
  · obtain ⟨w, hm, b, sz, hb, hp, hn⟩ := hw'
    obtain ⟨hr, hle⟩ := hw w hm
    rw [hr, hbase] at hb
    cases hb
    have hn' := hwf.noWrap 0 (fb m) 152 hbase
    rw [toNat_add_ofNat _ _ (by omega)] at hp hn
    omega

private theorem registers [Labels] {st d : MachineData} {env : Env} {U : SState}
    (h : InputRegs m st) (hm : Match env U d) (he : env.regs = st.regs.get64)
    (hb : U.reg .rbx = some (.reg .rbx)) (hs : U.reg .rsi = some (.reg .rsi))
    (hl : U.reg .rdx = some (.reg .rdx)) : InputRegs m d := by
  refine ⟨(hm.regs _ _ hb).trans ?_, (hm.regs _ _ hs).trans ?_, (hm.regs _ _ hl).trans ?_⟩
  · simpa only [eval_reg, he] using h.outReg
  · simpa only [eval_reg, he] using h.rowReg
  · simpa only [eval_reg, he] using h.lenReg

variable [Host] {k : Nat}

abbrev Ready (m : MachineData) (k : Nat) (s : MachineState) :=
  s.pc = Host.addrOf (k + b9Offset) ∧ At9 m s.data

private theorem defaultFlag (hp : Placed code k) (h : ConstraintsWPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b8Offset)) (hf : InBody m st.data) (hr : InputRegs m st.data)
    (hc : EWAt st.data.dmem (scratch m 56) (value m 5))
    (hi : EWAt st.data.dmem (scratch m 32) (value m 12)) (hn : n m ≤ 13) :
    Eventually (step1 Host.exe) (Ready m k) st := by
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := 0) h.1 frame_le
  refine exec_at (b8_in_code.trans hp.1 (by simp [b8])) run_b8 hwf (by intro l h; cases h) hpc
    hf.mid_match fun s hm hp' ↦ .done _ ?_
  have hfb := hf.of_block hf.mid_match hm hwf rfl (after_eq run_b8 ▸ b8_keeps)
  have hdm := hm.dmem_eq hwf rfl
  have hs := registers hr hm rfl rfl rfl rfl
  refine ⟨by simpa only [PcOk, Nat.add_assoc, b8_next] using hp', hfb, hs.outReg,
    hdm ▸ hc, hdm ▸ hi, ?_⟩
  unfold flagRegs
  rw [show reg s.data .r15 = 0#64 from hm.regs .r15 (.lit 0) rfl,
    show reg s.data .r12 = 0#64 from hm.regs .r12 (.lit 0) rfl,
    show reg s.data .r13 = 0#64 from hm.regs .r13 (.lit 0) rfl, ew_zero, absent hn]

private theorem readFlag (hp : Placed code k) (h : ConstraintsWPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset)) (hf : InBody m st.data) (hr : InputRegs m st.data)
    (hc : EWAt st.data.dmem (scratch m 56) (value m 5))
    (hi : EWAt st.data.dmem (scratch m 32) (value m 12)) (hn : 13 < n m) :
    Eventually (step1 Host.exe) (Ready m k) st := by
  obtain ⟨hwf, hm, hv⟩ := row_operand h hf hr.rowReg hn
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf (by intro l h; cases h) hpc hm
    fun s hm' hc' ↦ .done _ ?_
  have hfb := hf.of_block hm hm' hwf rfl (after_eq run_b4 ▸ b4_keeps)
  have hdm := hm'.dmem_eq hwf rfl
  have ⟨hl0, hl1, hl2⟩ := loadEW (r := 1) (E := rowEnv m st.data 13) hv
  refine ⟨hc'.trans (hp.label label_9_at), hfb,
    (hm'.regs .rbx (.reg .rbx) rfl).trans hr.outReg, hdm ▸ hc, hdm ▸ hi, ?_⟩
  unfold flagRegs
  rw [show reg s.data .r15 = _ from hm'.regs .r15 (.load 1 0 8) rfl,
    show reg s.data .r12 = _ from hm'.regs .r12 (.load 1 8 8) rfl,
    show reg s.data .r13 = _ from hm'.regs .r13 (.load 1 16 8) rfl,
    eval_load, eval_load, eval_load, hl0, hl1, hl2]
  cases value m 13; rfl

private theorem defaultInv (hp : Placed code k) (h : ConstraintsWPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hf : InBody m st.data) (hr : InputRegs m st.data)
    (hc : EWAt st.data.dmem (scratch m 56) (value m 5)) (hn : n m ≤ 12) :
    Eventually (step1 Host.exe) (Ready m k) st := by
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := 0) h.1 frame_le
  refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) run_b7 hwf (by intro l h; cases h) hpc
    hf.mid_match fun s hm hp' ↦ ?_
  obtain ⟨hk, hw, hstore⟩ := after_eq run_b7 ▸ b7_write
  have hfb := writeLocal h.1 hf hf.mid_match hm hwf rfl rfl hk (by decide) hw
  have hs := registers hr hm rfl rfl rfl rfl
  have hc' := keepLocal hm hwf rfl rfl (by decide) (by decide) hc hw
  have hi := ewAt_of_writes hm (r := 0) (o := 32) rfl (by decide) hstore.1 hstore.2.1 hstore.2.2
  refine defaultFlag hp h (by simpa only [PcOk, Nat.add_assoc, b7_next] using hp') hfb hs hc' ?_ (by omega)
  simpa only [absent hn, eval_lit, ew_zero] using hi

private theorem readInv (hp : Placed code k) (h : ConstraintsWPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (hf : InBody m st.data) (hr : InputRegs m st.data)
    (hc : EWAt st.data.dmem (scratch m 56) (value m 5)) (hn : 12 < n m) :
    Eventually (step1 Host.exe) (Ready m k) st := by
  obtain ⟨hwf, hm, hv⟩ := row_operand h hf hr.rowReg hn
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf (by intro l h; cases h) hpc hm
    fun s hm' hp' ↦ ?_
  obtain ⟨hk, hw, hstore⟩ := after_eq run_b3 ▸ b3_write
  have hfb := writeLocal h.1 hf hm hm' hwf rfl rfl hk (by decide) hw
  have hs : InputRegs m s.data :=
    ⟨(Match.reg_eq (r := .rbx) hm hm' rfl rfl).trans hr.outReg,
      (Match.reg_eq (r := .rsi) hm hm' rfl rfl).trans hr.rowReg,
      (Match.reg_eq (r := .rdx) hm hm' rfl rfl).trans hr.lenReg⟩
  have hc' := keepLocal hm' hwf rfl rfl (by decide) (by decide) hc hw
  have hi := ewAt_of_writes hm' (r := 0) (o := 32) rfl (by decide) hstore.1 hstore.2.1 hstore.2.2
  have ⟨hl0, hl1, hl2⟩ := loadEW (r := 1) (E := rowEnv m st.data 12) hv
  rw [eval_load, eval_load, eval_load, hl0, hl1, hl2] at hi
  have hi' : EWAt s.data.dmem (scratch m 32) (value m 12) := by
    cases e : value m 12
    rw [e] at hi
    exact hi
  simp only [PcOk, Nat.add_assoc, b3_next] at hp'
  rw [eval_cmp_eq, eval_reg, Env.ofMachine_regs, show st.data.regs.get64 .rdx = _ from hr.lenReg,
    eval_lit, beq_ofNat _ (by decide)] at hp'
  obtain ⟨ht, hf⟩ := Arrays.pc_cond hp'
  by_cases he : n m = 13
  · exact defaultFlag hp h ((ht (by simp [he])).trans (hp.label label_7_at)) hfb hs hc' hi' (by omega)
  · exact readFlag hp h (hf (by simp [he])) hfb hs hc' hi' (by omega)

theorem defaultCond (hp : Placed code k) (h : ConstraintsWPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b6Offset)) (hf : InBody m st.data) (hr : InputRegs m st.data)
    (hn : n m ≤ 5) : Eventually (step1 Host.exe) (Ready m k) st := by
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := 0) h.1 frame_le
  refine exec_at (b6_in_code.trans hp.1 (by simp [b6])) run_b6 hwf (by intro l h; cases h) hpc
    hf.mid_match fun s hm hp' ↦ ?_
  obtain ⟨hk, hw, hstore⟩ := after_eq run_b6 ▸ b6_write
  have hfb := writeLocal h.1 hf hf.mid_match hm hwf rfl rfl hk (by decide) hw
  have hs := registers hr hm rfl rfl rfl rfl
  have hc := ewAt_of_writes hm (r := 0) (o := 56) rfl (by decide) hstore.1 hstore.2.1 hstore.2.2
  refine defaultInv hp h (by simpa only [PcOk, Nat.add_assoc, b6_next] using hp') hfb hs ?_ (by omega)
  simpa only [absent hn, eval_lit, ew_zero] using hc

/-- `cmp; jbe` on the entry row length. -/
theorem eval_len_le (env : Env) {j : Nat} (hj : j < 2 ^ 64) :
    (((SBool.cmp .ult .W64 (.reg .rdx) (.lit j)).or
      (.cmp .eq .W64 (.reg .rdx) (.lit j))).eval env) = decide ((env.regs .rdx).toNat ≤ j) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hj, beq_ofNat _ hj, or_le]

theorem readCond (hp : Placed code k) (h : ConstraintsWPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (hf : InBody m st.data) (hr : InputRegs m st.data)
    (hn : 5 < n m) : Eventually (step1 Host.exe) (Ready m k) st := by
  obtain ⟨hwf, hm, hv⟩ := row_operand h hf hr.rowReg hn
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf (by intro l h; cases h) hpc hm
    fun s hm' hp' ↦ ?_
  obtain ⟨hk, hw, hstore⟩ := after_eq run_b2 ▸ b2_write
  have hfb := writeLocal h.1 hf hm hm' hwf rfl rfl hk (by decide) hw
  have hs : InputRegs m s.data :=
    ⟨(Match.reg_eq (r := .rbx) hm hm' rfl rfl).trans hr.outReg,
      (Match.reg_eq (r := .rsi) hm hm' rfl rfl).trans hr.rowReg,
      (Match.reg_eq (r := .rdx) hm hm' rfl rfl).trans hr.lenReg⟩
  have hc := ewAt_of_writes hm' (r := 0) (o := 56) rfl (by decide) hstore.1 hstore.2.1 hstore.2.2
  have ⟨hl0, hl1, hl2⟩ := loadEW (r := 1) (E := rowEnv m st.data 5) hv
  rw [eval_load, eval_load, eval_load, hl0, hl1, hl2] at hc
  have hc' : EWAt s.data.dmem (scratch m 56) (value m 5) := by
    cases e : value m 5
    rw [e] at hc
    exact hc
  simp only [PcOk, Nat.add_assoc, b2_next] at hp'
  rw [eval_len_le _ (by decide), Env.ofMachine_regs, show st.data.regs.get64 .rdx = _ from hr.lenReg] at hp'
  obtain ⟨ht, hf⟩ := Arrays.pc_cond hp'
  by_cases he : n m ≤ 12
  · exact defaultInv hp h ((ht (by simp [he])).trans (hp.label label_5_at)) hfb hs hc' he
  · exact readInv hp h (hf (by simp [he])) hfb hs hc' (by omega)

end
end NativeRustcVmX64.Layout.ConstraintsW
