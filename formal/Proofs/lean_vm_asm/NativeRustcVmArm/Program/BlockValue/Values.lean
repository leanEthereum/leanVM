module

public import NativeRustcVmArm.Program.BlockValue.Pos

/-!
# `block_value`'s values (AArch64)

`mul`: from `b14` (`MSt`), the value times its positions' weights (three `kmul` calls), added
 to the block's value (`b17`), then the next value (`b3`) or, the values done, `some` (`b22`). `vals`: from `b3`, a
value's word and its count of positions (`b3` to `b5`, `none` past the words' end), its positions
(`pos`, or none of them, `b13`), the product.
-/

namespace NativeRustcVmArm.Program.BlockValue

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVmArm.Vm.ProgramBlockValue
open NativeRustcVm (Region wordOf ewOf WordAt EWAt)

public section

variable {m0 : MachineData}

/-- **An argument area apart from the stack** keeps its bytes across a change in the stack. -/
theorem keep_off {st st' : MachineData} {R : BitVec 64 → Prop} {x : BitVec 64} {n : Nat}
    (hS : StackOk m0 NB) (hx : AreaOk m0 x n NB) (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ p, R p → InRange (stackBelow m0 NB) NB p) {bs : List UInt8} (hl : bs.length ≤ n)
    (hb : NativeRustcVm.BytesAt st.dmem x bs) : NativeRustcVm.BytesAt st'.dmem x bs :=
  hb.of_sameOutside hs fun i hi hp ↦
    not_inRange_of_apart hx.2 hx.1.2 (stack_noWrap hS) (by omega) (hR _ hp)

theorem scale_add (B s : EW) (v : UInt64) :
    B + EW.scale v s = ⟨kmul v s.c0 ^^^ B.c0, kmul v s.c1 ^^^ B.c1, kmul v s.c2 ^^^ B.c2⟩ := by
  show (⟨B.c0 ^^^ kmul v s.c0, B.c1 ^^^ kmul v s.c1, B.c2 ^^^ kmul v s.c2⟩ : EW) = _
  rw [UInt64.xor_comm B.c0, UInt64.xor_comm B.c1, UInt64.xor_comm B.c2]

variable [Host] {k : Nat}

private theorem callKmul {env : Env} {next : Int64} {st : MachineState}
    {R : MachineState → Prop} (h : ProgramBlockValuePre m0)
    (hkmul : Spec (Labels.label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hfr : Fr m0 st.data) {a : Nat} (hc : WordAt st.data.dmem (cA m0) a.toUInt64)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.Kmul.entryLabel) next st)
    (cont : ∀ t, t.pc = next → Fr m0 t.data → Saved st.data t.data →
      WordAt t.data.dmem (cA m0) a.toUInt64 →
      (∀ o w, o + 8 ≤ 144 → WordAt st.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w →
        WordAt t.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w) →
      t.data.regs.X0 = kmul st.data.regs.X0 st.data.regs.X1 →
      Eventually (step1 Host.exe) R t) : Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, -, -, hcursor, -⟩ := pre_parts h
  have hle : 144 + kmulStack ≤ NB := by native_decide
  refine call_then hpc hkmul (hfr.stackOk hS (by native_decide) hle) fun t hnext ⟨hv, hs, hsv⟩ ↦
    cont t hnext (hfr.call hS hle slots_le hs hsv) hsv ?_ ?_ hv
  · exact keep_off hS hcursor hs (fun _ hp ↦ inRange_stack_sub hp hfr.sp hle hS.2.1)
      (by rw [NativeRustcVm.length_wordBytes]) hc
  · intro o w ho hw
    exact hfr.bytes_call hS hle hs (by rwa [NativeRustcVm.length_wordBytes]) hw

/-- The three base-field products form one scaled value; the loop adds it to the block sum. -/
theorem mul (hp : Placed code k) (h : ProgramBlockValuePre m0)
    (hkmul : Spec (Labels.label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {cnt i a : Nat} {B : EW} {v : UInt64} {s : EW} {st : MachineData} (hM : MSt m0 cnt i a B v s st)
    (hr : res m0 = (prog m0).valuesSum (lowOf m0) (cnt - (i + 1)) a (B + EW.scale v s))
    (hnext : ∀ st', i + 1 < cnt → Cm m0 cnt (i + 1) a (B + EW.scale v s) st' →
      st'.regs.X22 = 4 → Eventually (step1 Host.exe) (Goal m0) ⟨st', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) (Goal m0) ⟨st, Host.addrOf (k + b14Offset)⟩ := by
  obtain ⟨hS, -, -, hc, -⟩ := pre_parts h
  have hfr := hM.cm.base.fr
  have hcursor := hM.cm.cur
  have hlocal : ∀ p, InRange (fbOf m0) 48 p → InRange (stackBelow m0 NB) NB p := fun p hp ↦
    inRange_frame_sub hS (F := 144) (by native_decide) (o := 0) (n := 48) (by native_decide)
      (by rw [NativeRustcVm.addr_add_zero]; exact hp)
  have em := match_fr h hfr
  refine exec_then (inf hp b14_in_code (by simp [b14])) run_b14 (wf_fr h hfr) em fun t1 m1 p1 ↦ ?_
  rw [← after_eq run_b14] at m1
  obtain ⟨k1, writes1⟩ := b14_keeps
  have w1 : ∀ w ∈ (after b14 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 48 :=
    fun w hw ↦ ⟨(writes1 w hw).1, (writes1 w hw).2.2⟩
  have f1 := Fr.of_low h hfr m1 k1 w1
  have c1 := keep_off hS hc (same_region_le m1 (wf_fr h hfr) (r := 0) rfl (by native_decide) w1)
    hlocal (by rw [NativeRustcVm.length_wordBytes]) hcursor
  have spill1 : ∀ o r, o + 8 ≤ 144 →
      (∀ j < 8, findWrite 0 (o + j) (after b14 frS).mem = some (.reg r, j)) →
      WordAt t1.data.dmem (fbOf m0 + BitVec.ofNat 64 o) (st.regs.getXReg r) := by
    intro o r ho hw
    exact Match.wordAt_write m1 (r := 0) (o := o) rfl ho (v := .reg r) hw
  have h23 : t1.data.regs.X23.toNat = i + 1 := by
    rw [← UInt64.toNat_toBitVec, show t1.data.regs.X23.toBitVec = _ from
      m1.regs .X23 (.bin .add .W64 (.reg .X23) (.lit 1)) (by native_decide)]
    sym_simp
    have := hM.cm.hi
    have := hM.cm.x6
    have := st.regs.X6.toNat_lt
    exact add1_toNat hM.cm.x23 (by omega)
  have t1v : t1.data.regs.X0 = v := (UInt64.toBitVec_inj.mp (m1.regs .X0 _ rfl)).trans hM.x19
  have t1s : t1.data.regs.X1 = s.c0 := (UInt64.toBitVec_inj.mp (m1.regs .X1 _ rfl)).trans hM.x8
  refine callKmul h hkmul f1 c1 p1 fun t2 p2 f2 sv2 c2 w2 kv0 ↦ ?_
  rw [t1v, t1s] at kv0
  have em2 := match_fr h f2
  refine exec_at (inf hp b15_in_code (by simp [b15])) run_b15 (wf_fr h f2) p2 em2 fun t3 m3 p3 ↦ ?_
  rw [← after_eq run_b15] at m3
  obtain ⟨k3, writes3⟩ := b15_keeps
  have w3 : ∀ w ∈ (after b15 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 48 :=
    fun w hw ↦ ⟨(writes3 w hw).1, le_trans (writes3 w hw).2 (by native_decide)⟩
  have f3 := Fr.of_low h f2 m3 k3 w3
  have c3 := keep_off hS hc (same_region_le m3 (wf_fr h f2) (r := 0) rfl (by native_decide) w3)
    hlocal (by rw [NativeRustcVm.length_wordBytes]) c2
  have save3 : ∀ o w, 8 ≤ o → o + 8 ≤ 144 → WordAt t2.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w →
      WordAt t3.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w := by
    intro o w hlo hhi hw j hj
    have hj' : j < 8 := by simpa [NativeRustcVm.length_wordBytes] using hj
    rw [NativeRustcVm.addr_add_add, Match.keep m3 (wf_fr h f2) (r := 0) rfl (o := o) (len := 8)
      hhi (fun w hw ↦ ⟨(writes3 w hw).1, .inl (le_trans (writes3 w hw).2 hlo)⟩) j hj',
      ← NativeRustcVm.addr_add_add]
    exact hw j hj
  have prod0 : WordAt t3.data.dmem (fbOf m0 + BitVec.ofNat 64 0) (kmul v s.c0) := by
    have hw := Match.wordAt_write m3 (r := 0) (o := 0) rfl (by native_decide) (v := .reg .X0) (by native_decide)
    change WordAt t3.data.dmem _ t2.data.regs.X0 at hw
    rwa [kv0] at hw
  have keep3 : ∀ r, calleeSaved r = true → t3.data.regs.getXReg r = t1.data.regs.getXReg r := by
    intro r hr
    rw [Match.reg_eq em2 m3 (r := r) (v := .reg r) (by cases r <;> rfl)
      (by cases r <;> first | rfl | simp [calleeSaved] at hr), sv2.1 r hr]
  have t3v : t3.data.regs.X0 = v := by
    rw [show t3.data.regs.X0 = t2.data.regs.getXReg .X19 from UInt64.toBitVec_inj.mp (m3.regs .X0 _ rfl),
      sv2.1 .X19 rfl, show t1.data.regs.getXReg .X19 = st.regs.X19 from Match.reg_eq em m1 rfl rfl,
      hM.x19]
  have t3s : t3.data.regs.X1 = s.c1 := by
    rw [show t3.data.regs.X1 = t2.data.regs.getXReg .X21 from UInt64.toBitVec_inj.mp (m3.regs .X1 _ rfl),
      sv2.1 .X21 rfl, show t1.data.regs.getXReg .X21 = st.regs.X21 from Match.reg_eq em m1 rfl rfl,
      hM.x21]
  refine callKmul h hkmul f3 c3 p3 fun t4 p4 f4 sv4 c4 w4 kv1 ↦ ?_
  rw [t3v, t3s] at kv1
  have em4 := match_fr h f4
  refine exec_at (inf hp b16_in_code (by simp [b16])) run_b16 (wf_fr h f4) p4 em4 fun t5 m5 p5 ↦ ?_
  obtain ⟨k5, writes5⟩ := after_eq run_b16 ▸ b16_keeps
  have f5 := f4.of_regs em4 m5 (wf_fr h f4) rfl k5 writes5
  have d5 : t5.data.dmem = t4.data.dmem := m5.dmem_eq (wf_fr h f4) writes5
  have t5v : t5.data.regs.X0 = v := by
    rw [show t5.data.regs.X0 = t4.data.regs.getXReg .X19 from UInt64.toBitVec_inj.mp (m5.regs .X0 _ rfl),
      sv4.1 .X19 rfl, keep3 .X19 rfl,
      show t1.data.regs.getXReg .X19 = st.regs.X19 from Match.reg_eq em m1 rfl rfl, hM.x19]
  have t5s : t5.data.regs.X1 = s.c2 := by
    rw [show t5.data.regs.X1 = t4.data.regs.getXReg .X20 from UInt64.toBitVec_inj.mp (m5.regs .X1 _ rfl),
      sv4.1 .X20 rfl, keep3 .X20 rfl,
      show t1.data.regs.getXReg .X20 = st.regs.X20 from Match.reg_eq em m1 rfl rfl, hM.x20]
  have t5p1 : t5.data.regs.X21 = kmul v s.c1 :=
    (UInt64.toBitVec_inj.mp (m5.regs .X21 _ rfl)).trans kv1
  refine callKmul h hkmul f5 (d5 ▸ c4) p5 fun t6 p6 f6 sv6 c6 w6 kv2 ↦ ?_
  rw [t5v, t5s] at kv2
  have words : ∀ o w, 8 ≤ o → o + 8 ≤ 144 → WordAt t1.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w →
      WordAt t6.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w := fun o w hlo hhi hw ↦
    w6 o w hhi (d5 ▸ w4 o w hhi (save3 o w hlo hhi (w2 o w hhi hw)))
  have word0 := w6 0 _ (by native_decide) (d5 ▸ w4 0 _ (by native_decide) prod0)
  have keep6 : ∀ r, calleeSaved r = true → r ≠ .X21 → t6.data.regs.getXReg r = t1.data.regs.getXReg r := by
    intro r hr hne
    rw [sv6.1 r hr, Match.reg_eq em4 m5 (r := r) (v := .reg r)
      (by cases r <;> rfl) (by cases r <;> first | rfl | contradiction), sv4.1 r hr, keep3 r hr]
  have em6 := match_fr h f6
  refine exec_at (inf hp b17_in_code (by simp [b17])) run_b17 (wf_fr h f6) p6 em6 fun t7 m7 p7 ↦ ?_
  obtain ⟨k7, writes7⟩ := after_eq run_b17 ▸ b17_keeps
  have f7 := f6.of_regs em6 m7 (wf_fr h f6) rfl k7 writes7
  have d7 : t7.data.dmem = t6.data.dmem := m7.dmem_eq (wf_fr h f6) writes7
  have c7 := d7 ▸ c6
  have load : ∀ o r, 8 ≤ o → o + 8 ≤ 144 →
      (∀ j < 8, findWrite 0 (o + j) (after b14 frS).mem = some (.reg r, j)) →
      (Env.ofMachine t6.data [(fbOf m0, 144)]).load 0 o 8 = (st.regs.getXReg r).toBitVec :=
    fun o r hlo hhi hw ↦ load_word (words o _ hlo hhi (spill1 o r hhi hw))
  have ret_load : ∀ r o r', (after b17 frS).reg r = some (.load 0 o 8) → 8 ≤ o → o + 8 ≤ 144 →
      (∀ j < 8, findWrite 0 (o + j) (after b14 frS).mem = some (.reg r', j)) →
      t7.data.regs.getXReg r = st.regs.getXReg r' := fun r o r' hreg hlo hhi hw ↦
    UInt64.toBitVec_inj.mp ((m7.regs r (.load 0 o 8) (after_eq run_b17 ▸ hreg)).trans (load o r' hlo hhi hw))
  have args := hM.cm.base
  have hb7 : Base m0 t7.data :=
    ⟨f7, (ret_load .X0 40 .X0 rfl (by native_decide) (by native_decide) (by native_decide)).trans args.x0,
      (ret_load .X1 32 .X1 rfl (by native_decide) (by native_decide) (by native_decide)).trans args.x1,
      (UInt64.toBitVec_inj.mp (m7.regs .X2 _ rfl)).trans <|
        (keep6 .X24 rfl (by native_decide)).trans <| (UInt64.toBitVec_inj.mp (m1.regs .X24 _ rfl)).trans args.x2,
      (ret_load .X3 8 .X3 rfl (by native_decide) (by native_decide) (by native_decide)).trans args.x3,
      (ret_load .X4 16 .X4 rfl (by native_decide) (by native_decide) (by native_decide)).trans args.x4,
      (ret_load .X5 24 .X5 rfl (by native_decide) (by native_decide) (by native_decide)).trans args.x5⟩
  have s0 : t6.data.regs.X28 = B.c0 := (keep6 .X28 rfl (by native_decide)).trans <|
    (Match.reg_eq em m1 rfl rfl).trans hM.cm.x28
  have s1 : t6.data.regs.X26 = B.c1 := (keep6 .X26 rfl (by native_decide)).trans <|
    (Match.reg_eq em m1 rfl rfl).trans hM.cm.x26
  have s2 : t6.data.regs.X25 = B.c2 := (keep6 .X25 rfl (by native_decide)).trans <|
    (Match.reg_eq em m1 rfl rfl).trans hM.cm.x25
  have hB : B + EW.scale v s = ⟨t7.data.regs.X28, t7.data.regs.X26, t7.data.regs.X25⟩ := by
    rw [scale_add]
    congr 1
    · apply UInt64.toBitVec_inj.mp
      rw [show t7.data.regs.X28.toBitVec = _ from m7.regs .X28 _ rfl]
      sym_simp
      rw [load_word word0, Env.ofMachine_regs, show t6.data.regs.getXReg .X28 = B.c0 from s0]; rfl
    · apply UInt64.toBitVec_inj.mp
      rw [show t7.data.regs.X26.toBitVec = _ from m7.regs .X26 _ rfl]
      sym_simp
      rw [Env.ofMachine_regs, Env.ofMachine_regs,
        show t6.data.regs.getXReg .X21 = kmul v s.c1 from (sv6.1 .X21 rfl).trans t5p1,
        show t6.data.regs.getXReg .X26 = B.c1 from s1]; rfl
    · apply UInt64.toBitVec_inj.mp
      rw [show t7.data.regs.X25.toBitVec = _ from m7.regs .X25 _ rfl]
      sym_simp
      rw [Env.ofMachine_regs, Env.ofMachine_regs, show t6.data.regs.getXReg .X0 = _ from kv2,
        show t6.data.regs.getXReg .X25 = B.c2 from s2]; rfl
  have idx : t6.data.regs.X23.toNat = i + 1 := by rw [show t6.data.regs.X23 = _ from keep6 .X23 rfl (by native_decide)]; exact h23
  have count : t6.data.regs.X22.toNat = cnt := by
    rw [show t6.data.regs.X22 = _ from keep6 .X22 rfl (by native_decide)]
    change t1.data.regs.X22.toNat = _
    rw [show t1.data.regs.X22 = st.regs.X6 from UInt64.toBitVec_inj.mp (m1.regs .X22 _ rfl)]
    exact hM.cm.x6
  have test : (SBool.cmp .eq .W64 (.reg .X23) (.reg .X22)).not.eval
      (Env.ofMachine t6.data [(fbOf m0, 144)]) = decide (i + 1 ≠ cnt) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_beq_toNat]
    change (!decide (t6.data.regs.X23.toNat = t6.data.regs.X22.toNat)) = decide (i + 1 ≠ cnt)
    rw [idx, count, decide_not]
  simp only [PcOk] at p7
  rw [test] at p7
  by_cases hlast : i + 1 = cnt
  · simp [hlast] at p7
    refine goto (p7.trans (by rw [Nat.add_assoc, b17_next])) (exec_then (inf hp b18_in_code (by simp [b18])) run_b18 (Env.wf_nil _)
      (match_nil _) fun t8 m8 p8 ↦ ?_)
    have hk8 := after_eq run_b18 ▸ b18_keeps
    have f8 := f7.of_regs (match_nil _) m8 (Env.wf_nil _) rfl hk8.1 hk8.2
    have d8 : t8.data.dmem = t7.data.dmem := m8.dmem_eq (Env.wf_nil _) hk8.2
    have e8 : ∀ r, t8.data.regs.getXReg r = t7.data.regs.getXReg r := fun r ↦
      Match.reg_eq (match_nil _) m8 (r := r) (v := .reg r) (by cases r <;> rfl) (by cases r <;> rfl)
    simp only [PcOk] at p8
    rw [hp.label (j := b22Offset) label_17_at] at p8
    refine goto p8 (exit_some hp h (hb7.of_keep f8 fun r _ ↦ e8 r)
      ((e8 .X28).trans (congrArg EW.c0 hB).symm) ((e8 .X26).trans (congrArg EW.c1 hB).symm)
      ((e8 .X25).trans (congrArg EW.c2 hB).symm) (d8 ▸ c7) ?_)
    rw [hr, ← hlast, Nat.sub_self]
    rfl
  · simp only [show decide (i + 1 ≠ cnt) = true from decide_eq_true hlast, ↓reduceIte] at p7
    rw [hp.label (j := b3Offset) label_3_at] at p7
    have hlt : i + 1 < cnt := by have := hM.cm.hi; omega
    refine goto p7 (hnext _ hlt ⟨hb7, ?_, ?_, ?_, c7, (congrArg EW.c0 hB).symm,
      (congrArg EW.c1 hB).symm, (congrArg EW.c2 hB).symm, ?_, hlt, hM.cm.hat⟩
      (UInt64.toBitVec_inj.mp (m7.regs .X22 _ rfl)))
    · exact (congrArg UInt64.toNat (UInt64.toBitVec_inj.mp (m7.regs .X6 _ rfl))).trans count
    · exact (congrArg UInt64.toNat (Match.reg_eq em6 m7 (r := .X23) rfl rfl)).trans idx
    · exact (congrArg UInt64.toNat ((Match.reg_eq em6 m7 (r := .X27) rfl rfl).trans
        ((keep6 .X27 rfl (by native_decide)).trans (Match.reg_eq em m1 rfl rfl)))).trans hM.cm.x27
    · exact (Match.reg_eq em6 m7 (r := .X29) rfl rfl).trans <|
        (keep6 .X29 rfl (by native_decide)).trans ((Match.reg_eq em m1 rfl rfl).trans hM.cm.x29)

/-- **The values' loop**, from value `i` at the word `a`: to the result. -/
theorem vals (hp : Placed code k) (h : ProgramBlockValuePre m0)
    (hkmul : Spec (Labels.label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost) {cnt : Nat} :
    ∀ (d : Nat) {i a : Nat} {B : EW} {st : MachineData}, cnt - i = d → Cm m0 cnt i a B st →
      st.regs.X22 = 4 → res m0 = (prog m0).valuesSum (lowOf m0) (cnt - i) a B →
      Eventually (step1 Host.exe) (Goal m0) ⟨st, Host.addrOf (k + b3Offset)⟩ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro i a B st hd hcm hx6 hr
  have hb := hcm.base
  have hwN : wN m0 < 2 ^ 64 := m0.regs.X2.toNat_lt
  have hw61 : 8 * wN m0 ≤ 2 ^ 64 := by
    have := (pre_parts h).2.1.1.2; unfold NoWrap at this; omega
  obtain ⟨c, hc⟩ : ∃ c, cnt - i = c + 1 := ⟨cnt - i - 1, by have := hcm.hi; omega⟩
  rw [hc] at hr
  -- `b3`: the value's word in the words
  refine exec_then (inf hp b3_in_code (by simp [b3])) run_b3 (Env.wf_nil _) (match_nil _)
    fun s1 hm1 hpc1 ↦ ?_
  have hk1 := after_eq run_b3 ▸ b3_keeps
  have hfr1 := hb.fr.of_regs (match_nil _) hm1 (Env.wf_nil _) rfl hk1.1 hk1.2
  have hd1 : s1.data.dmem = st.dmem := hm1.dmem_eq (Env.wf_nil _) hk1.2
  have e1 : ∀ r, s1.data.regs.getXReg r = st.regs.getXReg r := fun r ↦
    Match.reg_eq (match_nil _) hm1 (r := r) (v := .reg r) (by cases r <;> rfl) (by cases r <;> rfl)
  have hcm1 : Cm m0 cnt i a B s1.data := hcm.keep hfr1 hd1 fun r _ ↦ e1 r
  have hc1 : (SBool.cmp .ult .W64 (.reg .X27) (.reg .X2)).not.eval (Env.ofMachine st []) =
      decide (wN m0 ≤ a) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_ult_toNat]
    show (!decide (st.regs.X27.toNat < st.regs.X2.toNat)) = _
    rw [hcm.x27, show st.regs.X2 = m0.regs.X2 from hb.x2]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, wN]
    omega
  simp only [PcOk] at hpc1
  rw [hc1] at hpc1
  by_cases hend : wN m0 ≤ a
  · simp only [hend, decide_true, ↓reduceIte] at hpc1
    rw [hp.label (j := b20Offset) label_15_at] at hpc1
    refine goto hpc1 (exit_none hp h hcm1.base ?_)
    rw [hr, NativeVm.Model.Program.valuesSum, getW]
    simp only [show ¬a < wN m0 by omega, ↓reduceIte, Option.bind_eq_bind, Option.bind_none]
  simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have haw : a < wN m0 := by omega
  -- `b4`: the value, the cursor past it
  have hwf := wf_rd h hfr1 haw
  have hm : Match (Env.ofMachine s1.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * a), 8)])
      (rdS .X27) s1.data :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), trivial⟩
      rfl ⟨by
        show (s1.data.regs.getXReg .X3).toBitVec = cA m0 + BitVec.ofInt 64 0
        rw [show s1.data.regs.getXReg .X3 = m0.regs.X3 from hcm1.base.x3]; simp, trivial⟩
      trivial trivial
      ⟨by
        show (wIdx .X27).eval _ = wA m0 + BitVec.ofNat 64 (8 * a) + BitVec.ofInt 64 0
        rw [wIdx_eval (j := a) (by omega) (congrArg UInt64.toBitVec hcm1.base.x1)]
        · simp
        · apply BitVec.eq_of_toNat_eq
          rw [toNat_ofNat_lt (by omega)]
          exact hcm1.x27, trivial⟩
  refine exec_at (inf hp b4_in_code (by simp [b4])) run_b4 hwf hpc1 hm fun s2 hm2 hpc2 ↦ ?_
  have hk2 := after_eq run_b4 ▸ b4_keeps
  have hfr2 := Fr.of_cur h hfr1 hm hm2 hwf rfl hk2.1 rfl hk2.2
  have hd2 := same_region hm2 hwf (r := 0) rfl hk2.2
  have e2 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X23, .X27, .X28, .X26, .X25, .X29],
      s2.data.regs.getXReg r = s1.data.regs.getXReg r := by
    intro r hr'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Match.reg_eq hm hm2 rfl rfl
  have hval : s2.data.regs.X19 = wd m0 a := by
    apply UInt64.toBitVec_inj.mp
    rw [show s2.data.regs.X19.toBitVec = _ from hm2.regs .X19 _ rfl]
    show (Env.ofMachine s1.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * a), 8)]).load 1 0 8 = _
    rw [load8_eq]
    show (wordOf s1.data.dmem (wA m0 + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 0)).toBitVec = _
    rw [NativeRustcVm.addr_add_zero, rd_word h hfr1 haw]
  have h8 : (s2.data.regs.getXReg .X8).toBitVec.toNat = a + 1 := by
    rw [hm2.regs .X8 _ rfl]
    sym_simp
    exact add1_toNat hcm1.x27 (by omega)
  have hc2 : (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .X27) (.lit 1)) (.reg .X2)).not.eval
      (Env.ofMachine s1.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * a), 8)]) =
      decide (wN m0 ≤ a + 1) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_ult_toNat,
      add1_toNat (x := (s1.data.regs.getXReg .X27).toBitVec) hcm1.x27 (by omega),
      show s1.data.regs.getXReg .X2 = m0.regs.X2 from hcm1.base.x2]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, wN]
    have : m0.regs.X2.toBitVec.toNat = m0.regs.X2.toNat := rfl
    omega
  simp only [PcOk] at hpc2
  rw [hc2] at hpc2
  by_cases hend2 : wN m0 ≤ a + 1
  · simp only [hend2, decide_true, ↓reduceIte] at hpc2
    rw [hp.label (j := b20Offset) label_15_at] at hpc2
    refine goto hpc2 (exit_none hp h (hcm1.base.of_keep hfr2 fun r hr' ↦ e2 r (by
      simp at hr' ⊢; tauto)) ?_)
    rw [hr, NativeVm.Model.Program.valuesSum, getW, getW]
    simp only [haw, show ¬a + 1 < wN m0 by omega, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none]
  simp only [hend2, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
  have ha1 : a + 1 < wN m0 := by omega
  -- `b5`: the count of positions, the cursor past it
  have hwf' := wf_rd h hfr2 ha1
  have hm' : Match (Env.ofMachine s2.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * (a + 1)), 8)])
      (rdS .X8) s2.data :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), trivial⟩
      rfl ⟨by
        show (s2.data.regs.getXReg .X3).toBitVec = cA m0 + BitVec.ofInt 64 0
        rw [e2 .X3 (by simp), show s1.data.regs.getXReg .X3 = m0.regs.X3 from hcm1.base.x3]; simp,
        trivial⟩
      trivial trivial
      ⟨by
        show (wIdx .X8).eval _ = wA m0 + BitVec.ofNat 64 (8 * (a + 1)) + BitVec.ofInt 64 0
        rw [wIdx_eval (j := a + 1) (by omega)
          (by show (s2.data.regs.getXReg .X1).toBitVec = _
              rw [e2 .X1 (by simp)]; exact congrArg UInt64.toBitVec hcm1.base.x1)]
        · simp
        · apply BitVec.eq_of_toNat_eq
          rw [toNat_ofNat_lt (by omega)]
          exact h8, trivial⟩
  refine exec_at (inf hp b5_in_code (by simp [b5])) run_b5 hwf' hpc2 hm' fun s3 hm3 hpc3 ↦ ?_
  have hk3 := after_eq run_b5 ▸ b5_keeps
  have hfr3 := Fr.of_cur h hfr2 hm' hm3 hwf' rfl hk3.1 rfl hk3.2
  have e3 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X23, .X28, .X26, .X25, .X29],
      s3.data.regs.getXReg r = s1.data.regs.getXReg r := by
    intro r hr'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (Match.reg_eq hm' hm3 rfl rfl).trans (e2 _ (by simp))
  have x19 : s3.data.regs.X19 = wd m0 a := (Match.reg_eq (r := .X19) hm' hm3 rfl rfl).trans hval
  have hleft : (Env.ofMachine s2.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * (a + 1)), 8)]).load
      1 0 8 = (wd m0 (a + 1)).toBitVec := by
    rw [load8_eq]
    show (wordOf s2.data.dmem (wA m0 + BitVec.ofNat 64 (8 * (a + 1)) + BitVec.ofNat 64 0)).toBitVec = _
    rw [NativeRustcVm.addr_add_zero, rd_word h hfr2 ha1]
  have x9 : s3.data.regs.X9 = wd m0 (a + 1) :=
    UInt64.toBitVec_inj.mp ((hm3.regs .X9 _ rfl).trans hleft)
  have x27 : s3.data.regs.X27.toNat = a + 2 := by
    show (s3.data.regs.getXReg .X27).toBitVec.toNat = _
    rw [hm3.regs .X27 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, e2 .X27 (by simp)]
    exact add2_toNat hcm1.x27 (by omega)
  have hcur : WordAt s3.data.dmem (cA m0) (a + 2).toUInt64 := by
    have := Match.wordAt_write hm3 (r := 0) (o := 0) rfl (by native_decide)
      (v := .bin .add .W64 (.reg .X27) (.lit 2)) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at this
    convert this using 1
    rw [← hm3.regs .X27 _ rfl, UInt64.ofBitVec_toBitVec]
    apply UInt64.toNat_inj.mp
    show (a + 2).toUInt64.toNat = s3.data.regs.X27.toNat
    rw [x27, toUInt64_toNat (by omega)]
  have hcm3 : Cm m0 cnt i (a + 2) B s3.data := by
    refine ⟨hcm1.base.of_keep hfr3 fun r hr' ↦ e3 r (by simp at hr' ⊢; tauto), ?_, ?_, x27, hcur,
      ?_, ?_, ?_, ?_, hcm.hi, by omega⟩
    · rw [show s3.data.regs.X6 = s1.data.regs.X6 from e3 .X6 (by simp)]; exact hcm1.x6
    · rw [show s3.data.regs.X23 = s1.data.regs.X23 from e3 .X23 (by simp)]; exact hcm1.x23
    · exact (e3 .X28 (by simp)).trans hcm1.x28
    · exact (e3 .X26 (by simp)).trans hcm1.x26
    · exact (e3 .X25 (by simp)).trans hcm1.x25
    · exact (e3 .X29 (by simp)).trans hcm1.x29
  have x22 : s3.data.regs.X22 = 4 :=
    (Match.reg_eq (r := .X22) hm' hm3 rfl rfl).trans ((Match.reg_eq (r := .X22) hm hm2 rfl rfl).trans
      ((e1 .X22).trans hx6))
  -- the model from here
  have hrv : ∀ a' s', (prog m0).positionsSum (lowOf m0) (wd m0 (a + 1)).toNat (a + 2) 0 =
      some (s', a') → res m0 = (prog m0).valuesSum (lowOf m0) (cnt - (i + 1)) a'
        (B + EW.scale (wd m0 a) s') := by
    intro a' s' he
    rw [hr, NativeVm.Model.Program.valuesSum, getW, getW]
    simp only [haw, ha1, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, he]
    rw [show cnt - (i + 1) = c by omega]
  have hrn : (prog m0).positionsSum (lowOf m0) (wd m0 (a + 1)).toNat (a + 2) 0 = none →
      res m0 = none := by
    intro he
    rw [hr, NativeVm.Model.Program.valuesSum, getW, getW]
    simp only [haw, ha1, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, he, Option.bind_none]
  have hnext : ∀ a' s', (prog m0).positionsSum (lowOf m0) (wd m0 (a + 1)).toNat (a + 2) 0 =
      some (s', a') → ∀ st', MSt m0 cnt i a' B (wd m0 a) s' st' →
      Eventually (step1 Host.exe) (Goal m0) ⟨st', Host.addrOf (k + b14Offset)⟩ :=
    fun a' s' he st' hMs ↦ mul hp h hkmul hMs (hrv a' s' he) fun st'' hlt hcm'' hx6'' ↦
      ih (cnt - (i + 1)) (by omega) rfl hcm'' hx6'' (hrv a' s' he)
  have hc3 : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval
      (Env.ofMachine s2.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * (a + 1)), 8)]) =
      decide ((wd m0 (a + 1)).toNat = 0) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64]
    rw [hleft, bv_beq_toNat]
    rfl
  simp only [PcOk] at hpc3
  rw [hc3] at hpc3
  by_cases hz : (wd m0 (a + 1)).toNat = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc3
    rw [hp.label (j := b13Offset) label_12_at] at hpc3
    -- `b13`: no positions, the sum `0`
    refine goto hpc3 (exec_then (inf hp b13_in_code (by simp [b13])) run_b13 (Env.wf_nil _)
      (match_nil _) fun s4 hm4 hpc4 ↦ ?_)
    have hk4 := after_eq run_b13 ▸ b13_keeps
    have hfr4 := hfr3.of_regs (match_nil _) hm4 (Env.wf_nil _) rfl hk4.1 hk4.2
    have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq (Env.wf_nil _) hk4.2
    have e4 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X23, .X27, .X28, .X26, .X25, .X29],
        s4.data.regs.getXReg r = s3.data.regs.getXReg r := by
      intro r hr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq (match_nil _) hm4 rfl rfl
    simp only [PcOk] at hpc4
    refine goto hpc4 (hnext (a + 2) 0 (by rw [hz, positionsSum_zero]) s4.data
      ⟨hcm3.keep hfr4 hd4 e4, (Match.reg_eq (r := .X19) (match_nil _) hm4 rfl rfl).trans x19, UInt64.toBitVec_inj.mp (hm4.regs .X8 _ rfl),
        UInt64.toBitVec_inj.mp (hm4.regs .X21 _ rfl), UInt64.toBitVec_inj.mp (hm4.regs .X20 _ rfl)⟩)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
    -- `b6`: the sum `0`, the positions
    refine goto hpc3 (exec_then (inf hp b6_in_code (by simp [b6])) run_b6 (Env.wf_nil _)
      (match_nil _) fun s4 hm4 hpc4 ↦ ?_)
    have hk4 := after_eq run_b6 ▸ b6_keeps
    have hfr4 := hfr3.of_regs (match_nil _) hm4 (Env.wf_nil _) rfl hk4.1 hk4.2
    have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq (Env.wf_nil _) hk4.2
    have e4 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X23, .X27, .X28, .X26, .X25, .X29],
        s4.data.regs.getXReg r = s3.data.regs.getXReg r := by
      intro r hr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq (match_nil _) hm4 rfl rfl
    simp only [PcOk] at hpc4
    refine goto hpc4 (pos hp h _ (s := 0) ⟨hcm3.keep hfr4 hd4 e4,
        (Match.reg_eq (r := .X22) (match_nil _) hm4 rfl rfl).trans x22,
        (Match.reg_eq (r := .X19) (match_nil _) hm4 rfl rfl).trans x19,
        by rw [show s4.data.regs.X9 = s3.data.regs.X9 from
          Match.reg_eq (r := .X9) (match_nil _) hm4 rfl rfl, x9], hz,
        UInt64.toBitVec_inj.mp (hm4.regs .X8 _ rfl), UInt64.toBitVec_inj.mp (hm4.regs .X21 _ rfl) ,
        UInt64.toBitVec_inj.mp (hm4.regs .X20 _ rfl)⟩
      (fun a' s' st' he hMs ↦ hnext a' s' he st' hMs) hrn)

end

end NativeRustcVmArm.Program.BlockValue
