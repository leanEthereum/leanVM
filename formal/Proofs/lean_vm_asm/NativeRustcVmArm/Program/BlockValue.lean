module

public import NativeRustcVmArm.Program.BlockValue.Values

/-!
# `block_value` on AArch64

**`programBlockValue_spec`**: rustc's `Program::block_value(&self, at, low)`, placed anywhere in the
program, given `kmul`'s contract, stores at `out` the model's `blockValue` of the program from the
word at `at` (`NativeVm.Model.Program.blockValue`), and on `some` the word after the block at
`at`. `b0` reads the cursor and checks it against the words' count (past it, `b19` stores `none`
with no frame); `b1` saves the callee-saved registers, reads the block's count of values and
moves the cursor past it; with no values `b21` gives the block's value `0`, else `b2` starts the
values' loop (`vals`). The values' ends: `none` (`b20`) and `some` (`b22`), then `b23`
(`Exit.lean`).
-/

namespace NativeRustcVmArm.Program.BlockValue

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVmArm.Vm.ProgramBlockValue
open NativeRustcVm (Region wordOf ewOf WordAt EWAt)

public section

variable {m0 : MachineData}

/-- **The prologue** (`b1`): its writes in the frame's slots and the cursor make a body. -/
theorem fr_pro [Labels] (h : ProgramBlockValuePre m0) {rs : List (BitVec 64 × Nat)} {S' : SState}
    {m st : MachineData} (hd : m.dmem = m0.dmem)
    (hcs : ∀ r, calleeSaved r = true → m.regs.getXReg r = m0.regs.getXReg r)
    (hslot : ∀ q ∈ slots, m.regs.getXReg q.2 = m0.regs.getXReg q.2)
    (hwf : (Env.ofMachine m ((fbOf m0, 144) :: (cA m0, 8) :: rs)).WF)
    (hm : Match (Env.ofMachine m ((fbOf m0, 144) :: (cA m0, 8) :: rs)) S' st)
    (hsp : S'.sp = .ptr 0 0)
    (hw : ∀ p ∈ slots, p.1 + 8 ≤ 144 ∧ ∀ i < 8, findWrite 0 (p.1 + i) S'.mem = some (.reg p.2, i))
    (hregs : ∀ r ∈ freeRegs slots, S'.reg r = some (.reg r))
    (hmem : ∀ w ∈ S'.mem, (w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 144) ∨
      (w.r = 1 ∧ w.off + w.n ≤ 8)) : Fr m0 st := by
  obtain ⟨hS, -⟩ := pre_parts h
  have hF : 144 ≤ NB := by native_decide
  obtain ⟨-, -, he⟩ := frame_ok hS hF
  have hSle : NB ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
  refine ⟨?_, ?_, fun r hr hn ↦ ?_, fun p hp ↦ ?_, hd ▸ hm.kept hwf⟩
  · rw [hm.sp, hsp]; simp [Sym.eval, fbOf]
  · intro q hq i hi
    have e := hm.bytesAt_write (r := 0) rfl (hw q hq).1 (hw q hq).2 i hi
    simpa [Sym.eval, hslot q hq, fbOf] using e
  · apply UInt64.toBitVec_inj.mp
    rw [hm.regs r _ (hregs r (mem_freeRegs hr hn))]
    exact congrArg UInt64.toBitVec (hcs r hr)
  · rw [← hd]
    refine hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hp ?_
    rcases hmem w hw' with ⟨hr, -, hoff⟩ | ⟨hr, hoff⟩
    · rw [hr] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr ?_
      rw [Sym.inRange_iff (stack_noWrap hS), show (stackBelow m0 NB).toNat =
        m0.regs.SP.toBitVec.toNat - NB from toNat_sub_ofNat hSle]
      have := m0.regs.SP.toBitVec.isLt
      have hfb : (fbOf m0).toNat = m0.regs.SP.toBitVec.toNat - 144 := he
      rw [hfb] at h1 h2
      omega
    · rw [hr] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inl ⟨⟨cA m0, 8⟩, by simp [outs], ?_⟩
      show InRange (cA m0) 8 p
      rw [Sym.inRange_iff (hwf.noWrap 1 (cA m0) 8 rfl)]
      omega

variable [Host] {k : Nat}

private theorem fail19 (hp : Placed code k) {s : MachineData} (h : ProgramBlockValuePre m0)
    (hd : s.dmem = m0.dmem) (h0 : s.regs.X0 = m0.regs.X0) (h30 : s.regs.X30 = m0.regs.X30)
    (hcs : ∀ r, calleeSaved r = true → s.regs.getXReg r = m0.regs.getXReg r)
    (hsp : s.regs.SP = m0.regs.SP) (hr : res m0 = none) :
    Eventually (step1 Host.exe) (Goal m0) ⟨s, Host.addrOf (k + b19Offset)⟩ := by
  obtain ⟨-, -, -, -, ho, -⟩ := pre_parts h
  have hwf : (Env.ofMachine s [(oA m0, 32)]).WF :=
    wf_one (by rw [hd]; exact ho.1.1) ho.1.2
  have hm : Match (Env.ofMachine s [(oA m0, 32)]) outS s :=
    match_one (by show s.regs.X0.toBitVec = _; rw [h0]; simp)
  refine exec_then (inf hp b19_in_code (by simp [b19])) run_b19 hwf hm fun s' hm' hpc ↦ .done _ ?_
  rw [← after_eq run_b19] at hm'
  have hs := same_region_le hm' hwf (r := 0) rfl (show 8 ≤ 32 by native_decide) (by native_decide)
  have hw := Match.wordAt_write hm' (r := 0) (o := 0) rfl (by native_decide) (v := .lit 0) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hw
  simp only [PcOk] at hpc
  have hx30 : s'.data.regs.X30 = s.regs.X30 := Match.reg_eq hm hm' (r := .X30) rfl rfl
  have hret : s'.pc = retOf m0 := hpc.trans (by simp only [retOf, hx30, h30])
  have ho' : NativeRustcVm.Transcript.OptEWAt s'.data.dmem (oA m0) ((res m0).map (·.1)) := by
    rw [hr]
    exact hw
  have hc' : ∀ v n, res m0 = some (v, n) → WordAt s'.data.dmem (cA m0) n.toUInt64 := by
    intro v n he
    rw [hr] at he
    cases he
  refine ⟨hret, ho', hc', ?_, ?_⟩
  · rw [← hd]
    exact NativeRustcVm.SameOutside.mono hs fun p hp' ↦
      .inl (show InRange (oA m0) 32 p from Nat.lt_trans hp' (by native_decide))
  · refine ⟨fun r hrc ↦ ?_, ?_, fun p hp' ↦ hm'.kept hwf p ?_⟩
    · have hnot : r ≠ .X0 := by rintro rfl; simp [calleeSaved] at hrc
      exact (Match.reg_eq hm hm' (r := r) (v := .reg r)
        (by cases r <;> first | contradiction | rfl)
        (by cases r <;> first | contradiction | rfl)).trans (hcs r hrc)
    · exact (Match.sp_eq hm hm' rfl).trans hsp
    · change (s.dmem.get? p).isSome
      rw [hd]; exact hp'

/-- **`block_value` meets its contract.** -/
theorem programBlockValue_spec (hp : Placed code k)
    (hkmul : Spec (Labels.label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.ProgramBlockValue.entryLabel) ProgramBlockValuePre
      ProgramBlockValuePost := by
  intro m0 h
  rw [show Labels.label NativeRustcVmArm.Vm.ProgramBlockValue.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label NativeRustcVmArm.Vm.ProgramBlockValue.entry_at]
  obtain ⟨hS, hw, -, hc, ho, -, hcw, -⟩ := pre_parts h
  have hF : 144 ≤ NB := by native_decide
  obtain ⟨hfmap, hfnw, -⟩ := frame_ok hS hF
  have hwN : wN m0 < 2 ^ 64 := m0.regs.X2.toNat_lt
  have hw61 : 8 * wN m0 ≤ 2 ^ 64 := by have := hw.1.2; unfold NoWrap at this; omega
  set w0 := wordOf m0.dmem (cA m0)
  have hres : res m0 = ((prog m0).words[w0.toNat]?).bind fun count ↦
      (prog m0).valuesSum (lowOf m0) count.toNat (w0.toNat + 1) 0 := by
    show (prog m0).blockValue (wordOf m0.dmem m0.regs.X3.toBitVec).toNat (lowOf m0) = _
    rw [NativeVm.Model.Program.blockValue]
    rfl
  -- `b0`: the cursor
  have hwf0 : (Env.ofMachine m0 [(cA m0, 8)]).WF := wf_one hc.1.1 hc.1.2
  have hm0 : Match (Env.ofMachine m0 [(cA m0, 8)]) curS m0 := match_one (by
    show m0.regs.X3.toBitVec = m0.regs.X3.toBitVec + BitVec.ofInt 64 0; simp)
  refine exec_then (inf hp b0_in_code (by simp [b0])) run_b0 hwf0 hm0 fun s1 hm1 hpc1 ↦ ?_
  have hd1 : s1.data.dmem = m0.dmem := hm1.dmem_eq hwf0 rfl
  have e1 : ∀ r, r ≠ .X8 → s1.data.regs.getXReg r = m0.regs.getXReg r := fun r hr ↦ by
    by_cases h3 : r = .X3
    · subst h3
      apply UInt64.toBitVec_inj.mp
      rw [hm1.regs .X3 _ rfl]
      simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some,
        Option.getD_some, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
    · exact Match.reg_eq hm0 hm1 (r := r) (v := .reg r)
        (by cases r <;> first | contradiction | rfl) (by cases r <;> first | contradiction | rfl)
  have hl0 : (Env.ofMachine m0 [(cA m0, 8)]).load 0 0 8 = w0.toBitVec := by
    rw [load8_eq]
    show (wordOf m0.dmem (cA m0 + BitVec.ofNat 64 0)).toBitVec = _
    rw [NativeRustcVm.addr_add_zero]
  have h8 : s1.data.regs.X8 = w0 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X8 _ rfl).trans hl0)
  have hc0 : (SBool.cmp .ult .W64 (.load 0 0 8) (.reg .X2)).not.eval
      (Env.ofMachine m0 [(cA m0, 8)]) = decide (wN m0 ≤ w0.toNat) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs, Sym.low_W64]
    rw [hl0, bv_ult_toNat]
    show (!decide (w0.toNat < m0.regs.X2.toNat)) = _
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, wN]
    omega
  simp only [PcOk] at hpc1
  rw [hc0] at hpc1
  by_cases hend : wN m0 ≤ w0.toNat
  · -- `b19`: `none`, with no frame
    simp only [hend, decide_true, ↓reduceIte] at hpc1
    rw [hp.label (j := b19Offset) label_14_at] at hpc1
    have hr : res m0 = none := by
      rw [hres, getW]
      simp only [show ¬w0.toNat < wN m0 by omega, ↓reduceIte, Option.bind_none]
    exact goto hpc1 (fail19 hp h hd1 (e1 .X0 (by native_decide)) (e1 .X30 (by native_decide))
      (fun r hc' ↦ e1 r (by rintro rfl; simp [calleeSaved] at hc')) (Match.sp_eq hm0 hm1 rfl) hr)
  simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have haw : w0.toNat < wN m0 := by omega
  -- `b1`: the prologue, the count of values, the cursor past it
  obtain ⟨hwr, hwt⟩ := window hw.1 (o := 8 * w0.toNat) (l := 8) (by omega) (by native_decide)
  have hwf1 : (Env.ofMachine s1.data [(fbOf m0, 144), (cA m0, 8),
      (wA m0 + BitVec.ofNat 64 (8 * w0.toNat), 8)]).WF := by
    have hapc : Apart (fbOf m0) 144 (cA m0) 8 :=
      NativeRustcVm.Apart.symm (apart_frame hc.2 hF hS.2.1)
    have hapw : Apart (fbOf m0) 144 (wA m0) (8 * wN m0) :=
      NativeRustcVm.Apart.symm (apart_frame hw.2 hF hS.2.1)
    have hin : (wA m0).toNat ≤ (wA m0 + BitVec.ofNat 64 (8 * w0.toNat)).toNat := by rw [hwt]; omega
    have hend' : (wA m0 + BitVec.ofNat 64 (8 * w0.toNat)).toNat + 8 ≤
        (wA m0).toNat + 8 * wN m0 := by rw [hwt]; omega
    have hfmap' : Mapped s1.data.dmem (fbOf m0) 144 := hd1.symm ▸ hfmap
    have hcmap : Mapped s1.data.dmem (cA m0) 8 := hd1.symm ▸ hc.1.1
    have hwmap : Mapped s1.data.dmem (wA m0 + BitVec.ofNat 64 (8 * w0.toNat)) 8 := hd1.symm ▸ hwr.1
    refine Env.wf_of ⟨⟨hfmap', hfnw⟩, ⟨hcmap, hc.1.2⟩, ⟨hwmap, hwr.2⟩, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr (NativeRustcVm.Apart.mono_right hcw hin hend'))
    intro e he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · exact hapc
    · exact NativeRustcVm.Apart.mono_right hapw hin hend'
  have hm1' : Match (Env.ofMachine s1.data [(fbOf m0, 144), (cA m0, 8),
      (wA m0 + BitVec.ofNat 64 (8 * w0.toNat), 8)]) proS s1.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, rfl, fun h ↦ absurd h (by native_decide), rfl,
        fun h ↦ absurd h (by native_decide), trivial⟩
      (by
        show s1.data.regs.SP.toBitVec = fbOf m0 + BitVec.ofInt 64 144
        rw [show s1.data.regs.SP.toBitVec = m0.regs.SP.toBitVec from by rw [hm1.sp, hm0.sp]; rfl]
        simp [fbOf])
      ⟨by
        show (s1.data.regs.getXReg .X3).toBitVec = cA m0 + BitVec.ofInt 64 0
        rw [e1 .X3 (by native_decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl, trivial⟩ trivial trivial
      ⟨by
        show (wIdx .X8).eval _ = wA m0 + BitVec.ofNat 64 (8 * w0.toNat) + BitVec.ofInt 64 0
        rw [wIdx_eval (m0 := m0) (j := w0.toNat) (by omega)
          (by
            show (s1.data.regs.getXReg .X1).toBitVec = wA m0
            rw [e1 .X1 (by native_decide)]
            rfl)]
        · simp
        · show (s1.data.regs.getXReg .X8).toBitVec = _
          rw [show s1.data.regs.getXReg .X8 = w0 from h8]
          apply BitVec.eq_of_toNat_eq
          rw [toNat_ofNat_lt (by omega)]
          rfl, trivial⟩
  refine exec_at (inf hp b1_in_code (by simp [b1])) run_b1 hwf1 hpc1 hm1' fun s2 hm2 hpc2 ↦ ?_
  have hk2 := after_eq run_b1 ▸ b1_frame
  have hslots : ∀ q ∈ slots, s1.data.regs.getXReg q.2 = m0.regs.getXReg q.2 := by
    intro q hq
    apply e1
    intro he
    have hmem := List.mem_map_of_mem (f := (·.2)) hq
    rw [he] at hmem
    simp [slots] at hmem
  have hfr2 : Fr m0 s2.data := fr_pro h hd1
    (fun r hr ↦ e1 r (by rintro rfl; simp [calleeSaved] at hr))
    hslots hwf1 hm2 hk2.2.2.2 hk2.1 hk2.2.2.1 hk2.2.1
  have k2 : ∀ r ∈ [XReg.X0, .X1, .X2, .X4, .X5], s2.data.regs.getXReg r = m0.regs.getXReg r := by
    intro r hr'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;>
    exact (Match.reg_eq hm1' hm2 rfl rfl).trans (e1 _ (by native_decide))
  have hb2 : Base m0 s2.data := ⟨hfr2, k2 .X0 (by simp), k2 .X1 (by simp), k2 .X2 (by simp),
    UInt64.toBitVec_inj.mp ((hm2.regs .X3 _ rfl).trans (by simp [Sym.eval])), k2 .X4 (by simp),
    k2 .X5 (by simp)⟩
  have hcnt : (Env.ofMachine s1.data [(fbOf m0, 144), (cA m0, 8),
      (wA m0 + BitVec.ofNat 64 (8 * w0.toNat), 8)]).load 2 0 8 = (wd m0 w0.toNat).toBitVec := by
    rw [load8_eq]
    show (wordOf s1.data.dmem (wA m0 + BitVec.ofNat 64 (8 * w0.toNat) + BitVec.ofNat 64 0)).toBitVec = _
    rw [NativeRustcVm.addr_add_zero, hd1]
    rfl
  have h25 : s2.data.regs.X27.toNat = w0.toNat + 1 := by
    show (s2.data.regs.getXReg .X27).toBitVec.toNat = _
    rw [hm2.regs .X27 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs]
    exact add1_toNat (x := s1.data.regs.X8.toBitVec) (congrArg UInt64.toNat h8) (by omega)
  have hcur : WordAt s2.data.dmem (cA m0) (w0.toNat + 1).toUInt64 := by
    have := Match.wordAt_write hm2 (r := 1) (o := 0) rfl (by native_decide)
      (v := .bin .add .W64 (.reg .X8) (.lit 1)) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at this
    convert this using 1
    rw [← hm2.regs .X27 _ rfl, UInt64.ofBitVec_toBitVec]
    apply UInt64.toNat_inj.mp
    show (w0.toNat + 1).toUInt64.toNat = s2.data.regs.X27.toNat
    rw [h25, toUInt64_toNat (by omega)]
  have h21 : s2.data.regs.X6 = wd m0 w0.toNat :=
    UInt64.toBitVec_inj.mp ((hm2.regs .X6 _ rfl).trans hcnt)
  have hres' : res m0 = (prog m0).valuesSum (lowOf m0) (wd m0 w0.toNat).toNat (w0.toNat + 1) 0 := by
    rw [hres, getW]
    simp only [haw, ↓reduceIte, Option.bind_some]
  have hc2 : (SBool.cmp .eq .W64 (.load 2 0 8) (.lit 0)).eval (Env.ofMachine s1.data
      [(fbOf m0, 144), (cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * w0.toNat), 8)]) =
      decide ((wd m0 w0.toNat).toNat = 0) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64]
    rw [hcnt, bv_beq_toNat]
    rfl
  simp only [PcOk] at hpc2
  rw [hc2] at hpc2
  by_cases hz : (wd m0 w0.toNat).toNat = 0
  · -- `b21`: no values, then `some`
    simp only [hz, decide_true, ↓reduceIte] at hpc2
    rw [hp.label (j := b21Offset) label_16_at] at hpc2
    refine goto hpc2 (exec_then (inf hp b21_in_code (by simp [b21])) run_b21 (Env.wf_nil _)
      (match_nil _) fun s3 hm3 hpc3 ↦ ?_)
    have hk3 := after_eq run_b21 ▸ b21_keeps
    have hfr3 := hfr2.of_regs (match_nil _) hm3 (Env.wf_nil _) rfl hk3.1 hk3.2
    have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (Env.wf_nil _) hk3.2
    simp only [PcOk] at hpc3
    refine goto hpc3 (exit_some hp h (v := 0) (n := w0.toNat + 1) (hb2.of_keep hfr3 fun r hr' ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq (match_nil _) hm3 rfl rfl)
      (UInt64.toBitVec_inj.mp (hm3.regs .X28 _ rfl)) (UInt64.toBitVec_inj.mp (hm3.regs .X26 _ rfl))
      (UInt64.toBitVec_inj.mp (hm3.regs .X25 _ rfl))
      (hd3 ▸ hcur) ?_)
    rw [hres', hz]
    rfl
  · -- `b2`: the values' loop from value `0`
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
    refine goto hpc2 (exec_then (inf hp b2_in_code (by simp [b2])) run_b2 (Env.wf_nil _)
      (match_nil _) fun s3 hm3 hpc3 ↦ ?_)
    have hk3 := after_eq run_b2 ▸ b2_keeps
    have hfr3 := hfr2.of_regs (match_nil _) hm3 (Env.wf_nil _) rfl hk3.1 hk3.2
    have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (Env.wf_nil _) hk3.2
    have e3 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X27],
        s3.data.regs.getXReg r = s2.data.regs.getXReg r := by
      intro r hr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Match.reg_eq (match_nil _) hm3 rfl rfl
    simp only [PcOk] at hpc3
    have hb3 : Base m0 s3.data := hb2.of_keep hfr3 fun r hr' ↦ e3 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide)
    have hx21 : s3.data.regs.X6.toNat = (wd m0 w0.toNat).toNat :=
      congrArg UInt64.toNat ((e3 .X6 (by simp)).trans h21)
    have hx22 : s3.data.regs.X23.toNat = 0 := by
      show (s3.data.regs.getXReg .X23).toBitVec.toNat = 0
      rw [hm3.regs .X23 _ rfl]; rfl
    have hx25 : s3.data.regs.X27.toNat = w0.toNat + 1 :=
      (congrArg UInt64.toNat (e3 .X27 (by simp))).trans h25
    have hcm : Cm m0 (wd m0 w0.toNat).toNat 0 (w0.toNat + 1) 0 s3.data :=
      ⟨hb3, hx21, hx22, hx25, hd3 ▸ hcur, UInt64.toBitVec_inj.mp (hm3.regs .X28 _ rfl),
        UInt64.toBitVec_inj.mp (hm3.regs .X26 _ rfl), UInt64.toBitVec_inj.mp (hm3.regs .X25 _ rfl),
        UInt64.toBitVec_inj.mp (hm3.regs .X29 _ rfl), by omega, by omega⟩
    have hx6 : s3.data.regs.X22 = 4 := UInt64.toBitVec_inj.mp (hm3.regs .X22 _ rfl)
    exact goto hpc3 (vals hp h hkmul _ rfl hcm hx6 (by rw [hres', Nat.sub_zero]))

end

end NativeRustcVmArm.Program.BlockValue
