module

public import NativeRustcVmArm.Program.BlockValue.Pos

/-!
# `block_value`'s values (AArch64)

`mul`: from `b14` (`MSt`), the value times its positions' weights (`b14`, `b15`: two `kmul`s,
`out` and the words' address spilled at SP + 24, SP + 16), added to the block's value (`b16`),
then the next value (`b3`) or, the values done, `some` (`b17`, `b21`). `vals`: from `b3`, a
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
    B + EW.scale v s = ⟨kmul v s.c0 ^^^ B.c0, kmul v s.c1 ^^^ B.c1⟩ := by
  show (⟨B.c0 ^^^ kmul v s.c0, B.c1 ^^^ kmul v s.c1⟩ : EW) = _
  rw [UInt64.xor_comm B.c0, UInt64.xor_comm B.c1]

variable [Host] {k : Nat}

/-- **A value's product**, added to the block's value: the next value, or `some`. -/
theorem mul (hp : Placed code k) (h : ProgramBlockValuePre m0)
    (hkmul : Spec (Labels.label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {cnt i a : Nat} {B : EW} {v : UInt64} {s : EW} {st : MachineData} (hM : MSt m0 cnt i a B v s st)
    (hr : res m0 = (prog m0).valuesSum (lowOf m0) (cnt - (i + 1)) a (B + EW.scale v s))
    (hnext : ∀ st', i + 1 < cnt → Cm m0 cnt (i + 1) a (B + EW.scale v s) st' →
      st'.regs.X6 = 4 → Eventually (step1 Host.exe) (Goal m0) ⟨st', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) (Goal m0) ⟨st, Host.addrOf (k + b14Offset)⟩ := by
  obtain ⟨hS, -, -, hc, -⟩ := pre_parts h
  have hF : 128 ≤ NB := by decide
  have hle : 128 + kmulStack ≤ NB := by decide
  obtain ⟨-, hfnw, hfe⟩ := frame_ok hS hF
  have hcm := hM.cm
  have hb := hcm.base
  have hfr := hb.fr
  have hfb : ∀ p, InRange (fbOf m0) 32 p → InRange (stackBelow m0 NB) NB p := fun p hp ↦
    inRange_frame_sub hS hF (o := 0) (n := 32) (by omega)
      (by rw [NativeRustcVm.addr_add_zero]; exact hp)
  -- `b14`: the spills, `kmul(v, s₀)`
  have hm := match_fr h hfr
  refine exec_then (inf hp b14_in_code (by simp [b14])) run_b14 (wf_fr h hfr) hm
    fun s1 hm1 hpc1 ↦ ?_
  have hk1 := after_eq run_b14 ▸ b14_keeps
  have hfr1 := Fr.of_low h hfr hm1 hk1.1 fun w hw ↦ ⟨(hk1.2 w hw).1, (hk1.2 w hw).2.2⟩
  have hs1 : SameOutside st.dmem s1.data.dmem (InRange (fbOf m0) 32) :=
    same_region_le hm1 (wf_fr h hfr) (r := 0) rfl (by decide)
      fun w hw ↦ ⟨(hk1.2 w hw).1, (hk1.2 w hw).2.2⟩
  have w24 : WordAt s1.data.dmem (fbOf m0 + BitVec.ofNat 64 24) m0.regs.X0 := by
    have := Match.wordAt_write hm1 (r := 0) (o := 24) rfl (by decide) (v := .reg .X0) (by decide)
    convert this using 1
    show _ = UInt64.ofBitVec (st.regs.getXReg .X0).toBitVec
    rw [UInt64.ofBitVec_toBitVec]; exact hb.x0.symm
  have w16 : WordAt s1.data.dmem (fbOf m0 + BitVec.ofNat 64 16) m0.regs.X1 := by
    have := Match.wordAt_write hm1 (r := 0) (o := 16) rfl (by decide) (v := .reg .X1) (by decide)
    convert this using 1
    show _ = UInt64.ofBitVec (st.regs.getXReg .X1).toBitVec
    rw [UInt64.ofBitVec_toBitVec]; exact hb.x1.symm
  have r1 : ∀ r ∈ [XReg.X19, .X20, .X21, .X24, .X25, .X29], s1.data.regs.getXReg r =
      st.regs.getXReg r := by
    intro r hr'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_eq hm hm1 rfl rfl
  have f0 : s1.data.regs.X0 = v := (UInt64.toBitVec_inj.mp (hm1.regs .X0 _ rfl)).trans hM.x19
  have f1 : s1.data.regs.X1 = s.c0 := (UInt64.toBitVec_inj.mp (hm1.regs .X1 _ rfl)).trans hM.x8
  have f22 : s1.data.regs.X22.toNat = i + 1 := by
    show (s1.data.regs.getXReg .X22).toBitVec.toNat = _
    rw [hm1.regs .X22 _ rfl]
    sym_simp
    have := hcm.hi; have := hcm.x21; have := st.regs.X21.toNat_lt
    exact add1_toNat hcm.x22 (by omega)
  have f2 : s1.data.regs.X28 = m0.regs.X2 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X28 _ rfl)).trans hb.x2
  have f3 : s1.data.regs.X26 = m0.regs.X3 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X26 _ rfl)).trans hb.x3
  have f4 : s1.data.regs.X23 = m0.regs.X4 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl)).trans hb.x4
  have f5 : s1.data.regs.X27 = m0.regs.X5 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X27 _ rfl)).trans hb.x5
  refine call_then hpc1 hkmul (hfr1.stackOk hS (by decide) hle) fun s2 hpc2 ⟨hk0, hsame2, hsv2⟩ ↦ ?_
  have hfr2 := hfr1.call hS hle slots_le hsame2 hsv2
  have bc2 : ∀ {o : Nat} {w : UInt64}, o + 8 ≤ 128 → WordAt s1.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w →
      WordAt s2.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w := fun ho hw ↦
    hfr1.bytes_call hS hle hsame2 (by rw [NativeRustcVm.length_wordBytes]; omega) hw
  have hk0' : s2.data.regs.X0 = kmul v s.c0 := hk0.trans (by rw [f0, f1])
  have hstk2 : ∀ p, InRange (stackBelow s1.data kmulStack) kmulStack p →
      InRange (stackBelow m0 NB) NB p := fun p hp' ↦
    inRange_stack_sub hp' hfr1.sp (by decide) hS.2.1
  have hcur2 : WordAt s2.data.dmem (cA m0) a.toUInt64 :=
    keep_off hS hc hsame2 hstk2 (by rw [NativeRustcVm.length_wordBytes])
      (keep_off hS hc hs1 hfb (by rw [NativeRustcVm.length_wordBytes]) hcm.cur)
  -- `b15`: `k₀` spilled, `kmul(v, s₁)`
  have hm2 := match_fr h hfr2
  have hpc2' : s2.pc = Host.addrOf (k + b15Offset) := hpc2
  refine exec_at (inf hp b15_in_code (by simp [b15])) run_b15 (wf_fr h hfr2) hpc2' hm2
    fun s3 hm3 hpc3 ↦ ?_
  have hk3 := after_eq run_b15 ▸ b15_keeps
  have hall3 : ∀ w ∈ (after b15 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 32 :=
    fun w hw ↦ ⟨(hk3.2 w hw).1, by have := (hk3.2 w hw).2.2; omega⟩
  have hfr3 := Fr.of_low h hfr2 hm3 hk3.1 hall3
  have hs3 : SameOutside s2.data.dmem s3.data.dmem (InRange (fbOf m0) 32) :=
    same_region_le hm3 (wf_fr h hfr2) (r := 0) rfl (by decide) hall3
  have kp3 : ∀ {o : Nat} {w : UInt64}, 16 ≤ o → o + 8 ≤ 128 →
      WordAt s2.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w →
      WordAt s3.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w := by
    intro o w h1 h2 hw i hi
    have hi' : i < 8 := by rwa [NativeRustcVm.length_wordBytes] at hi
    rw [NativeRustcVm.addr_add_add, Match.keep hm3 (wf_fr h hfr2) (r := 0) rfl (o := o) (len := 8)
      h2 (fun w hw ↦ ⟨(hk3.2 w hw).1, .inl (by have := (hk3.2 w hw).2.2; omega)⟩) i hi',
      ← NativeRustcVm.addr_add_add]
    exact hw i hi
  have w8 : WordAt s3.data.dmem (fbOf m0 + BitVec.ofNat 64 8) (kmul v s.c0) := by
    have := Match.wordAt_write hm3 (r := 0) (o := 8) rfl (by decide) (v := .reg .X0) (by decide)
    convert this using 1
    show _ = UInt64.ofBitVec (s2.data.regs.getXReg .X0).toBitVec
    rw [UInt64.ofBitVec_toBitVec]; exact hk0'.symm
  have r3 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
      s3.data.regs.getXReg r = s1.data.regs.getXReg r := by
    intro r hr'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (Match.reg_eq hm2 hm3 rfl rfl).trans (hsv2.1 _ rfl)
  have g0 : s3.data.regs.X0 = v :=
    (UInt64.toBitVec_inj.mp (hm3.regs .X0 _ rfl)).trans ((hsv2.1 .X19 rfl).trans
      ((r1 .X19 (by simp)).trans hM.x19))
  have g1 : s3.data.regs.X1 = s.c1 :=
    (UInt64.toBitVec_inj.mp (hm3.regs .X1 _ rfl)).trans ((hsv2.1 .X20 rfl).trans
      ((r1 .X20 (by simp)).trans hM.x20))
  have hcur3 : WordAt s3.data.dmem (cA m0) a.toUInt64 :=
    keep_off hS hc hs3 hfb (by rw [NativeRustcVm.length_wordBytes]) hcur2
  refine call_then hpc3 hkmul (hfr3.stackOk hS (by decide) hle) fun s4 hpc4 ⟨hk1, hsame4, hsv4⟩ ↦ ?_
  have hfr4 := hfr3.call hS hle slots_le hsame4 hsv4
  have bc4 : ∀ {o : Nat} {w : UInt64}, o + 8 ≤ 128 →
      WordAt s3.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w →
      WordAt s4.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w := fun ho hw ↦
    hfr3.bytes_call hS hle hsame4 (by rw [NativeRustcVm.length_wordBytes]; omega) hw
  have hk1' : s4.data.regs.X0 = kmul v s.c1 := hk1.trans (by rw [g0, g1])
  have hcur4 : WordAt s4.data.dmem (cA m0) a.toUInt64 :=
    keep_off hS hc hsame4 (fun p hp' ↦ inRange_stack_sub hp' hfr3.sp (by decide) hS.2.1)
      (by rw [NativeRustcVm.length_wordBytes]) hcur3
  have u24 := bc4 (by decide) (kp3 (by decide) (by decide) (bc2 (by decide) w24))
  have u16 := bc4 (by decide) (kp3 (by decide) (by decide) (bc2 (by decide) w16))
  have u8 := bc4 (by decide) w8
  -- `b16`: the arguments back, the block's value, the count
  have hm4 := match_fr h hfr4
  have hpc4' : s4.pc = Host.addrOf (k + b16Offset) := hpc4
  refine exec_at (inf hp b16_in_code (by simp [b16])) run_b16 (wf_fr h hfr4) hpc4' hm4
    fun s5 hm5 hpc5 ↦ ?_
  have hk5 := after_eq run_b16 ▸ b16_keeps
  have hfr5 := hfr4.of_regs hm4 hm5 (wf_fr h hfr4) rfl hk5.1 hk5.2
  have hd5 : s5.data.dmem = s4.data.dmem := hm5.dmem_eq (wf_fr h hfr4) hk5.2
  have r4 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
      s4.data.regs.getXReg r = s1.data.regs.getXReg r := by
    have cs : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        calleeSaved r = true := by decide
    exact fun r hr' ↦ (hsv4.1 r (cs r hr')).trans (r3 r hr')
  have k5 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X25], s5.data.regs.getXReg r =
      s4.data.regs.getXReg r := by
    intro r hr'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_eq hm4 hm5 rfl rfl
  have lw' : ∀ {o : Nat} {w : UInt64}, WordAt s4.data.dmem (fbOf m0 + BitVec.ofNat 64 o) w →
      (Env.ofMachine s4.data [(fbOf m0, 128)]).load 0 o 8 = w.toBitVec := fun hw ↦ load_word hw
  have e_mov : ∀ (r r' : XReg) (x : UInt64), (after b16 frS).reg r = some (.reg r') →
      s4.data.regs.getXReg r' = x → s5.data.regs.getXReg r = x := fun r r' x h1 h2 ↦
    UInt64.toBitVec_inj.mp ((hm5.regs r _ h1).trans (congrArg UInt64.toBitVec h2))
  have hb5 : Base m0 s5.data :=
    ⟨hfr5, UInt64.toBitVec_inj.mp ((hm5.regs .X0 _ rfl).trans (lw' u24)),
      UInt64.toBitVec_inj.mp ((hm5.regs .X1 _ rfl).trans (lw' u16)),
      e_mov .X2 .X28 _ rfl ((r4 .X28 (by simp)).trans f2),
      e_mov .X3 .X26 _ rfl ((r4 .X26 (by simp)).trans f3),
      e_mov .X4 .X23 _ rfl ((r4 .X23 (by simp)).trans f4),
      e_mov .X5 .X27 _ rfl ((r4 .X27 (by simp)).trans f5)⟩
  have hB : B + EW.scale v s = ⟨s5.data.regs.X29, s5.data.regs.X24⟩ := by
    rw [scale_add]
    congr 1
    · apply UInt64.toBitVec_inj.mp
      rw [show s5.data.regs.X29.toBitVec = _ from hm5.regs .X29 _ rfl]
      sym_simp
      rw [lw' u8, Env.ofMachine_regs, r4 .X29 (by simp), r1 .X29 (by simp),
        show st.regs.getXReg .X29 = B.c0 from hcm.x29]
      rfl
    · apply UInt64.toBitVec_inj.mp
      rw [show s5.data.regs.X24.toBitVec = _ from hm5.regs .X24 _ rfl]
      sym_simp
      rw [Env.ofMachine_regs, Env.ofMachine_regs, show s4.data.regs.getXReg .X0 = _ from hk1',
        r4 .X24 (by simp), r1 .X24 (by simp), show st.regs.getXReg .X24 = B.c1 from hcm.x24]
      rfl
  have h21 : (s4.data.regs.getXReg .X21).toBitVec.toNat = cnt := by
    rw [r4 .X21 (by simp), r1 .X21 (by simp)]; exact hcm.x21
  have h22 : (s4.data.regs.getXReg .X22).toBitVec.toNat = i + 1 := by
    rw [r4 .X22 (by simp)]; exact f22
  have hc5 : (SBool.cmp .eq .W64 (.reg .X22) (.reg .X21)).not.eval
      (Env.ofMachine s4.data [(fbOf m0, 128)]) = decide (i + 1 ≠ cnt) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_beq_toNat, h22, h21]
    simp only [ne_eq, decide_not]
  have x21 : s5.data.regs.X21.toNat = cnt := by
    show (s5.data.regs.getXReg .X21).toBitVec.toNat = _
    rw [k5 .X21 (by simp)]; exact h21
  have x22 : s5.data.regs.X22.toNat = i + 1 := by
    show (s5.data.regs.getXReg .X22).toBitVec.toNat = _
    rw [k5 .X22 (by simp)]; exact h22
  have x25 : s5.data.regs.X25.toNat = a := by
    show (s5.data.regs.getXReg .X25).toBitVec.toNat = _
    rw [k5 .X25 (by simp), r4 .X25 (by simp), r1 .X25 (by simp)]; exact hcm.x25
  have hcur5 : WordAt s5.data.dmem (cA m0) a.toUInt64 := hd5 ▸ hcur4
  simp only [PcOk] at hpc5
  rw [hc5] at hpc5
  by_cases hlast : i + 1 = cnt
  · simp only [show decide (i + 1 ≠ cnt) = false from decide_eq_false (by simpa using hlast),
      Bool.false_eq_true, ↓reduceIte] at hpc5
    -- `b17`: to `some`
    refine goto hpc5 (exec_then (inf hp b17_in_code (by simp [b17])) run_b17 (Env.wf_nil _)
      (match_nil _) fun s6 hm6 hpc6 ↦ ?_)
    have hk6 := after_eq run_b17 ▸ b17_keeps
    have hfr6 := hfr5.of_regs (match_nil _) hm6 (Env.wf_nil _) rfl hk6.1 hk6.2
    have hd6 : s6.data.dmem = s5.data.dmem := hm6.dmem_eq (Env.wf_nil _) hk6.2
    have e6 : ∀ r, s6.data.regs.getXReg r = s5.data.regs.getXReg r := fun r ↦
      Match.reg_eq (match_nil _) hm6 (r := r) (v := .reg r) (by cases r <;> rfl) (by cases r <;> rfl)
    simp only [PcOk] at hpc6
    rw [hp.label (j := b21Offset) label_17_at] at hpc6
    refine goto hpc6 (exit_some hp h (hb5.of_keep hfr6 fun r _ ↦ e6 r)
      (v := B + EW.scale v s) (n := a) ((e6 .X29).trans (congrArg EW.c0 hB).symm)
      ((e6 .X24).trans (congrArg EW.c1 hB).symm)
      (hd6 ▸ hcur5) ?_)
    rw [hr, ← hlast, Nat.sub_self]
    rfl
  · simp only [show decide (i + 1 ≠ cnt) = true from decide_eq_true hlast, ↓reduceIte] at hpc5
    rw [hp.label (j := b3Offset) label_3_at] at hpc5
    exact goto hpc5 (hnext _ (by have := hcm.hi; omega)
      ⟨hb5, x21, x22, x25, hcur5, (congrArg EW.c0 hB).symm, (congrArg EW.c1 hB).symm,
        by have := hcm.hi; omega, hcm.hat⟩
      (UInt64.toBitVec_inj.mp (hm5.regs .X6 _ rfl)))

/-- **The values' loop**, from value `i` at the word `a`: to the result. -/
theorem vals (hp : Placed code k) (h : ProgramBlockValuePre m0)
    (hkmul : Spec (Labels.label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost) {cnt : Nat} :
    ∀ (d : Nat) {i a : Nat} {B : EW} {st : MachineData}, cnt - i = d → Cm m0 cnt i a B st →
      st.regs.X6 = 4 → res m0 = (prog m0).valuesSum (lowOf m0) (cnt - i) a B →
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
  have hc1 : (SBool.cmp .ult .W64 (.reg .X25) (.reg .X2)).not.eval (Env.ofMachine st []) =
      decide (wN m0 ≤ a) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_ult_toNat]
    show (!decide (st.regs.X25.toNat < st.regs.X2.toNat)) = _
    rw [hcm.x25, show st.regs.X2 = m0.regs.X2 from hb.x2]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, wN]
    omega
  simp only [PcOk] at hpc1
  rw [hc1] at hpc1
  by_cases hend : wN m0 ≤ a
  · simp only [hend, decide_true, ↓reduceIte] at hpc1
    rw [hp.label (j := b19Offset) label_15_at] at hpc1
    refine goto hpc1 (exit_none hp h hcm1.base ?_)
    rw [hr, NativeVm.Model.Program.valuesSum, getW]
    simp only [show ¬a < wN m0 by omega, ↓reduceIte, Option.bind_eq_bind, Option.bind_none]
  simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have haw : a < wN m0 := by omega
  -- `b4`: the value, the cursor past it
  have hwf := wf_rd h hfr1 haw
  have hm : Match (Env.ofMachine s1.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * a), 8)])
      (rdS .X25) s1.data :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), rfl, fun h ↦ absurd h (by decide), trivial⟩
      rfl ⟨by
        show (s1.data.regs.getXReg .X3).toBitVec = cA m0 + BitVec.ofInt 64 0
        rw [show s1.data.regs.getXReg .X3 = m0.regs.X3 from hcm1.base.x3]; simp, trivial⟩
      trivial trivial
      ⟨by
        show (wIdx .X25).eval _ = wA m0 + BitVec.ofNat 64 (8 * a) + BitVec.ofInt 64 0
        rw [wIdx_eval (j := a) (by omega) (congrArg UInt64.toBitVec hcm1.base.x1)]
        · simp
        · apply BitVec.eq_of_toNat_eq
          rw [toNat_ofNat_lt (by omega)]
          exact hcm1.x25, trivial⟩
  refine exec_at (inf hp b4_in_code (by simp [b4])) run_b4 hwf hpc1 hm fun s2 hm2 hpc2 ↦ ?_
  have hk2 := after_eq run_b4 ▸ b4_keeps
  have hfr2 := Fr.of_cur h hfr1 hm hm2 hwf rfl hk2.1 rfl hk2.2
  have hd2 := same_region hm2 hwf (r := 0) rfl hk2.2
  have e2 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X21, .X22, .X25, .X29, .X24],
      s2.data.regs.getXReg r = s1.data.regs.getXReg r := by
    intro r hr'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
    exact add1_toNat hcm1.x25 (by omega)
  have hc2 : (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .X25) (.lit 1)) (.reg .X2)).not.eval
      (Env.ofMachine s1.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * a), 8)]) =
      decide (wN m0 ≤ a + 1) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_ult_toNat,
      add1_toNat (x := (s1.data.regs.getXReg .X25).toBitVec) hcm1.x25 (by omega),
      show s1.data.regs.getXReg .X2 = m0.regs.X2 from hcm1.base.x2]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, wN]
    have : m0.regs.X2.toBitVec.toNat = m0.regs.X2.toNat := rfl
    omega
  simp only [PcOk] at hpc2
  rw [hc2] at hpc2
  by_cases hend2 : wN m0 ≤ a + 1
  · simp only [hend2, decide_true, ↓reduceIte] at hpc2
    rw [hp.label (j := b19Offset) label_15_at] at hpc2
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
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), rfl, fun h ↦ absurd h (by decide), trivial⟩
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
  have e3 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X21, .X22, .X29, .X24],
      s3.data.regs.getXReg r = s1.data.regs.getXReg r := by
    intro r hr'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (Match.reg_eq hm' hm3 rfl rfl).trans (e2 _ (by simp))
  have x19 : s3.data.regs.X19 = wd m0 a := (Match.reg_eq (r := .X19) hm' hm3 rfl rfl).trans hval
  have hleft : (Env.ofMachine s2.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * (a + 1)), 8)]).load
      1 0 8 = (wd m0 (a + 1)).toBitVec := by
    rw [load8_eq]
    show (wordOf s2.data.dmem (wA m0 + BitVec.ofNat 64 (8 * (a + 1)) + BitVec.ofNat 64 0)).toBitVec = _
    rw [NativeRustcVm.addr_add_zero, rd_word h hfr2 ha1]
  have x9 : s3.data.regs.X9 = wd m0 (a + 1) :=
    UInt64.toBitVec_inj.mp ((hm3.regs .X9 _ rfl).trans hleft)
  have x25 : s3.data.regs.X25.toNat = a + 2 := by
    show (s3.data.regs.getXReg .X25).toBitVec.toNat = _
    rw [hm3.regs .X25 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, e2 .X25 (by simp)]
    exact add2_toNat hcm1.x25 (by omega)
  have hcur : WordAt s3.data.dmem (cA m0) (a + 2).toUInt64 := by
    have := Match.wordAt_write hm3 (r := 0) (o := 0) rfl (by decide)
      (v := .bin .add .W64 (.reg .X25) (.lit 2)) (by decide)
    rw [NativeRustcVm.addr_add_zero] at this
    convert this using 1
    rw [← hm3.regs .X25 _ rfl, UInt64.ofBitVec_toBitVec]
    apply UInt64.toNat_inj.mp
    show (a + 2).toUInt64.toNat = s3.data.regs.X25.toNat
    rw [x25, toUInt64_toNat (by omega)]
  have hcm3 : Cm m0 cnt i (a + 2) B s3.data := by
    refine ⟨hcm1.base.of_keep hfr3 fun r hr' ↦ e3 r (by simp at hr' ⊢; tauto), ?_, ?_, x25, hcur,
      ?_, ?_, hcm.hi, by omega⟩
    · rw [show s3.data.regs.X21 = s1.data.regs.X21 from e3 .X21 (by simp)]; exact hcm1.x21
    · rw [show s3.data.regs.X22 = s1.data.regs.X22 from e3 .X22 (by simp)]; exact hcm1.x22
    · exact (e3 .X29 (by simp)).trans hcm1.x29
    · exact (e3 .X24 (by simp)).trans hcm1.x24
  have x6 : s3.data.regs.X6 = 4 :=
    (Match.reg_eq (r := .X6) hm' hm3 rfl rfl).trans ((Match.reg_eq (r := .X6) hm hm2 rfl rfl).trans
      ((e1 .X6).trans hx6))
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
    have e4 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X21, .X22, .X25, .X29, .X24],
        s4.data.regs.getXReg r = s3.data.regs.getXReg r := by
      intro r hr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq (match_nil _) hm4 rfl rfl
    simp only [PcOk] at hpc4
    refine goto hpc4 (hnext (a + 2) 0 (by rw [hz, positionsSum_zero]) s4.data
      ⟨hcm3.keep hfr4 hd4 e4, (Match.reg_eq (r := .X19) (match_nil _) hm4 rfl rfl).trans x19, UInt64.toBitVec_inj.mp (hm4.regs .X8 _ rfl),
        UInt64.toBitVec_inj.mp (hm4.regs .X20 _ rfl)⟩)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
    -- `b6`: the sum `0`, the positions
    refine goto hpc3 (exec_then (inf hp b6_in_code (by simp [b6])) run_b6 (Env.wf_nil _)
      (match_nil _) fun s4 hm4 hpc4 ↦ ?_)
    have hk4 := after_eq run_b6 ▸ b6_keeps
    have hfr4 := hfr3.of_regs (match_nil _) hm4 (Env.wf_nil _) rfl hk4.1 hk4.2
    have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq (Env.wf_nil _) hk4.2
    have e4 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X21, .X22, .X25, .X29, .X24],
        s4.data.regs.getXReg r = s3.data.regs.getXReg r := by
      intro r hr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq (match_nil _) hm4 rfl rfl
    simp only [PcOk] at hpc4
    refine goto hpc4 (pos hp h _ (s := 0) ⟨hcm3.keep hfr4 hd4 e4,
        (Match.reg_eq (r := .X6) (match_nil _) hm4 rfl rfl).trans x6,
        (Match.reg_eq (r := .X19) (match_nil _) hm4 rfl rfl).trans x19,
        by rw [show s4.data.regs.X9 = s3.data.regs.X9 from
          Match.reg_eq (r := .X9) (match_nil _) hm4 rfl rfl, x9], hz,
        UInt64.toBitVec_inj.mp (hm4.regs .X8 _ rfl), UInt64.toBitVec_inj.mp (hm4.regs .X20 _ rfl)⟩
      (fun a' s' st' he hMs ↦ hnext a' s' he st' hMs) hrn)

end

end NativeRustcVmArm.Program.BlockValue
