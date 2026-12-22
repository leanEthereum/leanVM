module

public import NativeRustcVmArm.Whir.LanesOf.Ret

/-! The wide and scalar loops for reversing base-field rows. -/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.LanesOf

@[expose] public def RvEnd (m0 st : MachineData) : Prop :=
  Body m0 (revL m0) (4 * qOf m0) st ∧ st.regs.X2.toNat = lenOf m0 ∧
    st.regs.X10.toNat = lenOf m0 ∧ st.regs.X11.toNat = 4 * qOf m0 ∧
    st.regs.X8.toBitVec = outOf m0 + BitVec.ofNat 64 (96 * qOf m0) ∧
    st.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - 4 * qOf m0))

public section

variable [Host] {k : Nat}

/-- Reverse and embed four scalar words. -/
theorem rv_step (hp : Placed code k) {m0 : MachineData} (hpre : LanesOfPre m0) {j : Nat}
    {st : MachineData} (hL : RvLoop m0 j st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (RvEnd m0 s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.LanesOf.b9Offset)) ∨
        (RvLoop m0 (j + 1) s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.LanesOf.b8Offset)))
      ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.LanesOf.b8Offset)⟩ := by
  have hb := hL.body
  have hj := hL.hj
  have hn := pre_len hpre
  unfold qOf at hj
  have hnw : NativeRustcVm.NoWrap (outOf m0) 1536 := (pre_parts hpre).2.1.1.2
  let o := lenOf m0 - 4 - 4 * j
  have hwf : (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * o), 32),
      (outOf m0 + BitVec.ofNat 64 (24 * (4 * j)), 96)]).WF :=
    wf_two hpre hb.fr (by omega) (by omega) (by omega) (by omega)
  have hm : Match (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * o), 32),
      (outOf m0 + BitVec.ofNat 64 (24 * (4 * j)), 96)]) revS st :=
    match_ofMachine
      ⟨rfl, fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl
      ⟨by
        show st.regs.X13.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 16
        rw [hL.x13, addr_add, show 8 * o + 16 = 8 * lenOf m0 - 16 - 32 * j by omega],
       by
        show st.regs.X12.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * (4 * j)) + BitVec.ofNat 64 48
        rw [hL.x12, addr_add, show 24 * (4 * j) + 48 = 96 * j + 48 by omega], trivial⟩
      trivial trivial trivial
  refine exec_then (inf hp b8_in_code (by simp [b8])) run_b8 hwf hm fun s hm' hpc ↦ ?_
  have hk := after_eq run_b8 ▸ b8_keeps
  have hfr := hb.fr.of_lanes hpre hm hm' hwf rfl hk.1 (c := 4 * j) rfl le_rfl hk.2 (by omega)
  have hsame := same_region hm' hwf (r := 1) rfl hk.2
  have w0 := Match.ewAt_write hm' (r := 1) (o := 0) rfl (by native_decide) (v0 := .load 0 24 8)
    (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide) (by native_decide)
  have w1 := Match.ewAt_write hm' (r := 1) (o := 24) rfl (by native_decide) (v0 := .load 0 16 8)
    (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide) (by native_decide)
  have w2 := Match.ewAt_write hm' (r := 1) (o := 48) rfl (by native_decide) (v0 := .load 0 8 8)
    (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide) (by native_decide)
  have w3 := Match.ewAt_write hm' (r := 1) (o := 72) rfl (by native_decide) (v0 := .load 0 0 8)
    (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide) (by native_decide)
  rw [load_eval hpre hb.fr (t := 3) rfl (by omega), addr_add, revL_of (c := 4 * j + 0) (by omega),
    show 24 * (4 * j) + 0 = 24 * (4 * j + 0) by omega] at w0
  rw [load_eval hpre hb.fr (t := 2) rfl (by omega), addr_add, revL_of (c := 4 * j + 1) (by omega),
    show 24 * (4 * j) + 24 = 24 * (4 * j + 1) by omega] at w1
  rw [load_eval hpre hb.fr (t := 1) rfl (by omega), addr_add, revL_of (c := 4 * j + 2) (by omega),
    show 24 * (4 * j) + 48 = 24 * (4 * j + 2) by omega] at w2
  rw [load_eval hpre hb.fr (t := 0) rfl (by omega), addr_add, revL_of (c := 4 * j + 3) (by omega),
    show 24 * (4 * j) + 72 = 24 * (4 * j + 3) by omega] at w3
  have hl : Lanes m0 (revL m0) (4 * j + 4) s.data :=
    hb.lanes.extend (w := 4) hnw (by omega) hsame fun t ht ↦
      match t, ht with
      | 0, _ => w0
      | 1, _ => w1
      | 2, _ => w2
      | 3, _ => w3
  have hb' : Body m0 (revL m0) (4 * j + 4) s.data :=
    ⟨hfr, hl, (reg_kept hm' (r := .X1) rfl).trans hb.x1, (reg_kept hm' (r := .X3) rfl).trans hb.x3,
      (reg_kept hm' (r := .X30) rfl).trans hb.x30⟩
  have h14 : (st.regs.getXReg .X14).toBitVec.toNat = 4 * qOf m0 - 4 * j := hL.x14
  have kp : ∀ r ∈ [XReg.X2, .X8, .X9, .X10, .X11], s.data.regs.getXReg r = st.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact reg_kept hm' rfl
  have hc : ((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .X14) (.lit 4)) (.lit 0)).not.eval
      (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * o), 32),
        (outOf m0 + BitVec.ofNat 64 (24 * (4 * j)), 96)])) = decide (j + 1 ≠ qOf m0) := by
    sym_simp
    rw [Env.ofMachine_regs, bv_beq_toNat, toNat_sub_ofNat (by rw [h14]; unfold qOf; omega), h14,
      toNat_ofNat_lt (by native_decide)]
    by_cases h : j + 1 = qOf m0
    · simp [h]; omega
    · simp [h]; unfold qOf at h ⊢; omega
  by_cases hlast : j + 1 = qOf m0
  · have hpc' := pc_fall hpc (by rw [hc]; simp [hlast])
    refine .done _ (.inl ⟨⟨by rw [← hlast]; exact hb', ?_, ?_, ?_, ?_, ?_⟩, hpc'⟩)
    · rw [show s.data.regs.X2 = st.regs.X2 from kp .X2 (by simp)]; exact hL.x2
    · rw [show s.data.regs.X10 = st.regs.X10 from kp .X10 (by simp)]; exact hL.x10
    · rw [show s.data.regs.X11 = st.regs.X11 from kp .X11 (by simp)]; exact hL.x11
    · rw [show s.data.regs.X8 = st.regs.X8 from kp .X8 (by simp)]; exact hL.x8
    · rw [show s.data.regs.X9 = st.regs.X9 from kp .X9 (by simp)]; exact hL.x9
  · have hpc' := pc_taken hpc (by rw [hc]; simp [hlast])
    rw [hp.label (j := NativeRustcVmArm.Vm.LanesOf.b8Offset) NativeRustcVmArm.Vm.LanesOf.label_7_at] at hpc'
    refine .done _ (.inr ⟨⟨by rw [show 4 * (j + 1) = 4 * j + 4 by omega]; exact hb', ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, by unfold qOf at hlast ⊢; omega⟩, hpc'⟩)
    · rw [show s.data.regs.X2 = st.regs.X2 from kp .X2 (by simp)]; exact hL.x2
    · rw [show s.data.regs.X10 = st.regs.X10 from kp .X10 (by simp)]; exact hL.x10
    · rw [show s.data.regs.X11 = st.regs.X11 from kp .X11 (by simp)]; exact hL.x11
    · have h := hm'.regs .X14 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs] at h
      refine toNat_of_eq h ?_
      rw [toNat_sub_ofNat (by rw [h14]; unfold qOf; omega), h14]
      omega
    · have h := hm'.regs .X13 _ rfl
      simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some,
        Option.getD_some] at h
      rw [add_ofInt_neg _ (n := 8 * o) (z := -16) (c := 16) (by omega)
        (by unfold qOf at hlast; omega)] at h
      rw [show 8 * lenOf m0 - 16 - 32 * (j + 1) = 8 * o - 16 by unfold qOf at hlast; omega]
      exact h
    · have h : (s.data.regs.getXReg .X12).toBitVec =
          outOf m0 + BitVec.ofNat 64 (24 * (4 * j)) + BitVec.ofInt 64 144 := hm'.regs .X12 _ rfl
      rw [show BitVec.ofInt 64 144 = BitVec.ofNat 64 144 from rfl, addr_add,
        show 24 * (4 * j) + 144 = 96 * (j + 1) + 48 by omega] at h
      exact h
    · rw [show s.data.regs.X8 = st.regs.X8 from kp .X8 (by simp)]; exact hL.x8
    · rw [show s.data.regs.X9 = st.regs.X9 from kp .X9 (by simp)]; exact hL.x9

/-- Reverse and embed one scalar word. -/
theorem rv1_step (hp : Placed code k) {m0 : MachineData} (hpre : LanesOfPre m0) {i : Nat}
    {st : MachineData} (hL : Rv1Loop m0 i st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (Done m0 (revL m0) (lenOf m0) s.data ∧ s.pc = Host.addrOf (k + b13Offset)) ∨
        (Rv1Loop m0 (i + 1) s.data ∧ s.pc = Host.addrOf (k + b11Offset)))
      ⟨st, Host.addrOf (k + b11Offset)⟩ := by
  have hb := hL.body
  have hi := hL.hi
  have hn := pre_len hpre
  have hnw : NativeRustcVm.NoWrap (outOf m0) 1536 := (pre_parts hpre).2.1.1.2
  have hrw : (rowOf m0).toNat + 8 * lenOf m0 ≤ 2 ^ 64 := (pre_parts hpre).1.1.2
  have how : (outOf m0).toNat + 1536 ≤ 2 ^ 64 := hnw
  let o := lenOf m0 - 1 - i
  let env := Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * o), 8),
    (outOf m0 + BitVec.ofNat 64 (24 * i), 24)]
  have hwf : env.WF := wf_two hpre hb.fr (by omega) (by omega) (by omega) (by omega)
  have hm : Match env rev1S st := match_ofMachine
    ⟨rfl, fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl
    ⟨by show _ = rowOf m0 + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 0; rw [NativeRustcVm.addr_add_zero]; exact hL.x9,
      by show _ = outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 0; rw [NativeRustcVm.addr_add_zero]; exact hL.x8,
      trivial⟩
    trivial trivial trivial
  refine exec_then (inf hp b11_in_code (by simp [b11])) run_b11 hwf hm fun s hm' hpc ↦ ?_
  have hk := after_eq run_b11 ▸ b11_keeps
  have hfr := hb.fr.of_lanes hpre hm hm' hwf rfl hk.1 (c := i) rfl le_rfl hk.2 (by omega)
  have hsame := same_region hm' hwf (r := 1) rfl hk.2
  have w := Match.ewAt_write hm' (r := 1) (o := 0) rfl (by native_decide) (v0 := .load 0 0 8)
    (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide) (by native_decide)
  rw [load_eval hpre hb.fr (t := 0) rfl (by omega), NativeRustcVm.addr_add_zero,
    revL_of (c := i + 0) (by omega), show 24 * i = 24 * (i + 0) by omega] at w
  have hl : Lanes m0 (revL m0) (i + 1) s.data :=
    hb.lanes.extend (w := 1) hnw (by omega) hsame fun t ht ↦ match t, ht with | 0, _ => w
  have hbody : Body m0 (revL m0) (i + 1) s.data :=
    ⟨hfr, hl, (reg_kept hm' (r := .X1) rfl).trans hb.x1, (reg_kept hm' (r := .X3) rfl).trans hb.x3,
      (reg_kept hm' (r := .X30) rfl).trans hb.x30⟩
  have x2 : s.data.regs.X2.toNat = lenOf m0 := by
    rw [show s.data.regs.X2 = st.regs.X2 from reg_kept hm' (r := .X2) rfl]; exact hL.x2
  have x10 : s.data.regs.X10.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * lenOf m0) := by
    rw [show s.data.regs.X10 = st.regs.X10 from reg_kept hm' (r := .X10) rfl]; exact hL.x10
  have x8 : s.data.regs.X8.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * (i + 1)) := by
    have h : s.data.regs.X8.toBitVec =
        outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 24 := hm'.regs .X8 _ rfl
    rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add,
      show 24 * i + 24 = 24 * (i + 1) by omega] at h
    exact h
  have hc : (SBool.cmp .eq .W64 (.ptr 1 24) (.reg .X10)).eval env =
      decide (i + 1 = lenOf m0) := by
    sym_simp
    change (outOf m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 == st.regs.X10.toBitVec) = _
    rw [hL.x10, addr_add]
    rw [show 24 * i + 24 = 24 * (i + 1) by omega]
    by_cases he : i + 1 = lenOf m0
    · rw [he]; simp
    · have hne : outOf m0 + BitVec.ofNat 64 (24 * (i + 1)) ≠
          outOf m0 + BitVec.ofNat 64 (24 * lenOf m0) := by
        intro heq
        have hc := congrArg (fun x : BitVec 64 ↦ x - outOf m0) heq
        have cancel (a b : BitVec 64) : a + b - a = b := by
          rw [BitVec.add_comm a b, BitVec.add_sub_cancel]
        simp only [cancel] at hc
        have hn' := congrArg BitVec.toNat hc
        rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at hn'
        omega
      rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false he]
  by_cases hlast : i + 1 = lenOf m0
  · have hpc' := pc_taken hpc (by rw [hc]; simp [hlast])
    rw [hp.label (j := b13Offset) label_12_at] at hpc'
    exact .done _ (.inl ⟨⟨hlast ▸ hbody, x2⟩, hpc'⟩)
  refine goto (pc_fall hpc (by rw [hc]; simp [hlast])) ?_
  refine exec_then (inf hp b12_in_code (by simp [b12])) run_b12 (Env.wf_nil _) (match_nil _)
    fun s2 hm2 hpc2 ↦ ?_
  have hk2 := after_eq run_b12 ▸ b12_keeps
  have hbody2 := hbody.of_regsS hm2 hk2.1 hk2.2 rfl rfl rfl
  have h11 : s.data.regs.X11.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * o) := by
    rw [show s.data.regs.X11 = st.regs.X11 from reg_kept hm' (r := .X11) rfl]; exact hL.x11
  have hc2 : ((SBool.cmp .eq .W64 (.reg .X11) (.reg .X1)).not.eval (Env.ofMachine s.data [])) = true := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_beq_toNat]
    change (!decide (s.data.regs.X11.toBitVec.toNat = s.data.regs.X1.toBitVec.toNat)) = true
    rw [h11, hbody.x1, toNat_add_ofNat' (by omega)]
    have ho : 0 < o := by omega
    simp [rowOf, show 8 * o ≠ 0 by omega]
  have hpc2' := pc_taken hpc2 hc2
  rw [hp.label (j := b11Offset) label_10_at] at hpc2'
  have x9 : s.data.regs.X9.toBitVec =
      rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - 1 - (i + 1))) := by
    have h := hm'.regs .X9 (.ptr 0 (-8)) rfl
    change s.data.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * o) +
      BitVec.ofInt 64 (-8) at h
    rw [add_ofInt_neg _ (n := 8 * o) (z := -8) (c := 8) (by omega) (by omega)] at h
    rw [h, show 8 * o - 8 = 8 * (lenOf m0 - 1 - (i + 1)) by omega]
  exact .done _ (.inr ⟨⟨hbody2,
    by rw [show s2.data.regs.X2 = s.data.regs.X2 from reg_kept hm2 (r := .X2) rfl]; exact x2,
    by rw [show s2.data.regs.X8 = s.data.regs.X8 from reg_kept hm2 (r := .X8) rfl]; exact x8,
    by rw [show s2.data.regs.X10 = s.data.regs.X10 from reg_kept hm2 (r := .X10) rfl]; exact x10,
    by rw [show s2.data.regs.X9 = s.data.regs.X9 from reg_kept hm2 (r := .X9) rfl]; exact x9,
    (hm2.regs .X11 _ rfl).trans (show (s.data.regs.getXReg .X9).toBitVec = _ from x9), by omega⟩, hpc2'⟩)

/-- Enter the scalar loop at its first unread word. -/
theorem rv_tail (hp : Placed code k) {m0 : MachineData} {e : Nat} {st : MachineData}
    (hT : RvTail m0 e st) :
    Eventually (step1 Host.exe) (fun s ↦ Rv1Loop m0 e s.data ∧ s.pc = Host.addrOf (k + b11Offset))
      ⟨st, Host.addrOf (k + b10Offset)⟩ := by
  have he := hT.he
  refine exec_then (inf hp b10_in_code (by simp [b10])) run_b10 (Env.wf_nil _) (match_nil _)
    fun s hm hpc ↦ .done _ ⟨?_, hpc⟩
  have hk := after_eq run_b10 ▸ b10_keeps
  have hx9 : st.regs.X9.toBitVec - BitVec.ofNat 64 8 =
      rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - 1 - e)) := by
    rw [hT.x9, sub_ofNat _ (by omega), show 8 * (lenOf m0 - e) - 8 = 8 * (lenOf m0 - 1 - e) by omega]
  refine ⟨hT.body.of_regsS hm hk.1 hk.2 rfl rfl rfl,
    by rw [show s.data.regs.X2 = st.regs.X2 from reg_kept hm (r := .X2) rfl]; exact hT.x2,
    by rw [show s.data.regs.X8 = st.regs.X8 from reg_kept hm (r := .X8) rfl]; exact hT.x8, ?_,
    (hm.regs .X9 _ rfl).trans (by sym_simp; exact hx9),
    (hm.regs .X11 _ rfl).trans (by sym_simp; exact hx9), he⟩
  have h := hm.regs .X10 _ rfl
  sym_simp at h
  rw [Env.ofMachine_regs, Env.ofMachine_regs] at h
  change s.data.regs.X10.toBitVec = st.regs.X2.toBitVec * 24 + st.regs.X3.toBitVec at h
  rw [h, show st.regs.X2.toBitVec = BitVec.ofNat 64 (lenOf m0) from
    BitVec.eq_of_toNat_eq (by rw [toNat_ofNat_lt (show lenOf m0 < 2 ^ 64 from m0.regs.X2.toNat_lt)]; exact hT.x2), hT.body.x3]
  simp [outOf, BitVec.ofNat_mul, BitVec.mul_comm, BitVec.add_comm]

end

end NativeRustcVmArm.Whir.LanesOf
