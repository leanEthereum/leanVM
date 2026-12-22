module

public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.NovelEval.Names
public import NativeRustcVmArm.Whir.NovelEval.Inv

/-! Sum the basis-weighted cubic coefficients using three scalar products per lane. -/

namespace NativeRustcVmArm.Whir.NovelEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.NovelEval NativeVm.Model
open NativeRustcVm.Whir NativeRustcArm

public section

theorem ite_ult_toNat (a b : BitVec 64) :
    (if a.ult b = true then a else b).toNat = min a.toNat b.toNat := by
  by_cases h : a.ult b = true
  · simp only [h, ↓reduceIte]
    simp only [BitVec.ult, decide_eq_true_eq] at h
    omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [BitVec.ult, decide_eq_true_eq] at h
    omega

/-- Coefficient `t` in a body. -/
theorem coef_eq {m0 st : MachineData} (hpre : NovelEvalPre m0) (hfr : NFrame m0 st) {t : Nat}
    (ht : t < cnt m0) :
    NativeRustcVm.ewOf st.dmem (m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * t)) =
      (csOf m0)[t]'(by rw [csOf_size]; exact ht) := by
  rw [csOf_get]
  refine NativeRustcVm.ewOf_congr fun i hi ↦ ?_
  rw [addr_add]
  exact hfr.get?_arg hpre.1 hpre.2.1 (fun r hr ↦ absurd hr List.not_mem_nil) _
    (by unfold cnt at ht; omega)

variable [Host] {k : Nat}

omit [Host] in
private theorem regs_kept {env : Env} {A B : SState} {s t : MachineData} [Labels]
    (ha : Match env A s) (hb : Match env B t) {r : XReg}
    (hA : A.reg r = some (.reg r)) (hB : B.reg r = some (.reg r)) :
    t.regs.getXReg r = s.regs.getXReg r := Match.reg_eq ha hb hA hB

private theorem sum_enter (hp : Placed code k) {m0 st : MachineData}
    (hM : Mid m0 st) (hx26 : st.regs.X26.toNat = lenOf m0) (hpos : 0 < lenOf m0) :
    Eventually (step1 Host.exe)
      (fun s ↦ SInv m0 0 s.data ∧ s.pc = Host.addrOf (k + b13Offset) ∧ 0 < lenOf m0)
      ⟨st, Host.addrOf (k + b12Offset)⟩ := by
  have hk := b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk run_b12 (Env.wf_nil _) (match_nil _) fun s hm hpc ↦ .done _ ?_
  have hkb := after_eq run_b12 ▸ b12_keeps
  have hd := hm.dmem_eq (Env.wf_nil _) hkb.2
  refine ⟨⟨hM.fr.of_regs (match_nil _) hm (Env.wf_nil _) rfl hkb.1 hkb.2,
    (regs_kept (match_nil _) hm (r := .X19) rfl rfl).trans hM.rg.x19, ?_, ?_, ?_, ?_, ?_, ?_,
    by unfold BasisAt; rw [show s.data.dmem = _ from hd]; exact hM.basis⟩, hpc, hpos⟩
  · rw [show s.data.regs.X26 = st.regs.X26 from regs_kept (match_nil _) hm (r := .X26) rfl rfl]
    exact hx26
  · refine (hm.regs .X28 _ rfl).trans ?_
    sym_simp
    change st.regs.X20.toBitVec + 16 = _
    rw [hM.rg.x20]
    rfl
  · refine (hm.regs .X29 _ rfl).trans ?_
    sym_simp
    change st.regs.SP.toBitVec + 80 = _
    rw [hM.fr.sp]
    rfl
  · rw [novelAcc_zero]; exact UInt64.toBitVec_inj.mp (hm.regs .X24 _ rfl)
  · rw [novelAcc_zero]; exact UInt64.toBitVec_inj.mp (hm.regs .X27 _ rfl)
  · rw [novelAcc_zero]; exact UInt64.toBitVec_inj.mp (hm.regs .X25 _ rfl)

/-- Enter the dot product, or its zero exit if there are no coefficients. -/
theorem mid_sum (hp : Placed code k) {m0 : MachineData} {st : MachineState}
    (hB : BasisExit k m0 st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (Done m0 s.data ∧ s.pc = Host.addrOf (k + b19Offset)) ∨
        (SInv m0 0 s.data ∧ s.pc = Host.addrOf (k + b13Offset) ∧ 0 < lenOf m0)) st := by
  obtain ⟨hM, hB⟩ := hB
  have h21 : (st.data.regs.getXReg .X21).toBitVec.toNat = cnt m0 := congrArg UInt64.toNat hM.rg.x21
  rcases hB with ⟨hpc, h8, hpos⟩ | ⟨hpc, hsize⟩
  · have hk := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_at hk run_b8 (Env.wf_nil _) hpc (match_nil _) fun s hm hp' ↦ ?_
    have hkb := after_eq run_b8 ▸ b8_keeps
    have hd := hm.dmem_eq (Env.wf_nil _) hkb.2
    have hh : Mid m0 s.data := ⟨hM.fr.of_regs (match_nil _) hm (Env.wf_nil _) rfl hkb.1 hkb.2,
      ⟨(regs_kept (match_nil _) hm (r := .X19) rfl rfl).trans hM.rg.x19,
       (regs_kept (match_nil _) hm (r := .X20) rfl rfl).trans hM.rg.x20,
       (regs_kept (match_nil _) hm (r := .X21) rfl rfl).trans hM.rg.x21⟩, by unfold BasisAt; rw [show s.data.dmem = _ from hd]; exact hM.basis⟩
    have h26 : s.data.regs.X26.toNat = lenOf m0 := by
      show (s.data.regs.getXReg .X26).toBitVec.toNat = _
      rw [hm.regs .X26 _ rfl]
      sym_simp
      rw [Env.ofMachine_regs, Env.ofMachine_regs, ite_ult_toNat, h21,
        show (st.data.regs.getXReg .X8).toBitVec.toNat = _ from h8]
      rfl
    simp only [PcOk] at hp'
    rw [hp.label (j := b12Offset) label_10_at] at hp'
    obtain ⟨d, pc⟩ := s
    simp only at hp'
    subst pc
    have hsize := novelPre_size_pos (whatOf m0) (cnt m0) (wn m0)
    exact (sum_enter hp hh h26 (by unfold lenOf; exact Nat.lt_min.mpr ⟨hsize, hpos⟩)).mono
      fun _ h ↦ .inr h
  · have hk := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_at hk run_b10 (Env.wf_nil _) hpc (match_nil _) fun s hm hp' ↦ ?_
    have hkb := after_eq run_b10 ▸ b10_keeps
    have hd := hm.dmem_eq (Env.wf_nil _) hkb.2
    have hh : Mid m0 s.data := ⟨hM.fr.of_regs (match_nil _) hm (Env.wf_nil _) rfl hkb.1 hkb.2,
      ⟨(regs_kept (match_nil _) hm (r := .X19) rfl rfl).trans hM.rg.x19,
       (regs_kept (match_nil _) hm (r := .X20) rfl rfl).trans hM.rg.x20,
       (regs_kept (match_nil _) hm (r := .X21) rfl rfl).trans hM.rg.x21⟩, by unfold BasisAt; rw [show s.data.dmem = _ from hd]; exact hM.basis⟩
    simp only [PcOk] at hp'
    sym_simp at hp'
    simp only [Env.ofMachine_regs, bv_beq_toNat, h21, BitVec.toNat_ofNat, Nat.zero_mod] at hp'
    by_cases h0 : cnt m0 = 0
    · have hlen : lenOf m0 = 0 := by simp [lenOf, h0]
      simp only [h0, decide_true, ↓reduceIte] at hp'
      have hl := hp.label (j := b18Offset) label_12_at
      have hkb := b18_in_code.trans hp.1 (List.cons_ne_nil _ _)
      refine exec_at hkb run_b18 (Env.wf_nil _) (hp'.trans hl) (match_nil _) fun t ht hpt ↦
        .done _ (.inl ⟨?_, hpt⟩)
      have hkb' := after_eq run_b18 ▸ b18_keeps
      refine ⟨hh.fr.of_regs (match_nil _) ht (Env.wf_nil _) rfl hkb'.1 hkb'.2,
        (regs_kept (match_nil _) ht (r := .X19) rfl rfl).trans hh.rg.x19, ?_, ?_, ?_⟩
      · rw [hlen, novelAcc_zero]; exact UInt64.toBitVec_inj.mp (ht.regs .X24 _ rfl)
      · rw [hlen, novelAcc_zero]; exact UInt64.toBitVec_inj.mp (ht.regs .X27 _ rfl)
      · rw [hlen, novelAcc_zero]; exact UInt64.toBitVec_inj.mp (ht.regs .X25 _ rfl)
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hp'
      have hlen : lenOf m0 = 1 := by unfold lenOf; rw [hsize]; omega
      have hkb := b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
      refine exec_at hkb run_b11 (Env.wf_nil _) hp' (match_nil _) fun t ht hpt ↦ ?_
      have hkb' := after_eq run_b11 ▸ b11_keeps
      have hd' := ht.dmem_eq (Env.wf_nil _) hkb'.2
      have hM' : Mid m0 t.data := ⟨hh.fr.of_regs (match_nil _) ht (Env.wf_nil _) rfl hkb'.1 hkb'.2,
        ⟨(regs_kept (match_nil _) ht (r := .X19) rfl rfl).trans hh.rg.x19,
         (regs_kept (match_nil _) ht (r := .X20) rfl rfl).trans hh.rg.x20,
         (regs_kept (match_nil _) ht (r := .X21) rfl rfl).trans hh.rg.x21⟩, by unfold BasisAt; rw [show t.data.dmem = _ from hd']; exact hh.basis⟩
      have h26 : t.data.regs.X26.toNat = lenOf m0 := by
        rw [hlen]
        exact congrArg UInt64.toNat (UInt64.toBitVec_inj.mp (ht.regs .X26 _ rfl) : t.data.regs.X26 = 1)
      obtain ⟨d, pc⟩ := t
      simp only [PcOk] at hpt
      subst pc
      exact (sum_enter hp hM' h26 (by omega)).mono fun _ h ↦ .inr h

omit [Host] in
/-- The basis is above the stack of each scalar field call. -/
private theorem call_basis {m0 st st' : MachineData} (hS : StackOk m0 novelEvalStack)
    (hc : cnt m0 ≤ 32) (hfr : NFrame m0 st) (hb : BasisAt m0 st)
    (hs : SameOutside st.dmem st'.dmem (InRange (stackBelow st kmulStack) kmulStack)) :
    BasisAt m0 st' := by
  -- The specialized basis stops after at most five doublings.
  have h32 : (basisOf m0 (wn m0)).size ≤ 32 := by
    change (novelPre (whatOf m0) (cnt m0) (wn m0)).size ≤ 32
    exact basis_size_le _ hc _
  exact hfr.bytes_call hS (by native_decide) hs (o := 80)
    (by rw [NativeRustcVm.length_wordsBytes, Array.length_toList]; omega) hb

/-- One complete cubic product and accumulation. -/
theorem sum_step (hp : Placed code k)
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {m0 : MachineData} (hpre : NovelEvalPre m0) (hc : cnt m0 ≤ 32) {t : Nat}
    (ht : t < lenOf m0) {st : MachineData} (hI : SInv m0 t st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (Done m0 s.data ∧ s.pc = Host.addrOf (k + b19Offset)) ∨
        (SInv m0 (t + 1) s.data ∧ s.pc = Host.addrOf (k + b13Offset) ∧ t + 1 < lenOf m0))
      ⟨st, Host.addrOf (k + b13Offset)⟩ := by
  have hS := hpre.1
  have hcs := hpre.2.1
  have hF : 432 ≤ novelEvalStack := by native_decide
  have hkle : 432 + kmulStack ≤ novelEvalStack := by native_decide
  obtain ⟨hfmap, hfnw, -⟩ := frame_ok hS hF
  let B := basisOf m0 (wn m0)
  have hlen : lenOf m0 = min B.size (cnt m0) := rfl
  have htB : t < B.size := by omega
  have htc : t < cnt m0 := by omega
  have htc' : t < (csOf m0).size := by rw [csOf_size]; exact htc
  let b := B[t]'htB
  let c := (csOf m0)[t]'htc'
  let ca := m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * t)
  let ba := fbOf m0 + BitVec.ofNat 64 (80 + 8 * t)
  have hcrd : Readable st ca 24 := hI.fr.readable (Readable.sub hcs.1 (by unfold cnt at htc; omega))
  have hbrd : Readable st ba 8 := hI.fr.readable (Readable.sub ⟨hfmap, hfnw⟩ (by omega))
  have hap0 := apart_frame hcs.2 hF hS.2.1
  have hcnw : m0.regs.X1.toBitVec.toNat + 24 * m0.regs.X2.toNat ≤ 2 ^ 64 := hcs.1.2
  have hfnw' : (fbOf m0).toNat + 432 ≤ 2 ^ 64 := hfnw
  have hap : Apart ca 24 ba 8 := by
    unfold Apart at hap0 ⊢
    change m0.regs.X1.toBitVec.toNat + 24 * m0.regs.X2.toNat ≤ (fbOf m0).toNat ∨
      (fbOf m0).toNat + 432 ≤ m0.regs.X1.toBitVec.toNat at hap0
    change (m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * t)).toNat + 24 ≤
        (fbOf m0 + BitVec.ofNat 64 (80 + 8 * t)).toNat ∨
      (fbOf m0 + BitVec.ofNat 64 (80 + 8 * t)).toNat + 8 ≤
        (m0.regs.X1.toBitVec + BitVec.ofNat 64 (24 * t)).toNat
    unfold cnt at htc
    rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]
    omega
  let env := Env.ofMachine st [(ca, 24), (ba, 8)]
  have hwf : env.WF := Env.wf_of ⟨hcrd, hbrd, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match env sumS st := match_ofMachine
    ⟨rfl, fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl
    ⟨by show st.regs.X28.toBitVec = ca + BitVec.ofNat 64 16; rw [hI.x28, addr_add],
     by show st.regs.X29.toBitVec = ba + BitVec.ofNat 64 0; rw [NativeRustcVm.addr_add_zero]; exact hI.x29,
     trivial⟩ trivial trivial trivial
  have hk13 := b13_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk13 run_b13 hwf hm fun s1 hm1 hp1 ↦ ?_
  have hb13 := after_eq run_b13 ▸ b13_keeps
  have f1 := hI.fr.of_regs hm hm1 hwf rfl hb13.1 hb13.2
  have B1 : BasisAt m0 s1.data := by
    unfold BasisAt
    rw [show s1.data.dmem = _ from (hm1.dmem_eq hwf hb13.2)]
    exact hI.basis
  have hb : env.load 1 0 8 = b.toBitVec := by
    apply load_word
    show NativeRustcVm.WordAt st.dmem (ba + BitVec.ofNat 64 0) b
    rw [NativeRustcVm.addr_add_zero]
    have hw := NativeRustcVm.wordsAt_getElem hI.basis (i := t) (by simpa using htB)
    rw [addr_add] at hw
    exact hw
  have hcoef : NativeRustcVm.ewOf st.dmem ca = c := coef_eq hpre hI.fr htc
  have hc0 : env.load 0 0 8 = c.c0.toBitVec := by
    rw [load8_eq, ← hcoef]; rw [show env.base 0 = ca from rfl, NativeRustcVm.addr_add_zero]; rfl
  have hc1 : env.load 0 8 8 = c.c1.toBitVec := by rw [load8_eq, ← hcoef]; rfl
  have hc2 : env.load 0 16 8 = c.c2.toBitVec := by rw [load8_eq, ← hcoef]; rfl
  have u0 : s1.data.regs.X0 = b := UInt64.toBitVec_inj.mp ((hm1.regs .X0 _ rfl).trans hb)
  have u20 : s1.data.regs.X20 = b := UInt64.toBitVec_inj.mp ((hm1.regs .X20 _ rfl).trans hb)
  have u1 : s1.data.regs.X1 = c.c0 := UInt64.toBitVec_inj.mp ((hm1.regs .X1 _ rfl).trans hc0)
  have u21 : s1.data.regs.X21 = c.c1 := UInt64.toBitVec_inj.mp ((hm1.regs .X21 _ rfl).trans hc1)
  have u22 : s1.data.regs.X22 = c.c2 := UInt64.toBitVec_inj.mp ((hm1.regs .X22 _ rfl).trans hc2)
  refine call_then hp1 hkmul (f1.stackOk hS rfl hkle) fun s2 hp2 ⟨v0, hs2, hv2⟩ ↦ ?_
  have f2 := f1.call hS hkle slots_le hs2 hv2
  have B2 := call_basis hS hc f1 B1 hs2
  have p0 : s2.data.regs.X0 = kmul b c.c0 := by rw [v0, u0, u1]
  have hk14 := b14_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hp2' : s2.pc = Host.addrOf (k + b14Offset) := hp2
  refine exec_at hk14 run_b14 (Env.wf_nil _) hp2' (match_nil _) fun s3 hm3 hp3 ↦ ?_
  have hb14 := after_eq run_b14 ▸ b14_keeps
  have f3 := f2.of_regs (match_nil _) hm3 (Env.wf_nil _) rfl hb14.1 hb14.2
  have B3 : BasisAt m0 s3.data := by
    unfold BasisAt
    rw [show s3.data.dmem = _ from (hm3.dmem_eq (Env.wf_nil _) hb14.2)]
    exact B2
  have v3b : s3.data.regs.X0 = b := (UInt64.toBitVec_inj.mp (hm3.regs .X0 _ rfl)).trans
    ((hv2.1 .X20 rfl).trans u20)
  have v3c : s3.data.regs.X1 = c.c1 := (UInt64.toBitVec_inj.mp (hm3.regs .X1 _ rfl)).trans
    ((hv2.1 .X21 rfl).trans u21)
  have p3 : s3.data.regs.X23 = kmul b c.c0 := (UInt64.toBitVec_inj.mp (hm3.regs .X23 _ rfl)).trans p0
  refine call_then hp3 hkmul (f3.stackOk hS rfl hkle) fun s4 hp4 ⟨v1, hs4, hv4⟩ ↦ ?_
  have f4 := f3.call hS hkle slots_le hs4 hv4
  have B4 := call_basis hS hc f3 B3 hs4
  have p1 : s4.data.regs.X0 = kmul b c.c1 := by rw [v1, v3b, v3c]
  have hk15 := b15_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hp4' : s4.pc = Host.addrOf (k + b15Offset) := hp4
  refine exec_at hk15 run_b15 (Env.wf_nil _) hp4' (match_nil _) fun s5 hm5 hp5 ↦ ?_
  have hb15 := after_eq run_b15 ▸ b15_keeps
  have f5 := f4.of_regs (match_nil _) hm5 (Env.wf_nil _) rfl hb15.1 hb15.2
  have B5 : BasisAt m0 s5.data := by
    unfold BasisAt
    rw [show s5.data.dmem = _ from (hm5.dmem_eq (Env.wf_nil _) hb15.2)]
    exact B4
  have v5b : s5.data.regs.X0 = b := (UInt64.toBitVec_inj.mp (hm5.regs .X0 _ rfl)).trans
    ((hv4.1 .X20 rfl).trans ((regs_kept (match_nil _) hm3 (r := .X20) rfl rfl).trans
      ((hv2.1 .X20 rfl).trans u20)))
  have v5c : s5.data.regs.X1 = c.c2 := (UInt64.toBitVec_inj.mp (hm5.regs .X1 _ rfl)).trans
    ((hv4.1 .X22 rfl).trans ((regs_kept (match_nil _) hm3 (r := .X22) rfl rfl).trans
      ((hv2.1 .X22 rfl).trans u22)))
  have p5 : s5.data.regs.X21 = kmul b c.c1 := (UInt64.toBitVec_inj.mp (hm5.regs .X21 _ rfl)).trans p1
  refine call_then hp5 hkmul (f5.stackOk hS rfl hkle) fun s6 hp6 ⟨v2, hs6, hv6⟩ ↦ ?_
  have f6 := f5.call hS hkle slots_le hs6 hv6
  have B6 := call_basis hS hc f5 B5 hs6
  have p2 : s6.data.regs.X0 = kmul b c.c2 := by rw [v2, v5b, v5c]
  have k6 : ∀ r ∈ [XReg.X19, .X24, .X25, .X26, .X27, .X28, .X29],
      s6.data.regs.getXReg r = s1.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hv6.1 _ rfl).trans ((regs_kept (match_nil _) hm5 rfl rfl).trans
        ((hv4.1 _ rfl).trans ((regs_kept (match_nil _) hm3 rfl rfl).trans (hv2.1 _ rfl))))
  have kst : ∀ r ∈ [XReg.X19, .X24, .X25, .X26, .X27],
      s6.data.regs.getXReg r = st.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact (k6 _ (by simp)).trans (regs_kept hm hm1 rfl rfl)
  have p6 : s6.data.regs.X23 = kmul b c.c0 := (hv6.1 .X23 rfl).trans
    ((regs_kept (match_nil _) hm5 (r := .X23) rfl rfl).trans ((hv4.1 .X23 rfl).trans p3))
  have e6 : s6.data.regs.X21 = kmul b c.c1 := (hv6.1 .X21 rfl).trans p5
  have hk16 := b16_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hp6' : s6.pc = Host.addrOf (k + b16Offset) := hp6
  refine exec_at hk16 run_b16 (Env.wf_nil _) hp6' (match_nil _) fun s7 hm7 hp7 ↦ ?_
  have hb16 := after_eq run_b16 ▸ b16_keeps
  have f7 := f6.of_regs (match_nil _) hm7 (Env.wf_nil _) rfl hb16.1 hb16.2
  have B7 : BasisAt m0 s7.data := by
    unfold BasisAt
    rw [show s7.data.dmem = _ from (hm7.dmem_eq (Env.wf_nil _) hb16.2)]
    exact B6
  have e19 : s7.data.regs.X19 = m0.regs.X0 :=
    (regs_kept (match_nil _) hm7 (r := .X19) rfl rfl).trans ((kst .X19 (by simp)).trans hI.x19)
  have hacc : novelAcc (csOf m0) B (t + 1) = novelAcc (csOf m0) B t + EW.scale b c :=
    novelAcc_succ _ _ htc' htB
  have a24 : s7.data.regs.X24 = (novelAcc (csOf m0) B (t + 1)).c0 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm7.regs .X24 _ rfl).trans ?_
    sym_simp
    change s6.data.regs.X23.toBitVec ^^^ s6.data.regs.X24.toBitVec = _
    rw [p6, show s6.data.regs.X24 = st.regs.X24 from kst .X24 (by simp), hI.x24, hacc]
    rw [BitVec.xor_comm, ← UInt64.toBitVec_xor]
    rfl
  have a27 : s7.data.regs.X27 = (novelAcc (csOf m0) B (t + 1)).c1 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm7.regs .X27 _ rfl).trans ?_
    sym_simp
    change s6.data.regs.X21.toBitVec ^^^ s6.data.regs.X27.toBitVec = _
    rw [e6, show s6.data.regs.X27 = st.regs.X27 from kst .X27 (by simp), hI.x27, hacc]
    rw [BitVec.xor_comm, ← UInt64.toBitVec_xor]
    rfl
  have a25 : s7.data.regs.X25 = (novelAcc (csOf m0) B (t + 1)).c2 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm7.regs .X25 _ rfl).trans ?_
    sym_simp
    change s6.data.regs.X0.toBitVec ^^^ s6.data.regs.X25.toBitVec = _
    rw [p2, show s6.data.regs.X25 = st.regs.X25 from kst .X25 (by simp), hI.x25, hacc]
    rw [BitVec.xor_comm, ← UInt64.toBitVec_xor]
    rfl
  have h26 : (s6.data.regs.getXReg .X26).toBitVec.toNat = lenOf m0 - t := by
    rw [kst .X26 (by simp)]; exact hI.x26
  simp only [PcOk] at hp7
  sym_simp at hp7
  simp only [Env.ofMachine_regs, bv_beq_toNat, h26, BitVec.toNat_ofNat, Nat.one_mod] at hp7
  by_cases hlast : lenOf m0 - t = 1
  · simp only [hlast, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp7
    have hk17 := b17_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_at hk17 run_b17 (Env.wf_nil _) hp7 (match_nil _) fun s8 hm8 hp8 ↦ .done _ (.inl ?_)
    have hb17 := after_eq run_b17 ▸ b17_keeps
    have hlast' : lenOf m0 = t + 1 := by omega
    simp only [PcOk] at hp8
    refine ⟨⟨f7.of_regs (match_nil _) hm8 (Env.wf_nil _) rfl hb17.1 hb17.2,
      (regs_kept (match_nil _) hm8 (r := .X19) rfl rfl).trans e19, ?_, ?_, ?_⟩,
      hp8.trans (hp.label (j := b19Offset) label_13_at)⟩
    · rw [hlast']; exact (regs_kept (match_nil _) hm8 (r := .X24) rfl rfl).trans a24
    · rw [hlast']; exact (regs_kept (match_nil _) hm8 (r := .X27) rfl rfl).trans a27
    · rw [hlast']; exact (regs_kept (match_nil _) hm8 (r := .X25) rfl rfl).trans a25
  · simp only [hlast, decide_false, Bool.not_false, ↓reduceIte] at hp7
    refine .done _ (.inr ⟨⟨f7, e19, ?_, ?_, ?_, a24, a27, a25, B7⟩,
      hp7.trans (hp.label (j := b13Offset) label_11_at), by omega⟩)
    · show (s7.data.regs.getXReg .X26).toBitVec.toNat = _
      rw [hm7.regs .X26 _ rfl]
      sym_simp
      rw [Env.ofMachine_regs, toNat_sub_ofNat (by rw [h26]; omega), h26]
      omega
    · have h : s1.data.regs.X28.toBitVec = ca + BitVec.ofInt 64 40 := hm1.regs .X28 _ rfl
      change s7.data.regs.X28.toBitVec = _
      rw [show s7.data.regs.X28 = s1.data.regs.X28 from
        (regs_kept (match_nil _) hm7 (r := .X28) rfl rfl).trans (k6 .X28 (by simp)), h]
      rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl]
      unfold ca
      rw [addr_add, show 24 * t + 40 = 24 * (t + 1) + 16 by omega]
    · have h : s1.data.regs.X29.toBitVec = ba + BitVec.ofInt 64 8 := hm1.regs .X29 _ rfl
      change s7.data.regs.X29.toBitVec = _
      rw [show s7.data.regs.X29 = s1.data.regs.X29 from
        (regs_kept (match_nil _) hm7 (r := .X29) rfl rfl).trans (k6 .X29 (by simp)), h]
      rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
      unfold ba
      rw [addr_add, show 80 + 8 * t + 8 = 80 + 8 * (t + 1) by omega]

end

end NativeRustcVmArm.Whir.NovelEval
