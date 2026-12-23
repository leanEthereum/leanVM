module

public import Bridge.NativeRustcVmArm.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ProdE.Names
public import NativeRustcVmArm.Bus.GkrStep.Children

/-! Take the products of the children and compare their combination with the sumcheck claim. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVm (EWAt EWsAt WordAt)

public section

structure AtTail [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (xs h0 h1 h2 : Array EW) (s : TState) (m : MachineData) : Prop where
  fr : SFr m0 m
  args : Args m0 xs.size m
  dataAt : ChildData m0 xs h0 h1 h2 m
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  run : run0 s0 g0 m0 = ((sampleChallenges m0.regs.X1.toNat).run s).bind fun y ↦
    some (⟨#[multilinearEval h0 y.1, multilinearEval h1 y.1, multilinearEval h2 y.1], y.1 ++ xs⟩, y.2)

private structure Core [Labels] (a : NativeRustcVm.Region) (m0 : MachineData)
    (c cl : EW) (xs h0 h1 h2 : Array EW) (s : TState) (m : MachineData) : Prop where
  fr : SFr m0 m
  args : Args m0 xs.size m
  claim : ClaimRegs cl m
  xi : EWAt m.dmem (loc m0 1976) c
  dataAt : ChildData m0 xs h0 h1 h2 m
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}
variable {c cl : EW} {xs h0 h1 h2 : Array EW} {s : TState} {m m' : MachineData}

private theorem Core.keep (h : GkrStepPre a s0 g0 m0) (hc : Core a m0 c cl xs h0 h1 h2 s m)
    (hf : SFr m0 m') (ha : Args m0 xs.size m') (hr : ClaimRegs cl m') {o n : Nat}
    (hlo : 1832 ≤ o) (hhi : o + n ≤ 1976) (hk : LocalKept m0 m m' o n)
    (ht : TStateAt m'.dmem m0.regs.X0.toBitVec a s) : Core a m0 c cl xs h0 h1 h2 s m' :=
  ⟨hf, ha, hr, hk.ew (by native_decide) (.inr hhi) hc.xi, hc.dataAt.keep_before h hlo hk, ht⟩

private theorem Core.same (hc : Core a m0 c cl xs h0 h1 h2 s m)
    (hf : SFr m0 m') (ha : Args m0 xs.size m') (hr : ClaimRegs cl m') (hd : m'.dmem = m.dmem) :
    Core a m0 c cl xs h0 h1 h2 s m' := by
  refine ⟨hf, ha, hr, hd.symm ▸ hc.xi, ?_, hd.symm ▸ hc.ts⟩
  rcases hc.dataAt with ⟨hs, hx, h0, h1, h2, hn0, hn1, hn2⟩
  exact ⟨hs, hd.symm ▸ hx, hd.symm ▸ h0, hd.symm ▸ h1, hd.symm ▸ h2, hn0, hn1, hn2⟩

private theorem prod_call (h : GkrStepPre a s0 g0 m0)
    (hpr : Spec (Labels.label NativeRustcVmArm.Vm.ProdE.entryLabel) ProdEPre ProdEPost)
    {st : MachineState} {next : Int64} {o : Nat} {xs' : Array EW} (ho : o + 96 ≤ 2096)
    (hc : Core a m0 c cl xs h0 h1 h2 s st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.ProdE.entryLabel ∧ retOf st.data = next)
    (e0 : st.data.regs.X0.toBitVec = loc m0 1904) (e1 : st.data.regs.X1.toBitVec = loc m0 o)
    (e2 : st.data.regs.X2.toNat = arity m0) (hxs : EWsAt st.data.dmem (loc m0 o) xs'.toList)
    (hs : xs'.size = arity m0)
    (cont : ∀ m', Core a m0 c cl xs h0 h1 h2 s m' → EWAt m'.dmem (loc m0 1904) (prodE xs') →
      LocalKept m0 st.data m' 1904 24 →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', next⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) st := by
  have hn : 24 * arity m0 ≤ 96 := arity_le h
  have hb : 2 ≤ arity m0 ∧ arity m0 ≤ 4 := by
    rcases arity_cases (pre_step h) with e | e <;> rw [show arity m0 = _ from e] <;> native_decide
  refine local_call h le_prod (by decide : 1904 + 24 ≤ 2000) hpr hc.fr hpc ?_
    (fun m' hq ↦ ⟨by rw [← e0]; exact hq.2.1, hq.2.2⟩)
    fun m' hf hq hr hk ht ↦ ?_
  · refine ⟨hc.fr.stackOk h.1 rfl le_prod, by rw [e2]; exact hb.1, by rw [e2]; exact hb.2, ?_, ?_⟩
    · unfold SliceOk
      rw [e1, e2]
      exact wk h hc.fr le_prod (by omega)
    · rw [e0]
      exact wk h hc.fr le_prod (by native_decide)
  · have hw := hq.1
    rw [e0, slice_loc hxs e1 (e2.trans hs.symm)] at hw
    exact cont m' (hc.keep h hf (hc.args.call hr) (hc.claim.call hr) (by native_decide) (by native_decide) hk (ht _ hc.ts)) hw hk

private theorem poly_call (h : GkrStepPre a s0 g0 m0)
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    {st : MachineState} {next : Int64} (hc : Core a m0 c cl xs h0 h1 h2 s st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel ∧ retOf st.data = next)
    (e0 : st.data.regs.X0.toBitVec = loc m0 1904) (e1 : st.data.regs.X1.toBitVec = loc m0 1832)
    (e2 : st.data.regs.X2.toNat = 3) (e3 : st.data.regs.X3.toBitVec = loc m0 1976)
    (hs : EWsAt st.data.dmem (loc m0 1832) #[prodE h0, prodE h1, prodE h2].toList)
    (cont : ∀ m', Core a m0 c cl xs h0 h1 h2 s m' →
      EWAt m'.dmem (loc m0 1904) (polyEval #[prodE h0, prodE h1, prodE h2] c) →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', next⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) st := by
  refine local_call h le_pe (by decide : 1904 + 24 ≤ 2000) hpe hc.fr hpc ?_
    (fun m' hq ↦ ⟨by rw [← e0]; exact hq.2.1, hq.2.2⟩)
    fun m' hf hq hr hk ht ↦ ?_
  · have ho := wk h hc.fr le_pe (o := 1904) (n := 24) (by native_decide)
    have hp := wk h hc.fr le_pe (o := 1976) (n := 24) (by native_decide)
    refine ⟨hc.fr.stackOk h.1 rfl le_pe, by rw [e2]; native_decide, ?_,
      e0.symm ▸ ho.1, e0.symm ▸ ho.2, e3.symm ▸ hp.1, e3.symm ▸ hp.2, ?_, ?_⟩
    · unfold SliceOk
      rw [e1, e2]
      exact wk h hc.fr le_pe (by native_decide)
    · rw [e0, e1, e2]; exact loc_apart h (by native_decide) (by native_decide) (.inr (by native_decide))
    · rw [e0, e3]; exact loc_apart h (by native_decide) (by native_decide) (.inl (by native_decide))
  · have hw := hq.1
    rw [e0, slice_loc hs e1 e2, e3, NativeRustcVm.ewOf_of_ewAt hc.xi] at hw
    exact cont m' (hc.keep h hf (hc.args.call hr) (hc.claim.call hr) (by native_decide) (by native_decide) hk (ht _ hc.ts)) hw

omit [Host] in
private theorem ew_words {d : DataMem} {o : Nat} {x : EW} (h : EWAt d (loc m0 o) x) :
    WordAt d (loc m0 o) x.c0 ∧ WordAt d (loc m0 (o + 8)) x.c1 ∧ WordAt d (loc m0 (o + 16)) x.c2 := by
  rwa [NativeRustcVm.ewAt_iff, add_loc, add_loc] at h

private theorem save_prod {S : SState} {o : Nat} {v : EW}
    (hm : Match (envF m0 m) S m') (ho : o + 24 ≤ 2096) (hv : EWAt m.dmem (loc m0 1904) v)
    (w0 : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.load 0 1904 8, i))
    (w1 : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (.load 0 1912 8, i))
    (w2 : ∀ i < 8, findWrite 0 (o + 16 + i) S.mem = some (.load 0 1920 8, i)) :
    EWAt m'.dmem (loc m0 o) v := by
  obtain ⟨e0, e1, e2⟩ := ew_words hv
  rw [NativeRustcVm.ewAt_iff, add_loc, add_loc]
  have ew {j u : Nat} {x : UInt64} (hj : j + 8 ≤ 2096) (e : WordAt m.dmem (loc m0 u) x)
      (hw : ∀ i < 8, findWrite 0 (j + i) S.mem = some (.load 0 u 8, i)) : WordAt m'.dmem (loc m0 j) x := by
    have hh := Transcript.wordAt_write hm (r := 0) rfl hj hw
    rw [show (Sym.load 0 u 8).eval (envF m0 m) = x.toBitVec from Transcript.load_ofMachine rfl e,
      UInt64.ofBitVec_toBitVec] at hh
    exact hh
  exact ⟨ew (by omega) e0 w0, ew (by omega) e1 w1, ew (by omega) e2 w2⟩

omit [Host] in
private theorem coeffs {p0 p1 p2 : EW} (e0 : EWAt m.dmem (loc m0 1832) p0)
    (e1 : EWAt m.dmem (loc m0 1856) p1) (e2 : EWAt m.dmem (loc m0 1880) p2) :
    EWsAt m.dmem (loc m0 1832) #[p0, p1, p2].toList := by
  rw [show #[p0, p1, p2].toList = [p0] ++ ([p1] ++ [p2]) from rfl, NativeRustcVm.ewsAt_append,
    NativeRustcVm.ewsAt_append]
  refine ⟨NativeRustcVm.ewsAt_singleton.mpr e0, ?_, ?_⟩
  · rw [add_loc]; exact NativeRustcVm.ewsAt_singleton.mpr e1
  · rw [add_loc, add_loc]; exact NativeRustcVm.ewsAt_singleton.mpr e2

private theorem reg_child {S : SState} {n o : Nat} (ha : Args m0 n m) (hm : Match (envF m0 m) S m')
    (h1 : S.reg .X1 = some (.bin .add .W64 (.reg .X25) (.lit o))) : m'.regs.X1.toBitVec = loc m0 (1544 + o) := by
  show (m'.regs.getXReg .X1).toBitVec = _
  rw [hm.regs _ _ h1]
  simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64, ha.children, add_loc]

private theorem compare_limb (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hc : Core a m0 c cl xs h0 h1 h2 s m) {o j je : Nat} {r : XReg} {p q : UInt64}
    (hpw : m.regs.getXReg r = p) (hqw : WordAt m.dmem (loc m0 o) q)
    {D : List Directive} {S : SState} (hin : D.IsInfixAt code j) (hn : D ≠ []) (he : j + D.length = je)
    (hr : exec D frS = some (S, .cond (.not (.cmp .eq .W64 (.reg r) (.load 0 o 8))) label_14))
    (hS : S.mem = [] ∧ S.sp = .ptr 0 0)
    (hAk : [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25].all (fun r ↦ S.reg r == some (.reg r)) = true)
    (hCk : [XReg.X26, .X27, .X28].all (fun r ↦ S.reg r == some (.reg r)) = true)
    (hfail : p ≠ q → run0 s0 g0 m0 = none)
    (cont : ∀ m', p = q → Core a m0 c cl xs h0 h1 h2 s m' → m'.dmem = m.dmem →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', Host.addrOf (k + je)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + j)⟩ := by
  refine Fr.runBlock h.1 N_ge rfl hc.fr (hin.trans hp.1 hn) hr hS.1 hS.2 rfl rfl
    fun st hf hd hm hpc ↦ ?_
  have hl : (Sym.load 0 o 8).eval (envF m0 m) = q.toBitVec := Transcript.load_ofMachine rfl hqw
  have hp0 : (Sym.reg r).eval (envF m0 m) = p.toBitVec := congrArg UInt64.toBitVec hpw
  simp only [PcOk, SBool.eval, hp0, hl, CmpOp.apply, low_W64, Nat.add_assoc, he] at hpc
  by_cases eq : p = q
  · simp only [eq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    exact at_pc hpc (cont _ eq (hc.same hf (hc.args.block hm hAk) (hc.claim.block hm hCk) hd) hd)
  · have hne : (p.toBitVec == q.toBitVec) = false := beq_eq_false_iff_ne.mpr fun h' ↦ eq (UInt64.toBitVec_inj.mp h')
    simp only [hne, Bool.not_false, ↓reduceIte] at hpc
    exact at_pc (hpc.trans (hp.label (j := b29Offset) label_14_at)) (fail_spec hp h hf (hfail eq))

omit [Host] in
private theorem ew_beq (p q : EW) : (p == q) = ((p.c0 == q.c0) && (p.c1 == q.c1) && (p.c2 == q.c2)) := by
  cases p; cases q
  rw [Bool.eq_iff_iff]
  simp [and_assoc]

/-- The three products, their combination, and all three limb comparisons. -/
theorem prods_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hpr : Spec (Labels.label NativeRustcVmArm.Vm.ProdE.entryLabel) ProdEPre ProdEPost)
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (htail : ∀ m', AtTail a s0 g0 m0 xs h0 h1 h2 s m' →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', Host.addrOf (k + b18Offset)⟩)
    (hi : AtProds a s0 g0 m0 c cl xs h0 h1 h2 s m) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b11Offset)⟩ := by
  have core : Core a m0 c cl xs h0 h1 h2 s m := ⟨hi.fr, hi.args, hi.claim, hi.xi, hi.dataAt, hi.ts⟩
  refine Fr.runBlock h.1 N_ge rfl hi.fr (b11_in_code.trans hp.1 (by native_decide)) run_b11 rfl rfl rfl rfl
    fun st hf hd hm hpc ↦ ?_
  have hc := core.same hf (hi.args.block hm (by native_decide)) (hi.claim.block hm (by native_decide)) hd
  have h2' : st.data.regs.X2.toNat = arity m0 :=
    (congrArg UInt64.toNat (reg_of hm (r := .X2) (r' := .X23) rfl)).trans hi.args.arity
  rw [Nat.add_assoc, b11_next] at hpc
  refine prod_call h hpr (o := 1544) (by native_decide) hc hpc
    (reg_loc hm (r := .X0) (o := 1904) rfl) (reg_loc hm (r := .X1) (o := 1544) rfl) h2'
    hc.dataAt.c0 hc.dataAt.sz0 fun m1 hc1 p0 _ ↦ ?_
  refine run_local h hc1.fr (b12_in_code.trans hp.1 (by native_decide)) run_b12 rfl (o := 1832) (n := 24)
    (by native_decide) (by native_decide) fun st2 hf2 hm2 hk2 ht2 hpc2 ↦ ?_
  have hc2 := hc1.keep h hf2 (hc1.args.block hm2 (by native_decide)) (hc1.claim.block hm2 (by native_decide))
    (by native_decide) (by native_decide) hk2 (ht2 _ hc1.ts)
  have pp0 := save_prod hm2 (o := 1832) (by native_decide) p0 (by native_decide) (by native_decide) (by native_decide)
  have e2 : st2.data.regs.X2.toNat = arity m0 :=
    (congrArg UInt64.toNat (reg_of hm2 (r := .X2) (r' := .X23) rfl)).trans hc1.args.arity
  rw [Nat.add_assoc, b12_next] at hpc2
  refine prod_call h hpr (o := 1640) (by native_decide) hc2 hpc2 (reg_loc hm2 (r := .X0) (o := 1904) rfl)
    (reg_child hc1.args hm2 (o := 96) rfl)
    e2 hc2.dataAt.c1 hc2.dataAt.sz1 fun m2 hc3 p1 kp1 ↦ ?_
  have pp0' := kp1.ew (by native_decide) (.inl (by native_decide)) pp0
  refine run_local h hc3.fr (b13_in_code.trans hp.1 (by native_decide)) run_b13 rfl (o := 1856) (n := 24)
    (by native_decide) (by native_decide) fun st3 hf3 hm3 hk3 ht3 hpc3 ↦ ?_
  have hc4 := hc3.keep h hf3 (hc3.args.block hm3 (by native_decide)) (hc3.claim.block hm3 (by native_decide))
    (by native_decide) (by native_decide) hk3 (ht3 _ hc3.ts)
  have pp1 := save_prod hm3 (o := 1856) (by native_decide) p1 (by native_decide) (by native_decide) (by native_decide)
  have e3 : st3.data.regs.X2.toNat = arity m0 :=
    (congrArg UInt64.toNat (reg_of hm3 (r := .X2) (r' := .X23) rfl)).trans hc3.args.arity
  rw [Nat.add_assoc, b13_next] at hpc3
  refine prod_call h hpr (o := 1736) (by native_decide) hc4 hpc3 (reg_loc hm3 (r := .X0) (o := 1904) rfl)
    (reg_child hc3.args hm3 (o := 192) rfl)
    e3 hc4.dataAt.c2 hc4.dataAt.sz2 fun m3 hc5 p2 kp2 ↦ ?_
  have pp0'' := kp2.ew (by native_decide) (.inl (by native_decide)) (hk3.ew (by native_decide) (.inl (by native_decide)) pp0')
  have pp1' := kp2.ew (by native_decide) (.inl (by native_decide)) pp1
  refine run_local h hc5.fr (b14_in_code.trans hp.1 (by native_decide)) run_b14 rfl (o := 1880) (n := 24)
    (by native_decide) (by native_decide) fun st4 hf4 hm4 hk4 ht4 hpc4 ↦ ?_
  have hc6 := hc5.keep h hf4 (hc5.args.block hm4 (by native_decide)) (hc5.claim.block hm4 (by native_decide))
    (by native_decide) (by native_decide) hk4 (ht4 _ hc5.ts)
  have pp2 := save_prod hm4 (o := 1880) (by native_decide) p2 (by native_decide) (by native_decide) (by native_decide)
  have ps := coeffs (hk4.ew (by native_decide) (.inl (by native_decide)) pp0'') (hk4.ew (by native_decide) (.inl (by native_decide)) pp1') pp2
  rw [Nat.add_assoc, b14_next] at hpc4
  refine poly_call h hpe hc6 hpc4 (reg_loc hm4 (r := .X0) (o := 1904) rfl)
    (reg_loc hm4 (r := .X1) (o := 1832) rfl) (reg_nat hm4 (r := .X2) (n := 3) rfl (by native_decide))
    (reg_loc hm4 (r := .X3) (o := 1976) rfl) ps fun m4 hc7 p ↦ ?_
  let value := polyEval #[prodE h0, prodE h1, prodE h2] c
  obtain ⟨v0, v1, v2⟩ := ew_words p
  have bad : (cl == value) = false → run0 s0 g0 m0 = none := by
    intro hb
    rw [hi.run, gkrFinish, hb]
    rfl
  refine compare_limb hp h hc7 hc7.claim.c0 v0 b15_in_code (by native_decide) (by decide : b15Offset + b15.length = b16Offset)
    run_b15 (by native_decide) (by native_decide) (by native_decide) (fun he ↦ bad (by simp [value, ew_beq, he])) fun m5 e0 hc8 hd ↦ ?_
  refine compare_limb hp h hc8 hc8.claim.c1 (hd.symm ▸ v1) b16_in_code (by native_decide)
    (by decide : b16Offset + b16.length = b17Offset) run_b16 (by native_decide) (by native_decide) (by native_decide)
    (fun he ↦ bad (by simp [value, ew_beq, he])) fun m6 e1 hc9 hd' ↦ ?_
  refine compare_limb hp h hc9 hc9.claim.c2 ((hd'.trans hd).symm ▸ v2) b17_in_code (by native_decide)
    (by decide : b17Offset + b17.length = b18Offset) run_b17 (by native_decide) (by native_decide) (by native_decide)
    (fun he ↦ bad (by simp [value, ew_beq, he])) fun m7 e2 hc10 _ ↦ ?_
  have good : (cl == value) = true := by simp [value, ew_beq, e0, e1, e2]
  exact htail m7 ⟨hc10.fr, hc10.args, hc10.dataAt, hc10.ts, by rw [hi.run, gkrFinish, good]; rfl⟩

end
end NativeRustcVmArm.Bus.GkrStep
