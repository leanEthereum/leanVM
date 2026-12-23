module

public import NativeRustcVmArm.Bus.GkrStep.Eval

/-! The three child evaluations and the new point prefix (`b19`–`b24`). -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

public section

/-- The state just before copying the old point after the new coordinates. -/
structure AtCopy [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (xs y vs : Array EW) (s : TState) (m : MachineData) : Prop where
  fr : SFr m0 m
  args : Args m0 xs.size m
  size : xs.size + m0.regs.X1.toNat ≤ busPointCap
  ysize : y.size = m0.regs.X1.toNat
  vsize : vs.size = 3
  hxs : EWsAt m.dmem (loc m0 32) xs.toList
  vals : EWsAt m.dmem m0.regs.X2.toBitVec vs.toList
  count : WordAt m.dmem (dst m0 72) (y.size + xs.size).toUInt64
  ys : EWsAt m.dmem (dst m0 80) y.toList
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  run : run0 s0 g0 m0 = some (⟨vs, y ++ xs⟩, s)

end

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

private theorem AtEval.keepData (h : GkrStepPre a s0 g0 m0) {xs y h0 h1 h2 : Array EW}
    {s : TState} {m m' : MachineData} (hi : AtEval a s0 g0 m0 xs y h0 h1 h2 s m)
    (hf : SFr m0 m') (ha : Args m0 xs.size m') (ht : TStateAt m'.dmem m0.regs.X0.toBitVec a s)
    (hk : ∀ j bs, j + bs.length ≤ 1952 → NativeRustcVm.BytesAt m.dmem (loc m0 j) bs →
      NativeRustcVm.BytesAt m'.dmem (loc m0 j) bs) : AtEval a s0 g0 m0 xs y h0 h1 h2 s m' := by
  have hn := arity_le h
  have hs := pre_step h
  have hz : xs.size + m0.regs.X1.toNat ≤ 63 := hi.size
  refine ⟨hf, ha, hi.size, hi.ysize, hk _ _ ?_ hi.xsAt, hk _ _ ?_ hi.ysAt,
    hk _ _ ?_ hi.c0, hk _ _ ?_ hi.c1, hk _ _ ?_ hi.c2, hi.sz0, hi.sz1, hi.sz2, ht, hi.run⟩ <;>
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList]
  · omega
  · rw [hi.ysize]; omega
  · rw [hi.sz0]; omega
  · rw [hi.sz1]; omega
  · rw [hi.sz2]; omega

private theorem AtEval.afterCall (h : GkrStepPre a s0 g0 m0) {xs y h0 h1 h2 : Array EW}
    {s : TState} {m m' : MachineData} (hi : AtEval a s0 g0 m0 xs y h0 h1 h2 s m)
    (hf : SFr m0 m') (ha : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r)
    (hk : LocalKept m0 m m' 1952 24)
    (ht : ∀ s, TStateAt m.dmem m0.regs.X0.toBitVec a s → TStateAt m'.dmem m0.regs.X0.toBitVec a s) :
    AtEval a s0 g0 m0 xs y h0 h1 h2 s m' :=
  hi.keepData h hf (hi.args.call ha) (ht s hi.ts) fun j bs hb ↦ hk j bs (by omega) (Or.inl hb)

private theorem AtEval.afterOut (h : GkrStepPre a s0 g0 m0) {xs y h0 h1 h2 : Array EW}
    {s : TState} {m m' : MachineData} (hi : AtEval a s0 g0 m0 xs y h0 h1 h2 s m)
    (hf : SFr m0 m') {o n : Nat} (ho : o + n ≤ 1592) {S : SState} (hm : Match (envP m0 m) S m')
    (hr : [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25].all (fun r ↦ S.reg r == frP.reg r) = true)
    (hk : SameOutside m.dmem m'.dmem (InRange (dst m0 o) n))
    (ht : ∀ s, TStateAt m.dmem m0.regs.X0.toBitVec a s → TStateAt m'.dmem m0.regs.X0.toBitVec a s) :
    AtEval a s0 g0 m0 xs y h0 h1 h2 s m' :=
  hi.keepData h hf (hi.args.outBlock (match_out h hi.fr hi.args) hm hr) (ht s hi.ts)
    fun _ _ hb hv ↦ out_keep_loc h ho (by omega) hv hk

private theorem copy_frame_word {m m' : MachineData} {S : SState} {j o : Nat} {v : EW}
    (hm : Match (envP m0 m) S m') (hj : j + 24 ≤ 1592) (hv : EWAt m.dmem (loc m0 o) v)
    (h0 : ∀ i < 8, findWrite 1 (j+i) S.mem = some (.load 0 o 8, i))
    (h1 : ∀ i < 8, findWrite 1 (j+8+i) S.mem = some (.load 0 (o+8) 8, i))
    (h2 : ∀ i < 8, findWrite 1 (j+16+i) S.mem = some (.load 0 (o+16) 8, i)) :
    EWAt m'.dmem (dst m0 j) v := by
  obtain ⟨l0,l1,l2⟩ := load_ew (e := envP m0 m) (r := 0) (o := o) hv
  have hw := write_ew hm rfl hj h0 h1 h2
  simp only [Sym.eval, l0, l1, l2, UInt64.ofBitVec_toBitVec] at hw
  exact hw

omit [Labels] in
private theorem values_at {d : DataMem} {v0 v1 v2 : EW}
    (h0 : EWAt d (dst m0 0) v0) (h1 : EWAt d (dst m0 24) v1) (h2 : EWAt d (dst m0 48) v2) :
    EWsAt d m0.regs.X2.toBitVec [v0,v1,v2] := by
  rw [show [v0,v1,v2] = [v0] ++ ([v1] ++ [v2]) from rfl, NativeRustcVm.ewsAt_append,
    NativeRustcVm.ewsAt_append, List.length_singleton, NativeRustcVm.ewsAt_singleton,
    NativeRustcVm.ewsAt_singleton, NativeRustcVm.ewsAt_singleton, NativeRustcVm.addr_add_add]
  rw [show dst m0 0 = m0.regs.X2.toBitVec by simp [dst]] at h0
  exact ⟨h0,h1,h2⟩

private theorem keep_values (h : GkrStepPre a s0 g0 m0) {d d' : DataMem} {o n : Nat}
    (ho : 72 ≤ o) (hn : o + n ≤ 1592) {v0 v1 v2 : EW}
    (hv : EWsAt d m0.regs.X2.toBitVec [v0,v1,v2])
    (hw : SameOutside d d' (InRange (dst m0 o) n)) : EWsAt d' m0.regs.X2.toBitVec [v0,v1,v2] := by
  have hv' : EWsAt d (dst m0 0) [v0,v1,v2] := by
    rw [show dst m0 0 = m0.regs.X2.toBitVec by simp [dst]]
    exact hv
  have hk := out_keep h hn (j := 0) (bs := [v0,v1,v2].flatMap NativeRustcVm.ewBytes)
    (by rw [NativeRustcVm.length_ewsBytes]; simp)
    (Or.inl (by rw [NativeRustcVm.length_ewsBytes]; exact ho)) hv' hw
  rw [show dst m0 0 = m0.regs.X2.toBitVec by simp [dst]] at hk
  exact hk

omit [Labels] in
private theorem pair_list {l : List EW} (h : l.length = 2) :
    l = [l[0]'(by omega), l[1]'(by omega)] := by
  rcases l with _ | ⟨u, _ | ⟨v, l⟩⟩
  · contradiction
  · simp at h
  · have hl : l.length = 0 := by simp only [List.length_cons] at h; omega
    have hn := List.eq_nil_of_length_eq_zero hl
    subst l
    rfl

end

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

/-- Evaluate all three child slices, then write the length and the first one or two points. -/
public theorem eval_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) (hmle : MleSpec)
    {xs y h0 h1 h2 : Array EW} {s : TState} {m : MachineData}
    (hi : AtEval a s0 g0 m0 xs y h0 h1 h2 s m)
    (hcopy : ∀ m', AtCopy a s0 g0 m0 xs y
      #[multilinearEval h0 y, multilinearEval h1 y, multilinearEval h2 y] s m' →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', Host.addrOf (k+b25Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k+b19Offset)⟩ := by
  refine Bus.Gkr.Fr.runBlock h.1 N_ge rfl hi.fr (b19_in_code.trans hp.1 (by native_decide)) run_b19 rfl rfl
    (by native_decide) (by native_decide) fun st hf hd hm hpc ↦ ?_
  have hi19 := hi.keepData h hf (hi.args.block hm (by native_decide)) (by rw [hd]; exact hi.ts)
    (fun _ _ _ hv ↦ by rw [hd]; exact hv)
  rw [Nat.add_assoc, b19_next] at hpc
  refine mle_call h hmle (o := 1544) (by native_decide) hf hpc hi19.c0 hi19.ysAt hi.sz0 hi.ysize
    (reg_loc hm (r := .X0) (o := 1952) rfl)
    ((reg_of hm (r := .X1) (r' := .X23) rfl).trans (reg_of hm (r := .X3) (r' := .X23) rfl).symm)
    (reg_loc hm (r := .X2) (o := 1544) rfl)
    ((congrArg UInt64.toNat (reg_of hm (r := .X3) (r' := .X23) rfl)).trans hi.args.arity)
    (reg_loc hm (r := .X4) (o := 1904) rfl)
    ((reg_of hm (r := .X5) (r' := .X19) rfl).trans hi.args.step) fun m20 hf20 v0 hr20 hl20 ht20 _ ↦ ?_
  have hi20 := hi19.afterCall h hf20 hr20 hl20 ht20
  refine run_out h hf20 hi20.args (b20_in_code.trans hp.1 (by native_decide)) run_b20 rfl (o := 0) (n := 24)
    (by native_decide) (by native_decide) fun s20 hF20 hm20 hd20 hT20 pc20 ↦ ?_
  have h20 := hi20.afterOut h hF20 (by native_decide) hm20 (by native_decide) hd20 hT20
  have w0 := copy_frame_word hm20 (j := 0) (o := 1952) (by native_decide) v0
    (by native_decide) (by native_decide) (by native_decide)
  have x2 : s20.data.regs.X2.toBitVec = loc m0 1640 := by
    show (s20.data.regs.getXReg .X2).toBitVec = _
    rw [hm20.regs .X2 _ rfl]
    sym_simp
    change (m20.regs.getXReg .X25).toBitVec + BitVec.ofNat 64 96 = _
    rw [hi20.args.children, add_loc]
  rw [Nat.add_assoc, b20_next] at pc20
  refine mle_call h hmle (o := 1640) (by native_decide) hF20 pc20 h20.c1 h20.ysAt hi.sz1 hi.ysize
    (reg_loc hm20 (r := .X0) (o := 1952) rfl)
    ((reg_of hm20 (r := .X1) (r' := .X23) rfl).trans (reg_of hm20 (r := .X3) (r' := .X23) rfl).symm)
    x2 ((congrArg UInt64.toNat (reg_of hm20 (r := .X3) (r' := .X23) rfl)).trans hi20.args.arity)
    (reg_loc hm20 (r := .X4) (o := 1904) rfl)
    ((reg_of hm20 (r := .X5) (r' := .X19) rfl).trans hi20.args.step) fun m21 hf21 v1 hr21 hl21 ht21 hk21 ↦ ?_
  have hi21 := h20.afterCall h hf21 hr21 hl21 ht21
  have w0' : EWAt m21.dmem (dst m0 0) (multilinearEval h0 y) :=
    hk21 0 _ (by rw [NativeRustcVm.length_ewBytes]; native_decide) w0
  refine run_out h hf21 hi21.args (b21_in_code.trans hp.1 (by native_decide)) run_b21 rfl (o := 24) (n := 24)
    (by native_decide) (by native_decide) fun s21 hF21 hm21 hd21 hT21 pc21 ↦ ?_
  have h21 := hi21.afterOut h hF21 (by native_decide) hm21 (by native_decide) hd21 hT21
  have w1 := copy_frame_word hm21 (j := 24) (o := 1952) (by native_decide) v1
    (by native_decide) (by native_decide) (by native_decide)
  have w0'' : EWAt s21.data.dmem (dst m0 0) (multilinearEval h0 y) :=
    out_keep h (by native_decide) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (Or.inl (by rw [NativeRustcVm.length_ewBytes])) w0' hd21
  have x2' : s21.data.regs.X2.toBitVec = loc m0 1736 := by
    show (s21.data.regs.getXReg .X2).toBitVec = _
    rw [hm21.regs .X2 _ rfl]
    sym_simp
    change (m21.regs.getXReg .X25).toBitVec + BitVec.ofNat 64 192 = _
    rw [hi21.args.children, add_loc]
  rw [Nat.add_assoc, b21_next] at pc21
  refine mle_call h hmle (o := 1736) (by native_decide) hF21 pc21 h21.c2 h21.ysAt hi.sz2 hi.ysize
    (reg_loc hm21 (r := .X0) (o := 1952) rfl)
    ((reg_of hm21 (r := .X1) (r' := .X23) rfl).trans (reg_of hm21 (r := .X3) (r' := .X23) rfl).symm)
    x2' ((congrArg UInt64.toNat (reg_of hm21 (r := .X3) (r' := .X23) rfl)).trans hi21.args.arity)
    (reg_loc hm21 (r := .X4) (o := 1904) rfl)
    ((reg_of hm21 (r := .X5) (r' := .X19) rfl).trans hi21.args.step) fun m22 hf22 v2 hr22 hl22 ht22 hk22 ↦ ?_
  have hi22 := h21.afterCall h hf22 hr22 hl22 ht22
  have w02 : EWAt m22.dmem (dst m0 0) (multilinearEval h0 y) :=
    hk22 0 _ (by rw [NativeRustcVm.length_ewBytes]; native_decide) w0''
  have w12 : EWAt m22.dmem (dst m0 24) (multilinearEval h1 y) :=
    hk22 24 _ (by rw [NativeRustcVm.length_ewBytes]; native_decide) w1
  refine run_out h hf22 hi22.args (b22_in_code.trans hp.1 (by native_decide)) run_b22 rfl (o := 48) (n := 24)
    (by native_decide) (by native_decide) fun s22 hF22 hm22 hd22 hT22 pc22 ↦ ?_
  have h22 := hi22.afterOut h hF22 (by native_decide) hm22 (by native_decide) hd22 hT22
  have w2 := copy_frame_word hm22 (j := 48) (o := 1952) (by native_decide) v2
    (by native_decide) (by native_decide) (by native_decide)
  have w03 : EWAt s22.data.dmem (dst m0 0) (multilinearEval h0 y) :=
    out_keep h (by native_decide) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (Or.inl (by rw [NativeRustcVm.length_ewBytes]; native_decide)) w02 hd22
  have w13 : EWAt s22.data.dmem (dst m0 24) (multilinearEval h1 y) :=
    out_keep h (by native_decide) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (Or.inl (by rw [NativeRustcVm.length_ewBytes])) w12 hd22
  have vs := values_at w03 w13 w2
  have hlen : xs.size + m0.regs.X1.toNat ≤ 63 := hi.size
  have hsum : (m22.regs.getXReg .X22).toBitVec + (m22.regs.getXReg .X19).toBitVec =
      BitVec.ofNat 64 (xs.size + m0.regs.X1.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, UInt64.toNat_toBitVec, hi22.args.count, hi22.args.step, UInt64.toNat_toBitVec,
      BitVec.toNat_ofNat]
  have h8 : s22.data.regs.getXReg .X8 = (y.size + xs.size).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    rw [hm22.regs .X8 _ rfl]
    sym_simp
    change (m22.regs.getXReg .X22).toBitVec + (m22.regs.getXReg .X19).toBitVec = _
    rw [hsum, hi.ysize, Nat.add_comm]
    rfl
  have hc : SBool.eval (envP m0 m22)
      (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .X22) (.reg .X19)) (.lit 64))) = false := by
    simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    change (!(CmpOp.ult.apply .W64 ((m22.regs.getXReg .X22).toBitVec + (m22.regs.getXReg .X19).toBitVec) 64#64)) = false
    rw [hsum]
    simp [CmpOp.apply, low_W64, BitVec.ult]
    omega
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b22_next] at pc22
  refine at_pc pc22 (run_out h hF22 h22.args (b23_in_code.trans hp.1 (by native_decide)) run_b23 rfl (o := 72) (n := 32)
    (by native_decide) (by native_decide) fun s23 hF23 hm23 hd23 hT23 pc23 ↦ ?_)
  have h23 := h22.afterOut h hF23 (by native_decide) hm23 (by native_decide) hd23 hT23
  have len23 : WordAt s23.data.dmem (dst m0 72) (y.size+xs.size).toUInt64 := by
    have hw := Bus.wordAt_write hm23 (r := 1) (o := 72) (v := .reg .X8) rfl (by native_decide) (by native_decide)
    simp only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec, h8] at hw
    exact hw
  have vs23 : EWsAt s23.data.dmem m0.regs.X2.toBitVec
      [multilinearEval h0 y, multilinearEval h1 y, multilinearEval h2 y] := by
    exact keep_values h (by native_decide) (by native_decide) vs hd23
  have hs := pre_step h
  have hylen : y.toList.length = m0.regs.X1.toNat := by rw [Array.length_toList, hi.ysize]
  have hy0 : 0 < y.toList.length := by omega
  have vY0 : EWAt s23.data.dmem (dst m0 80) y.toList[0] :=
    copy_frame_word hm23 (j := 80) (o := 1904) (by native_decide)
      (by simpa only [add_loc, Nat.mul_zero, Nat.add_zero] using NativeRustcVm.ewsAt_getElem h22.ysAt hy0)
      (by native_decide) (by native_decide) (by native_decide)
  have hc23 : SBool.eval (envP m0 s22.data) (.cmp .eq .W64 (.reg .X19) (.lit 1)) =
      decide (m0.regs.X1.toNat = 1) := by
    change CmpOp.eq.apply .W64 (s22.data.regs.getXReg .X19).toBitVec 1#64 = _
    rw [h22.args.step]
    rcases hs with hs | hs
    · rw [show m0.regs.X1 = 1 from UInt64.toNat_inj.mp hs]; native_decide
    · rw [show m0.regs.X1 = 2 from UInt64.toNat_inj.mp hs]; native_decide
  simp only [PcOk, hc23, Nat.add_assoc, b23_next] at pc23
  rcases hs with hs | hs
  · simp only [hs, decide_true, ↓reduceIte] at pc23
    have hy : y.toList = [y.toList[0]] := by
      obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (hylen.trans hs)
      simp [hv]
    refine at_pc (pc23.trans (hp.label (j := b25Offset) label_10_at)) (hcopy s23.data
      ⟨hF23, h23.args, hi.size, hi.ysize, rfl, h23.xsAt, vs23, len23, ?_, h23.ts, hi.run⟩)
    rw [hy, NativeRustcVm.ewsAt_singleton]
    exact vY0
  · simp only [hs, show (2 : Nat) ≠ 1 by native_decide, decide_false, Bool.false_eq_true, ↓reduceIte] at pc23
    refine at_pc pc23 (run_out h hF23 h23.args (b24_in_code.trans hp.1 (by native_decide)) run_b24 rfl (o := 104) (n := 24)
      (by native_decide) (by native_decide) fun s24 hF24 hm24 hd24 hT24 pc24 ↦ ?_)
    have h24 := h23.afterOut h hF24 (by native_decide) hm24 (by native_decide) hd24 hT24
    have hy1 : 1 < y.toList.length := by omega
    have vY1 : EWAt s24.data.dmem (dst m0 104) y.toList[1] :=
      copy_frame_word hm24 (j := 104) (o := 1928) (by native_decide)
        (by simpa only [add_loc] using NativeRustcVm.ewsAt_getElem h23.ysAt hy1)
        (by native_decide) (by native_decide) (by native_decide)
    have vY0' : EWAt s24.data.dmem (dst m0 80) y.toList[0] :=
      out_keep h (by native_decide) (by rw [NativeRustcVm.length_ewBytes]; native_decide)
        (Or.inl (by rw [NativeRustcVm.length_ewBytes])) vY0 hd24
    have hy : y.toList = [y.toList[0], y.toList[1]] := pair_list (hylen.trans hs)
    have vy24 : EWsAt s24.data.dmem (dst m0 80) y.toList := by
      rw [hy, show [y.toList[0], y.toList[1]] = [y.toList[0]] ++ [y.toList[1]] from rfl,
        NativeRustcVm.ewsAt_append, List.length_singleton, NativeRustcVm.ewsAt_singleton,
        NativeRustcVm.ewsAt_singleton, add_dst]
      exact ⟨vY0',vY1⟩
    have len24 := out_keep h (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (Or.inl (by rw [NativeRustcVm.length_wordBytes]; native_decide)) len23 hd24
    have vs24 : EWsAt s24.data.dmem m0.regs.X2.toBitVec
        [multilinearEval h0 y, multilinearEval h1 y, multilinearEval h2 y] := by
      exact keep_values h (by native_decide) (by native_decide) vs23 hd24
    simp only [PcOk, Nat.add_assoc, b24_next] at pc24
    exact at_pc pc24 (hcopy s24.data ⟨hF24, h24.args, hi.size, hi.ysize, rfl, h24.xsAt,
      vs24, len24, vy24, h24.ts, hi.run⟩)

end NativeRustcVmArm.Bus.GkrStep
