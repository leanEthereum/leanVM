module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Exit
public import NativeRustcVmArm.Sumcheck.QueryOpenings.TailFacts

/-! Read each top node's four digest words, then emit the rows only if all match. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt)

public section

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData} {k : Nat}

/-- The registers the compare loop reads: the result and the root's digest. -/
private structure Want (m0 : MachineData) (root : RootW) (d : MachineData) : Prop where
  x19 : d.regs.X19.toBitVec = result m0
  x26 : d.regs.X26 = root.digest[0]
  x27 : d.regs.X27 = root.digest[1]
  x28 : d.regs.X28 = root.digest[2]
  x11 : d.regs.X11 = root.digest[3]

private theorem Want.keep {m0 d d' : MachineData} {root : RootW} (h : Want m0 root d)
    {e : Env} {S : SState} (hm : Match e S d') (he : e.regs = fun r ↦ (d.regs.getXReg r).toBitVec)
    (hk : ∀ r ∈ [XReg.X19, .X26, .X27, .X28, .X11], S.reg r = some (.reg r)) : Want m0 root d' := by
  have keep : ∀ r ∈ [XReg.X19, .X26, .X27, .X28, .X11], d'.regs.getXReg r = d.regs.getXReg r := fun r hr ↦
    UInt64.toBitVec_inj.mp ((hm.regs r _ (hk r hr)).trans (congrFun he r))
  have h19 : d'.regs.X19 = d.regs.X19 := keep .X19 (by simp)
  have h26 : d'.regs.X26 = d.regs.X26 := keep .X26 (by simp)
  have h27 : d'.regs.X27 = d.regs.X27 := keep .X27 (by simp)
  have h28 : d'.regs.X28 = d.regs.X28 := keep .X28 (by simp)
  have h11 : d'.regs.X11 = d.regs.X11 := keep .X11 (by simp)
  exact ⟨h19 ▸ h.x19, h26 ▸ h.x26, h27 ▸ h.x27, h28 ▸ h.x28, h11 ▸ h.x11⟩

private theorem compareWord (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    {st : MachineState} {base : BitVec 64} {b : List Directive} {j : Nat} {T : SState} {v w : Sym}
    (hb : b.IsInfixAt code j) (hne : b ≠ [])
    (hex : exec b digestS = some (T, .cond (.not (.cmp .eq .W64 v w)) label_19))
    (hm0 : Mapped st.data.dmem base 32) (hnw : NoWrap base 32)
    (hm : st.data.regs.X9.toBitVec = off base 24) (hf : BodyAt m0 st.data)
    (hpc : st.pc = Host.addrOf (k + j)) (hx19 : st.data.regs.X19.toBitVec = result m0)
    (hmem : T.mem = []) (hsp : T.sp = .sp) (h19 : T.reg .X19 = some (.reg .X19))
    {x y : UInt64} (hleft : v.eval (Env.ofMachine st.data [(base, 32)]) = x.toBitVec)
    (hright : w.eval (Env.ofMachine st.data [(base, 32)]) = y.toBitVec)
    (hbad : x ≠ y → (queryOpenings m0.regs.X2.toNat Q).run s = none)
    (cont : x = y → ∀ st', Match (Env.ofMachine st.data [(base, 32)]) T st'.data →
      st'.data.dmem = st.data.dmem → BodyAt m0 st'.data → st'.pc = Host.addrOf (k + j + b.length) →
      Eventually (step1 Host.exe) (Fin a s Q m0) st') :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hwf : (Env.ofMachine st.data [(base, 32)]).WF :=
    Env.wf_of ⟨⟨hm0, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmatch : Match (Env.ofMachine st.data [(base, 32)]) digestS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨hm, trivial⟩ trivial trivial trivial
  refine readBlock hp hb hne hex hwf hmatch rfl hmem hsp hf hpc fun st' hm' hd' hf' hpc' ↦ ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, hleft, hright] at hpc'
  by_cases he : x = y
  · simp only [he, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact cont he st' hm' hd' hf' hpc'
  · have hb : (x.toBitVec == y.toBitVec) = false :=
      beq_eq_false_iff_ne.mpr fun hh ↦ he (UInt64.toBitVec_inj.mp hh)
    simp only [hb, Bool.not_false, ↓reduceIte] at hpc'
    exact reject23 hp hpre (hpc'.trans (hp.label label_19_at)) hf'
      ((hm'.regs .X19 _ h19).trans hx19) (hbad he)

private theorem compareNode (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    {st : MachineState} {base : BitVec 64} {root : RootW} {node : NodeW}
    (hm0 : Mapped st.data.dmem base 32) (hnw : NoWrap base 32)
    (hx9 : st.data.regs.X9.toBitVec = off base 24) (hf : BodyAt m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b28Offset)) (hw : Want m0 root st.data)
    (hn : WordsAt st.data.dmem base node.digest.toList)
    (hbad : node.digest ≠ root.digest → (queryOpenings m0.regs.X2.toNat Q).run s = none)
    (cont : node.digest = root.digest → ∀ st', st'.pc = Host.addrOf (k + b32Offset) →
      BodyAt m0 st'.data → st'.data.dmem = st.data.dmem → Want m0 root st'.data →
      st'.data.regs.X8 = st.data.regs.X8 → st'.data.regs.X9.toBitVec = off base 64 →
      Eventually (step1 Host.exe) (Fin a s Q m0) st') :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have nodeWord : ∀ i (hi : i < 4), WordAt st.data.dmem (off base (8 * i)) node.digest[i] := by
    intro i hi
    exact NativeRustcVm.wordsAt_iff.mp hn i (by simpa using hi)
  have bad : ∀ i (hi : i < 4), node.digest[i] ≠ root.digest[i] →
      (queryOpenings m0.regs.X2.toNat Q).run s = none :=
    fun i hi hne ↦ hbad fun he ↦ hne (by rw [he])
  refine compareWord hp hpre b28_in_code (by simp [b28]) run_b28 hm0 hnw hx9 hf hpc hw.x19 rfl rfl rfl
    (load_ofMachine (r := 0) (o := 0) rfl (nodeWord 0 (by decide)))
    (congrArg UInt64.toBitVec hw.x26) (bad 0 (by decide)) fun h0 st1 hm1 hd1 hf1 hpc1 ↦ ?_
  have hc1 := hpc1.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b28_next]))
  have w1 := hw.keep hm1 rfl (by decide +kernel)
  have x91 : st1.data.regs.X9.toBitVec = off base 24 := hm1.regs .X9 (.ptr 0 24) rfl
  refine compareWord hp hpre b29_in_code (by simp [b29]) run_b29 (hd1.symm ▸ hm0) hnw x91 hf1 hc1 w1.x19
    rfl rfl rfl (load_ofMachine (r := 0) (o := 8) rfl (hd1.symm ▸ nodeWord 1 (by decide)))
    (congrArg UInt64.toBitVec w1.x27) (bad 1 (by decide)) fun h1 st2 hm2 hd2 hf2 hpc2 ↦ ?_
  have hc2 := hpc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b29_next]))
  have w2 := w1.keep hm2 rfl (by decide +kernel)
  have x92 : st2.data.regs.X9.toBitVec = off base 24 := hm2.regs .X9 (.ptr 0 24) rfl
  have d2 := hd2.trans hd1
  refine compareWord hp hpre b30_in_code (by simp [b30]) run_b30 (d2.symm ▸ hm0) hnw x92 hf2 hc2 w2.x19
    rfl rfl rfl (load_ofMachine (r := 0) (o := 16) rfl (d2.symm ▸ nodeWord 2 (by decide)))
    (congrArg UInt64.toBitVec w2.x28) (bad 2 (by decide)) fun h2 st3 hm3 hd3 hf3 hpc3 ↦ ?_
  have hc3 := hpc3.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b30_next]))
  have w3 := w2.keep hm3 rfl (by decide +kernel)
  have x93 : st3.data.regs.X9.toBitVec = off base 24 := hm3.regs .X9 (.ptr 0 24) rfl
  have d3 := hd3.trans d2
  refine compareWord hp hpre b31_in_code (by simp [b31]) run_b31 (d3.symm ▸ hm0) hnw x93 hf3 hc3 w3.x19
    rfl rfl rfl (load_ofMachine (r := 0) (o := 24) rfl (d3.symm ▸ nodeWord 3 (by decide)))
    (congrArg UInt64.toBitVec w3.x11) (bad 3 (by decide)) fun h3 st4 hm4 hd4 hf4 hpc4 ↦ ?_
  have w4 := w3.keep hm4 rfl (by decide +kernel)
  have x94 : st4.data.regs.X9.toBitVec = off base 64 := hm4.regs .X9 (.ptr 0 64) rfl
  have p8 := (hm4.regs .X8 (.reg .X8) rfl).trans ((hm3.regs .X8 (.reg .X8) rfl).trans
    ((hm2.regs .X8 (.reg .X8) rfl).trans (hm1.regs .X8 (.reg .X8) rfl)))
  exact cont (digest_eq h0 h1 h2 h3) st4 (hpc4.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b31_next])))
    hf4 (hd4.trans d3) w4 (UInt64.toBitVec_inj.mp p8) x94

omit [Host] in
private theorem nodes_tail {d : DataMem} {b : BitVec 64} {x : NodeW} {xs : List NodeW}
    (h : NodesAt d b (x :: xs)) : NodesAt d (off b nodeBytes) xs := by
  intro i hi
  have hw := h (i + 1) (by simpa using Nat.succ_lt_succ hi)
  simpa only [List.getElem_cons_succ, Nat.mul_add, Nat.mul_one, off_off, Nat.add_comm] using hw

private theorem checkNodes (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {root : RootW} {rows : RowsW} {sh : TState} (node : NodeW) (ns : List NodeW) (o : Nat)
    (hlen : (node :: ns).length ≤ queryCap) (hb : o + nodeBytes * (node :: ns).length ≤ merkleBytes)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b28Offset)) (hf : BodyAt m0 st.data)
    (hw : Want m0 root st.data)
    (hx8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (40 * (node :: ns).length))
    (hx9 : st.data.regs.X9.toBitVec = off (merkle m0) (o + 32))
    (hrows : RowsAt st.data.dmem (off (fb m0) 40) a (merkle m0) rows)
    (hts : TStateAt st.data.dmem (transcript m0) a sh) (hn : NodesAt st.data.dmem (off (merkle m0) o) (node :: ns))
    (hr : (queryOpenings m0.regs.X2.toNat Q).run s =
      if (node :: ns).all (·.digest == root.digest) then some (rows, sh) else none) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hcap : queryCap = 223 := rfl
  have hnsize : nodeBytes = 40 := rfl
  have hsz : o + 8 + 32 ≤ merkleBytes := by rw [hnsize, List.length_cons] at hb; omega
  let base := off (merkle m0) (o + 8)
  have hM := pre_merkle hpre
  have hm0 : Mapped st.data.dmem base 32 :=
    Mapped.keeps (NativeRustcVm.Mapped.sub hM.1 hsz) hf.frame.kept
  have hnw : NoWrap base 32 := NativeRustcVm.NoWrap.sub hM.2.1 hsz
  have hptr : st.data.regs.X9.toBitVec = off base 24 := by
    rw [hx9]
    change off (merkle m0) (o + 32) = off (off (merkle m0) (o + 8)) 24
    rw [off_off, Nat.add_assoc]
  have hn0 := (hn 0 (by simp)).2
  simp only [Nat.mul_zero, off_zero, off_off] at hn0
  have bad (hne : node.digest ≠ root.digest) : (queryOpenings m0.regs.X2.toNat Q).run s = none := by
    rw [hr]; simp [hne]
  refine compareNode (node := node) hp hpre hm0 hnw hptr hf hpc hw hn0 bad
    fun he st1 hpc1 hf1 hd1 w1 x81 x91 ↦ ?_
  have hr' : (queryOpenings m0.regs.X2.toNat Q).run s =
      if ns.all (·.digest == root.digest) then some (rows, sh) else none := by rw [hr]; simp [he]
  have x81' : st1.data.regs.X8.toBitVec = BitVec.ofNat 64 (40 * (node :: ns).length) :=
    (congrArg UInt64.toBitVec x81).trans hx8
  refine readRegs hp b32_in_code (by simp [b32]) run_b32 rfl rfl hf1 hpc1 fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
  have w2 := w1.keep hm2 rfl (by decide +kernel)
  have d2 := hd2.trans hd1
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc2
  change st2.pc = (if !((st1.data.regs.X8.toBitVec) == 40#64) then Labels.label label_24
      else Host.addrOf (k + b32Offset + b32.length)) at hpc2
  rw [x81'] at hpc2
  cases ns with
  | nil =>
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b32_next] at hpc2
    exact accept33 hp hpre hmc hpc2 hf2 w2.x19 (d2.symm ▸ hrows) (d2.symm ▸ hts) (by simpa using hr')
  | cons y ys =>
    have heq : (BitVec.ofNat 64 (40 * (node :: y :: ys).length) == 40#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun e ↦ ?_
      have hn' := congrArg BitVec.toNat e
      have hlen' : (node :: y :: ys).length ≤ 223 := hlen
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn'
      change 40 * (node :: y :: ys).length = 40 at hn'
      simp only [List.length_cons] at hn'
      omega
    simp only [heq, Bool.not_false, ↓reduceIte] at hpc2
    have x82 : st2.data.regs.X8.toBitVec = BitVec.ofNat 64 (40 * (y :: ys).length) := by
      rw [show st2.data.regs.X8.toBitVec =
        (Sym.bin .sub .W64 (.reg .X8) (.lit 40)).eval (Env.ofMachine st1.data []) from hm2.regs .X8 _ rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      change st1.data.regs.X8.toBitVec - 40#64 = _
      rw [x81', List.length_cons, Nat.mul_add, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have x92 : st2.data.regs.X9.toBitVec = off (merkle m0) (o + nodeBytes + 32) := by
      rw [show st2.data.regs.X9.toBitVec = st1.data.regs.X9.toBitVec from hm2.regs .X9 (.reg .X9) rfl, x91]
      change off (off (merkle m0) (o + 8)) 64 = _
      rw [off_off, hnsize]
    have hnt := nodes_tail hn
    rw [off_off] at hnt
    exact checkNodes hp hpre hmc y ys (o + nodeBytes) (by simp only [List.length_cons] at hlen ⊢; omega)
      (by simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hb ⊢; omega)
      (hpc2.trans (hp.label label_24_at)) hf2 w2 x82 x92 (d2.symm ▸ hrows) (d2.symm ▸ hts) (d2.symm ▸ hnt) hr'
termination_by ns.length

/-- At `.L22`, the final buffer has `top` nodes; all digests must match `root`. -/
theorem check_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {root : RootW} {rows : RowsW} {sh : TState} {top : List NodeW} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b26Offset)) (hf : BodyAt m0 st.data)
    (hx19 : st.data.regs.X19.toBitVec = result m0) (hx20 : st.data.regs.X20.toBitVec = merkle m0)
    (hx22 : st.data.regs.X22.toNat = top.length) (hx26 : st.data.regs.X26 = root.digest[0])
    (hx27 : st.data.regs.X27 = root.digest[1]) (hx28 : st.data.regs.X28 = root.digest[2])
    (hx29 : st.data.regs.X29.toNat = root.height) (hlen : top.length ≤ queryCap)
    (hd3 : WordAt st.data.dmem (off (fb m0) 32) root.digest[3])
    (hrows : RowsAt st.data.dmem (off (fb m0) 40) a (merkle m0) rows)
    (hts : TStateAt st.data.dmem (transcript m0) a sh) (hn : NodesAt st.data.dmem (nodeArray m0 root.height) top)
    (hr : (queryOpenings m0.regs.X2.toNat Q).run s = tailRun root rows 0 top sh) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  rw [tail_zero] at hr
  refine readRegs hp b26_in_code (by simp [b26]) run_b26 rfl rfl hf hpc fun st1 hm1 hd1 hf1 hpc1 ↦ ?_
  have x191 := (hm1.regs .X19 (.reg .X19) rfl).trans hx19
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc1
  change st1.pc = (if st.data.regs.X22.toBitVec == 0#64 then Labels.label label_29
    else Host.addrOf (k + b26Offset + b26.length)) at hpc1
  rw [toBits_eq hx22] at hpc1
  cases top with
  | nil =>
    simp only [List.length_nil, beq_self_eq_true, ↓reduceIte] at hpc1
    exact accept33 hp hpre hmc (hpc1.trans (hp.label label_29_at)) hf1 x191 (hd1.symm ▸ hrows)
      (hd1.symm ▸ hts) (by simpa using hr)
  | cons x xs =>
    have hn0 : (BitVec.ofNat 64 (x :: xs).length == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun e ↦ ?_
      have hn' := congrArg BitVec.toNat e
      have hlen' : (x :: xs).length ≤ 223 := hlen
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn'
      change (x :: xs).length = 0 at hn'
      simp only [List.length_cons] at hn'
      omega
    simp only [hn0, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b26_next] at hpc1
    have l3 : (frameEnv m0 st1.data frameBytes []).load 0 32 8 = root.digest[3].toBitVec :=
      load_ofMachine (o := 32) rfl (by rw [hd1]; exact hd3)
    refine readBlock hp b27_in_code (by simp [b27]) run_b27 (wfFrame hpre hf1) (matchFrame hpre hf1.frame)
      rfl rfl rfl hf1 hpc1 fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
    have nx22 : st1.data.regs.X22.toBitVec = BitVec.ofNat 64 (x :: xs).length :=
      (hm1.regs .X22 (.reg .X22) rfl).trans (toBits_eq hx22)
    have nx29 : st1.data.regs.X29.toBitVec = BitVec.ofNat 64 root.height :=
      (hm1.regs .X29 (.reg .X29) rfl).trans (toBits_eq hx29)
    have nx20 : st1.data.regs.X20.toBitVec = merkle m0 := (hm1.regs .X20 (.reg .X20) rfl).trans hx20
    have x82 : st2.data.regs.X8.toBitVec = BitVec.ofNat 64 (40 * (x :: xs).length) := by
      change (st2.data.regs.getXReg .X8).toBitVec = _
      rw [hm2.regs .X8 _ rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      change UnOp.apply _ .W64 (st1.data.regs.X22.toBitVec + UnOp.apply _ .W64 st1.data.regs.X22.toBitVec) = _
      rw [nx22, countBytes]
    have x92 : st2.data.regs.X9.toBitVec = off (merkle m0) (merkleNodesOff (root.height % 2) + 32) := by
      change (st2.data.regs.getXReg .X9).toBitVec = _
      rw [hm2.regs .X9 _ rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      change (UnOp.apply .trunc .W32 (st1.data.regs.X29.toBitVec &&& 1#64) * 8920#64 +
        st1.data.regs.X20.toBitVec) + 1816#64 = _
      rw [nx29, nx20, nodeStart, off_off]
    have keep12 : ∀ r ∈ [XReg.X19, .X26, .X27, .X28], st2.data.regs.getXReg r = st.data.regs.getXReg r := by
      intro r hr
      have h1 : ∀ r ∈ [XReg.X19, .X26, .X27, .X28], (after b26 regsS).reg r = some (.reg r) := by decide +kernel
      have h2 : ∀ r ∈ [XReg.X19, .X26, .X27, .X28], (after b27 frameS).reg r = some (.reg r) := by
        decide +kernel
      have e1 := h1 r hr
      have e2 := h2 r hr
      rw [after_eq run_b26] at e1
      rw [after_eq run_b27] at e2
      exact UInt64.toBitVec_inj.mp ((hm2.regs r _ e2).trans (hm1.regs r _ e1))
    have w2 : Want m0 root st2.data := by
      refine ⟨?_, (keep12 .X26 (by simp)).trans hx26, (keep12 .X27 (by simp)).trans hx27,
        (keep12 .X28 (by simp)).trans hx28,
        UInt64.toBitVec_inj.mp ((hm2.regs .X11 (.load 0 32 8) rfl).trans l3)⟩
      exact (congrArg UInt64.toBitVec (keep12 .X19 (by simp))).trans hx19
    have hd' := hd2.trans hd1
    have hfit : merkleNodesOff (root.height % 2) + nodeBytes * (x :: xs).length ≤ merkleBytes :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left nodeBytes hlen) _).trans (array_bound root.height)
    simp only [PcOk, Nat.add_assoc, b27_next] at hpc2
    exact checkNodes hp hpre hmc x xs (merkleNodesOff (root.height % 2)) hlen hfit hpc2 hf2 w2 x82 x92
      (hd'.symm ▸ hrows) (hd'.symm ▸ hts) (hd'.symm ▸ hn) hr

end

end NativeRustcVmArm.Sumcheck.QueryOpenings
