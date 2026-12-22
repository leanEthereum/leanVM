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

private theorem compareWord (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    {st : MachineState} {base : BitVec 64} {b : List Directive} {j : Nat} {T : SState} {v w : Sym}
    (hb : b.IsInfixAt code j) (hne : b ≠ [])
    (hex : exec b digestS = some (T, .cond (.not (.cmp .eq .W64 v w)) label_21))
    (hm0 : Mapped st.data.dmem base 32) (hnw : NoWrap base 32)
    (ha : Apart (fb m0) frameBytes base 32)
    (hm : st.data.regs.X9.toBitVec = off base 24) (hf : BodyAt m0 st.data)
    (hpc : st.pc = Host.addrOf (k + j)) (hx0 : st.data.regs.X0.toBitVec = result m0)
    (hmem : T.mem = []) (hsp : T.sp = .ptr 0 0) (h0 : T.reg .X0 = some (.reg .X0))
    {x y : UInt64} (hleft : v.eval (frameEnv m0 st.data frameBytes [(base, 32)]) = x.toBitVec)
    (hright : w.eval (frameEnv m0 st.data frameBytes [(base, 32)]) = y.toBitVec)
    (hbad : x ≠ y → (queryOpenings m0.regs.X2.toNat Q).run s = none)
    (cont : x = y → ∀ st', Match (frameEnv m0 st.data frameBytes [(base, 32)]) T st'.data →
      st'.data.dmem = st.data.dmem → BodyAt m0 st'.data → st'.pc = Host.addrOf (k + j + b.length) →
      Eventually (step1 Host.exe) (Fin a s Q m0) st') :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hwf : (frameEnv m0 st.data frameBytes [(base, 32)]).WF :=
    Env.wf_of ⟨⟨frame_mapped_at hpre hf, frame_no_wrap hpre⟩, ⟨hm0, hnw⟩, trivial⟩
      (List.pairwise_pair.mpr ha)
  have hmatch : Match (frameEnv m0 st.data frameBytes [(base, 32)]) digestS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hpre.1 frame_le (by native_decide), rfl, nofun, trivial⟩
      (hf.frame.sp.trans (eval_ptr rfl).symm) ⟨hm, trivial⟩ trivial trivial trivial
  refine readBlock hp hb hne hex hwf hmatch rfl hmem hsp hf hpc fun st' hm' hd' hf' hpc' ↦ ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, hleft, hright] at hpc'
  by_cases he : x = y
  · simp only [he, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact cont he st' hm' hd' hf' hpc'
  · have hb : (x.toBitVec == y.toBitVec) = false :=
      beq_eq_false_iff_ne.mpr fun hh ↦ he (UInt64.toBitVec_inj.mp hh)
    simp only [hb, Bool.not_false, ↓reduceIte] at hpc'
    exact reject25 hp hpre (hpc'.trans (hp.label label_21_at)) hf'
      ((hm'.regs .X0 _ h0).trans hx0) (hbad he)

private theorem compareNode (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    {st : MachineState} {base : BitVec 64} {root : RootW} {node : NodeW}
    (hm0 : Mapped st.data.dmem base 32) (hnw : NoWrap base 32)
    (ha : Apart (fb m0) frameBytes base 32)
    (hx9 : st.data.regs.X9.toBitVec = off base 24) (hf : BodyAt m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b30Offset)) (hx0 : st.data.regs.X0.toBitVec = result m0)
    (hx24 : st.data.regs.X24 = root.digest[0])
    (hr : WordsAt st.data.dmem (fb m0) [root.digest[0], root.digest[3], root.digest[2], root.digest[1]])
    (hn : WordsAt st.data.dmem base node.digest.toList)
    (hbad : node.digest ≠ root.digest → (queryOpenings m0.regs.X2.toNat Q).run s = none)
    (cont : node.digest = root.digest → ∀ st', st'.pc = Host.addrOf (k + b34Offset) →
      BodyAt m0 st'.data → st'.data.dmem = st.data.dmem → st'.data.regs.X0.toBitVec = result m0 →
      st'.data.regs.X8 = st.data.regs.X8 → st'.data.regs.X9.toBitVec = off base 64 →
      st'.data.regs.X24 = root.digest[0] → Eventually (step1 Host.exe) (Fin a s Q m0) st') :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have nodeWord : ∀ i (hi : i < 4), WordAt st.data.dmem (off base (8 * i)) node.digest[i] := by
    intro i hi
    exact NativeRustcVm.wordsAt_iff.mp hn i (by simpa using hi)
  have r1 : WordAt st.data.dmem (off (fb m0) 24) root.digest[1] := NativeRustcVm.wordsAt_iff.mp hr 3 (by simp)
  have r2 : WordAt st.data.dmem (off (fb m0) 16) root.digest[2] := NativeRustcVm.wordsAt_iff.mp hr 2 (by simp)
  have r3 : WordAt st.data.dmem (off (fb m0) 8) root.digest[3] := NativeRustcVm.wordsAt_iff.mp hr 1 (by simp)
  have bad : ∀ i (hi : i < 4), node.digest[i] ≠ root.digest[i] →
      (queryOpenings m0.regs.X2.toNat Q).run s = none :=
    fun i hi hne ↦ hbad fun he ↦ hne (by rw [he])
  refine compareWord hp hpre b30_in_code (by simp [b30]) run_b30 hm0 hnw ha hx9 hf hpc hx0 rfl rfl rfl
    (load_ofMachine (r := 1) (o := 0) rfl (nodeWord 0 (by native_decide)))
    (congrArg UInt64.toBitVec hx24) (bad 0 (by native_decide)) fun h0 st1 hm1 hd1 hf1 hpc1 ↦ ?_
  have hc1 := hpc1.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b30_next]))
  have x01 := (hm1.regs .X0 (.reg .X0) rfl).trans hx0
  have x91 : st1.data.regs.X9.toBitVec = off base 24 := hm1.regs .X9 (.ptr 1 24) rfl
  refine compareWord hp hpre b31_in_code (by simp [b31]) run_b31 (hd1.symm ▸ hm0) hnw ha x91 hf1 hc1 x01 rfl rfl rfl
    (load_ofMachine (r := 1) (o := 8) rfl (hd1.symm ▸ nodeWord 1 (by native_decide)))
    (load_ofMachine (r := 0) (o := 24) rfl (hd1.symm ▸ r1)) (bad 1 (by native_decide)) fun h1 st2 hm2 hd2 hf2 hpc2 ↦ ?_
  have hc2 := hpc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b31_next]))
  have x02 := (hm2.regs .X0 (.reg .X0) rfl).trans x01
  have x92 : st2.data.regs.X9.toBitVec = off base 24 := hm2.regs .X9 (.ptr 1 24) rfl
  have d2 := hd2.trans hd1
  refine compareWord hp hpre b32_in_code (by simp [b32]) run_b32 (d2.symm ▸ hm0) hnw ha x92 hf2 hc2 x02 rfl rfl rfl
    (load_ofMachine (r := 1) (o := 16) rfl (d2.symm ▸ nodeWord 2 (by native_decide)))
    (load_ofMachine (r := 0) (o := 16) rfl (d2.symm ▸ r2)) (bad 2 (by native_decide)) fun h2 st3 hm3 hd3 hf3 hpc3 ↦ ?_
  have hc3 := hpc3.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b32_next]))
  have x03 := (hm3.regs .X0 (.reg .X0) rfl).trans x02
  have x93 : st3.data.regs.X9.toBitVec = off base 24 := hm3.regs .X9 (.ptr 1 24) rfl
  have d3 := hd3.trans d2
  refine compareWord hp hpre b33_in_code (by simp [b33]) run_b33 (d3.symm ▸ hm0) hnw ha x93 hf3 hc3 x03 rfl rfl rfl
    (load_ofMachine (r := 1) (o := 24) rfl (d3.symm ▸ nodeWord 3 (by native_decide)))
    (load_ofMachine (r := 0) (o := 8) rfl (d3.symm ▸ r3)) (bad 3 (by native_decide)) fun h3 st4 hm4 hd4 hf4 hpc4 ↦ ?_
  have x04 := (hm4.regs .X0 (.reg .X0) rfl).trans x03
  have x94 : st4.data.regs.X9.toBitVec = off base 64 := hm4.regs .X9 (.ptr 1 64) rfl
  have p8 := (hm4.regs .X8 (.reg .X8) rfl).trans ((hm3.regs .X8 (.reg .X8) rfl).trans
    ((hm2.regs .X8 (.reg .X8) rfl).trans (hm1.regs .X8 (.reg .X8) rfl)))
  have p24 := (hm4.regs .X24 (.reg .X24) rfl).trans ((hm3.regs .X24 (.reg .X24) rfl).trans
    ((hm2.regs .X24 (.reg .X24) rfl).trans (hm1.regs .X24 (.reg .X24) rfl)))
  exact cont (digest_eq h0 h1 h2 h3) st4 (hpc4.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b33_next])))
    hf4 (hd4.trans d3) x04 (UInt64.toBitVec_inj.mp p8) x94 ((UInt64.toBitVec_inj.mp p24).trans hx24)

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
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b30Offset)) (hf : BodyAt m0 st.data)
    (hx0 : st.data.regs.X0.toBitVec = result m0)
    (hx8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (40 * (node :: ns).length))
    (hx9 : st.data.regs.X9.toBitVec = off (merkle m0) (o + 32)) (hx24 : st.data.regs.X24 = root.digest[0])
    (hroot : WordsAt st.data.dmem (fb m0) [root.digest[0], root.digest[3], root.digest[2], root.digest[1]])
    (hrows : RowsAt st.data.dmem (off (fb m0) 32) a (merkle m0) rows)
    (hts : TStateAt st.data.dmem (transcript m0) a sh) (hn : NodesAt st.data.dmem (off (merkle m0) o) (node :: ns))
    (hr : (queryOpenings m0.regs.X2.toNat Q).run s =
      if (node :: ns).all (·.digest == root.digest) then some (rows, sh) else none) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hcap : queryCap = 226 := rfl
  have hnsize : nodeBytes = 40 := rfl
  have hsz : o + 8 + 32 ≤ merkleBytes := by rw [hnsize, List.length_cons] at hb; omega
  let base := off (merkle m0) (o + 8)
  have hM := pre_merkle hpre
  have hbase : base.toNat = (merkle m0).toNat + (o + 8) :=
    toNat_off (by have := hM.2.1; unfold NoWrap at this; omega)
  have hg := apart_frame hM.2.2.2.2.1 hpre.1.2.1 frame_le
  have hm0 : Mapped st.data.dmem base 32 :=
    Mapped.keeps (NativeRustcVm.Mapped.sub hM.1 hsz) hf.frame.kept
  have hnw : NoWrap base 32 := NativeRustcVm.NoWrap.sub hM.2.1 hsz
  have ha : Apart (fb m0) frameBytes base 32 := NativeRustcVm.Apart.symm
    (NativeRustcVm.Apart.mono hg (by rw [hbase]; omega) (by rw [hbase]; omega) le_rfl le_rfl)
  have hptr : st.data.regs.X9.toBitVec = off base 24 := by
    rw [hx9]
    change off (merkle m0) (o + 32) = off (off (merkle m0) (o + 8)) 24
    rw [off_off, Nat.add_assoc]
  have hn0 := (hn 0 (by simp)).2
  simp only [Nat.mul_zero, off_zero, off_off] at hn0
  have bad (hne : node.digest ≠ root.digest) : (queryOpenings m0.regs.X2.toNat Q).run s = none := by
    rw [hr]; simp [hne]
  refine compareNode (node := node) hp hpre hm0 hnw ha hptr hf hpc hx0 hx24 hroot hn0 bad
    fun he st1 hpc1 hf1 hd1 x01 x81 x91 x241 ↦ ?_
  have hr' : (queryOpenings m0.regs.X2.toNat Q).run s =
      if ns.all (·.digest == root.digest) then some (rows, sh) else none := by rw [hr]; simp [he]
  have x81' : st1.data.regs.X8.toBitVec = BitVec.ofNat 64 (40 * (node :: ns).length) :=
    (congrArg UInt64.toBitVec x81).trans hx8
  refine readRegs hp b34_in_code (by simp [b34]) run_b34 rfl rfl hf1 hpc1 fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
  have x02 := (hm2.regs .X0 (.reg .X0) rfl).trans x01
  have d2 := hd2.trans hd1
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc2
  change st2.pc = (if !((st1.data.regs.X8.toBitVec) == 40#64) then Labels.label label_26
      else Host.addrOf (k + b34Offset + b34.length)) at hpc2
  rw [x81'] at hpc2
  cases ns with
  | nil =>
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b34_next] at hpc2
    exact accept35 hp hpre hmc hpc2 hf2 x02 (d2.symm ▸ hrows) (d2.symm ▸ hts) (by simpa using hr')
  | cons y ys =>
    have heq : (BitVec.ofNat 64 (40 * (node :: y :: ys).length) == 40#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun e ↦ ?_
      have hn' := congrArg BitVec.toNat e
      have hlen' : (node :: y :: ys).length ≤ 226 := hlen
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
      (hpc2.trans (hp.label label_26_at)) hf2 x02 x82 x92
      ((UInt64.toBitVec_inj.mp (hm2.regs .X24 (.reg .X24) rfl)).trans x241)
      (d2.symm ▸ hroot) (d2.symm ▸ hrows) (d2.symm ▸ hts) (d2.symm ▸ hnt) hr'
termination_by ns.length

/-- At `.L24`, the final buffer has `top` nodes; all digests must match `root`. -/
theorem check_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {root : RootW} {rows : RowsW} {sh : TState} {top : List NodeW} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b28Offset)) (hf : BodyAt m0 st.data)
    (hx0 : st.data.regs.X0.toBitVec = result m0) (hx19 : st.data.regs.X19.toBitVec = merkle m0)
    (hx20 : st.data.regs.X20.toNat = top.length) (hx24 : st.data.regs.X24 = root.digest[0])
    (hx27 : st.data.regs.X27.toNat = root.height) (hlen : top.length ≤ queryCap)
    (hroot : WordsAt st.data.dmem (fb m0) [root.digest[0], root.digest[3], root.digest[2], root.digest[1]])
    (hrows : RowsAt st.data.dmem (off (fb m0) 32) a (merkle m0) rows)
    (hts : TStateAt st.data.dmem (transcript m0) a sh) (hn : NodesAt st.data.dmem (nodeArray m0 root.height) top)
    (hr : (queryOpenings m0.regs.X2.toNat Q).run s = tailRun root rows 0 top sh) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  rw [tail_zero] at hr
  refine readRegs hp b28_in_code (by simp [b28]) run_b28 rfl rfl hf hpc fun st1 hm1 hd1 hf1 hpc1 ↦ ?_
  have x01 := (hm1.regs .X0 (.reg .X0) rfl).trans hx0
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc1
  change st1.pc = (if st.data.regs.X20.toBitVec == 0#64 then Labels.label label_31
    else Host.addrOf (k + b28Offset + b28.length)) at hpc1
  rw [toBits_eq hx20] at hpc1
  cases top with
  | nil =>
    simp only [List.length_nil, beq_self_eq_true, ↓reduceIte] at hpc1
    exact accept35 hp hpre hmc (hpc1.trans (hp.label label_31_at)) hf1 x01 (hd1.symm ▸ hrows)
      (hd1.symm ▸ hts) (by simpa using hr)
  | cons x xs =>
    have hn0 : (BitVec.ofNat 64 (x :: xs).length == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun e ↦ ?_
      have hn' := congrArg BitVec.toNat e
      have hlen' : (x :: xs).length ≤ 226 := hlen
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn'
      change (x :: xs).length = 0 at hn'
      simp only [List.length_cons] at hn'
      omega
    simp only [hn0, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b28_next] at hpc1
    have nx20 : st1.data.regs.X20.toBitVec = BitVec.ofNat 64 (x :: xs).length :=
      (hm1.regs .X20 (.reg .X20) rfl).trans (toBits_eq hx20)
    have nx27 : st1.data.regs.X27.toBitVec = BitVec.ofNat 64 root.height :=
      (hm1.regs .X27 (.reg .X27) rfl).trans (toBits_eq hx27)
    have nx19 : st1.data.regs.X19.toBitVec = merkle m0 := (hm1.regs .X19 (.reg .X19) rfl).trans hx19
    refine readRegs hp b29_in_code (by simp [b29]) run_b29 rfl rfl hf1 hpc1 fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
    have x02 := (hm2.regs .X0 (.reg .X0) rfl).trans x01
    have x82 : st2.data.regs.X8.toBitVec = BitVec.ofNat 64 (40 * (x :: xs).length) := by
      change (st2.data.regs.getXReg .X8).toBitVec = _
      rw [hm2.regs .X8 _ rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      change UnOp.apply _ .W64 (st1.data.regs.X20.toBitVec + UnOp.apply _ .W64 st1.data.regs.X20.toBitVec) = _
      rw [nx20, countBytes]
    have x92 : st2.data.regs.X9.toBitVec = off (merkle m0) (merkleNodesOff (root.height % 2) + 32) := by
      change (st2.data.regs.getXReg .X9).toBitVec = _
      rw [hm2.regs .X9 _ rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      change (UnOp.apply .trunc .W32 (st1.data.regs.X27.toBitVec &&& 1#64) * 9040#64 +
        st1.data.regs.X19.toBitVec) + 1840#64 = _
      rw [nx27, nx19, nodeStart, off_off]
    have p24 := (hm2.regs .X24 (.reg .X24) rfl).trans (hm1.regs .X24 (.reg .X24) rfl)
    have hd' := hd2.trans hd1
    have hfit : merkleNodesOff (root.height % 2) + nodeBytes * (x :: xs).length ≤ merkleBytes :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left nodeBytes hlen) _).trans (array_bound root.height)
    simp only [PcOk, Nat.add_assoc, b29_next] at hpc2
    exact checkNodes hp hpre hmc x xs (merkleNodesOff (root.height % 2)) hlen hfit hpc2 hf2 x02 x82 x92
      ((UInt64.toBitVec_inj.mp p24).trans hx24) (hd'.symm ▸ hroot) (hd'.symm ▸ hrows) (hd'.symm ▸ hts)
      (hd'.symm ▸ hn) hr

end

end NativeRustcVmArm.Sumcheck.QueryOpenings
