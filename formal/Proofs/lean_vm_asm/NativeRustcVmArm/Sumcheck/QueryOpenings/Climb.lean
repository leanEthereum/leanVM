module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Check
public import NativeRustcVmArm.Sumcheck.QueryOpenings.ClimbCall

/-! From the completed leaf buffer, alternate buffers until the final digest check. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt)

private structure CoreAt (a : Region) (m0 : MachineData) (root : RootW) (rows : RowsW) (d : MachineData) : Prop where
  frame : BodyAt m0 d
  rootAt : WordsAt d.dmem (fb m0) [root.digest[0], root.digest[3], root.digest[2], root.digest[1]]
  rowsAt : RowsAt d.dmem (off (fb m0) 32) a (merkle m0) rows
  x19 : d.regs.X19.toBitVec = merkle m0
  x24 : d.regs.X24 = root.digest[0]
  x27 : d.regs.X27.toNat = root.height
  x28 : d.regs.X28.toBitVec = result m0
  x29 : d.regs.X29.toBitVec = transcript m0

private structure LevelAt (a : Region) (m0 : MachineData) (root : RootW) (rows : RowsW)
    (j : Nat) (ns : List NodeW) (sr : TState) (d : MachineData) : Prop where
  core : CoreAt a m0 root rows d
  ts : TStateAt d.dmem (transcript m0) a sr
  nodes : NodesAt d.dmem (nodeArray m0 j) ns
  cap : ns.length ≤ queryCap
  x20 : d.regs.X20.toNat = ns.length
  x21 : d.regs.X21.toBitVec = BitVec.ofNat 64 j
  x22 : d.regs.X22.toBitVec = nodeArray m0 1
  x23 : d.regs.X23.toBitVec = nodeArray m0 0
  x8 : d.regs.X8.toBitVec = transcript m0

private theorem CoreAt.keep {a : Region} {m0 d d' : MachineData} {root : RootW} {rows : RowsW}
    (h : CoreAt a m0 root rows d) (hf : BodyAt m0 d')
    (hr : WordsAt d'.dmem (fb m0) [root.digest[0], root.digest[3], root.digest[2], root.digest[1]])
    (hrows : RowsAt d'.dmem (off (fb m0) 32) a (merkle m0) rows)
    (hk : ∀ r ∈ [XReg.X19, .X24, .X27, .X28, .X29], d'.regs.getXReg r = d.regs.getXReg r) :
    CoreAt a m0 root rows d' := by
  refine ⟨hf, hr, hrows, ?_, ?_, ?_, ?_, ?_⟩
  · change (d'.regs.getXReg .X19).toBitVec = _; rw [hk .X19 (by simp)]; exact h.x19
  · change d'.regs.getXReg .X24 = _; rw [hk .X24 (by simp)]; exact h.x24
  · change (d'.regs.getXReg .X27).toNat = _; rw [hk .X27 (by simp)]; exact h.x27
  · change (d'.regs.getXReg .X28).toBitVec = _; rw [hk .X28 (by simp)]; exact h.x28
  · change (d'.regs.getXReg .X29).toBitVec = _; rw [hk .X29 (by simp)]; exact h.x29

private theorem saved_core {d d' : MachineData} (h : Saved d d')
    (r : XReg) (hr : r ∈ [XReg.X19, .X24, .X27, .X28, .X29]) : d'.regs.getXReg r = d.regs.getXReg r := by
  apply h.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem atomKeep [Kraken.Labels] {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine d rs) S d') {regs : List XReg}
    (h : regs.all (fun r ↦ S.reg r == some (.reg r)) = true) :
    ∀ r ∈ regs, d'.regs.getXReg r = d.regs.getXReg r :=
  fun r hr ↦ UInt64.toBitVec_inj.mp (hm.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp h r hr)))

private theorem uint_beq_false {x y : BitVec 64} (h : x.toNat ≠ y.toNat) : (x == y) = false :=
  beq_eq_false_iff_ne.mpr fun e ↦ h (congrArg BitVec.toNat e)

private theorem countLT {n : Nat} (h : n ≤ queryCap) : (BitVec.ofNat 64 n).toNat = n :=
  NativeRustcVm.toNat_ofNat_of_lt (h.trans_lt (by decide))

private theorem root0 {d : DataMem} {b : BitVec 64} {root : RootW}
    (hr : WordsAt d b [root.digest[0], root.digest[3], root.digest[2], root.digest[1]]) :
    WordAt d b root.digest[0] := by
  have hw := NativeRustcVm.wordsAt_iff.mp hr 0 (by simp)
  change WordAt d (off b 0) root.digest[0] at hw
  rwa [off_zero] at hw

public section

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData} {k : Nat}

private theorem walk (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hc : ∀ a s ns, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel)
      (ClimbLevelPre a s ns) (ClimbLevelPost a s ns))
    (hmc : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {root : RootW} {rows : RowsW} (j : Nat) (hj : j < root.height)
    {ns : List NodeW} {sr : TState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b20Offset)) (h : LevelAt a m0 root rows j ns sr st.data)
    (hr : (queryOpenings m0.regs.X2.toNat Q).run s = tailRun root rows (root.height - j) ns sr) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hn : ns.length ≤ 226 := h.cap
  have ht := toBits_eq h.x20
  have hlt : ((BitVec.ofNat 64 ns.length).ult 227#64) = true := by
    change decide ((BitVec.ofNat 64 ns.length).toNat < 227) = true
    rw [countLT h.cap]
    exact decide_eq_true (Nat.lt_succ_of_le hn)
  refine readRegs hp b20_in_code (by simp [b20]) run_b20 rfl rfl h.core.frame hpc fun st1 hm1 hd1 hf1 hpc1 ↦ ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc1
  change st1.pc = (if !st.data.regs.X20.toBitVec.ult 227#64 then Kraken.Labels.label! label_21
    else Host.addrOf (k + b20Offset + b20.length)) at hpc1
  simp only [ht, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b20_next] at hpc1
  have keep1 := atomKeep hm1 (regs := [.X8, .X19, .X20, .X21, .X22, .X23, .X24, .X27, .X28, .X29]) (by decide)
  have get1 (r : XReg) (hr : r ∈ [XReg.X8, .X19, .X20, .X21, .X22, .X23, .X24, .X27, .X28, .X29]) :=
    congrArg UInt64.toBitVec (keep1 r hr)
  have x211 : st1.data.regs.X21.toBitVec = BitVec.ofNat 64 j := (get1 .X21 (by simp)).trans h.x21
  let e1 := Env.ofMachine st1.data []
  have hp0 : (.cmp .eq .W64 (.bin .and .W64 (.reg .X21) (.lit 1)) (.lit 0) : SBool).eval e1 =
      decide (j % 2 = 0) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, e1, Env.ofMachine_regs]
    change (st1.data.regs.X21.toBitVec &&& 1#64 == 0#64) = _
    rw [x211, parityBits]
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hh | hh <;> rw [hh] <;> rfl
  refine readRegs hp b21_in_code (by simp [b21]) run_b21 rfl rfl hf1 hpc1 fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
  have keep2 := atomKeep hm2 (regs := [.X19, .X20, .X21, .X22, .X23, .X24, .X27, .X28, .X29]) (by decide)
  have core2 : CoreAt a m0 root rows st2.data :=
    h.core.keep hf2 ((hd2.trans hd1).symm ▸ h.core.rootAt) ((hd2.trans hd1).symm ▸ h.core.rowsAt)
      (fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (keep2 _ (by simp)).trans (keep1 _ (by simp)))
  have hc2 : st2.data.regs.X0.toBitVec = transcript m0 :=
    (hm2.regs .X0 (.reg .X8) rfl).trans ((get1 .X8 (by simp)).trans h.x8)
  have hn2 : st2.data.regs.X2.toNat = ns.length :=
    (congrArg BitVec.toNat ((hm2.regs .X2 (.reg .X20) rfl).trans ((get1 .X20 (by simp)).trans ht))).trans (countLT h.cap)
  have arr1 : st2.data.regs.X1.toBitVec = nodeArray m0 j := by
    change (st2.data.regs.getXReg .X1).toBitVec = _
    rw [hm2.regs .X1 _ rfl]
    change (if (.cmp .eq .W64 (.bin .and .W64 (.reg .X21) (.lit 1)) (.lit 0) : SBool).eval e1
      then st1.data.regs.X23.toBitVec else st1.data.regs.X22.toBitVec) = _
    rw [hp0]
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hh | hh
    · rw [hh, show nodeArray m0 j = nodeArray m0 0 from by unfold nodeArray; rw [hh]]
      exact (get1 .X23 (by simp)).trans h.x23
    · rw [hh, show nodeArray m0 j = nodeArray m0 1 from by unfold nodeArray; rw [hh]]
      exact (get1 .X22 (by simp)).trans h.x22
  have arr3 : st2.data.regs.X3.toBitVec = nodeArray m0 (j + 1) := by
    change (st2.data.regs.getXReg .X3).toBitVec = _
    rw [hm2.regs .X3 _ rfl]
    change (if (.cmp .eq .W64 (.bin .and .W64 (.reg .X21) (.lit 1)) (.lit 0) : SBool).eval e1
      then st1.data.regs.X22.toBitVec else st1.data.regs.X23.toBitVec) = _
    rw [hp0]
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hh | hh
    · rw [hh, show nodeArray m0 (j + 1) = nodeArray m0 1 from by
        unfold nodeArray; rw [parity_succ, hh]]
      exact (get1 .X22 (by simp)).trans h.x22
    · rw [hh, show nodeArray m0 (j + 1) = nodeArray m0 0 from by
        unfold nodeArray; rw [parity_succ, hh]]
      exact (get1 .X23 (by simp)).trans h.x23
  have hModel : (queryOpenings m0.regs.X2.toNat Q).run s =
      ((climbLevel ns).run sr).bind fun (ps, state) ↦ tailRun root rows (root.height - (j + 1)) ps state := by
    rw [hr, show root.height - j = root.height - (j + 1) + 1 by omega, tail_succ]
  rw [show k + b21Offset + b21.length = k + b22Offset from by rw [Nat.add_assoc, b21_next]] at hpc2
  refine call_level hpre hc hpc2 hf2 core2.rootAt (by simp) core2.rowsAt ((hd2.trans hd1).symm ▸ h.ts)
    ((hd2.trans hd1).symm ▸ h.nodes) h.cap hc2 arr1 hn2 arr3 fun st3 hpc3 hf3 hsv3 hr3 hrows3 htag hpost ↦ ?_
  have core3 := core2.keep hf3 hr3 hrows3 (saved_core hsv3)
  refine readRegs hp b22_in_code (by simp [b22]) run_b22 rfl rfl hf3 hpc3 fun st4 hm4 hd4 hf4 hpc4 ↦ ?_
  have keep4 := atomKeep hm4 (regs := [.X19, .X21, .X22, .X23, .X24, .X27, .X28, .X29]) (by decide)
  have core4 := core3.keep hf4 (hd4.symm ▸ hr3) (hd4.symm ▸ hrows3) (fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact keep4 _ (by simp))
  have x04 := (hm4.regs .X0 (.reg .X28) rfl).trans core3.x28
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc4
  change st4.pc = (if !(st3.data.regs.X0.toBitVec == 1#64) then Kraken.Labels.label! label_21
    else Host.addrOf (k + b22Offset + b22.length)) at hpc4
  cases he : (climbLevel ns).run sr with
  | none =>
    have hz : st3.data.regs.X0.toBitVec = 0#64 := by rw [htag, he]; rfl
    simp only [hz, show (0#64 == 1#64) = false by rfl, Bool.not_false, ↓reduceIte] at hpc4
    exact reject25 hp hpre (hpc4.trans (hp.label label_21_at)) hf4 x04 (by rw [hModel, he]; rfl)
  | some p =>
    obtain ⟨ps, sp⟩ := p
    have hps := parent_count ns sr he |>.trans h.cap
    obtain ⟨n3, nodes3, ts3⟩ := hpost ps sp he
    have ho : st3.data.regs.X0.toBitVec = 1#64 := by rw [htag, he]; rfl
    simp only [ho, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b22_next] at hpc4
    have x14 : st4.data.regs.X1.toBitVec = BitVec.ofNat 64 ps.length := (hm4.regs .X1 (.reg .X1) rfl).trans (toBits_eq n3)
    have prev (r : XReg) (hK : calleeSaved r = true)
        (h1 : r ∈ [XReg.X8, .X19, .X20, .X21, .X22, .X23, .X24, .X27, .X28, .X29])
        (h2 : r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X27, .X28, .X29])
        (h4 : r ∈ [XReg.X19, .X21, .X22, .X23, .X24, .X27, .X28, .X29]) :=
      (keep4 r h4).trans ((hsv3.1 r hK).trans ((keep2 r h2).trans (keep1 r h1)))
    have x214 : st4.data.regs.X21.toBitVec = BitVec.ofNat 64 j :=
      (congrArg UInt64.toBitVec (prev .X21 rfl (by simp) (by simp) (by simp))).trans h.x21
    have x274 := toBits_eq core4.x27
    refine readRegs hp b23_in_code (by simp [b23]) run_b23 rfl rfl hf4 hpc4 fun st5 hm5 hd5 hf5 hpc5 ↦ ?_
    have keep5 := atomKeep hm5 (regs := [.X19, .X22, .X23, .X24, .X27, .X28, .X29]) (by decide)
    have core5 := core4.keep hf5 (hd5.symm ▸ core4.rootAt) (hd5.symm ▸ core4.rowsAt) (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact keep5 _ (by simp))
    have x05 := (hm5.regs .X0 (.reg .X0) rfl).trans x04
    have x205 : st5.data.regs.X20.toNat = ps.length :=
      (congrArg BitVec.toNat ((hm5.regs .X20 (.reg .X1) rfl).trans x14)).trans (countLT hps)
    have d53 := hd5.trans hd4
    have hr5 : (queryOpenings m0.regs.X2.toNat Q).run s = tailRun root rows (root.height - (j + 1)) ps sp := by
      rw [hModel, he]; rfl
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at hpc5
    change st5.pc = (if !(st4.data.regs.X27.toBitVec == st4.data.regs.X21.toBitVec + 1#64)
      then Kraken.Labels.label! label_17 else Host.addrOf (k + b23Offset + b23.length)) at hpc5
    rw [x274, x214, ← show BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 j + 1#64 from BitVec.ofNat_add j 1] at hpc5
    by_cases hj' : j + 1 = root.height
    · simp only [hj', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b23_next] at hpc5
      refine readRegs hp b24_in_code (by simp [b24]) run_b24 rfl rfl hf5 hpc5 fun st6 hm6 hd6 hf6 hpc6 ↦ ?_
      have x206 : st6.data.regs.X20.toNat = ps.length :=
        (congrArg BitVec.toNat (hm6.regs .X20 (.reg .X20) rfl)).trans x205
      have x06 := (hm6.regs .X0 (.reg .X0) rfl).trans x05
      have x196 := (hm6.regs .X19 (.reg .X19) rfl).trans core5.x19
      have x246 := (UInt64.toBitVec_inj.mp (hm6.regs .X24 (.reg .X24) rfl)).trans core5.x24
      have x276 := (congrArg BitVec.toNat (hm6.regs .X27 (.reg .X27) rfl)).trans core5.x27
      have bound : ((st5.data.regs.X20.toBitVec.ult 226#64) || (st5.data.regs.X20.toBitVec == 226#64)) = true := by
        have hl : ps.length ≤ 226 := hps
        rcases lt_or_eq_of_le hl with hl | heq
        · have hh : st5.data.regs.X20.toBitVec.ult 226#64 = true := by
            change decide (st5.data.regs.X20.toBitVec.toNat < 226) = true
            rw [UInt64.toNat_toBitVec, x205]
            exact decide_eq_true hl
          rw [hh]; rfl
        · rw [toBits_eq x205, heq]; rfl
      simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc6
      change st6.pc = (if st5.data.regs.X20.toBitVec.ult 226#64 || st5.data.regs.X20.toBitVec == 226#64
        then Kraken.Labels.label! label_24 else Host.addrOf (k + b24Offset + b24.length)) at hpc6
      rw [bound] at hpc6
      have pc6 := hpc6.trans (hp.label label_24_at)
      have d63 := hd6.trans d53
      rw [hj', Nat.sub_self] at hr5
      rw [hj'] at nodes3
      exact check_spec hp hpre hmc pc6 hf6 x06 x196 x206 x246 x276 hps
        (hd6.symm ▸ core5.rootAt) (hd6.symm ▸ core5.rowsAt) (d63.symm ▸ ts3) (d63.symm ▸ nodes3) hr5
    · have hbits : (BitVec.ofNat 64 root.height == BitVec.ofNat 64 (j + 1)) = false := by
        apply uint_beq_false
        have hw : root.height < 2 ^ 64 := core4.x27 ▸ st4.data.regs.X27.toNat_lt
        rw [NativeRustcVm.toNat_ofNat_of_lt hw, NativeRustcVm.toNat_ofNat_of_lt (by omega)]
        exact Ne.symm hj'
      simp only [hbits, Bool.not_false, ↓reduceIte] at hpc5
      have x215 : st5.data.regs.X21.toBitVec = BitVec.ofNat 64 (j + 1) := by
        change (st5.data.regs.getXReg .X21).toBitVec = _
        rw [hm5.regs .X21 _ rfl]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
        change st4.data.regs.X21.toBitVec + 1#64 = _
        rw [x214, BitVec.ofNat_add]
      have x225 : st5.data.regs.X22.toBitVec = nodeArray m0 1 :=
        (congrArg UInt64.toBitVec ((keep5 .X22 (by simp)).trans (prev .X22 rfl (by simp) (by simp) (by simp)))).trans h.x22
      have x235 : st5.data.regs.X23.toBitVec = nodeArray m0 0 :=
        (congrArg UInt64.toBitVec ((keep5 .X23 (by simp)).trans (prev .X23 rfl (by simp) (by simp) (by simp)))).trans h.x23
      have x85 := (hm5.regs .X8 (.reg .X29) rfl).trans core4.x29
      exact walk hp hpre hc hmc (j + 1) (by omega) (hpc5.trans (hp.label label_17_at))
        ⟨core5, d53.symm ▸ ts3, d53.symm ▸ nodes3, hps, x205, x215, x225, x235, x85⟩ hr5
termination_by root.height - j

/-- From the completed leaf array at `b18`, climb and check the root, returning the rows or `None`. -/
theorem tail_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hc : ∀ a s ns, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel)
      (ClimbLevelPre a s ns) (ClimbLevelPost a s ns))
    (hmc : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {root : RootW} {rows : RowsW} {leaves : List NodeW} {sr : TState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b18Offset)) (hf : BodyAt m0 st.data)
    (hrows : RowsAt st.data.dmem (off (fb m0) 32) a (merkle m0) rows)
    (hroot : WordsAt st.data.dmem (fb m0) [root.digest[0], root.digest[3], root.digest[2], root.digest[1]])
    (hts : TStateAt st.data.dmem (transcript m0) a sr) (hnodes : NodesAt st.data.dmem (nodeArray m0 0) leaves)
    (hcap : leaves.length ≤ queryCap) (h19 : st.data.regs.X19.toBitVec = merkle m0)
    (h20 : st.data.regs.X20.toNat = leaves.length) (h23 : st.data.regs.X23.toBitVec = nodeArray m0 0)
    (h27 : st.data.regs.X27.toNat = root.height) (h28 : st.data.regs.X28.toBitVec = result m0)
    (h29 : st.data.regs.X29.toBitVec = transcript m0)
    (hrun : (queryOpenings m0.regs.X2.toNat Q).run s = tailRun root rows root.height leaves sr) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  refine readRegs hp b18_in_code (by simp [b18]) run_b18 rfl rfl hf hpc fun st1 hm1 hd1 hf1 hpc1 ↦ ?_
  have r1 := atomKeep hm1 (regs := [.X19, .X20, .X23, .X27, .X28, .X29]) (by decide)
  have x191 := (congrArg UInt64.toBitVec (r1 .X19 (by simp))).trans h19
  have x201 := (congrArg UInt64.toNat (r1 .X20 (by simp))).trans h20
  have x231 := (congrArg UInt64.toBitVec (r1 .X23 (by simp))).trans h23
  have x271 := (congrArg UInt64.toNat (r1 .X27 (by simp))).trans h27
  have x281 := (congrArg UInt64.toBitVec (r1 .X28 (by simp))).trans h28
  have x291 := (congrArg UInt64.toBitVec (r1 .X29 (by simp))).trans h29
  have l0 : (frameEnv m0 st1.data frameBytes []).load 0 0 8 = root.digest[0].toBitVec :=
    load_ofMachine (o := 0) rfl (by rw [off_zero, hd1]; exact root0 hroot)
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc1
  change st1.pc = (if st.data.regs.X27.toBitVec == 0#64 then Kraken.Labels.label! label_23
    else Host.addrOf (k + b18Offset + b18.length)) at hpc1
  by_cases hh : root.height = 0
  · rw [toBits_eq h27, hh] at hpc1
    simp only [beq_self_eq_true, ↓reduceIte] at hpc1
    refine readBlock hp b27_in_code (by simp [b27]) run_b27 (wfFrame hpre hf1) (matchFrame hpre hf1.frame)
      rfl rfl rfl hf1 (hpc1.trans (hp.label label_23_at)) fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
    have x02 := (hm2.regs .X0 (.reg .X28) rfl).trans x281
    have x192 := (hm2.regs .X19 (.reg .X19) rfl).trans x191
    have x202 := (congrArg BitVec.toNat (hm2.regs .X20 (.reg .X20) rfl)).trans x201
    have x242 := UInt64.toBitVec_inj.mp ((hm2.regs .X24 (.load 0 0 8) rfl).trans l0)
    have x272 := (congrArg BitVec.toNat (hm2.regs .X27 (.reg .X27) rfl)).trans x271
    have hd := hd2.trans hd1
    simp only [PcOk, Nat.add_assoc, b27_next] at hpc2
    exact check_spec hp hpre hmc hpc2 hf2 x02 x192 x202 x242 x272 hcap (hd.symm ▸ hroot) (hd.symm ▸ hrows)
      (hd.symm ▸ hts) (by rw [hh]; exact hd.symm ▸ hnodes) (by rw [hrun, hh])
  · have hne : (st.data.regs.X27.toBitVec == 0#64) = false := uint_beq_false (by rw [UInt64.toNat_toBitVec, h27]; exact hh)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b18_next] at hpc1
    refine readBlock hp b19_in_code (by simp [b19]) run_b19 (wfFrame hpre hf1) (matchFrame hpre hf1.frame)
      rfl rfl rfl hf1 hpc1 fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
    have x192 := (hm2.regs .X19 (.reg .X19) rfl).trans x191
    have x202 := (congrArg BitVec.toNat (hm2.regs .X20 (.reg .X20) rfl)).trans x201
    have x212 : st2.data.regs.X21.toBitVec = 0#64 := hm2.regs .X21 (.lit 0) rfl
    have x222 : st2.data.regs.X22.toBitVec = nodeArray m0 1 := by
      change (st2.data.regs.getXReg .X22).toBitVec = _
      rw [hm2.regs .X22 _ rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [show (st1.data.regs.getXReg .X19).toBitVec = merkle m0 from x191]
      change off (merkle m0) 10848 = off (merkle m0) (merkleNodesOff (1 % 2))
      rw [show merkleNodesOff (1 % 2) = 10848 by decide]
    have x232 := (hm2.regs .X23 (.reg .X23) rfl).trans x231
    have x242 := UInt64.toBitVec_inj.mp ((hm2.regs .X24 (.load 0 0 8) rfl).trans l0)
    have x272 := (congrArg BitVec.toNat (hm2.regs .X27 (.reg .X27) rfl)).trans x271
    have x282 := (hm2.regs .X28 (.reg .X28) rfl).trans x281
    have x292 := (hm2.regs .X29 (.reg .X29) rfl).trans x291
    have x82 := (hm2.regs .X8 (.reg .X29) rfl).trans x291
    have hd := hd2.trans hd1
    simp only [PcOk, Nat.add_assoc, b19_next] at hpc2
    exact walk hp hpre hc hmc 0 (Nat.pos_of_ne_zero hh) hpc2
      ⟨⟨hf2, hd.symm ▸ hroot, hd.symm ▸ hrows, x192, x242, x272, x282, x292⟩,
        hd.symm ▸ hts, hd.symm ▸ hnodes, hcap, x202, x212, x222, x232, x82⟩ (by simpa using hrun)

end

end NativeRustcVmArm.Sumcheck.QueryOpenings
