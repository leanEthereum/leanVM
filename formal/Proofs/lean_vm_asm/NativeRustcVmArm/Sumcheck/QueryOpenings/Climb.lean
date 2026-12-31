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
  rootAt : WordsAt d.dmem (off (fb m0) 8) [root.digest[2], root.digest[1], root.digest[0], root.digest[3]]
  rowsAt : RowsAt d.dmem (off (fb m0) 40) a (merkle m0) rows
  x19 : d.regs.X19.toBitVec = result m0
  x20 : d.regs.X20.toBitVec = merkle m0
  x21 : d.regs.X21.toBitVec = transcript m0
  x26 : d.regs.X26 = root.digest[0]
  x27 : d.regs.X27 = root.digest[1]
  x28 : d.regs.X28 = root.digest[2]
  x29 : d.regs.X29.toNat = root.height

private structure LevelAt (a : Region) (m0 : MachineData) (root : RootW) (rows : RowsW)
    (j : Nat) (ns : List NodeW) (sr : TState) (d : MachineData) : Prop where
  core : CoreAt a m0 root rows d
  ts : TStateAt d.dmem (transcript m0) a sr
  nodes : NodesAt d.dmem (nodeArray m0 j) ns
  cap : ns.length ≤ queryCap
  x22 : d.regs.X22.toNat = ns.length
  x23 : d.regs.X23.toBitVec = BitVec.ofNat 64 j
  x24 : d.regs.X24.toBitVec = nodeArray m0 1
  x25 : d.regs.X25.toBitVec = nodeArray m0 0

private abbrev coreRegs : List XReg := [.X19, .X20, .X21, .X26, .X27, .X28, .X29]

private theorem CoreAt.keep {a : Region} {m0 d d' : MachineData} {root : RootW} {rows : RowsW}
    (h : CoreAt a m0 root rows d) (hf : BodyAt m0 d')
    (hr : WordsAt d'.dmem (off (fb m0) 8) [root.digest[2], root.digest[1], root.digest[0], root.digest[3]])
    (hrows : RowsAt d'.dmem (off (fb m0) 40) a (merkle m0) rows)
    (hk : ∀ r ∈ coreRegs, d'.regs.getXReg r = d.regs.getXReg r) :
    CoreAt a m0 root rows d' := by
  have h19 : d'.regs.X19 = d.regs.X19 := hk .X19 (by simp)
  have h20 : d'.regs.X20 = d.regs.X20 := hk .X20 (by simp)
  have h21 : d'.regs.X21 = d.regs.X21 := hk .X21 (by simp)
  have h26 : d'.regs.X26 = d.regs.X26 := hk .X26 (by simp)
  have h27 : d'.regs.X27 = d.regs.X27 := hk .X27 (by simp)
  have h28 : d'.regs.X28 = d.regs.X28 := hk .X28 (by simp)
  have h29 : d'.regs.X29 = d.regs.X29 := hk .X29 (by simp)
  exact ⟨hf, hr, hrows, h19 ▸ h.x19, h20 ▸ h.x20, h21 ▸ h.x21, h26 ▸ h.x26, h27 ▸ h.x27, h28 ▸ h.x28,
    h29 ▸ h.x29⟩

private theorem saved_core {d d' : MachineData} (h : Saved d d') (r : XReg) (hr : r ∈ coreRegs) :
    d'.regs.getXReg r = d.regs.getXReg r := by
  apply h.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem atomKeep [Labels] {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine d rs) S d') {regs : List XReg}
    (h : regs.all (fun r ↦ S.reg r == some (.reg r)) = true) :
    ∀ r ∈ regs, d'.regs.getXReg r = d.regs.getXReg r :=
  fun r hr ↦ UInt64.toBitVec_inj.mp (hm.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp h r hr)))

private theorem uint_beq_false {x y : BitVec 64} (h : x.toNat ≠ y.toNat) : (x == y) = false :=
  beq_eq_false_iff_ne.mpr fun e ↦ h (congrArg BitVec.toNat e)

private theorem countLT {n : Nat} (h : n ≤ queryCap) : (BitVec.ofNat 64 n).toNat = n :=
  NativeRustcVm.toNat_ofNat_of_lt (h.trans_lt (by decide))

public section

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData} {k : Nat}

private theorem walk (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hc : ∀ a s ns, Spec (Labels.label NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel)
      (ClimbLevelPre a s ns) (ClimbLevelPost a s ns))
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {root : RootW} {rows : RowsW} (j : Nat) (hj : j < root.height)
    {ns : List NodeW} {sr : TState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b18Offset)) (h : LevelAt a m0 root rows j ns sr st.data)
    (hr : (queryOpenings m0.regs.X2.toNat Q).run s = tailRun root rows (root.height - j) ns sr) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have hn : ns.length ≤ 223 := h.cap
  have ht := toBits_eq h.x22
  have hlt : ((BitVec.ofNat 64 ns.length).ult 224#64) = true := by
    change decide ((BitVec.ofNat 64 ns.length).toNat < 224) = true
    rw [countLT h.cap]
    exact decide_eq_true (Nat.lt_succ_of_le hn)
  refine readRegs hp b18_in_code (by simp [b18]) run_b18 rfl rfl h.core.frame hpc fun st1 hm1 hd1 hf1 hpc1 ↦ ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc1
  change st1.pc = (if !st.data.regs.X22.toBitVec.ult 224#64 then Labels.label label_19
    else Host.addrOf (k + b18Offset + b18.length)) at hpc1
  simp only [ht, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b18_next] at hpc1
  have keep1 := atomKeep hm1 (regs := coreRegs ++ [.X22, .X23, .X24, .X25]) (by decide +kernel)
  have get1 (r : XReg) (hr : r ∈ coreRegs ++ [.X22, .X23, .X24, .X25]) :=
    congrArg UInt64.toBitVec (keep1 r hr)
  have x231 : st1.data.regs.X23.toBitVec = BitVec.ofNat 64 j := (get1 .X23 (by simp)).trans h.x23
  let e1 := Env.ofMachine st1.data []
  have hp0 : (.cmp .eq .W64 (.bin .and .W64 (.reg .X23) (.lit 1)) (.lit 0) : SBool).eval e1 =
      decide (j % 2 = 0) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, e1, Env.ofMachine_regs]
    change (st1.data.regs.X23.toBitVec &&& 1#64 == 0#64) = _
    rw [x231, parityBits]
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hh | hh <;> rw [hh] <;> rfl
  refine readRegs hp b19_in_code (by simp [b19]) run_b19 rfl rfl hf1 hpc1 fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
  have keep2 := atomKeep hm2 (regs := coreRegs ++ [.X22, .X23, .X24, .X25]) (by decide +kernel)
  have core2 : CoreAt a m0 root rows st2.data :=
    h.core.keep hf2 ((hd2.trans hd1).symm ▸ h.core.rootAt) ((hd2.trans hd1).symm ▸ h.core.rowsAt)
      (fun r hr ↦ (keep2 _ (List.mem_append_left _ hr)).trans (keep1 _ (List.mem_append_left _ hr)))
  have hc2 : st2.data.regs.X0.toBitVec = transcript m0 :=
    (hm2.regs .X0 (.reg .X21) rfl).trans ((get1 .X21 (by simp)).trans h.core.x21)
  have hn2 : st2.data.regs.X2.toNat = ns.length :=
    (congrArg BitVec.toNat ((hm2.regs .X2 (.reg .X22) rfl).trans ((get1 .X22 (by simp)).trans ht))).trans (countLT h.cap)
  have arr1 : st2.data.regs.X1.toBitVec = nodeArray m0 j := by
    change (st2.data.regs.getXReg .X1).toBitVec = _
    rw [hm2.regs .X1 _ rfl]
    change (if (.cmp .eq .W64 (.bin .and .W64 (.reg .X23) (.lit 1)) (.lit 0) : SBool).eval e1
      then st1.data.regs.X25.toBitVec else st1.data.regs.X24.toBitVec) = _
    rw [hp0]
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hh | hh
    · rw [hh, show nodeArray m0 j = nodeArray m0 0 from by unfold nodeArray; rw [hh]]
      exact (get1 .X25 (by simp)).trans h.x25
    · rw [hh, show nodeArray m0 j = nodeArray m0 1 from by unfold nodeArray; rw [hh]]
      exact (get1 .X24 (by simp)).trans h.x24
  have arr3 : st2.data.regs.X3.toBitVec = nodeArray m0 (j + 1) := by
    change (st2.data.regs.getXReg .X3).toBitVec = _
    rw [hm2.regs .X3 _ rfl]
    change (if (.cmp .eq .W64 (.bin .and .W64 (.reg .X23) (.lit 1)) (.lit 0) : SBool).eval e1
      then st1.data.regs.X24.toBitVec else st1.data.regs.X25.toBitVec) = _
    rw [hp0]
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hh | hh
    · rw [hh, show nodeArray m0 (j + 1) = nodeArray m0 1 from by
        unfold nodeArray; rw [parity_succ, hh]]
      exact (get1 .X24 (by simp)).trans h.x24
    · rw [hh, show nodeArray m0 (j + 1) = nodeArray m0 0 from by
        unfold nodeArray; rw [parity_succ, hh]]
      exact (get1 .X25 (by simp)).trans h.x25
  have hModel : (queryOpenings m0.regs.X2.toNat Q).run s =
      ((climbLevel ns).run sr).bind fun (ps, state) ↦ tailRun root rows (root.height - (j + 1)) ps state := by
    rw [hr, show root.height - j = root.height - (j + 1) + 1 by omega, tail_succ]
  rw [show k + b19Offset + b19.length = k + b20Offset from by rw [Nat.add_assoc, b19_next]] at hpc2
  refine call_level hpre hc hpc2 hf2 core2.rootAt (by simp) core2.rowsAt ((hd2.trans hd1).symm ▸ h.ts)
    ((hd2.trans hd1).symm ▸ h.nodes) h.cap hc2 arr1 hn2 arr3 fun st3 hpc3 hf3 hsv3 hr3 hrows3 htag hpost ↦ ?_
  have core3 := core2.keep hf3 hr3 hrows3 (saved_core hsv3)
  refine readRegs hp b20_in_code (by simp [b20]) run_b20 rfl rfl hf3 hpc3 fun st4 hm4 hd4 hf4 hpc4 ↦ ?_
  have keep4 := atomKeep hm4 (regs := coreRegs ++ [.X23, .X24, .X25]) (by decide +kernel)
  have core4 := core3.keep hf4 (hd4.symm ▸ hr3) (hd4.symm ▸ hrows3)
    (fun r hr ↦ keep4 _ (List.mem_append_left _ hr))
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc4
  change st4.pc = (if !(st3.data.regs.X0.toBitVec == 1#64) then Labels.label label_19
    else Host.addrOf (k + b20Offset + b20.length)) at hpc4
  cases he : (climbLevel ns).run sr with
  | none =>
    have hz : st3.data.regs.X0.toBitVec = 0#64 := by rw [htag, he]; rfl
    simp only [hz, show (0#64 == 1#64) = false by rfl, Bool.not_false, ↓reduceIte] at hpc4
    exact reject23 hp hpre (hpc4.trans (hp.label label_19_at)) hf4 core4.x19 (by rw [hModel, he]; rfl)
  | some p =>
    obtain ⟨ps, sp⟩ := p
    have hps := parent_count ns sr he |>.trans h.cap
    obtain ⟨n3, nodes3, ts3⟩ := hpost ps sp he
    have ho : st3.data.regs.X0.toBitVec = 1#64 := by rw [htag, he]; rfl
    simp only [ho, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b20_next] at hpc4
    have x14 : st4.data.regs.X1.toBitVec = BitVec.ofNat 64 ps.length := (hm4.regs .X1 (.reg .X1) rfl).trans (toBits_eq n3)
    have prev (r : XReg) (hK : calleeSaved r = true) (h1 : r ∈ coreRegs ++ [.X22, .X23, .X24, .X25])
        (h4 : r ∈ coreRegs ++ [.X23, .X24, .X25]) : st4.data.regs.getXReg r = st.data.regs.getXReg r :=
      (keep4 r h4).trans ((hsv3.1 r hK).trans ((keep2 r h1).trans (keep1 r h1)))
    have x234 : st4.data.regs.X23.toBitVec = BitVec.ofNat 64 j :=
      (congrArg UInt64.toBitVec (prev .X23 rfl (by simp) (by simp))).trans h.x23
    have x294 := toBits_eq core4.x29
    refine readRegs hp b21_in_code (by simp [b21]) run_b21 rfl rfl hf4 hpc4 fun st5 hm5 hd5 hf5 hpc5 ↦ ?_
    have keep5 := atomKeep hm5 (regs := coreRegs ++ [.X24, .X25]) (by decide +kernel)
    have core5 := core4.keep hf5 (hd5.symm ▸ core4.rootAt) (hd5.symm ▸ core4.rowsAt)
      (fun r hr ↦ keep5 _ (List.mem_append_left _ hr))
    have x225 : st5.data.regs.X22.toNat = ps.length :=
      (congrArg BitVec.toNat ((hm5.regs .X22 (.reg .X1) rfl).trans x14)).trans (countLT hps)
    have d53 := hd5.trans hd4
    have hr5 : (queryOpenings m0.regs.X2.toNat Q).run s = tailRun root rows (root.height - (j + 1)) ps sp := by
      rw [hModel, he]; rfl
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at hpc5
    change st5.pc = (if !(st4.data.regs.X29.toBitVec == st4.data.regs.X23.toBitVec + 1#64)
      then Labels.label label_15 else Host.addrOf (k + b21Offset + b21.length)) at hpc5
    rw [x294, x234, ← show BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 j + 1#64 from BitVec.ofNat_add j 1] at hpc5
    by_cases hj' : j + 1 = root.height
    · simp only [hj', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b21_next] at hpc5
      refine readRegs hp b22_in_code (by simp [b22]) run_b22 rfl rfl hf5 hpc5 fun st6 hm6 hd6 hf6 hpc6 ↦ ?_
      have keep6 := atomKeep hm6 (regs := coreRegs ++ [.X22]) (by decide +kernel)
      have core6 := core5.keep hf6 (hd6.symm ▸ core5.rootAt) (hd6.symm ▸ core5.rowsAt)
        (fun r hr ↦ keep6 _ (List.mem_append_left _ hr))
      have x226 : st6.data.regs.X22.toNat = ps.length :=
        (congrArg UInt64.toNat (keep6 .X22 (by simp))).trans x225
      have bound : ((st5.data.regs.X22.toBitVec.ult 223#64) || (st5.data.regs.X22.toBitVec == 223#64)) = true := by
        have hl : ps.length ≤ 223 := hps
        rcases lt_or_eq_of_le hl with hl | heq
        · have hh : st5.data.regs.X22.toBitVec.ult 223#64 = true := by
            change decide (st5.data.regs.X22.toBitVec.toNat < 223) = true
            rw [UInt64.toNat_toBitVec, x225]
            exact decide_eq_true hl
          rw [hh]; rfl
        · rw [toBits_eq x225, heq]; rfl
      simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc6
      change st6.pc = (if st5.data.regs.X22.toBitVec.ult 223#64 || st5.data.regs.X22.toBitVec == 223#64
        then Labels.label label_22 else Host.addrOf (k + b22Offset + b22.length)) at hpc6
      rw [bound] at hpc6
      have pc6 := hpc6.trans (hp.label label_22_at)
      have d63 := hd6.trans d53
      rw [hj', Nat.sub_self] at hr5
      rw [hj'] at nodes3
      have hd3 : WordAt st6.data.dmem (off (fb m0) 32) root.digest[3] := by
        have hw := NativeRustcVm.wordsAt_iff.mp core6.rootAt 3 (by simp)
        change WordAt st6.data.dmem (off (off (fb m0) 8) 24) root.digest[3] at hw
        rwa [show off (off (fb m0) 8) 24 = off (fb m0) 32 from off_off ..] at hw
      exact check_spec hp hpre hmc pc6 hf6 core6.x19 core6.x20 x226 core6.x26 core6.x27 core6.x28 core6.x29
        hps hd3 core6.rowsAt (d63.symm ▸ ts3) (d63.symm ▸ nodes3) hr5
    · have hbits : (BitVec.ofNat 64 root.height == BitVec.ofNat 64 (j + 1)) = false := by
        apply uint_beq_false
        have hw : root.height < 2 ^ 64 := core4.x29 ▸ st4.data.regs.X29.toNat_lt
        rw [NativeRustcVm.toNat_ofNat_of_lt hw, NativeRustcVm.toNat_ofNat_of_lt (by omega)]
        exact Ne.symm hj'
      simp only [hbits, Bool.not_false, ↓reduceIte] at hpc5
      have x235 : st5.data.regs.X23.toBitVec = BitVec.ofNat 64 (j + 1) := by
        change (st5.data.regs.getXReg .X23).toBitVec = _
        rw [hm5.regs .X23 _ rfl]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
        change st4.data.regs.X23.toBitVec + 1#64 = _
        rw [x234, BitVec.ofNat_add]
      have x245 : st5.data.regs.X24.toBitVec = nodeArray m0 1 :=
        (congrArg UInt64.toBitVec ((keep5 .X24 (by simp)).trans (prev .X24 rfl (by simp) (by simp)))).trans h.x24
      have x255 : st5.data.regs.X25.toBitVec = nodeArray m0 0 :=
        (congrArg UInt64.toBitVec ((keep5 .X25 (by simp)).trans (prev .X25 rfl (by simp) (by simp)))).trans h.x25
      exact walk hp hpre hc hmc (j + 1) (by omega) (hpc5.trans (hp.label label_15_at))
        ⟨core5, d53.symm ▸ ts3, d53.symm ▸ nodes3, hps, x225, x235, x245, x255⟩ hr5
termination_by root.height - j

/-- From the completed leaf array at `b16`, climb and check the root, returning the rows or `None`. -/
theorem tail_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hc : ∀ a s ns, Spec (Labels.label NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel)
      (ClimbLevelPre a s ns) (ClimbLevelPost a s ns))
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {root : RootW} {rows : RowsW} {leaves : List NodeW} {sr : TState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b16Offset)) (hf : BodyAt m0 st.data)
    (hrows : RowsAt st.data.dmem (off (fb m0) 40) a (merkle m0) rows)
    (hroot : WordsAt st.data.dmem (off (fb m0) 8)
      [root.digest[2], root.digest[1], root.digest[0], root.digest[3]])
    (hts : TStateAt st.data.dmem (transcript m0) a sr) (hnodes : NodesAt st.data.dmem (nodeArray m0 0) leaves)
    (hcap : leaves.length ≤ queryCap) (h19 : st.data.regs.X19.toBitVec = result m0)
    (h20 : st.data.regs.X20.toBitVec = merkle m0) (h21 : st.data.regs.X21.toBitVec = transcript m0)
    (h22 : st.data.regs.X22.toNat = leaves.length) (h25 : st.data.regs.X25.toBitVec = nodeArray m0 0)
    (h29 : st.data.regs.X29.toNat = root.height)
    (hrun : (queryOpenings m0.regs.X2.toNat Q).run s = tailRun root rows root.height leaves sr) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  refine readRegs hp b16_in_code (by simp [b16]) run_b16 rfl rfl hf hpc fun st1 hm1 hd1 hf1 hpc1 ↦ ?_
  have r1 := atomKeep hm1 (regs := [.X19, .X20, .X21, .X22, .X25, .X29]) (by decide +kernel)
  have x191 := (congrArg UInt64.toBitVec (r1 .X19 (by simp))).trans h19
  have x201 := (congrArg UInt64.toBitVec (r1 .X20 (by simp))).trans h20
  have x211 := (congrArg UInt64.toBitVec (r1 .X21 (by simp))).trans h21
  have x221 := (congrArg UInt64.toNat (r1 .X22 (by simp))).trans h22
  have x251 := (congrArg UInt64.toBitVec (r1 .X25 (by simp))).trans h25
  have x291 := (congrArg UInt64.toNat (r1 .X29 (by simp))).trans h29
  have word (i : Nat) (hi : i < 4) : WordAt st1.data.dmem (off (fb m0) (8 + 8 * i))
      [root.digest[2], root.digest[1], root.digest[0], root.digest[3]][i] := by
    have hw := NativeRustcVm.wordsAt_iff.mp hroot i (by simpa using hi)
    change WordAt st.data.dmem (off (off (fb m0) 8) (8 * i)) _ at hw
    rw [show off (off (fb m0) 8) (8 * i) = off (fb m0) (8 + 8 * i) from off_off ..] at hw
    rw [hd1]
    exact hw
  have l8 : (frameEnv m0 st1.data frameBytes []).load 0 8 8 = root.digest[2].toBitVec :=
    load_ofMachine (o := 8) rfl (word 0 (by decide))
  have l16 : (frameEnv m0 st1.data frameBytes []).load 0 16 8 = root.digest[1].toBitVec :=
    load_ofMachine (o := 16) rfl (word 1 (by decide))
  have l24 : (frameEnv m0 st1.data frameBytes []).load 0 24 8 = root.digest[0].toBitVec :=
    load_ofMachine (o := 24) rfl (word 2 (by decide))
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc1
  change st1.pc = (if st.data.regs.X29.toBitVec == 0#64 then Labels.label label_21
    else Host.addrOf (k + b16Offset + b16.length)) at hpc1
  by_cases hh : root.height = 0
  · rw [toBits_eq h29, hh] at hpc1
    simp only [beq_self_eq_true, ↓reduceIte] at hpc1
    refine readBlock hp b25_in_code (by simp [b25]) run_b25 (wfFrame hpre hf1) (matchFrame hpre hf1.frame)
      rfl rfl rfl hf1 (hpc1.trans (hp.label label_21_at)) fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
    have x192 := (hm2.regs .X19 (.reg .X19) rfl).trans x191
    have x202 := (hm2.regs .X20 (.reg .X20) rfl).trans x201
    have x222 := (congrArg BitVec.toNat (hm2.regs .X22 (.reg .X22) rfl)).trans x221
    have x262 := UInt64.toBitVec_inj.mp ((hm2.regs .X26 (.load 0 24 8) rfl).trans l24)
    have x272 := UInt64.toBitVec_inj.mp ((hm2.regs .X27 (.load 0 16 8) rfl).trans l16)
    have x282 := UInt64.toBitVec_inj.mp ((hm2.regs .X28 (.load 0 8 8) rfl).trans l8)
    have x292 := (congrArg BitVec.toNat (hm2.regs .X29 (.reg .X29) rfl)).trans x291
    have hd := hd2.trans hd1
    have hd3 : WordAt st2.data.dmem (off (fb m0) 32) root.digest[3] := by
      rw [hd2]
      exact word 3 (by decide)
    simp only [PcOk, Nat.add_assoc, b25_next] at hpc2
    exact check_spec hp hpre hmc hpc2 hf2 x192 x202 x222 x262 x272 x282 x292 hcap hd3 (hd.symm ▸ hrows)
      (hd.symm ▸ hts) (by rw [hh]; exact hd.symm ▸ hnodes) (by rw [hrun, hh])
  · have hne : (st.data.regs.X29.toBitVec == 0#64) = false := uint_beq_false (by rw [UInt64.toNat_toBitVec, h29]; exact hh)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b16_next] at hpc1
    refine readBlock hp b17_in_code (by simp [b17]) run_b17 (wfFrame hpre hf1) (matchFrame hpre hf1.frame)
      rfl rfl rfl hf1 hpc1 fun st2 hm2 hd2 hf2 hpc2 ↦ ?_
    have x192 := (hm2.regs .X19 (.reg .X19) rfl).trans x191
    have x202 := (hm2.regs .X20 (.reg .X20) rfl).trans x201
    have x212 := (hm2.regs .X21 (.reg .X21) rfl).trans x211
    have x222 := (congrArg BitVec.toNat (hm2.regs .X22 (.reg .X22) rfl)).trans x221
    have x232 : st2.data.regs.X23.toBitVec = 0#64 := hm2.regs .X23 (.lit 0) rfl
    have x242 : st2.data.regs.X24.toBitVec = nodeArray m0 1 := by
      change (st2.data.regs.getXReg .X24).toBitVec = _
      rw [hm2.regs .X24 _ rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [show (st1.data.regs.getXReg .X20).toBitVec = merkle m0 from x201]
      change off (merkle m0) 10704 = off (merkle m0) (merkleNodesOff (1 % 2))
      rw [show merkleNodesOff (1 % 2) = 10704 by decide]
    have x252 := (hm2.regs .X25 (.reg .X25) rfl).trans x251
    have x262 := UInt64.toBitVec_inj.mp ((hm2.regs .X26 (.load 0 24 8) rfl).trans l24)
    have x272 := UInt64.toBitVec_inj.mp ((hm2.regs .X27 (.load 0 16 8) rfl).trans l16)
    have x282 := UInt64.toBitVec_inj.mp ((hm2.regs .X28 (.load 0 8 8) rfl).trans l8)
    have x292 := (congrArg BitVec.toNat (hm2.regs .X29 (.reg .X29) rfl)).trans x291
    have hd := hd2.trans hd1
    simp only [PcOk, Nat.add_assoc, b17_next] at hpc2
    exact walk hp hpre hc hmc 0 (Nat.pos_of_ne_zero hh) hpc2
      ⟨⟨hf2, hd.symm ▸ hroot, hd.symm ▸ hrows, x192, x202, x212, x262, x272, x282, x292⟩,
        hd.symm ▸ hts, hd.symm ▸ hnodes, hcap, x222, x232, x242, x252⟩ (by simpa using hrun)

end

end NativeRustcVmArm.Sumcheck.QueryOpenings
