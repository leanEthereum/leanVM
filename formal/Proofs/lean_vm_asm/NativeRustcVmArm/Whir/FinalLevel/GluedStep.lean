module

public import Bridge.NativeRustcVmArm.Code.Vm.GluedEval.Names
public import NativeRustcVmArm.Whir.FinalLevel.End

/-! One glued claim: take its suffix of the unrotated point, call `glued_eval`, and XOR its
already-scaled contribution into the three-limb weight. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVm (EWAt EWsAt WordAt)
open NativeRustcVmArm.Transcript (load_ofMachine load_of_wordAt eval_ptr wordAt_write)

public section

abbrev gluedAddr (m0 : MachineData) (i : Nat) := off (pA m0) (760 + 2576 * i)

/-- The nonempty loop's state, with the remaining byte count in X24. -/
structure GInv [Labels] (a : NativeRustcVm.Region) (m0 m : MachineData) (b : BasisW) (w : WhirStateW)
    (folded tail : Array EW) (claim : EW) (s5 : TState) (i : Nat) : Prop where
  data : FinalData a m0 m w folded tail claim s5
  x26 : m.regs.X26.toNat = (w.alphas ++ tail).size
  x21 : m.regs.X21.toBitVec = gluedAddr m0 i
  x24 : m.regs.X24.toNat = 2576 * (w.glued.size - i)
  x22 : m.regs.X22 = (weightAt m0.regs.X6.toNat b w tail i).c0
  x29 : m.regs.X29 = (weightAt m0.regs.X6.toNat b w tail i).c1
  x25 : m.regs.X25 = (weightAt m0.regs.X6.toNat b w tail i).c2

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : LeanVM.Parameters.Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {m0 : MachineData} {k : Nat}

/-- The workspace point remains available in calls which only write the stack. -/
theorem Ctx.point_in (c : Ctx a s0 level ba b w m0) :
    WhirIn m0 (pointAddr m0) 720 finalLevelStack :=
  WhirLevels.whirIn_sub c.pIn (o := 32) (k := 720) (by native_decide)

/-- The immutable suffix data stays available through a local call. -/
theorem FinalData.call (c : Ctx a s0 level ba b w m0) {m m' : MachineData} {folded tail claim s5}
    (h : FinalData a m0 m w folded tail claim s5) (hf : FFr m0 m') {N lo n : Nat}
    (hle : 2256 + N ≤ finalLevelStack) (hr : lo + n ≤ 2160) (hlo : 800 ≤ lo)
    (hmem : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ InRange (loc m0 lo) n q))
    (hk : Saved m m') : FinalData a m0 m' w folded tail claim s5 := by
  have hw : SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m N) N q ∨ InRange (loc m0 lo) n q ∨ outs m0 q) :=
    NativeRustcVm.SameOutside.mono hmem fun _ y ↦ y.elim .inl (fun x ↦ .inr (.inl x))
  have hs := c.call_stk h.fr hle (show lo + n ≤ frameBytes from hr.trans (by native_decide)) hmem
  have hb : 2 ^ mu m0 ≤ 32 := Nat.pow_le_pow_right (by native_decide) c.mu5
  exact h.saved hf (fun r hr ↦ hk.1 r (by revert r; native_decide))
    (NativeRustcVm.Layout.BytesAt.of_same h.fold
      (c.same_call h.fr hle hw (o := 32) (len := 768) (by native_decide) (.inl hlo) (hr.trans (by native_decide)))
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.size]; omega))
    (NativeRustcVm.Layout.BytesAt.of_same h.point (c.same_in hs c.point_in) (by
      have := c.alphas
      simp only [NativeRustcVm.length_ewsBytes, Array.length_toList, Array.size_append, h.tail_size]
      change w.alphas.size + mu m0 ≤ 30 at this
      omega))
    (word_same h.ptr (c.same_call h.fr hle hw (o := 16) (len := 8) (by native_decide) (.inl (by omega))
      (hr.trans (by native_decide))))
    (word_same h.claimHigh (c.same_call h.fr hle hw (o := 24) (len := 8) (by native_decide) (.inl (by omega))
      (hr.trans (by native_decide))))
    (c.ts_stk hk.2.2 hs h.ts)

/-- A register-only step transports all the suffix data. -/
theorem FinalData.regs {m m' : MachineData} {folded tail claim s5}
    (h : FinalData a m0 m w folded tail claim s5) (hf : FFr m0 m') (hd : m'.dmem = m.dmem)
    (hk : ∀ r ∈ finalRegs, m'.regs.getXReg r = m.regs.getXReg r) : FinalData a m0 m' w folded tail claim s5 :=
  h.saved hf hk (hd ▸ h.fold) (hd ▸ h.point) (hd ▸ h.ptr) (hd ▸ h.claimHigh) (hd ▸ h.ts)

omit [Host] in
private theorem weight_lanes (x y : EW) :
    (x + y).c0.toBitVec = y.c0.toBitVec ^^^ x.c0.toBitVec ∧
    (x + y).c1.toBitVec = y.c1.toBitVec ^^^ x.c1.toBitVec ∧
    (x + y).c2.toBitVec = y.c2.toBitVec ^^^ x.c2.toBitVec := by
  change (x.c0 ^^^ y.c0).toBitVec = _ ∧ (x.c1 ^^^ y.c1).toBitVec = _ ∧ (x.c2 ^^^ y.c2).toBitVec = _
  simp only [UInt64.toBitVec_xor, BitVec.xor_comm, and_self]

private theorem step_end (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    {st : MachineState} {folded tail : Array EW} {claim value : EW} {s5 : TState} {i : Nat}
    (hi : i < w.glued.size) (hpc : st.pc = Host.addrOf (k + b35Offset))
    (h : GInv a m0 st.data b w folded tail claim s5 i)
    (hvalue : EWAt st.data.dmem (loc m0 2112) value)
    (he : value = w.glued[i].eval ((w.alphas ++ tail).extract w.glued[i].foldStart (w.alphas ++ tail).size))
    (next : ∀ u : MachineState, u.pc = Host.addrOf (k + b32Offset) → i + 1 < w.glued.size →
      GInv a m0 u.data b w folded tail claim s5 (i + 1) →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) u)
    (done : ∀ u : MachineState, u.pc = Host.addrOf (k + b37Offset) →
      FinalData a m0 u.data w folded tail claim s5 →
      u.data.regs.X22 = (finalWeight m0.regs.X6.toNat b w tail).c0 →
      WordAt u.data.dmem (loc m0 2088) (finalWeight m0.regs.X6.toNat b w tail).c1 →
      WordAt u.data.dmem (loc m0 2096) (finalWeight m0.regs.X6.toNat b w tail).c2 →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) u) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  let wt := weightAt m0.regs.X6.toNat b w tail (i + 1)
  have hw : wt = weightAt m0.regs.X6.toNat b w tail i + value := by
    dsimp only [wt]
    rw [weightAt_succ _ _ _ _ hi, he]
    rfl
  obtain ⟨l0, l1, l2⟩ := frame_load_ew (rs := []) hvalue
  obtain ⟨e0, e1, e2⟩ := weight_lanes (weightAt m0.regs.X6.toNat b w tail i) value
  refine c.fblock hp b35_in_code (by simp [b35]) run_b35 rfl rfl hpc h.data.fr fun u hu hpu hfu hdu hku ↦ ?_
  have hd := h.data.regs hfu hdu (fun r hr ↦ hku r (kept_of (by native_decide) r hr))
  have u22 : u.data.regs.X22 = wt.c0 := by
    apply UInt64.toBitVec_inj.mp
    rw [show u.data.regs.X22.toBitVec = _ from hu.regs .X22 (.bin .eor .W64 (.load 0 2112 8) (.reg .X22)) rfl]
    sym_simp
    rw [l0, show (fenv m0 st.data []).regs .X22 = _ from congrArg UInt64.toBitVec h.x22, hw, e0]
  have u29 : u.data.regs.X29 = wt.c1 := by
    apply UInt64.toBitVec_inj.mp
    rw [show u.data.regs.X29.toBitVec = _ from hu.regs .X29 (.bin .eor .W64 (.load 0 2120 8) (.reg .X29)) rfl]
    sym_simp
    rw [l1, show (fenv m0 st.data []).regs .X29 = _ from congrArg UInt64.toBitVec h.x29, hw, e1]
  have u25 : u.data.regs.X25 = wt.c2 := by
    apply UInt64.toBitVec_inj.mp
    rw [show u.data.regs.X25.toBitVec = _ from hu.regs .X25 (.bin .eor .W64 (.load 0 2128 8) (.reg .X25)) rfl]
    sym_simp
    rw [l2, show (fenv m0 st.data []).regs .X25 = _ from congrArg UInt64.toBitVec h.x25, hw, e2]
  simp only [PcOk] at hpu
  sym_simp at hpu
  have hb := Arrays.pc_ne hpu
  have hcnt : ((fenv m0 st.data []).regs .X24 = 2576#64) ↔ i + 1 = w.glued.size := by
    constructor
    · intro he'
      have hn := congrArg BitVec.toNat he'
      change st.data.regs.X24.toNat = 2576 at hn
      rw [h.x24] at hn
      omega
    · intro he'
      apply BitVec.eq_of_toNat_eq
      change st.data.regs.X24.toNat = 2576
      rw [h.x24]
      omega
  by_cases hend : i + 1 = w.glued.size
  · have hpc' := (hb.2 (hcnt.mpr hend)).trans (by rw [Nat.add_assoc, b35_next])
    have hwf := c.fwf hfu
    have hm := c.fmatch hfu
    refine exec_at (inf hp b36_in_code (by simp [b36])) run_b36 hwf hpc' hm fun v hv hpv ↦ ?_
    have hv' : Match (fenv m0 u.data []) (after b36 fS) v.data := after_eq run_b36 ▸ hv
    have wr : ∀ y ∈ (after b36 fS).mem, y.r = 0 ∧ y.off + y.n ≤ 2160 := by native_decide
    have hfv := c.fr_block hfu hm hv' hwf rfl wr
    have hs := c.suffix_stk hv' hwf wr
    have hpc'' := hpv.trans (by rw [Nat.add_assoc, b36_next])
    have hdone : wt = finalWeight m0.regs.X6.toNat b w tail := by dsimp [wt]; rw [hend, weightAt_size]
    have hmass : 24 * folded.size ≤ 768 := by
      rw [hd.size]; have : 2 ^ mu m0 ≤ 32 := Nat.pow_le_pow_right (by native_decide) c.mu5; omega
    have df := hd.saved hfv (fun r hr ↦ reg_of hv' (kept_of (by native_decide) r hr) rfl)
      (NativeRustcVm.Layout.BytesAt.of_same hd.fold (Ctx.same_block hv' hwf (o := 32) (len := 768)
        (by native_decide) (by native_decide)) (by rwa [NativeRustcVm.length_ewsBytes, Array.length_toList]))
      (NativeRustcVm.Layout.BytesAt.of_same hd.point (c.same_in hs c.point_in) (by
        have := c.alphas
        change w.alphas.size + mu m0 ≤ 30 at this
        simp only [NativeRustcVm.length_ewsBytes, Array.length_toList, Array.size_append, hd.tail_size]
        omega))
      (word_same hd.ptr (Ctx.same_block hv' hwf (by native_decide) (by native_decide)))
      (word_same hd.claimHigh (Ctx.same_block hv' hwf (by native_decide) (by native_decide)))
      (c.ts_stk (hv'.kept hwf) hs hd.ts)
    refine done v hpc'' df ((reg_of hv (r := .X22) (v := .reg .X22) rfl rfl).trans (u22.trans (congrArg EW.c0 hdone))) ?_ ?_
    · have hstore := wordAt_write hv' (r := 0) (o := 2088) rfl (by decide : 2088 + 8 ≤ 2256)
        (v := .reg .X29) (by native_decide)
      change WordAt v.data.dmem (loc m0 2088) u.data.regs.X29 at hstore
      rw [u29, hdone] at hstore
      exact hstore
    · have hstore := wordAt_write hv' (r := 0) (o := 2096) rfl (by decide : 2096 + 8 ≤ 2256)
        (v := .reg .X25) (by native_decide)
      change WordAt v.data.dmem (loc m0 2096) u.data.regs.X25 at hstore
      rw [u25, hdone] at hstore
      exact hstore
  · have hpc' := (hb.1 (fun hf ↦ hend (hcnt.mp hf))).trans (hp.label label_18_at)
    refine next u hpc' (by omega) ⟨hd, (congrArg UInt64.toNat (hku .X26 rfl)).trans h.x26, ?_, ?_, u22, u29, u25⟩
    · rw [show u.data.regs.X21.toBitVec = _ from hu.regs .X21 (.bin .add .W64 (.reg .X21) (.lit 2576)) rfl]
      sym_simp
      rw [show (fenv m0 st.data []).regs .X21 = _ from h.x21, NativeRustcVm.addr_add_add]
      rw [show 760 + 2576 * i + 2576 = 760 + 2576 * (i + 1) by omega]
    · rw [← UInt64.toNat_toBitVec, show u.data.regs.X24.toBitVec = _ from
        hu.regs .X24 (.bin .sub .W64 (.reg .X24) (.lit 2576)) rfl]
      sym_simp
      change (st.data.regs.X24.toBitVec - 2576#64).toNat = _
      have hrem := h.x24
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 2576 ≤ st.data.regs.X24.toNat; omega)]
      change st.data.regs.X24.toNat - 2576 = _
      omega

/-- One complete turn of the glued-claim loop. -/
theorem gstep (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hge : ∀ g, Spec (Labels.label NativeRustcVmArm.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    {st : MachineState} {folded tail : Array EW} {claim : EW} {s5 : TState} {i : Nat}
    (hpc : st.pc = Host.addrOf (k + b32Offset)) (hi : i < w.glued.size)
    (h : GInv a m0 st.data b w folded tail claim s5 i)
    (next : ∀ u : MachineState, u.pc = Host.addrOf (k + b32Offset) → i + 1 < w.glued.size →
      GInv a m0 u.data b w folded tail claim s5 (i + 1) →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) u)
    (done : ∀ u : MachineState, u.pc = Host.addrOf (k + b37Offset) →
      FinalData a m0 u.data w folded tail claim s5 →
      u.data.regs.X22 = (finalWeight m0.regs.X6.toNat b w tail).c0 →
      WordAt u.data.dmem (loc m0 2088) (finalWeight m0.regs.X6.toNat b w tail).c1 →
      WordAt u.data.dmem (loc m0 2096) (finalWeight m0.regs.X6.toNat b w tail).c2 →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) u) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  let pt := w.alphas ++ tail
  let g := w.glued[i]
  have hbound : g.foldStart ≤ pt.size := by
    rw [Array.size_append, h.data.tail_size]
    exact c.gluedStart g (Array.getElem_mem hi)
  have hpt30 : pt.size ≤ 30 := by
    rw [Array.size_append, h.data.tail_size]
    exact c.alphas
  have gIn : WhirIn m0 (gluedAddr m0 i) gluedBytes finalLevelStack := by
    have hcap : w.glued.size ≤ 5 := c.wa.glued_le
    exact WhirLevels.whirIn_sub c.pIn (o := 760 + 2576 * i) (k := 2576)
      (Nat.le_trans (show 760 + 2576 * i + 2576 ≤ 13640 by omega) (by native_decide))
  have ga : GluedAt st.data.dmem (gluedAddr m0 i) g := c.glued_at h.data.fr i hi
  have hf := h.data.fr
  have hwf := c.wf1 hf (whirIn_pre (n := 32) gIn (by native_decide))
  have hm := c.match1 (n := 32) (r := .X21) hf h.x21
  refine exec_at (inf hp b32_in_code (by simp [b32])) run_b32 hwf hpc hm fun u hu hpu ↦ ?_
  have hfu : FFr m0 u.data := Fr.ofBlock hf hm hu hwf rfl rfl rfl (fun _ q ↦ by cases q)
  have hdu : u.data.dmem = st.data.dmem := hu.dmem_eq hwf rfl
  have hstart : (fenv m0 st.data [(gluedAddr m0 i, 32)]).load 1 24 8 = g.foldStart.toUInt64.toBitVec :=
    load_ofMachine (r := 1) (o := 24) rfl ga.2.2.1
  have vfs : ((fenv m0 st.data [(gluedAddr m0 i, 32)]).load 1 24 8).toNat = g.foldStart := by
    rw [hstart, UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ga.2.1]
  have n26 : ((fenv m0 st.data [(gluedAddr m0 i, 32)]).regs .X26).toNat = pt.size := h.x26
  have x3 : u.data.regs.X3.toNat = pt.size - g.foldStart := by
    rw [← UInt64.toNat_toBitVec, show u.data.regs.X3.toBitVec = _ from
      hu.regs .X3 (.bin .sub .W64 (.reg .X26) (.load 1 24 8)) rfl]
    sym_simp
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, vfs, n26]; exact hbound), vfs, n26]
  simp only [PcOk] at hpu
  sym_simp at hpu
  have hbranch : ((fenv m0 st.data [(gluedAddr m0 i, 32)]).regs .X26).ult
      ((fenv m0 st.data [(gluedAddr m0 i, 32)]).load 1 24 8) = false := by
    rw [bv_ult_toNat, n26, vfs]
    exact decide_eq_false (by omega)
  rw [hbranch] at hpu
  simp only [Bool.false_eq_true, ↓reduceIte] at hpu
  have u8 : (u.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 g.foldStart := by
    apply BitVec.eq_of_toNat_eq
    rw [hu.regs .X8 (.load 1 24 8) rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ga.2.1]
    exact vfs
  have u21 : (u.data.regs.getXReg .X21).toBitVec = gluedAddr m0 i :=
    (hu.regs .X21 (.ptr 1 0) rfl).trans (eval_ptr rfl)
  refine c.fblock hp b33_in_code (by simp [b33]) run_b33 rfl rfl
    (hpu.trans (by rw [Nat.add_assoc, b32_next])) hfu fun v hv hpv hfv hdv hkv ↦ ?_
  have v0 : v.data.regs.X0.toBitVec = loc m0 2104 := reg_val hv (r := .X0) (v := .ptr 0 2104) rfl
  have v1 : v.data.regs.X1.toBitVec = gluedAddr m0 i := (reg_val hv (r := .X1) (v := .reg .X21) rfl).trans u21
  have v3 : v.data.regs.X3.toNat = pt.size - g.foldStart := (congrArg UInt64.toNat (hkv .X3 rfl)).trans x3
  have v2 : v.data.regs.X2.toBitVec = off (pointAddr m0) (24 * g.foldStart) := by
    have hp16 : WordAt u.data.dmem (loc m0 16) (UInt64.ofBitVec (pointAddr m0)) := by
      rw [hdu]; exact h.data.ptr
    have ll : (fenv m0 u.data []).load 0 16 8 = (pointAddr m0) :=
      load_ofMachine (r := 0) (o := 16) rfl hp16
    rw [show v.data.regs.X2.toBitVec = _ from hv.regs .X2
      (.bin .add .W64 (.bin .mul .W64 (.reg .X8) (.lit 24)) (.load 0 16 8)) rfl]
    sym_simp
    rw [ll, show (fenv m0 u.data []).regs .X8 = _ from u8]
    rw [BitVec.add_comm, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hle : 2256 + gluedEvalStack ≤ finalLevelStack := by native_decide
  have hin : WhirIn m0 (off (pointAddr m0) (24 * g.foldStart)) (24 * (pt.size - g.foldStart)) finalLevelStack :=
    WhirIn.sub c.point_in (by omega)
  have hpre : GluedEvalPre g v.data := by
    refine ⟨c.stackOk' hfv hle, ?_, ?_, ?_, ?_⟩
    · rw [v1, hdv, hdu]; exact ga
    · rw [v1]; exact c.whirIn' hfv hle gIn
    · unfold SliceOk
      rw [v2, v3]; exact c.whirIn' hfv hle hin
    · rw [v0]; exact c.locIn hfv hle (by native_decide)
  have hpt : slice v.data v.data.regs.X2 v.data.regs.X3 = pt.extract g.foldStart pt.size := by
    have hd := NativeRustcVm.EWsAt.drop h.data.point g.foldStart
    rw [show pt.extract g.foldStart pt.size = (pt.toList.drop g.foldStart).toArray from Array.ext' (by simp)]
    exact slice_eq v2 (by rw [v3]; simp) (hdv ▸ hdu ▸ hd)
  have hpv' : PcOk (fenv m0 u.data []) (.call NativeRustcVmArm.Vm.GluedEval.entryLabel)
      (Host.addrOf (k + b34Offset)) v := by simpa only [← b33_next, ← Nat.add_assoc] using hpv
  refine c.call hfv (lo := 2104) (n := 32) hle (by native_decide) (hge g) hpv' hpre
    (fun m' hq ↦ ⟨optCall (v0 ▸ hq.2.1), hq.2.2⟩) fun m hfm hq hkm ↦ ?_
  have hval := hq.1
  rw [v0, hpt] at hval
  have hget : ∀ r ∈ finalRegs, v.data.regs.getXReg r = st.data.regs.getXReg r := by
    intro r hr
    exact (hkv r (kept_of (by native_decide) r hr)).trans (reg_of hu (kept_of (by native_decide) r hr) rfl)
  have d0 := h.data.regs hfv (hdv.trans hdu) hget
  have hs : SameOutside v.data.dmem m.dmem (fun q ↦ InRange (stackBelow v.data gluedEvalStack) gluedEvalStack q ∨
      InRange (loc m0 2104) 32 q) := by
    refine NativeRustcVm.SameOutside.mono (v0 ▸ hq.2.1) fun _ hh ↦ hh.elim ?_ .inl
    rintro ⟨r, hr, hp'⟩
    simp only [List.mem_singleton] at hr
    subst r
    exact .inr hp'
  have dm := d0.call c hfm hle (by native_decide) (by native_decide) hs hq.2.2
  refine c.fblock hp b34_in_code (by simp [b34]) run_b34 rfl rfl rfl hfm fun t ht hpt' hft hdt hkt ↦ ?_
  simp only [PcOk] at hpt'
  rw [cbz_load (load_of_wordAt hval.1)] at hpt'
  simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpt'
  have reg : ∀ r ∈ [.X22, .X24, .X25, .X26, .X29], t.data.regs.getXReg r = st.data.regs.getXReg r := by
    intro r hr
    exact (hkt r (kept_of (by native_decide) r hr)).trans ((hkm r (by revert r; native_decide)).trans
      ((hkv r (kept_of (by native_decide) r hr)).trans (reg_of hu (kept_of (by native_decide) r hr) rfl)))
  have x21 : t.data.regs.X21.toBitVec = gluedAddr m0 i :=
    (congrArg UInt64.toBitVec ((hkt .X21 rfl).trans ((hkm .X21 rfl).trans (hkv .X21 rfl)))).trans u21
  have hval' : EWAt t.data.dmem (loc m0 2112) (g.eval (pt.extract g.foldStart pt.size)) := by
    rw [hdt, ← loc_off m0 2104 8]
    exact hval.2
  refine step_end hp c hi (hpt'.trans (by rw [Nat.add_assoc, b34_next]))
    ⟨dm.regs hft hdt (fun r hr ↦ hkt r (kept_of (by native_decide) r hr)),
      (congrArg UInt64.toNat (reg .X26 (by simp))).trans h.x26, x21,
      (congrArg UInt64.toNat (reg .X24 (by simp))).trans h.x24,
      (reg .X22 (by simp)).trans h.x22, (reg .X29 (by simp)).trans h.x29,
      (reg .X25 (by simp)).trans h.x25⟩ hval' rfl next done

end
end NativeRustcVmArm.Whir.FinalLevel
