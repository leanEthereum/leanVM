module

public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SubspaceTable.Names
public import NativeRustcVmArm.Whir.InducedWeight.Outer

/-! Build the bounded subspace table and copy its pairs out of the scratch buffer before
that buffer is reused for each query's `What`s. -/

namespace NativeRustcVmArm.Whir.InducedWeight

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.InducedWeight NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm.Transcript (off)

public section

structure AtB3 (m st : MachineData) : Prop where
  fr : Fr m st
  out : W m st 8 m.regs.X0
  pp : W m st 24 m.regs.X5
  lp : W m st 56 m.regs.X4
  pn : W m st 64 m.regs.X6
  items : PairsAt st.dmem (a m 80) (table m).toList
  size : (table m).size ≤ 31
  tn : st.regs.X22 = (table m).size.toUInt64
  tp : st.regs.X25.toBitVec = a m 80
  qp : st.regs.X23 = m.regs.X2
  qn : st.regs.X24 = m.regs.X3

private theorem pair_bytes {ps : List (UInt64 × UInt64)} :
    ((pairWords ps).flatMap NativeRustcVm.wordBytes).length = 16 * ps.length := by
  rw [NativeRustcVm.length_wordsBytes]; simp [pairWords]; omega

private theorem copy_pairs {m st st' : MachineData} (h : PairsAt st.dmem (a m 592) (table m).toList)
    (hle : (table m).size ≤ 31) (hc : NativeRustcVm.BytesAt st'.dmem (a m 80) (bytesOf st.dmem (a m 592) 496)) :
    PairsAt st'.dmem (a m 80) (table m).toList := by
  have hw := KeccakGkr.bytes_copy (o := 0) (by rw [NativeRustcVm.addr_add_zero]; exact h)
    hc (by rw [pair_bytes]; change 0 + 16 * (table m).size ≤ 496; omega)
  rwa [NativeRustcVm.addr_add_zero] at hw

variable [Host] {k : Nat}

/-- The prologue obtains the specialized table at the entry's bounded message dimension. -/
theorem entry_a (hp : Placed code k)
    (htab : Spec (label NativeRustcVmArm.Vm.SubspaceTable.entryLabel) SubspaceTablePre SubspaceTablePost)
    (hmemcpy : Spec (label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {m : MachineData} (hpre : InducedWeightPre m) {R : MachineState → Prop}
    (cont : ∀ s, s.pc = Host.addrOf (k + b3Offset) → AtB3 m s.data → Eventually (step1 Host.exe) R s) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  have hS := hpre.1
  have hN := stk.2.1
  obtain ⟨hmap, hn, -⟩ := frame_ok hS stk.1
  let e := Env.ofMachine m [(fb m, 1296)]
  have wf : e.WF := wf_one hmap hn
  have mt : Match e entryS m := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hS stk.1 rfl, trivial⟩ (by simp [Sym.eval]) trivial trivial trivial trivial
  refine exec_then (inf hp b0_in_code (by simp [b0])) run_b0 wf mt fun s0 mat0 pc0 ↦ ?_
  have hb0 := after_eq run_b0 ▸ b0_frame
  have hf0 : Fr m s0.data := Frame.of_entry hS stk.1 wf mat0 rfl hb0.1 hb0.2.2 hb0.2.1
  have w24 : W m s0.data 24 m.regs.X5 := Match.wordAt_write mat0 (r := 0) rfl (o := 24) (by native_decide) (v := .reg .X5) (by native_decide)
  have w56 : W m s0.data 56 m.regs.X4 := Match.wordAt_write mat0 (r := 0) rfl (o := 56) (by native_decide) (v := .reg .X4) (by native_decide)
  have w64 : W m s0.data 64 m.regs.X6 := Match.wordAt_write mat0 (r := 0) rfl (o := 64) (by native_decide) (v := .reg .X6) (by native_decide)
  have hx0 : s0.data.regs.X0.toBitVec = a m 576 := by refine (mat0.regs .X0 _ rfl).trans ?_; sym_simp; rfl
  have hx1 : s0.data.regs.X1 = m.regs.X1 := UInt64.toBitVec_inj.mp (mat0.regs .X1 _ rfl)
  have hx19 : s0.data.regs.X19.toBitVec = a m 576 := by refine (mat0.regs .X19 _ rfl).trans ?_; sym_simp; rfl
  have hx20 : s0.data.regs.X20 = m.regs.X0 := UInt64.toBitVec_inj.mp (mat0.regs .X20 _ rfl)
  have hx23 : s0.data.regs.X23 = m.regs.X2 := UInt64.toBitVec_inj.mp (mat0.regs .X23 _ rfl)
  have hx24 : s0.data.regs.X24 = m.regs.X3 := UInt64.toBitVec_inj.mp (mat0.regs .X24 _ rfl)
  have pre0 : SubspaceTablePre s0.data := by
    refine ⟨hf0.stackOk hS rfl hN, ?_, ?_⟩
    · rw [hx0]; exact frameIn hS hf0 (o := 576) (by native_decide) hN
    · rw [hx1]; exact hpre.2.1
  refine call_then pc0 htab pre0 fun s1 pc1 ⟨hv, hc, hs⟩ ↦ ?_
  rw [hx0, hx1] at hv
  rw [hx0] at hc
  have hf1 := call_out hS hf0 hN (o := 576) (n := 512) (by native_decide) hc hs
  have hk01 : Keep m s0.data s1.data 24 72 := call_keep hS hf0 hN (o := 576) (n := 512) (by native_decide) (by native_decide) (by native_decide) hc
  obtain ⟨w576, hlen, w584, hpair⟩ := hv
  have hsize : (table m).size ≤ 31 := hlen
  have w584 : W m s1.data 584 (table m).size.toUInt64 := by
    simp only [a, off, addr_add] at w584
    exact w584
  have hpair : PairsAt s1.data.dmem (a m 592) (table m).toList := by
    simp only [a, off, addr_add] at hpair
    exact hpair
  obtain ⟨wf1, mt1⟩ := frame_env hS hf1
  let e1 := Env.ofMachine s1.data [(fb m, 1296)]
  have htag := loadW (env := e1) rfl rfl w576
  refine exec_at (inf hp b1_in_code (by simp [b1])) run_b1 wf1 pc1 mt1 fun s2 mat2 pc2 ↦ ?_
  have hb1 := after_eq run_b1 ▸ b1_keeps
  have hf2 := hf1.of_regs mt1 mat2 wf1 rfl hb1.1 hb1.2
  have hd2 : s2.data.dmem = s1.data.dmem := mat2.dmem_eq wf1 hb1.2
  have hx19' : s2.data.regs.X19.toBitVec = a m 576 :=
    (mat2.regs .X19 _ rfl).trans ((congrArg UInt64.toBitVec (hs.1 .X19 rfl)).trans hx19)
  have hx20' : s2.data.regs.X20 = m.regs.X0 :=
    (UInt64.toBitVec_inj.mp (mat2.regs .X20 _ rfl)).trans ((hs.1 .X20 rfl).trans hx20)
  have hx23' : s2.data.regs.X23 = m.regs.X2 :=
    (UInt64.toBitVec_inj.mp (mat2.regs .X23 _ rfl)).trans ((hs.1 .X23 rfl).trans hx23)
  have hx24' : s2.data.regs.X24 = m.regs.X3 :=
    (UInt64.toBitVec_inj.mp (mat2.regs .X24 _ rfl)).trans ((hs.1 .X24 rfl).trans hx24)
  simp only [PcOk] at pc2
  sym_simp at pc2
  rw [htag] at pc2
  have pc2' : s2.pc = Host.addrOf (k + b2Offset) := by
    simpa only [show ((1 : UInt64).toBitVec == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Nat.add_assoc, b1_next] using pc2
  let e2 := Env.ofMachine s2.data [(fb m, 1296)]
  have wf2 : e2.WF := wf_one (fun i hi ↦ hf2.kept _ (hmap i hi)) hn
  have mt2 : Match e2 copyS s2.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hS stk.1 rfl, trivial⟩
    (by rw [hf2.sp]; simp [Sym.eval]) ⟨hx19', trivial⟩ trivial trivial trivial
  have htl := loadW (env := e2) rfl rfl ((dmem_keep hd2).word (lo := 584) (hi := 592) (by native_decide) (by native_decide) w584)
  refine exec_at (inf hp b2_in_code (by simp [b2])) run_b2 wf2 pc2' mt2 fun s3 mat3 pc3 ↦ ?_
  have hb2 := after_eq run_b2 ▸ b2_keeps
  have hf3 := block_fr hS hf2 mt2 mat3 wf2 rfl hb2.1 (o := 0) region0 (by native_decide) (by native_decide)
    (fun w hw ↦ ⟨(hb2.2 w hw).1, (hb2.2 w hw).2.2⟩)
  have hk23 := block_keep wf2 mat3 rfl hS (o := 0) (lo := 16) (hi := 1296) region0 (by native_decide) (by native_decide)
    (fun w hw ↦ ⟨(hb2.2 w hw).1, .inr (by have := (hb2.2 w hw).2.2; omega)⟩)
  have h0 : s3.data.regs.X0.toBitVec = a m 80 := by refine (mat3.regs .X0 _ rfl).trans ?_; sym_simp; rfl
  have h1 : s3.data.regs.X1.toBitVec = a m 592 := by refine (mat3.regs .X1 _ rfl).trans ?_; sym_simp; rfl
  have h2 : s3.data.regs.X2.toNat = 496 := by
    rw [← UInt64.toNat_toBitVec, show s3.data.regs.X2.toBitVec = 496#64 from mat3.regs .X2 _ rfl]; rfl
  have h22 : s3.data.regs.X22 = (table m).size.toUInt64 := UInt64.toBitVec_inj.mp ((mat3.regs .X22 _ rfl).trans htl)
  have h25 : s3.data.regs.X25.toBitVec = a m 80 := by refine (mat3.regs .X25 _ rfl).trans ?_; sym_simp; rfl
  have w8 : W m s3.data 8 m.regs.X0 := by
    have hw := Match.wordAt_write mat3 (r := 0) rfl (o := 8) (by native_decide) (v := .reg .X20) (by native_decide)
    change W m s3.data 8 s2.data.regs.X20 at hw
    rwa [hx20'] at hw
  have pre3 : MemcpyPre s3.data := by
    unfold MemcpyPre
    rw [h0, h1, h2]
    have p0 := hf3.readable (inside (o := 80) (n := 496) (by native_decide) hS)
    have p1 := hf3.readable (inside (o := 592) (n := 496) (by native_decide) hS)
    exact ⟨p0.1, p1.1, p0.2, p1.2, NativeRustcVm.apart_of_le hn (by native_decide) (by native_decide) (Or.inl (by native_decide))⟩
  refine call_then pc3 hmemcpy pre3 fun s4 pc4 ⟨_, hcopy, hc4, hs4⟩ ↦ ?_
  rw [h0, h1, h2] at hcopy
  rw [h0, h2] at hc4
  have hf4 := hf3.change hc4
    (fun _ hw ↦ .inr (inRange_frame_sub hS stk.1 (o := 80) (n := 496) (by native_decide) hw))
    (fun q hq i hi ↦ not_inRange_slot hS stk.1 (o := 80) (n := 496) (by native_decide) (slots_hi q hq) hi
      (Or.inl (Nat.le_trans (by native_decide) (slots_lo q hq))))
    (fun r hr _ ↦ hs4.1 r hr) hs4.2.1 hs4.2.2
  have hk34 : Keep m s3.data s4.data 8 80 := by
    intro i _ hi
    refine hc4 _ ?_
    have hfnw : NativeRustcVm.NoWrap (fb m) 1296 := hn
    exact NativeRustcVm.not_inRange_sub hfnw (o := 80) (m := 496) (by native_decide) (by omega) (Or.inl hi)
  have hk04 : Keep m s0.data s4.data 24 72 := by
    intro i lo hi
    rw [hk34 i (by omega) (by omega), hk23 i (by omega) (by omega), hd2, hk01 i lo hi]
  have hpair3 := hk23.pairs (o := 592) (by native_decide) (by change 592 + 16 * (table m).size ≤ 1296; omega)
    ((dmem_keep hd2).pairs (lo := 592) (hi := 1088) (by native_decide) (by change 592 + 16 * (table m).size ≤ 1088; omega) hpair)
  exact cont s4 pc4 ⟨hf4, hk34.word (by native_decide) (by native_decide) w8,
    hk04.word (by native_decide) (by native_decide) w24, hk04.word (by native_decide) (by native_decide) w56, hk04.word (by native_decide) (by native_decide) w64,
    copy_pairs hpair3 hsize hcopy, hsize, (hs4.1 .X22 rfl).trans h22,
    (congrArg UInt64.toBitVec (hs4.1 .X25 rfl)).trans h25,
    (hs4.1 .X23 rfl).trans ((UInt64.toBitVec_inj.mp (mat3.regs .X23 _ rfl)).trans hx23'),
    (hs4.1 .X24 rfl).trans ((UInt64.toBitVec_inj.mp (mat3.regs .X24 _ rfl)).trans hx24')⟩

end
end NativeRustcVmArm.Whir.InducedWeight
