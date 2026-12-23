module

public import NativeRustcVmArm.Whir.InducedWeight.Entry

/-! Initialize the sum and power, and return the final cubic weight. -/

namespace NativeRustcVmArm.Whir.InducedWeight

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.InducedWeight NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm.Transcript (off)

public section

variable [Host] {k : Nat}

/-- Write `Some` of the weighted sum and restore the caller's frame. -/
theorem finish (hp : Placed code k) {m : MachineData} (hpre : InducedWeightPre m)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b17Offset)) (h : Done m s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m ∧ InducedWeightPost m s'.data) s := by
  have hS := hpre.1
  have hout := hpre.2.2.2.2.2
  let out := m.regs.X0.toBitVec
  let e := Env.ofMachine s.data [(fb m, 1296), (out, 32)]
  obtain ⟨hm, hn, -⟩ := frame_ok hS stk.1
  have wf : e.WF := Env.wf_of ⟨⟨fun i hi ↦ h.fr.kept _ (hm i hi), hn⟩, h.fr.readable hout.1, trivial⟩
    (List.pairwise_pair.mpr (apart_frame hout.2 stk.1 hS.2.1).symm)
  have mt : Match e outS s.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hS stk.1 rfl, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
    (by rw [h.fr.sp]; simp [Sym.eval]) trivial trivial trivial
    ⟨by
      change e.load 0 8 8 = out + 0#64
      rw [BitVec.add_zero]; exact loadW (env := e) rfl rfl h.out, trivial⟩
  refine exec_at (inf hp b17_in_code (by simp [b17])) run_b17 wf hpc mt fun s1 mat1 pc1 ↦ ?_
  have pc18 : s1.pc = Host.addrOf (k + b18Offset) := by simpa only [PcOk, Nat.add_assoc, b17_next] using pc1
  refine exec_at (inf hp b18_in_code (by simp [b18])) (exec_after run_b17 run_b18) wf pc18 mat1 fun s2 mat2 pc2 ↦ ?_
  have hb18 := after_eq (exec_after run_b17 run_b18) ▸ b18_restores
  obtain ⟨hs, hret⟩ := h.fr.ret mat2 wf (by simp [slots]) hb18.1
  have ho : e.regions[1]? = some (out, 32) := rfl
  refine Eventually.done _ ⟨pc2.trans (by simp only [retOf, hret]), ⟨?_, ?_⟩, ?_, hs⟩
  · have hh := Match.wordAt_write mat2 ho (o := 0) (by native_decide) (v := .lit 1) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at hh
    exact hh
  · have hh := KeccakGkr.Match.ewAt_write mat2 (r := 1) (o := 8) ho (by native_decide)
      (v0 := .reg .X21) (v1 := .reg .X19) (v2 := .reg .X29) (by native_decide) (by native_decide) (by native_decide)
    have he : inducedWeight m.regs.X1.toNat (queries m) (lambda m) (point m) = (tot m (count m)).1 := by
      rw [inducedWeight_eq, queries_size]; rfl
    show NativeRustcVm.EWAt s2.data.dmem (out + 8#64)
      (inducedWeight m.regs.X1.toNat (queries m) (lambda m) (point m))
    rw [he, ← h.sum]
    exact hh
  · intro p hnc
    rw [mat2.get?_mem0 wf fun hw ↦ hnc (.inl ⟨⟨out, 32⟩, List.mem_singleton_self _,
      Written.inRange ho hout.1.2 hb18.2 hw⟩)]
    exact h.fr.same p (fun hw ↦ hnc (.inr (hw.resolve_left (by simp [NativeRustcVm.InAny]))))

omit [Host] in
private theorem shl3 (x : BitVec 64) : x <<< 3 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- A nonempty query slice enters the outer loop with sum zero and power one. -/
theorem start (hp : Placed code k) {m : MachineData} (hpre : InducedWeightPre m)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b3Offset)) (h : AtB3 m s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b17Offset) ∧ Done m s'.data) ∨
      (s'.pc = Host.addrOf (k + b7Offset) ∧ Outer m s'.data 0)) s := by
  have hS := hpre.1
  obtain ⟨wf, mt⟩ := frame_env hS h.fr
  refine exec_at (inf hp b3_in_code (by simp [b3])) run_b3 wf hpc mt fun s1 mat1 pc1 ↦ ?_
  have hb3 := after_eq run_b3 ▸ b3_keeps
  have hf1 := block_fr hS h.fr mt mat1 wf rfl hb3.1 (o := 0) region0 (by native_decide) (by native_decide)
    (fun w hw ↦ ⟨(hb3.2 w hw).1, (hb3.2 w hw).2.2.2⟩)
  have hk01 := block_keep wf mat1 rfl hS (o := 0) (lo := 8) (hi := 72) region0 (by native_decide) (by native_decide)
    (fun w hw ↦ ⟨(hb3.2 w hw).1, .inl (by have := (hb3.2 w hw).2.1; omega)⟩)
  have hk01' := block_keep wf mat1 rfl hS (o := 0) (lo := 80) (hi := 576) region0 (by native_decide) (by native_decide)
    (fun w hw ↦ by
      obtain ⟨hr, _, h, _⟩ := hb3.2 w hw
      exact ⟨hr, h.elim (fun hr ↦ Or.inr (by omega)) (fun hr ↦ Or.inl (by omega))⟩)
  have hpow : C m s1.data 1088 (tot m 0).2 := by
    have hw := KeccakGkr.Match.ewAt_write mat1 (r := 0) (o := 1088) rfl (by native_decide)
      (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) (by native_decide) (by native_decide) (by native_decide)
    unfold tot; rw [indTot_zero]; exact hw
  simp only [PcOk] at pc1
  sym_simp at pc1
  rw [show (Env.ofMachine s.data [(fb m, 1296)]).regs .X24 = m.regs.X3.toBitVec from congrArg UInt64.toBitVec h.qn,
    toBitVec_beq_zero] at pc1
  by_cases hz : m.regs.X3 = 0
  · have pc16 : s1.pc = Host.addrOf (k + b16Offset) := by
      simpa only [hz, decide_true, ↓reduceIte, hp.label (j := b16Offset) label_7_at] using pc1
    refine exec_at (inf hp b16_in_code (by simp [b16])) run_b16 (Env.wf_nil _) pc16 (match_nil _) fun s2 mat2 pc2 ↦ ?_
    have hb16 := after_eq run_b16 ▸ b16_keeps
    have hf2 := hf1.of_regs (match_nil _) mat2 (Env.wf_nil _) rfl hb16.1 hb16.2
    have hd2 : s2.data.dmem = s1.data.dmem := mat2.dmem_eq (Env.wf_nil _) hb16.2
    have hc : count m = 0 := by unfold count; rw [hz]; rfl
    refine Eventually.done _ (.inl ⟨by simpa only [PcOk, Nat.add_assoc, b16_next] using pc2, hf2,
      (dmem_keep hd2).word (lo := 8) (hi := 16) (by native_decide) (by native_decide) (hk01.word (by native_decide) (by native_decide) h.out), ?_⟩)
    rw [hc, tot, indTot_zero]
    unfold sumReg
    rw [show s2.data.regs.X21 = 0 from UInt64.toBitVec_inj.mp (mat2.regs .X21 _ rfl),
      show s2.data.regs.X19 = 0 from UInt64.toBitVec_inj.mp (mat2.regs .X19 _ rfl),
      show s2.data.regs.X29 = 0 from UInt64.toBitVec_inj.mp (mat2.regs .X29 _ rfl)]
    rfl
  · have pc4 : s1.pc = Host.addrOf (k + b4Offset) := by
      simpa only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b3_next] using pc1
    have hc : 0 < count m := by
      by_contra hn
      exact hz (UInt64.toNat_inj.mp (show m.regs.X3.toNat = (0 : UInt64).toNat by
        change count m = 0; omega))
    obtain ⟨wf1, mt1⟩ := frame_env hS hf1
    have hx22 : s1.data.regs.X22 = (table m).size.toUInt64 :=
      (UInt64.toBitVec_inj.mp (mat1.regs .X22 _ rfl)).trans h.tn
    have hx25 : s1.data.regs.X25.toBitVec = a m 80 := (mat1.regs .X25 _ rfl).trans h.tp
    have hx23 : s1.data.regs.X23 = m.regs.X2 := (UInt64.toBitVec_inj.mp (mat1.regs .X23 _ rfl)).trans h.qp
    have hx24 : s1.data.regs.X24 = m.regs.X3 := (UInt64.toBitVec_inj.mp (mat1.regs .X24 _ rfl)).trans h.qn
    have ht : s1.data.regs.X22.toBitVec.ult 32#64 = true := by
      rw [hx22, toBitVec_ult_ofNat (n := 32) (by native_decide), natCast_toUInt64_toNat (by have := h.size; omega)]
      exact decide_eq_true (by have := h.size; omega)
    refine exec_at (inf hp b4_in_code (by simp [b4])) run_b4 wf1 pc4 mt1 fun s2 mat2 pc2 ↦ ?_
    have hb4 := after_eq run_b4 ▸ b4_keeps
    have hf2 := block_fr hS hf1 mt1 mat2 wf1 rfl hb4.1 (o := 0) region0 (by native_decide) (by native_decide)
      (fun w hw ↦ ⟨(hb4.2 w hw).1, (hb4.2 w hw).2.2.2⟩)
    have hk12 := block_keep wf1 mat2 rfl hS (o := 0) (lo := 56) (hi := 1296) region0 (by native_decide) (by native_decide)
      (fun w hw ↦ ⟨(hb4.2 w hw).1, .inr (by have := (hb4.2 w hw).2.2.2; omega)⟩)
    have hkOut := block_keep wf1 mat2 rfl hS (o := 0) (lo := 8) (hi := 16) region0 (by native_decide) (by native_decide)
      (fun w hw ↦ ⟨(hb4.2 w hw).1, .inl (by have := (hb4.2 w hw).2.1; omega)⟩)
    have hkPt := block_keep wf1 mat2 rfl hS (o := 0) (lo := 24) (hi := 32) region0 (by native_decide) (by native_decide)
      (fun w hw ↦ ⟨(hb4.2 w hw).1, (hb4.2 w hw).2.2.1.elim (fun h ↦ .inr (by omega)) (fun h ↦ .inl (by omega))⟩)
    have w16 : W m s2.data 16 (UInt64.ofBitVec (a m 584)) := by
      have hw := Match.wordAt_write mat2 (r := 0) rfl (o := 16) (by native_decide) (v := .ptr 0 584) (by native_decide)
      sym_simp at hw; exact hw
    have w32 : W m s2.data 32 (table m).size.toUInt64 := by
      have hw := Match.wordAt_write mat2 (r := 0) rfl (o := 32) (by native_decide)
        (v := .ite (.cmp .ult .W64 (.reg .X22) (.lit 32)) (.reg .X22) (.lit 0)) (by native_decide)
      sym_simp at hw
      change NativeRustcVm.WordAt s2.data.dmem (a m 32)
        (UInt64.ofBitVec (if s1.data.regs.X22.toBitVec.ult 32#64 = true then s1.data.regs.X22.toBitVec else 0#64)) at hw
      rw [ht, ite_eq_left rfl, UInt64.ofBitVec_toBitVec, hx22] at hw
      exact hw
    have w40 : W m s2.data 40 (UInt64.ofBitVec (a m 80)) := by
      have hw := Match.wordAt_write mat2 (r := 0) rfl (o := 40) (by native_decide)
        (v := .ite (.cmp .ult .W64 (.reg .X22) (.lit 32)) (.reg .X25) (.lit 8)) (by native_decide)
      sym_simp at hw
      change NativeRustcVm.WordAt s2.data.dmem (a m 40)
        (UInt64.ofBitVec (if s1.data.regs.X22.toBitVec.ult 32#64 = true then s1.data.regs.X25.toBitVec else 8#64)) at hw
      simp only [ht, ↓reduceIte, hx25] at hw
      exact hw
    have w48 : W m s2.data 48 (UInt64.ofBitVec (qa m (count m))) := by
      have hw := Match.wordAt_write mat2 (r := 0) rfl (o := 48) (by native_decide)
        (v := .bin .add .W64 (.reg .X23) (.un (.shift .LSL 3) .W64 (.reg .X24))) (by native_decide)
      sym_simp at hw
      change NativeRustcVm.WordAt s2.data.dmem (a m 48)
        (UInt64.ofBitVec (s1.data.regs.X23.toBitVec + (s1.data.regs.X24.toBitVec <<< 3))) at hw
      rw [hx23, hx24, shl3, UInt64.toNat_toBitVec] at hw
      exact hw
    have hf : Fixed m s2.data :=
      ⟨hkOut.word (by native_decide) (by native_decide) (hk01.word (by native_decide) (by native_decide) h.out), w16,
        hkPt.word (by native_decide) (by native_decide) (hk01.word (by native_decide) (by native_decide) h.pp), w32, w40, w48,
        hk12.word (by native_decide) (by native_decide) (hk01.word (by native_decide) (by native_decide) h.lp),
        hk12.word (by native_decide) (by native_decide) (hk01.word (by native_decide) (by native_decide) h.pn), h.size,
        hk12.pairs (by native_decide) (by change 80 + 16 * (table m).size ≤ 1296; have := h.size; omega)
          (hk01'.pairs (by native_decide) (by change 80 + 16 * (table m).size ≤ 576; have := h.size; omega) h.items)⟩
    refine Eventually.done _ (.inr ⟨pc2.trans (hp.label (j := b7Offset) label_4_at), hf2, hf, hc, ?_, ?_,
      hk12.ew (by native_decide) (by native_decide) hpow⟩)
    · exact (mat2.regs .X23 _ rfl).trans ((congrArg UInt64.toBitVec hx23).trans (BitVec.add_zero _).symm)
    · unfold sumReg tot
      rw [indTot_zero, show s2.data.regs.X21 = 0 from UInt64.toBitVec_inj.mp (mat2.regs .X21 _ rfl),
        show s2.data.regs.X19 = 0 from UInt64.toBitVec_inj.mp (mat2.regs .X19 _ rfl),
        show s2.data.regs.X29 = 0 from UInt64.toBitVec_inj.mp (mat2.regs .X29 _ rfl)]
      rfl

end
end NativeRustcVmArm.Whir.InducedWeight
