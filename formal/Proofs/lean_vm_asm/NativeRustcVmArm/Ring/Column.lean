module

public import Bridge.NativeRustcVmArm.Code.Vm.ColumnWeight.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.StackPoint.Names
public import NativeRustcVmArm.Ring.Column.Basic
public meta import NativeRustcVmArm.Ring.Column.Basic

/-! `column_weight` builds a bounded stack point and evaluates its equality weight. -/

namespace NativeRustcVmArm.Ring.Column

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.ColumnWeight

public section

variable {m0 : MachineData}

private theorem widen {m : MachineData} (hf : CFr m0 m) : OutFr m0 m :=
  ⟨hf.sp, hf.keep, hf.slots, fun p hp ↦ hf.same p fun h ↦ h.elim (fun h ↦ hp (.inl h)) id, hf.kept⟩

variable [Host] {k : Nat}

private theorem outMatch (h : ColumnWeightPre m0) {m : MachineData} (hf : OutFr m0 m)
    (hx : m.regs.getXReg .X19 = m0.regs.X0) : Match (envR m0 m) retS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le (by native_decide), rfl,
      fun h ↦ absurd h (by native_decide), trivial⟩
    (by rw [hf.sp]; simp [Sym.eval])
    ⟨by show (m.regs.getXReg .X19).toBitVec = _; rw [hx]; simp [Sym.eval, oA], trivial⟩
    trivial trivial trivial

private theorem finish (hp : Placed code k) (h : ColumnWeightPre m0) {m : MachineData}
    (hf : OutFr m0 m) (h19 : m.regs.getXReg .X19 = m0.regs.X0) {v : Option EW}
    (h8 : m.regs.getXReg .X8 = okWord v.isSome)
    (hv : ∀ x, v = some x → NativeRustcVm.EWAt m.dmem (off (oA m0) 8) x)
    (hval : v = if nOf m0 ≤ 66 then some (eqEval (zOf m0) (slice m0 m0.regs.X6 m0.regs.X7)) else none) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ ColumnWeightPost m0 st.data)
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have hwf := envR_wf h hf.kept
  refine exec_then (hb b4_in_code (by simp [b4]) hp) run_b4 hwf (outMatch h hf h19)
    fun st hm hpc ↦ .done _ ?_
  obtain ⟨hr, hsv⟩ := hf.exit hm hwf (by native_decide)
  have htag := hm.bytesAt_write (r := 1) (o := 0) (n := 8) (v := .reg .X8) rfl
    (by native_decide) (by native_decide)
  rw [wordBytes_reg, NativeRustcVm.addr_add_zero] at htag
  change NativeRustcVm.WordAt st.data.dmem (oA m0) (m.regs.getXReg .X8) at htag
  rw [h8] at htag
  have hs : SameOutside m.dmem st.data.dmem (InRange (oA m0) 8) := by
    refine NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun p ⟨w, hw, b, n, hb, h1, h2⟩ ↦ ?_
    have bounds {S : SState} (_ : Match (envR m0 m) S st.data)
        (h : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 8) := h
    obtain ⟨hr, hle⟩ := bounds hm (by native_decide) w hw
    rw [hr] at hb
    change some (oA m0, 32) = some (b, n) at hb
    cases hb
    have how : NoWrap (oA m0) 32 := h.2.2.2.1.1.2
    exact (Sym.inRange_iff (NativeRustcVm.NoWrap.mono how (by native_decide))).mpr (by omega)
  have hv' : OptEWAt st.data.dmem (oA m0) v := by
    cases v with
    | none => exact htag
    | some x =>
      refine ⟨htag, NativeRustcVm.BytesAt.of_sameOutside (hv x rfl) hs fun i hi hq ↦ ?_⟩
      have hn := h.2.2.2.1.1.2
      change NoWrap (oA m0) 32 at hn
      rw [NativeRustcVm.length_ewBytes] at hi
      rw [Sym.inRange_iff (NativeRustcVm.NoWrap.mono hn (by native_decide)),
        NativeRustcVm.addr_add_add, NativeRustcVm.toNat_add_ofNat] at hq
      all_goals unfold NoWrap at hn; omega
  refine ⟨by simpa only [PcOk, hr] using hpc, ?_, ?_, hsv⟩
  · rw [hval] at hv'
    exact hv'
  · intro p hp
    rw [hs p (fun hq ↦ hp (.inl (Nat.lt_of_lt_of_le hq (by native_decide))))]
    exact hf.same p fun hq ↦ hp (hq.elim .inr .inl)

/-- `column_weight`'s machine contract. -/
theorem columnWeight_spec (hp : Placed code k)
    (hsp : Spec (Labels.label NativeRustcVmArm.Vm.StackPoint.entryLabel) StackPointPre StackPointPost)
    (hee : Spec (Labels.label NativeRustcVmArm.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost) :
    Spec (Labels.label entryLabel) ColumnWeightPre ColumnWeightPost := by
  intro m0 h
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine stepEntry hp h hsp fun m hM hres ↦ ?_
  have hwf := envR_wf h hM.fr.kept
  have hm := matchR h hM
  refine exec_then (hb b1_in_code (by simp [b1]) hp) run_b1 hwf hm fun st hm' hpc ↦ ?_
  have hf : CFr m0 st.data := hM.fr.ofBlock hm hm' hwf rfl rfl rfl (by
    intro r hr
    simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩)
  have hd := hm'.dmem_eq hwf rfl
  have hmid : Mid m0 st.data := ⟨hf,
    (Match.reg_eq hm hm' (r := .X19) rfl rfl).trans hM.x19,
    (Match.reg_eq hm hm' (r := .X20) rfl rfl).trans hM.x20,
    (Match.reg_eq hm hm' (r := .X21) rfl rfl).trans hM.x21⟩
  have hc : (SBool.not (.cmp .eq .W64 (.reg .X0) (.lit 1))).eval (envR m0 m) =
      !(m.regs.X0.toBitVec == BitVec.ofNat 64 1) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, Env.ofMachine_regs, low_W64]
    rfl
  by_cases hn : nOf m0 ≤ 66
  · rw [ite_eq_left hn] at hres
    obtain ⟨hx0, hx1, hz⟩ := hres
    have hb2 : st.pc = Host.addrOf (k + b2Offset) := by
      have hnext : k + b1Offset + b1.length = k + b2Offset := by rw [Nat.add_assoc, b1_next]
      simpa only [PcOk, hc, hx0, show (!((1 : UInt64).toBitVec == 1#64)) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hnext] using hpc
    have hwf' := envR_wf h hf.kept
    have hm2 := matchR h hmid
    refine exec_at (hb b2_in_code (by simp [b2]) hp) run_b2 hwf' hb2 hm2 fun st2 hm2' hpc2 ↦ ?_
    have hf2 : CFr m0 st2.data := hf.ofBlock hm2 hm2' hwf' rfl rfl rfl (by
      intro r hr
      simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩)
    have hd2 : st2.data.dmem = m.dmem := (hm2'.dmem_eq hwf' rfl).trans hd
    have e0 : st2.data.regs.X0.toBitVec = off (oA m0) 8 := hm2'.regs .X0 (.ptr 1 8) rfl
    have e1 : st2.data.regs.X1.toBitVec = fb m0 :=
      (hm2'.regs .X1 (.ptr 0 0) rfl).trans (NativeRustcVm.addr_add_zero _)
    have e2 : st2.data.regs.X2.toNat = nOf m0 :=
      (congrArg UInt64.toNat (reg_of hm2' (r := .X2) (v := .reg .X1) rfl rfl)).trans
      ((congrArg UInt64.toNat (Match.reg_eq hm hm' (r := .X1) rfl rfl)).trans hx1)
    have e3 : st2.data.regs.X3 = m0.regs.X6 :=
      reg_of hm2' (r := .X3) (v := .reg .X21) rfl (by simp [Sym.eval, hmid.x21])
    have e4 : st2.data.regs.X4 = m0.regs.X7 :=
      reg_of hm2' (r := .X4) (v := .reg .X20) rfl (by simp [Sym.eval, hmid.x20])
    have hlen : 24 * nOf m0 ≤ 1632 := by omega
    have hx := h.2.2.1
    have ho := h.2.2.2.1
    have hle : 1632 + eqEvalStack ≤ columnWeightStack := le_rfl
    have hrd : Mapped st2.data.dmem (oA m0) 32 := fun i hi ↦ hf2.kept _ (ho.1.1 i hi)
    have hout : Apart (oA m0) 32 (stackBelow st2.data eqEvalStack) eqEvalStack :=
      hf2.apart (hN h) ho.2 hle
    have how : NoWrap (oA m0) 32 := ho.1.2
    have hsub : (off (oA m0) 8).toNat = (oA m0).toNat + 8 :=
      NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at how; omega)
    have hpre : EqEvalPre st2.data := by
      simp only [EqEvalPre, SliceOk, Readable, OffStack, e0, e1, e2, e3, e4]
      refine ⟨hf2.stackOk h.1 (by native_decide) hle, ⟨⟨fun i hi ↦ hf2.kept _
        (frame_mapped h.1 frame_le i (by omega)), NativeRustcVm.NoWrap.mono (fbw h) hlen⟩, ?_⟩,
        ⟨⟨fun i hi ↦ hf2.kept _ (hx.1.1 i hi), hx.1.2⟩, hf2.apart (hN h) hx.2 hle⟩,
        ⟨NativeRustcVm.Mapped.sub hrd (by native_decide), NativeRustcVm.NoWrap.sub how (by native_decide)⟩,
        NativeRustcVm.Apart.mono hout (by rw [hsub]; omega) (by rw [hsub]) le_rfl le_rfl⟩
      have ha := apart_callee h hf2 (o := 0) (n := 24 * nOf m0) (by omega) hle
      rwa [NativeRustcVm.addr_add_zero] at ha
    have h3 : k + b2Offset + b2.length = k + b3Offset := by rw [Nat.add_assoc, b2_next]
    refine (widen hf2).leafAt (hN h) hle keep_cs slots_le
      (fun p hp ↦ NativeRustcVm.Apart.not_inRange (out_frame h) how (fbw h) hp)
      hee (by simpa only [PcOk, h3] using hpc2) hpre (fun _ q ↦ ⟨?_, q.2.2⟩) fun m3 hf3 q hcs ↦ ?_
    · refine NativeRustcVm.SameOutside.mono q.2.1 fun p hp ↦ hp.elim (fun hp ↦ .inr ?_) .inl
      rw [e0, Sym.inRange_iff (NativeRustcVm.NoWrap.sub how (by native_decide)), hsub] at hp
      exact (Sym.inRange_iff how).mpr (by omega)
    · have hzs : slice st2.data st2.data.regs.X1 st2.data.regs.X2 = zOf m0 := by
        unfold slice
        rw [e1, e2, hd2, ← zOf_size, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hz]
      have hxs : slice st2.data st2.data.regs.X3 st2.data.regs.X4 = slice m0 m0.regs.X6 m0.regs.X7 := by
        unfold slice
        rw [e3, e4, NativeRustcVm.ewsOf_congr fun j hj ↦ same_of h hf2 hx.2 hx.1.2 hj]
      have hval := q.1
      rw [e0, hzs, hxs] at hval
      have h19 := (hcs .X19 rfl).trans ((Match.reg_eq hm2 hm2' (r := .X19) rfl rfl).trans hmid.x19)
      have hwf3 := envR_wf h hf3.kept
      have hm3 := outMatch h hf3 h19
      refine exec_then (hb b3_in_code (by simp [b3]) hp) run_b3 hwf3 hm3 fun st4 hm4 hpc4 ↦ ?_
      have hf4 : OutFr m0 st4.data := hf3.ofBlock hm3 hm4 hwf3 rfl rfl rfl (by
        intro r hr
        simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩)
      have hd4 := hm4.dmem_eq hwf3 rfl
      have h4 : k + b3Offset + b3.length = k + b4Offset := by rw [Nat.add_assoc, b3_next]
      change Eventually (step1 Host.exe) _ ⟨st4.data, st4.pc⟩
      rw [show st4.pc = Host.addrOf (k + b4Offset) from by simpa only [PcOk, h4] using hpc4]
      exact finish hp h hf4 ((Match.reg_eq hm3 hm4 (r := .X19) rfl rfl).trans h19)
        (v := some _) (reg_of hm4 (v := .lit 1) rfl rfl) (by intro x hx; cases hx; rwa [hd4])
        (by rw [ite_eq_left hn])
  · rw [ite_eq_right hn] at hres
    have h4 : st.pc = Host.addrOf (k + b4Offset) := by
      have hj := hp.label (j := b4Offset) label_2_at
      simpa only [PcOk, hc, hres, show (!((0 : UInt64).toBitVec == 1#64)) = true from rfl,
        ↓reduceIte, hj] using hpc
    change Eventually (step1 Host.exe) _ ⟨st.data, st.pc⟩
    rw [h4]
    exact finish hp h (widen hf) hmid.x19 (v := none) (reg_of hm' (v := .lit 0) rfl rfl)
      (by intro _ hx; cases hx) (by rw [ite_eq_right hn])

end

end NativeRustcVmArm.Ring.Column
