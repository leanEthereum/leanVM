module

public import NativeRustcVmX64.Arrays.IndexMleFrom.Loop

/-! `index_mle_from` writes its cubic accumulator through RDI and repeatedly squares the
independent generator slot at RSI. The point at RDX is read-only. -/

namespace NativeRustcVmX64.Arrays.IndexMleFrom

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.IndexMleFrom
open NativeVm.Model
open NativeRustcVm.Transcript (off off_zero)
open NativeRustcVm (EWAt)

public section

variable [Host] {k : Nat} {m : MachineData}

abbrev Post (m : MachineData) (s : MachineState) :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ IndexMleFromPost m s.data

private theorem finish (hp : Placed code k) (g : Geo m) {st : MachineState} (h : Done m k st) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hpc, fr, ha⟩ := h
  have hwf := g.wf fr.frame.kept (rs := []) (ret := 0) (by simp) (by simp) (by simp)
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 hwf nofun hpc (matchMid fr)
    fun st1 mm1 hp1 ↦ ?_
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit_b7 hwf nofun
    (hp1.trans (by rw [Nat.add_assoc, b6_next])) mm1 fun st2 mm2 hp2 ↦ .done _ ?_
  obtain ⟨hepi, hmem⟩ := ok_ret
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue fr.frame hwf mm2 hepi
  have hd : st2.data.dmem = st.data.dmem := mm2.dmem_eq hwf hmem
  simp only [PcOk] at hp2
  refine ⟨hp2.trans (fr.frame.load_ret g.stack frame_le), hrsp, ?_, ?_, hsv⟩
  · rw [hd]; exact model_eq.symm ▸ ha
  · rw [hd]
    exact fr.same.mono fun _ hq ↦ hq.elim (fun hq ↦ .inr (.inr hq)) (fun hq ↦ hq.elim .inl (fun hq ↦ .inr (.inl hq)))

private theorem oneAt {d : MachineData} {S : SState}
    (hm : Match (frameEnv m m F [(out m, 24)] (fun _ ↦ 0) 0) S d)
    (h : words S 1 [(0, .lit 1), (8, .lit 0), (16, .lit 0)]) : EWAt d.dmem (out m) 1 := by
  have he := NativeRustcVmX64.Arrays.ewAt_of_writes hm (r := 1) (o := 0) rfl (by native_decide)
    (h (0, .lit 1) (by simp)) (h (8, .lit 0) (by simp)) (h (16, .lit 0) (by simp))
  change EWAt d.dmem (off (out m) 0) 1 at he
  rwa [off_zero] at he

private theorem emptyReturn (hp : Placed code k) (g : Geo m) {st : MachineState}
    (hwf : (frameEnv m m F [(out m, 24)] (fun _ ↦ 0) 0).WF)
    (hm : Match (frameEnv m m F [(out m, 24)] (fun _ ↦ 0) 0) (after b0 entryS) st.data)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hlen : len m = 0) :
    Eventually (step1 Host.exe) (Post m) st := by
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit_empty hwf nofun hpc hm fun st' mm hc ↦ .done _ ?_
  obtain ⟨hsp, hmem, hregs⟩ := ok_empty
  have hrsp : rspOf st'.data = rspOf m + 8#64 := by
    rw [show rspOf st'.data = _ from mm.regs _ _ hsp]
    change off (fb m) (F + 8) = _
    exact frame_add F 8
  have hret := (Frame.entry (m0 := m) (F := F)).load_ret (rest := [(out m, 24)])
    (vars := fun _ ↦ 0) (ret := 0) g.stack frame_le
  have hw : words (after b7 (after b0 entryS)) 1 [(0, .lit 1), (8, .lit 0), (16, .lit 0)] := by
    unfold words; rw [hmem]; exact ok_one
  refine ⟨hc.trans hret, hrsp, ?_, ?_, ?_⟩
  · rw [model_eq, hlen]; exact oneAt mm hw
  · intro p hp'
    exact mm.get?_mem0 hwf fun hW ↦ hp' (.inl ((g.writtenPair hwf (fun w hw' ↦ .inr (ok_b0 w (by rwa [← hmem]))) hW).resolve_left
      (fun hq ↦ hp' (.inr (.inr (g.frame_in hq))))))
  · exact ⟨fun r hr ↦ mm.regs _ _ (keepsOthers_spec hregs hr (by simp)), mm.kept hwf⟩

private theorem count_init (g : Geo m) :
    countBytes.eval (frameEnv m m F [(out m, 24)] (fun _ ↦ 0) 0) = BitVec.ofNat 64 (24 * len m) := by
  have hlen : 24 * len m < 2 ^ 64 := NativeRustcVmX64.Arrays.lt_of_offStack g.pts.1.2 g.pts.2
  apply BitVec.eq_of_toNat_eq
  simp only [countBytes, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change ((len m * 8 % 2 ^ 64) + ((len m * 8 % 2 ^ 64) * 2 % 2 ^ 64)) % 2 ^ 64 = 24 * len m % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : len m * 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : len m * 8 * 2 < 2 ^ 64)]
  congr 1
  omega

/-- The placed x64 `index_mle_from` meets the precise two-output contract. -/
theorem indexMleFrom_spec (hp : Placed code k) (hmul : MulSpec) (hsq : SquareSpec) :
    Spec (Labels.label entryLabel) IndexMleFromPre IndexMleFromPost := by
  intro m hpre
  rw [hp.label entry_at]
  have g := geo hpre
  have hwf := g.wfOut (d := m) (fun _ h ↦ h) (ret := 0)
  have hm : Match (frameEnv m m F [(out m, 24)] (fun _ ↦ 0) 0) entryS m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(Frame.entry (F := F) (m0 := m)).rsp_eval, trivial⟩
      trivial trivial ⟨by show out m = out m + 0#64; rw [BitVec.add_zero], trivial⟩
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf nofun hm fun st1 mm1 hp1 ↦ ?_
  have htest : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval
      (frameEnv m m F [(out m, 24)] (fun _ ↦ 0) 0) = decide (len m = 0) := by
    rw [NativeRustcVmX64.Arrays.eval_test]
    have he : reg m .rcx = BitVec.ofNat 64 (len m) := by
      symm
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change (reg m .rcx == 0#64) = _
    rw [he, count_beq_zero (reg m .rcx).isLt]
  obtain ⟨hT, hF⟩ := NativeRustcVmX64.Arrays.pc_cond hp1
  by_cases hz : len m = 0
  · exact emptyReturn hp g hwf mm1 ((hT (by rw [htest, decide_eq_true hz])).trans (hp.label label_4_at)) hz
  · have hpc1 := hF (by rw [htest, decide_eq_false hz]; native_decide)
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf nofun
      (hpc1.trans (by rw [Nat.add_assoc]; rfl)) mm1 fun st2 mm2 hp2 ↦ ?_
    obtain ⟨hpro, hw, hr⟩ := after_eq run_b1 ▸ ok_b1
    have hf2 := Frame.of_prologue Frame.entry hwf mm2 hpro slots_le slots_cs
    have hs2 : NativeRustcVm.SameOutside m.dmem st2.data.dmem
        (fun q ↦ NativeRustcVm.InRange (fb m) F q ∨ NativeRustcVm.InRange (out m) 24 q) :=
      fun q hq ↦ mm2.get?_mem0 hwf fun hW ↦ hq (g.writtenPair hwf hw hW)
    have fr2 : St m 8 st2.data := ⟨hf2, hs2.mono fun _ hq ↦ hq.imp g.frame_in Or.inl⟩
    have hgen : EWAt st2.data.dmem (scratch m) (seed m) := by
      refine NativeRustcVm.Transcript.bytesAt_congr (NativeRustcVm.ewAt_of_mapped g.tmp.1) fun j hj ↦ hs2 _ fun hq ↦ ?_
      rw [NativeRustcVm.length_ewBytes] at hj
      rcases hq with hq | hq
      · exact NativeRustcVm.Apart.not_inRange_add g.tmp.2.2 g.tmp.2.1 (noWrap_stackBelow g.stack) hj
          (inRange_mono (g.frame_in hq) (by omega))
      · exact NativeRustcVm.Apart.not_inRange_add (Apart.symm' g.dstTmp) g.tmp.2.1 g.dst.2.1 hj hq
    have hA2 := oneAt mm2 (S := after b1 (after b0 entryS)) (by rw [after_eq run_b1]; native_decide)
    have hI : Inv m 0 st2.data := by
      refine ⟨fr2, Nat.pos_of_ne_zero hz, ?_, ?_, hA2, hgen⟩
      · exact ⟨mm2.regs _ _ (hr (.rbx, .reg .rsi) (by simp)), mm2.regs _ _ (hr (.r14, .reg .rdi) (by simp)),
          (mm2.regs _ _ (hr (.r12, .ptr 0 16) (by simp))).trans (eval_ptr0 16),
          (mm2.regs _ _ (hr (.r15, .ptr 0 40) (by simp))).trans (eval_ptr0 40),
          (mm2.regs _ _ (hr (.r13, countBytes) (by simp))).trans (count_init g)⟩
      · rw [show reg st2.data .rdx = point m from mm2.regs _ _ (hr (.rdx, .reg .rdx) (by simp)), Nat.mul_zero, off_zero]
    have hstart : st2.pc = Host.addrOf (k + b2Offset) := hp2.trans (by rw [Nat.add_assoc, b1_next])
    refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + b2Offset) ∧ ∃ i, len m - i = n ∧ Inv m i s.data)
      (fun n s ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨hstart, 0, rfl, hI⟩
    refine (step hp g hmul hsq hpc hI).bind fun s' hh ↦ ?_
    rcases hh with hdone | ⟨hpc', hi'⟩
    · exact (finish hp g hdone).mono fun _ h ↦ .inl h
    · exact .done _ (.inr ⟨len m - (i + 1), by have := hi'.lt; omega, hpc', i + 1, rfl, hi'⟩)

end

end NativeRustcVmX64.Arrays.IndexMleFrom
