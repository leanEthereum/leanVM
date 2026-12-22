module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.OuterSecond
public import NativeRustcVmX64.KeccakGkr.FirstClaim.Loop

/-! Compose the outer word loop with its one or two window updates. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeVm.Model NativeVm.Math.Keccak LeanVM.Protocol.Verifier

public section

variable [Host] {inst segment words : Array EW} {m0 : MachineData} {k : Nat}

omit [Host] in
private theorem keep_args {d d' : DataMem} (h : InnerKeeps m0 d d') (a : ArgLocals m0 d) :
    ArgLocals m0 d' := by
  have keep {o : Nat} {v : BitVec 64} (hlo : 16 ≤ o) (hhi : o + 8 ≤ 1336)
      (hap : o + 8 ≤ 32 ∨ 56 ≤ o) (hw : FrameWord m0 d o v) : FrameWord m0 d' o v :=
    h.bytes hlo (by rw [NativeRustcVm.length_wordBytes]; exact hhi)
      (by rw [NativeRustcVm.length_wordBytes]; exact hap) hw
  exact ⟨keep (by native_decide) (by native_decide) (by native_decide) a.out, keep (by native_decide) (by native_decide) (by native_decide) a.seg,
    keep (by native_decide) (by native_decide) (by native_decide) a.ip, keep (by native_decide) (by native_decide) (by native_decide) a.ov,
    keep (by native_decide) (by native_decide) (by native_decide) a.il, keep (by native_decide) (by native_decide) (by native_decide) a.wp⟩

private theorem keep_spills {d d' : DataMem} {j : Nat} (h : InnerKeeps m0 d d') (a : WordSpills m0 j d) :
    WordSpills m0 j d' := by
  have keep {o : Nat} {v : BitVec 64} (hlo : 56 ≤ o) (hhi : o + 8 ≤ 1336)
      (hw : FrameWord m0 d o v) : FrameWord m0 d' o v :=
    h.bytes (by omega) (by rw [NativeRustcVm.length_wordBytes]; exact hhi) (Or.inr hlo) hw
  exact ⟨keep_args h a.args, keep (by native_decide) (by native_decide) a.next,
    keep (by native_decide) (by native_decide) a.index, keep (by native_decide) (by native_decide) a.table⟩

private theorem word_step (hp : Placed code k) (hpre : FirstClaimPre inst segment words m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {j : Nat} (hj : j < 36) {s : MachineState} (hc : s.pc = Host.addrOf (k + b5Offset))
    (hi : WordInv m0 words j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b4Offset) ∧
      Restart m0 words j s'.data) s := by
  have h := preOk hpre
  obtain ⟨hbase1, hbit1, hlen1, hbase2, hbit2, -, hlen2⟩ := windows_fit j hj
  refine (setup_first hp h hj hc hi).bind fun st ⟨ha, hi⟩ ↦ ?_
  refine (firstWindow hp hpre hmul (weightPrefix_size words j) hbase1 hbit1 hlen1 ha hi.inner).bind



    fun st1 ⟨hpc1, h1⟩ ↦ ?_
  have hfirst : AfterFirst m0 words j st1.data :=
    ⟨h1.body, keep_spills h1.keep hi.spills, h1.w, h1.scaleLo, h1.scaleHi, h1.scaleTop,
      h1.keep.bytes (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) (by simp [NativeRustcVm.length_wordBytes]) hi.inner.spill0,
      h1.keep.bytes (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) (by simp [NativeRustcVm.length_wordBytes]) hi.inner.spill1⟩
  refine (setup_second hp h hj hpc1 hfirst).bind fun st2 ht ↦ ?_
  rcases ht with ⟨hpc2, hrestart⟩ | ⟨hpc2, hsecond⟩
  · exact .done _ ⟨hpc2, hrestart⟩
  · have hsize : (prefix1 words j).size = 1600 := (windowPrefix_size ..).trans (weightPrefix_size ..)
    refine (secondWindow hp hpre hmul hsize hbase2 hbit2 (hlen2 hsecond.two) hpc2 hsecond.inner).bind




      fun st3 ⟨hpc3, h2⟩ ↦ ?_
    have hw := wf_body h h2.body.frame.kept (d := st3.data) (vars := fun _ ↦ 0) (ret := 0)
    refine exec_at (infix_of b20_in_code (by simp [b20]) hp) exit_b20 hw nofun hpc3 (match_callS h2.body.frame)
      fun st4 hm hc4 ↦ ?_
    obtain ⟨hmid, hmem⟩ := ok_b20
    have hd : st4.data.dmem = st3.data.dmem := hm.dmem_eq hw hmem
    have hbody := h2.body.of_mem (Frame.of_block h2.body.frame hw hm hmid slots_le') hd
    have hspills := keep_spills h2.keep hsecond.spills
    have ew : weightPrefix words (j + 1) = addWin (prefix1 words j) (words.getD j 0) (win2 j) := by
      rw [weightPrefix_succ _ hj, hsecond.two]; rfl
    exact .done _ ⟨(show st4.pc = Labels.label label_15 from hc4).trans (label_of_infix hp b4_in_code rfl),
      hbody, hd ▸ hspills.args, hd ▸ hspills.next, hd ▸ ew ▸ h2.w⟩

private theorem advance_word (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 36) {s : MachineState} (hc : s.pc = Host.addrOf (k + b4Offset))
    (hi : Restart m0 words j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (j + 1 < 36 ∧ s'.pc = Host.addrOf (k + b5Offset) ∧ WordInv m0 words (j + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b21Offset) ∧ WDone m0 words s'.data)) s := by
  let env := frameEnv m0 s.data 1328 [(argA m0,16)]
  have hwf : env.WF := wf_body h hi.body.frame.kept
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf nofun hc (match_callS hi.body.frame)
    fun st hm hc' ↦ ?_
  obtain ⟨hmid, hmem, hcx, hdx⟩ := ok_b4
  have he : st.data.dmem = s.data.dmem := hm.dmem_eq hwf hmem
  have hb := hi.body.of_mem (Frame.of_block hi.body.frame hwf hm hmid slots_le') he
  have hx : (Sym.load 0 120 8).eval env = BitVec.ofNat 64 (j + 1) := load_wordslot hi.next
  have ht := eq_nat (x := .load 0 120 8) (y := .lit 36) hx rfl (by omega) (by native_decide)
  simp only [PcOk, ht] at hc'
  by_cases hj' : j + 1 = 36
  · simp only [hj', decide_true, ite_true] at hc'
    have hweights : weightPrefix words (j + 1) = keccakOutputWeights words := by
      rw [hj', keccakOutputWeights_wordsPrefix]; rfl
    exact .done _ (Or.inr ⟨hc'.trans (label_of_infix hp b21_in_code rfl), hb,
      he ▸ hweights ▸ hi.w, he ▸ hi.args⟩)
  · simp only [hj', decide_false, Bool.false_eq_true, ite_false] at hc'
    exact .done _ (Or.inl ⟨by omega, hc'.trans (by rw [Nat.add_assoc, b4_next]), hb, he ▸ hi.args,
      he ▸ hi.w, (hm.regs .rdi _ hdx).trans (load_arg h hi.body.same (i := 1) (by native_decide)),
      (hm.regs .rax _ hcx).trans hx⟩)

/-- All 36 output words contribute their exact windows to the bit weights. -/
theorem output_weight_loop (hp : Placed code k) (hpre : FirstClaimPre inst segment words m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {s : MachineState} (hc : s.pc = Host.addrOf (k + b5Offset)) (hi : WordInv m0 words 0 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b21Offset) ∧ WDone m0 words s'.data) s :=
  loop (fun n (s : MachineState) ↦ ∃ j, n = 36 - j ∧ j < 36 ∧
      s.pc = Host.addrOf (k + b5Offset) ∧ WordInv m0 words j s.data)
    (fun _ s ⟨j, hn, hj, hc, hi⟩ ↦ (word_step hp hpre hmul hj hc hi).bind fun st ⟨hc, hi⟩ ↦
      (advance_word hp (preOk hpre) hj hc hi).mono fun s' hs ↦ by
        rcases hs with ⟨hlt, hc, hi⟩ | hd
        · exact Or.inr ⟨36 - (j + 1), by omega, j + 1, rfl, hlt, hc, hi⟩
        · exact Or.inl hd)
    ⟨0, rfl, by native_decide, hc, hi⟩

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
