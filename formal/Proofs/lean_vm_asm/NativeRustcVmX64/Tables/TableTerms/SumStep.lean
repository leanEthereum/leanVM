module

public import NativeRustcVmX64.Tables.TableTerms.Point

/-! # The next loop head follows from adding the weighted summand and advancing the walks -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck
open NativeRustcVmX64.Vm.TableTerms
open NativeRustcVm.Tables.TableTerms

public section

variable [Host] {k : Nat} {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}
  {heights : Array Nat} {forms : Array (Array FormW)}

omit [Host] in
private theorem advanceAddr (a : BitVec 64) (init step i : Nat) :
    BitVec.ofNat 64 step + (a + BitVec.ofNat 64 (init + step * i)) =
      a + BitVec.ofNat 64 (init + step * (i + 1)) := by
  rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 step) a, BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.mul_succ]
  congr 2
  omega

/-- The body computes exactly the model step, and branches back iff there is another table. -/
theorem sum_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hh : heights.size = 6) (hf : forms.size = 6)
    {i : Nat} (hi : i < 6) {acc : Acc} {si s' : TState} {xs : Array EW} {d : MachineData}
    (hrun : preRun heights forms (wts m0) (fpw m0) (ptw m0) i s = some (acc, si))
    (hrs : (readScalars (tb i).width).run si = some (xs, s'))
    (H : PointDone a heights m0 i acc xs s' (summand m0 i (forms.getD i #[]) xs) d)
    (cont : ∀ acc' d', Head a s heights forms m0 (i + 1) acc' s' d' →
      (i + 1 < 6 → Eventually (step1 Host.exe) (Goal a s heights forms m0)
        ⟨d', Host.addrOf (k + b1Offset)⟩) ∧
      (i + 1 = 6 → Eventually (step1 Host.exe) (Goal a s heights forms m0)
        ⟨d', Host.addrOf (k + b12Offset)⟩)) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d, Host.addrOf (k + b11Offset)⟩ := by
  let env := E m0 d [] 0
  have hwf : env.WF := wf_nil h H.bd.fr.kept
  have hm : Match env sF d := match_body H.bd ⟨rfl, trivial⟩ trivial
  refine exec_then (infix_of b11_in_code (by simp [b11]) hp) exit_b11 hwf nofun hm
    fun st hm' hpc ↦ ?_
  have mid : MidOk 272 8 slots S11 = true := by decide +kernel
  obtain ⟨hb, hs⟩ := blockL h H.bd hwf hm' mid (by decide +kernel)
  have it' := itLocal h hi H.it (hm'.kept hwf) hs
  have pt' : NativeRustcVm.BufEWAt st.data.dmem (evi m0 i) 30 (ptI heights m0 i).toList :=
    BufEWAt.of_same H.pt (n := 728) (Same.of_sameOutside hs fun j hj hq ↦
      outs_not_stackN h (.inr (.inr (evi_in h hi (NativeRustcVm.inRange_add (by omega) (by norm_num))))) hq)
      (by omega)
  have rg : ∀ {r : Reg64} {v : Sym}, S11.reg r = some v → reg st.data r = v.eval env :=
    fun hv ↦ hm'.regs _ _ hv
  let f' := acc.1 + summand m0 i (forms.getD i #[]) xs
  let o' := acc.2.push (ptI heights m0 i, xs)
  let acc' : Acc := (f', o')
  have w104 : (Sym.load 0 104 8).eval env = BitVec.ofNat 64 (32 * i) :=
    ld0 (H.fw (104, .ofBitVec (BitVec.ofNat 64 (32 * i))) (by simp [loopW, sumW]))
  have w88 : (Sym.load 0 88 8).eval env = fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8)) :=
    ld0 (H.fw (88, .ofBitVec (fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8)))) (by simp [fptW]))
  have fw : FW m0 st.data (cws m0 ++ walks m0 (i + 1)) := by
    apply FW.append (fw_block hwf hm' (writesIn_of_mid mid) (by simp [cws])
      (by change missO S11 [8, 56, 64, 72, 80] = true; decide +kernel)
      (L := cws m0) (fun p hp ↦ H.fw p (by simp [loopW, baseW, hp])))
    intro p hp
    simp only [walks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine wroteW hm' (by omega)
        (show WordW 0 40 (.bin .add .W64 (.lit 24) (.reg .r14)) S11 by decide +kernel) ?_
      rw [eval_add, eval_reg, H.r14]
      change 24#64 + (wA m0 + BitVec.ofNat 64 (24 * i)) = wA m0 + BitVec.ofNat 64 (24 * (i + 1))
      simpa only [Nat.zero_add] using advanceAddr (wA m0) 0 24 i
    · refine wroteW hm' (by omega)
        (show WordW 0 48 (.bin .add .W64 (.lit 8) (.reg .r12)) S11 by decide +kernel) ?_
      rw [eval_add, eval_reg, H.r12]
      change 8#64 + (hA m0 + BitVec.ofNat 64 (8 * i)) = hA m0 + BitVec.ofNat 64 (8 * (i + 1))
      simpa only [Nat.zero_add] using advanceAddr (hA m0) 0 8 i
  have hnext : Head a s heights forms m0 (i + 1) acc' s' st.data := by
    refine ⟨hb, fw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, it'.ts, ?_⟩
    · rw [rg (r := .rsi) (v := .bin .add .W64 (.lit 32) (.load 0 104 8)) rfl, eval_add, w104]
      change BitVec.ofNat 64 32 + BitVec.ofNat 64 (32 * i) = _
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    · rw [rg (r := .r13) (v := .bin .add .W64 (.lit lit% tableEvalBytes) (.reg .r13)) rfl, eval_add, eval_reg,
        H.r13, evi, evi]
      change (BitVec.ofNat 64 lit% tableEvalBytes) + (ev m0 + BitVec.ofNat 64 (lit% tableEvalBytes * i)) =
        ev m0 + BitVec.ofNat 64 (lit% tableEvalBytes * (i + 1))
      simpa only [Nat.zero_add] using advanceAddr (ev m0) 0 lit% tableEvalBytes i
    · rw [rg (r := .rbx) (v := .bin .add .W64 (.lit lit% (3 * formBufBytes)) (.load 0 88 8)) rfl, eval_add, w88]
      unfold fR
      change BitVec.ofNat 64 lit% (3 * formBufBytes) + (fA m0 + BitVec.ofNat 64 (lit% (3 * formBufBytes) * i) +
        BitVec.ofNat 64 lit% (2 * formBufBytes + 8)) =
        fA m0 + BitVec.ofNat 64 (lit% (3 * formBufBytes) * (i + 1)) + BitVec.ofNat 64 lit% (2 * formBufBytes + 8)
      have e := advanceAddr (fA m0) 0 lit% (3 * formBufBytes) i
      simp only [Nat.zero_add] at e
      rw [← e]
      exact (BitVec.add_assoc _ _ _).symm
    · rw [rg (r := .rdi) (v := .bin .xor .W64 (.load 0 96 8) (.reg .r15)) rfl, eval_xor,
        ld0 (H.fw (96, acc.1.c0) (by simp [loopW, sumW])), eval_reg, H.r15]
      exact (ew_xor0 _ _).symm
    · rw [rg (r := .rdx) (v := .bin .xor .W64 (.load 0 112 8) (.reg .rbp)) rfl, eval_xor,
        ld0 (H.fw (112, acc.1.c1) (by simp [loopW, sumW])), eval_reg, H.rbp]
      exact (ew_xor1 _ _).symm
    · rw [rg (r := .rcx) (v := .bin .xor .W64 (.load 0 120 8) (.reg .rbx)) rfl, eval_xor,
        ld0 (H.fw (120, acc.1.c2) (by simp [loopW, sumW])), eval_reg, H.rbx]
      exact (ew_xor2 _ _).symm
    · obtain ⟨f, o⟩ := acc
      rw [preRun_succ hh hf (wts_size m0) hi, hrun]
      change (tableTermsStep (fpw m0) (ptw m0) (f, o) _).run si = _
      rw [step_run, hrs]
      rfl
    · change (acc.2.push _).size = _
      rw [Array.size_push, it'.osz]
    · intro j hj
      change j < (acc.2.push _).size at hj
      rw [Array.size_push] at hj
      change TableEvalAt st.data.dmem (evi m0 j) (acc.2.push _)[j]
      by_cases hj' : j < acc.2.size
      · rw [Array.getElem_push_lt hj']; exact it'.evs j hj'
      · have ej : j = acc.2.size := by omega
        subst j
        rw [Array.getElem_push_eq, it'.osz]
        exact ⟨pt', it'.vals⟩
  change st.pc = if !(SBool.cmp .eq .W64
    (.bin .add .W64 (.lit 32) (.load 0 104 8)) (.lit 192)).eval env then
      Labels.label label_1 else Host.addrOf (k + b11Offset + b11.length) at hpc
  have test : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 32) (.load 0 104 8)) (.lit 192)).eval env =
      decide (i + 1 = 6) := by
    change (32#64 + (Sym.load 0 104 8).eval env == 192#64) = _
    rw [w104]
    interval_cases i <;> decide +kernel
  rw [test] at hpc
  obtain ⟨back, finish⟩ := cont acc' st.data hnext
  by_cases he : i + 1 = 6
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    exact at_pc (hpc.trans (addr_eq (by rw [Nat.add_assoc, b11_next]))) (finish he)
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte] at hpc
    exact at_pc (hpc.trans (lbl_1 hp)) (back (by omega))

end

end NativeRustcVmX64.Tables.TableTerms
