module

public import NativeRustcVmX64.Tables.TableTerms.Point

/-! # The next loop head follows from adding the weighted summand and advancing four walks -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck
open NativeRustcVmX64.Vm.TableTerms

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
    (hrun : preRun heights forms m0 i s = some (acc, si)) (hcur : acc.1 = cursorAt i)
    (hrs : (readScalars (tb i).width).run si = some (xs, s'))
    (H : PointDone a heights m0 i acc xs s' (summand m0 i (forms.getD i #[]) xs) d)
    (cont : ∀ acc' d', Head a s heights forms m0 (i + 1) acc' s' d' →
      (i + 1 < 6 → Eventually (step1 Host.exe) (Goal a s heights forms m0)
        ⟨d', Host.addrOf (k + b1Offset)⟩) ∧
      (i + 1 = 6 → Eventually (step1 Host.exe) (Goal a s heights forms m0)
        ⟨d', Host.addrOf (k + b14Offset)⟩)) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d, Host.addrOf (k + b13Offset)⟩ := by
  let env := E m0 d [] 0
  have hwf : env.WF := wf_nil h H.bd.fr.kept
  have hm : Match env sF d := match_body H.bd ⟨rfl, trivial⟩ trivial
  refine exec_then (infix_of b13_in_code (by simp [b13]) hp) exit_b13 hwf nofun hm
    fun st hm' hpc ↦ ?_
  have mid : MidOk 384 8 slots S13 = true := by decide +kernel
  obtain ⟨hb, hs⟩ := blockL h H.bd hwf hm' mid (by decide +kernel)
  have it' := itLocal h hi H.it (hm'.kept hwf) hs
  have pt' : NativeRustcVm.BufEWAt st.data.dmem (evi m0 i) 30 (ptI heights m0 i).toList :=
    BufEWAt.of_same H.pt (n := 728) (Same.of_sameOutside hs fun j hj hq ↦
      outs_not_stackN h (.inr (.inr (evi_in h hi (NativeRustcVm.inRange_add (by omega) (by norm_num))))) hq)
      (by omega)
  have rg : ∀ {r : Reg64} {v : Sym}, S13.reg r = some v → reg st.data r = v.eval env :=
    fun hv ↦ hm'.regs _ _ hv
  let f' := acc.2.1 + summand m0 i (forms.getD i #[]) xs
  let o' := acc.2.2.push (ptI heights m0 i, xs)
  let acc' : Acc := (cursorAt (i + 1), f', o')
  have cr := cursor_le hi
  have w56 : (Sym.load 0 56 8).eval env = wA m0 + BitVec.ofNat 64 (24 * i) :=
    ld0 (H.fw (56, .ofBitVec (wA m0 + BitVec.ofNat 64 (24 * i))) (by simp [consW, loopW, baseW, walks]))
  have w104 : (Sym.load 0 104 8).eval env = (Labels.label tablesL).toBitVec + BitVec.ofNat 64 (16 + 40 * i) :=
    ld0 (H.fw (104, .ofBitVec ((Labels.label tablesL).toBitVec + BitVec.ofNat 64 (16 + 40 * i))) (by simp [consW, saveTab]))
  have w112 : (Sym.load 0 112 8).eval env = BitVec.ofNat 64 (tb i).nConstraints :=
    ld0 (H.fw (112, .ofBitVec (BitVec.ofNat 64 (tb i).nConstraints)) (by simp [consW, saveCounts]))
  have w120 : (Sym.load 0 120 8).eval env = BitVec.ofNat 64 (cursorAt i) :=
    ld0 (H.fw (120, .ofBitVec (BitVec.ofNat 64 (cursorAt i))) (by simp [consW, saveCounts]))
  have fw : FW m0 st.data (cws m0 ++ walks m0 (i + 1)) := by
    apply FW.append (fw_block hwf hm' (writesIn_of_mid mid) (by simp [cws]) (by change missO S13 [40, 64, 72, 80, 88, 96] = true; decide +kernel)
      (L := cws m0) (fun p hp ↦ H.fw p (by simp [consW, loopW, baseW, hp])))
    intro p hp
    simp only [walks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine wroteW hm' (by omega) (show WordW 0 48 (.bin .add .W64 (.lit 8) (.reg .rbx)) S13 by decide +kernel) ?_
      rw [eval_add, eval_reg, H.rbx]
      change 8#64 + (hA m0 + BitVec.ofNat 64 (8 * i)) = hA m0 + BitVec.ofNat 64 (8 * (i + 1))
      simpa only [Nat.zero_add] using advanceAddr (hA m0) 0 8 i
    · refine wroteW hm' (by omega) (show WordW 0 56 (.bin .add .W64 (.lit 24) (.load 0 56 8)) S13 by decide +kernel) ?_
      rw [eval_add, w56]
      change 24#64 + (wA m0 + BitVec.ofNat 64 (24 * i)) = wA m0 + BitVec.ofNat 64 (24 * (i + 1))
      simpa only [Nat.zero_add] using advanceAddr (wA m0) 0 24 i
  have hnext : Head a s heights forms m0 (i + 1) acc' s' st.data := by
    refine ⟨hb, fw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, it'.ts, ?_⟩
    · rw [rg (r := .rbx) (v := .bin .add .W64 (.lit 3808) (.reg .r15)) rfl, eval_add,
        eval_reg, H.r15, evi, evi]
      change 3808#64 + (ev m0 + BitVec.ofNat 64 (3808 * i)) = ev m0 + BitVec.ofNat 64 (3808 * (i + 1))
      simpa only [Nat.zero_add] using advanceAddr (ev m0) 0 3808 i
    · rw [rg (r := .r15) (v := .bin .add .W64 (.lit 40) (.load 0 104 8)) rfl, eval_add, w104]
      exact advanceAddr _ 16 40 i
    · rw [rg (r := .r12) (v := .bin .add .W64 (.lit 23160) (.reg .r12)) rfl, eval_add,
        eval_reg, H.r12]
      change 23160#64 + BitVec.ofNat 64 (23160 * i) = _
      rw [BitVec.add_comm, ← BitVec.ofNat_add, Nat.mul_succ]
    · rw [rg (r := .r14) (v := .bin .add .W64 (.load 0 112 8) (.load 0 120 8)) rfl, eval_add,
        w112, w120, ← BitVec.ofNat_add, cursorAt_succ, Nat.add_comm]
    · rw [rg (r := .rsi) (v := .bin .xor .W64 (.load 0 144 8) (.reg .r13)) rfl, eval_xor,
        ld0 (H.fw (144, .ofBitVec (acc.2.1.c0.toBitVec)) (by simp [consW, loopW, ewW])), eval_reg, H.r13]
      exact (ew_xor0 _ _).symm
    · rw [rg (r := .rdx) (v := .bin .xor .W64 (.load 0 152 8) (.reg .rbp)) rfl, eval_xor,
        ld0 (H.fw (152, .ofBitVec (acc.2.1.c1.toBitVec)) (by simp [consW, loopW, ewW])), eval_reg, H.rbp]
      exact (ew_xor1 _ _).symm
    · rw [rg (r := .rcx) (v := .bin .xor .W64 (.load 0 160 8) (.reg .r14)) rfl, eval_xor,
        ld0 (H.fw (160, .ofBitVec (acc.2.1.c2.toBitVec)) (by simp [consW, loopW, ewW])), eval_reg, H.r14]
      exact (ew_xor2 _ _).symm
    · obtain ⟨c, f, o⟩ := acc
      rw [preRun_succ hh hf hi, hrun]
      change (stp m0 (c, f, o) _).run si = _
      rw [stp_run, hrs]
      change c = cursorAt i at hcur
      subst c
      change _ = some ((cursorAt (i + 1), f', o'), s')
      rw [cursorAt_succ]
      rfl
    · change (acc.2.2.push _).size = _
      rw [Array.size_push, it'.osz]
    · intro j hj
      change j < (acc.2.2.push _).size at hj
      rw [Array.size_push] at hj
      change TableEvalAt st.data.dmem (evi m0 j) (acc.2.2.push _)[j]
      by_cases hj' : j < acc.2.2.size
      · rw [Array.getElem_push_lt hj']; exact it'.evs j hj'
      · have ej : j = acc.2.2.size := by omega
        subst j
        rw [Array.getElem_push_eq, it'.osz]
        exact ⟨pt', it'.vals⟩
  change st.pc = if !(SBool.cmp .eq .W64
    (.bin .add .W64 (.lit 23160) (.reg .r12)) (.lit 138960)).eval env then
      Labels.label label_1 else Host.addrOf (k + b13Offset + b13.length) at hpc
  have test : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 23160) (.reg .r12)) (.lit 138960)).eval env =
      decide (i + 1 = 6) := by
    change (23160#64 + reg d .r12 == 138960#64) = _
    rw [H.r12]
    interval_cases i <;> decide +kernel
  rw [test] at hpc
  obtain ⟨back, finish⟩ := cont acc' st.data hnext
  by_cases he : i + 1 = 6
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    exact at_pc (hpc.trans (addr_eq (by rw [Nat.add_assoc, b13_next]))) (finish he)
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte] at hpc
    exact at_pc (hpc.trans (lbl_1 hp)) (back (by omega))

end

end NativeRustcVmX64.Tables.TableTerms
