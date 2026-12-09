module

public import NativeRustcArm.XmssVerify.Codeword.Loop
public import NativeRustcArm.XmssVerify.Codeword.Popcount
public import NativeRustcArm.XmssVerify.Epilogue

/-!
# The codeword's blocks around the loop

`b5` returns 0 through `b74` if the digest's lanes are not a codeword, else falls into `b6` in the
state it started from (`b5_step`); `b6` stores `e` at `0` and sets up the loop's turn 0
(`b6_step`); `b8`, after the loop, sets the chains' registers and jumps to `b10` (`b8_step`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

public section

variable [NativeRustcArm.Host]

/-- **`b5`**: the machine returns 0 if the digest's lanes are not a codeword, else reaches `b6`
in `AtCodeword`. -/
theorem b5_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) (m : MachineData)
    (h : r.AtCodeword m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      (isCodeword (valueLanes r.digest) = false ∧ r.Done false st) ∨
        (isCodeword (valueLanes r.digest) = true ∧ st.pc = r.pc b6Offset ∧
          r.AtCodeword st.data)) ⟨m, r.pc b5Offset⟩ := by
  obtain ⟨hF, hI, hD, h25, h23, h28, hW8, hE⟩ := h
  have hok := ok5_true
  rw [ok5] at hok
  rcases hx : exec b5 frameS with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    List.isEmpty_iff, and_assoc] at hok
  obtain ⟨rfl, hmem, hsp, hs29, hs23, hs25, hs28⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (known := [(.X29, .ptr 0 5568)])
    (labels := []) (bounds := []) (aliases := []) ⟨hF.2.1, trivial⟩ trivial trivial trivial
  refine blk r hp b5_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ ?_
  have hF' : r.Frame st.data :=
    Run.Frame.of_match r hpre hF hm' hwf hsp hs29 (by simp [Run.frameWrites, hmem])
  have hpc' := pc_cond hpc
  rw [eval_testSym, ← valueLanes_digest r hD] at hpc'
  cases hc : isCodeword (valueLanes r.digest)
  · rw [hc, Bool.not_false, NativeRustcArm.Sym.ite_pos rfl, labelAt r hp b74_in_code rfl] at hpc'
    exact pc_at hpc' (Eventually.mono (fail_return r hp hpre st.data hF') fun _ hd ↦ .inl ⟨rfl, hd⟩)
  · rw [hc, Bool.not_true, NativeRustcArm.Sym.ite_neg Bool.false_ne_true, b5_next] at hpc'
    have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
    refine .done _ (.inr ⟨rfl, hpc', hF', by unfold Run.Inputs; rw [hd]; exact hI,
      by rw [hd]; exact hD, regIs_reg hm' hs25 h25, regIs_reg hm' hs23 h23,
      regIs_reg hm' hs28 h28, by unfold Run.WordAt; rw [hd]; exact hW8, by rw [hd]; exact hE⟩)

/-- **`b6`**: `e` stored at `0`, the loop's turn 0. -/
theorem b6_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) (m : MachineData)
    (h : r.AtCodeword m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc b7Offset ∧ AtDigits r 0 st.data) ⟨m, r.pc b6Offset⟩ := by
  obtain ⟨hF, hI, hD, h25, h23, h28, hW8, hE⟩ := h
  have hok := ok6_true
  rw [ok6] at hok
  rcases hx : exec b6 frameS with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    and_assoc] at hok
  obtain ⟨rfl, hsp, hs29, hc25, hn8, hfw, hs8, hs9, hs10, hs23, hs28⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (known := [(.X29, .ptr 0 5568)])
    (labels := []) (bounds := []) (aliases := []) ⟨hF.2.1, trivial⟩ trivial trivial trivial
  refine blk r hp b6_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · rw [← b6_next]
    exact hpc
  have w0 := frame_write_val hm' (o := 0) (n := 8) (by omega) hc25
  rw [show (Sym.reg .X25).eval (r.env m) = r.e.toUInt64.toBitVec from h25,
    ← Hasher.wordBytes_ofBitVec] at w0
  have hkeep : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ 5664 → Run.noWriteIn S o n = true :=
    fun h1 h2 ↦ noWriteIn_mono hn8 h1 (by omega)
  refine ⟨Run.Frame.of_match r hpre hF hm' hwf hsp hs29 hfw,
    inputs_kept hpre hm' hwf (hkeep (by omega) (by omega)) hI,
    r.bytesAt_kept hpre hm' hwf (by rw [length_digest]; omega) hD
      (by rw [length_digest]; exact hkeep (by omega) (by omega)), w0,
    wordAt_kept hpre hm' hwf (by omega) (hkeep le_rfl (by omega)) hW8,
    r.bytesAt_kept hpre hm' hwf (by rw [length_be32]; omega) hE
      (by rw [length_be32]; exact hkeep (by omega) (by omega)),
    fun i hi ↦ absurd hi (by simp [length_digitsPre]), ?_, regIs_ptr hm' hs9,
    regIs_lit hm' hs10, regIs_reg hm' hs23 h23, regIs_reg hm' hs28 h28⟩
  unfold Run.RegIs
  rw [hm'.regs .X8 _ hs8]
  exact eval_orr_3256 r hpre m

/-- **`b8`**: from the loop's end, the chains' state at `b10` with the 72 digits. -/
theorem b8_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) (m : MachineData)
    (h : AtDigits r 18 m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = r.pc b10Offset ∧
      r.AtChains (digits r.digest) st.data) ⟨m, r.pc b8Offset⟩ := by
  obtain ⟨hF, hI, -, hW0, hW8, hE, hX, -, -, -, h23, h28⟩ := h
  have hok := ok8_true
  rw [ok8] at hok
  rcases hx : exec b8 frameS with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    List.isEmpty_iff, and_assoc] at hok
  obtain ⟨rfl, hmem, hsp, hs29, hs10, hs26, hs19, hs12, hs24, hs27, hs23, hs28⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (known := [(.X29, .ptr 0 5568)])
    (labels := []) (bounds := []) (aliases := []) ⟨hF.2.1, trivial⟩ trivial trivial trivial
  refine blk r hp b8_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · have hpc' : st.pc = Labels.label label_7 := hpc
    rw [hpc']
    exact labelAt r hp b10_in_code rfl
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
  refine ⟨by simp [digits],
    Run.Frame.of_match r hpre hF hm' hwf hsp hs29 (by simp [Run.frameWrites, hmem]),
    by unfold Run.Inputs; rw [hd]; exact hI, by rw [hd, ← digitsPre_72]; exact hX,
    regIs_lit hm' hs27, regIs_ptr hm' hs10, regIs_lit hm' hs12, regIs_ptr hm' hs26,
    regIs_ptr hm' hs19, regIs_lit hm' hs24, regIs_reg hm' hs23 h23, regIs_reg hm' hs28 h28,
    by unfold Run.WordAt; rw [hd]; exact hW0, by unfold Run.WordAt; rw [hd]; exact hW8,
    by rw [hd]; exact hE⟩

end

end NativeRustcArm.XmssVerifyProof.Codeword
