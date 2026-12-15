module

public import NativeRustcArm.XmssVerify.Codeword.Steps

/-!
# Region 3: the codeword

From `b5` with the digest at `6168` (`AtSum`): the loop `b6` (`loop_run`) writes the 80 digits to
`4456` (`b5_step`), `b7` sums them and returns 0 through `b73` unless the sum is 160, else `b8`
copies the digits to `2776` and reaches `b10` (`b78_step`): `codeword_run`; `codeword_spec` states it for `CodewordSpec`. Every byte of the
frame outside the `WriteArea` is as it was at `b5` (`AfterCodeword`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Xmss.XmssVerify Codeword

public section

variable [NativeRustcArm.Host]

/-- **The codeword's blocks**: from `b5`, the machine returns 0 if the digits' sum is not 160, else
reaches `b10` with the digits at `2776` and the registers the chains read. -/
theorem codeword_run (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    (m : MachineData) (h : AtSum r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      (digitSum r.digest ≠ 160 ∧ r.Done false st) ∨ (digitSum r.digest = 160 ∧
        st.pc = r.pc b10Offset ∧ AfterCodeword r m st.data)) ⟨m, r.pc b5Offset⟩ := by
  refine Eventually.bind (b5_step r hp hpre m h) fun st1 ⟨hpc1, h1⟩ ↦ pc_at hpc1 ?_
  refine Eventually.bind (loop_run r hp hpre m 20 0 rfl (by omega) st1.data h1)
    fun st2 ⟨hpc2, h2⟩ ↦ pc_at hpc2 ?_
  exact b78_step r hp hpre m st2.data h2

omit [NativeRustcArm.Host] in
/-- The digest's digits are the statement's: `codeword` is the digit sum's test. -/
theorem codeword_eq_digitSum (d : List UInt8) :
    codeword d = if digitSum d = 160 then some (digitsPre d 80) else none := by
  have : digits d = digitsPre d 80 := rfl
  by_cases h : digitSum d = 160 <;> simp [codeword, this, digitSum] at h ⊢ <;> simp [h]

/-- **Region 3, the codeword** (`CodewordSpec`): from `b5`, the machine returns 0 if the digits'
sum is not 160, else reaches `b10` with the digits at `2776`. -/
theorem codeword_spec : CodewordSpec := by
  intro r hp _ hpre m h
  obtain ⟨hF, hI, hD, h19, h23, h24, h27, h12, h448, h468⟩ := h
  refine Eventually.mono (codeword_run r hp hpre m ⟨hF, hD, h19, h23, h27, h24⟩) fun st hst ↦ ?_
  rcases hst with ⟨hne, hd⟩ | ⟨hs, hpc, hF', hso, hX, x10, x12, x20, x21, x25, x27, x28, x24⟩
  · exact .inl ⟨by rw [codeword_eq_digitSum, NativeRustcArm.Sym.ite_neg hne], hd⟩
  refine .inr ⟨digitsPre r.digest 80, by rw [codeword_eq_digitSum, NativeRustcArm.Sym.ite_pos hs], hpc,
    length_digitsPre _ _, hF', ⟨?_, ?_⟩, hX, x28, x10, x12, x20, x21, x24, x25, x27, ?_, ?_, ?_⟩
  · exact bytesAt_area hpre hso (by rw [length_pkB r]; omega)
      (by rw [length_pkB r]; simp only [copyAt, digitsAt]; omega) hI.1
  · exact bytesAt_area hpre hso (by rw [length_sigMem']; omega)
      (by rw [length_sigMem']; simp only [copyAt, digitsAt]; omega) hI.2
  · exact bytesAt_area hpre hso (by rw [length_u32Bytes]; omega)
      (by rw [length_u32Bytes]; simp only [copyAt, digitsAt]; omega) h12
  · exact bytesAt_area hpre hso (by rw [length_wordBytes]; omega)
      (by rw [length_wordBytes]; simp only [copyAt, digitsAt]; omega) h448
  · exact bytesAt_area hpre hso (by rw [length_be32]; omega)
      (by rw [length_be32]; simp only [copyAt, digitsAt]; omega) h468

end

end NativeRustcArm.XmssVerifyProof
