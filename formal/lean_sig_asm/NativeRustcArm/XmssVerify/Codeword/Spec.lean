module

public import NativeRustcArm.XmssVerify.Codeword.Steps

/-!
# Region 3: the codeword

From `b5` with the digest at `6168` (`AtSum`): the loop `b6` (`loop_run`) writes the 80 digits to
`4456` (`b5_step`), `b7` sums them and returns 0 through `b73` unless the sum is 160, else `b8`
copies the digits to `2776` and reaches `b10` (`b78_step`): `codeword_run`. Every byte of the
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

end

end NativeRustcArm.XmssVerifyProof
