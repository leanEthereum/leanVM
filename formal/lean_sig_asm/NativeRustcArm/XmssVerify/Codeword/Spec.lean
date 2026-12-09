module

public import NativeRustcArm.XmssVerify.Codeword.Steps

/-!
# Region 3: the codeword

From `b5` with the digest at `5080` (`AtCodeword`): `b5` returns 0 if the digest's lanes are not a
codeword (`b5_step`), else `b6` (`b6_step`), the loop (`loop_run`) and `b8` (`b8_step`) reach
`b10` with its 72 digits at `3256` (`codeword_spec : CodewordSpec`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc.Xmss NativeRustcArm.Xmss.XmssVerify Codeword

public section

/-- **Region 3, the codeword** (`CodewordSpec`): from `b5`, the machine returns 0 if the digest
is not a codeword, else reaches `b10` with its digits at `3256`. -/
theorem codeword_spec [NativeRustcArm.Host] : CodewordSpec := by
  intro r hp _ hpre m h
  refine Eventually.bind (b5_step r hp hpre m h) fun st1 h1 ↦ ?_
  rcases h1 with ⟨hcw, hd⟩ | ⟨hcw, hpc1, hB⟩
  · exact .done _ (.inl ⟨by rw [codeword, hcw, NativeRustcArm.Sym.ite_neg Bool.false_ne_true], hd⟩)
  refine pc_at hpc1 (Eventually.bind (b6_step r hp hpre st1.data hB) fun st2 ⟨hpc2, hA⟩ ↦
    pc_at hpc2 ?_)
  refine Eventually.bind (loop_run r hp hpre 18 0 rfl (by omega) st2.data hA)
    fun st3 ⟨hpc3, hA3⟩ ↦ pc_at hpc3 ?_
  exact Eventually.mono (b8_step r hp hpre st3.data hA3) fun st ⟨hpc, hch⟩ ↦
    .inr ⟨_, by rw [codeword, hcw, NativeRustcArm.Sym.ite_pos rfl], hpc, hch⟩

end

end NativeRustcArm.XmssVerifyProof
