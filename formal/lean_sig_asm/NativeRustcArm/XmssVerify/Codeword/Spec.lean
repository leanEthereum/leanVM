module

public import NativeRustcArm.XmssVerify.Codeword.Steps

/-!
# Region 3: the codeword

From `b11` with the digest at `2704` (`AtCodeword`): the digest's number is `2⁶⁴ hi + lo` of the
two words `b11` loads (`leNat_digest`); `b11` returns 0 if it is not a codeword (`b11_step`),
else `b12` (`b12_step`), the loop (`loop_run`) and `b14` (`b14_step`) reach `b16` with its 64
digits at `2640` (`codeword_spec : CodewordSpec`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc.Xmss NativeRustcArm.Xmss.XmssVerify Codeword

public section

/-- **Region 3, the codeword** (`CodewordSpec`): from `b11`, the machine returns 0 if the digest
is not a codeword, else reaches `b16` with its digits at `2640`. -/
theorem codeword_spec [NativeRustcArm.Host] : CodewordSpec := by
  intro r hp _ hpre m h
  have hD := leNat_digest r h.2.2.1
  refine Eventually.bind (b11_step r hp hpre m h rfl rfl) fun st1 h1 ↦ ?_
  rcases h1 with ⟨hcw, hd⟩ | ⟨hcw, hpc1, hB⟩
  · exact .done _ (.inl ⟨by rw [codeword, hD, hcw, NativeRustcArm.Sym.ite_neg Bool.false_ne_true], hd⟩)
  refine pc_at hpc1 (Eventually.bind (b12_step r hp hpre st1.data hB) fun st2 ⟨hpc2, hA⟩ ↦
    pc_at hpc2 ?_)
  refine Eventually.bind (loop_run r hp hpre 16 0 rfl (by omega) st2.data hA)
    fun st3 ⟨hpc3, hA3⟩ ↦ pc_at hpc3 ?_
  exact Eventually.mono (b14_step r hp hpre st3.data hA3) fun st ⟨hpc, hch⟩ ↦
    .inr ⟨_, by rw [codeword, hD, hcw, NativeRustcArm.Sym.ite_pos rfl], hpc, hch⟩

end

end NativeRustcArm.XmssVerifyProof
