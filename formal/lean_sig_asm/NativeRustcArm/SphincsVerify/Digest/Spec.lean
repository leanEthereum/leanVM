module

public import NativeRustcArm.SphincsVerify.Digest.Index

/-!
# Region 2, the digest: `DigestSpec`

From `AtDigest` at `b36` to `AtFors` at `b46`: the digest input (`build_spec`), `H_msg`'s two
hashes (`hash_spec`, `join_spec`), the 28 leaves (`loop_spec`), the index words and the leaves' copy
(`copy_spec`, `words_spec`). The loop reads the digest through X20, which `AtDigest` must give
(`Run.AtDigestX`); `digest_spec_of` is `DigestSpec` given that fact.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs

public section

/-- Region 2 from `AtDigest` with X20 the digest's place. -/
def DigestSpecX [NativeRustcArm.Host] : Prop :=
  RegionSpec Run.AtDigestX NativeRustcArm.Sphincs.SphincsVerify.b36Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b46Offset ∧ r.AtFors st.data

theorem bytesAt_nil (d : DataMem) (a : BitVec 64) : BytesAt d a [] := fun _ hi ↦ absurd hi (by simp)

/-- **Region 2, the digest.** -/
theorem digest_spec_x [NativeRustcArm.Host] : DigestSpecX := by
  intro r hp hc hpre m hA
  have hlen : r.dg.length = 64 := by
    rw [Run.dg_eq, List.length_append, Run.length_d1, Run.length_d2]
  refine Run.stage r (build_spec r hp hpre hc.1 hA) fun m₁ h₁ ↦
    Run.stage r (hash_spec r hp hpre hc.1 h₁) fun m₂ h₂ ↦
    Run.stage r (join_spec r hp hpre h₂) fun m₃ h₃ ↦ ?_
  obtain ⟨hK, h20, h21, h8, h9, h10, hD⟩ := h₃
  refine Run.stage r (loop_spec r hp hpre hlen (c := 0) ⟨by decide, hK, h8, h9, h10, h20, h21, hD,
    bytesAt_nil _ _⟩) fun m₄ h₄ ↦ ?_
  exact Run.stage r (copy_spec r hp hpre hc.1 h₄) fun m₅ h₅ ↦ words_spec r hp hpre h₅

/-- **`DigestSpec`**, given X20 at `AtDigest`. -/
theorem digest_spec_of [NativeRustcArm.Host]
    (hx : ∀ (r : Run) (m : MachineData), r.AtDigest m → Run.RegIs m .X20 (r.off 22544)) :
    DigestSpec := by
  intro r hp hc hpre m hA
  exact digest_spec_x r hp hc hpre m ⟨hA, hx r m hA⟩

end

end NativeRustcArm.SphincsVerifyProof.Digest
