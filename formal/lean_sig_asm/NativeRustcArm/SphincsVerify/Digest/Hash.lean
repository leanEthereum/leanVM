module

public import NativeRustcArm.SphincsVerify.Digest.Build
public import NativeRustc.HashBytes

/-!
# `H_msg`: `b28`

`b28` calls `keccak256::hash` on the 132 input bytes at `13520`: the digest `H_msg` (`Run.dg`) at
`12872` (`Hashed`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **After `b28`**: what the digest keeps, X21, X23 and X25, `H_msg` at `12872`. -/
def Hashed (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X21 (r.off 12872) ∧ Run.RegIs m .X23 (r.off 13520) ∧
    Run.RegIs m .X25 (r.off 6464) ∧ BytesAt m.dmem (r.off 12872) r.dg

end

public section

theorem Run.length_dg (r : Run) : r.dg.length = 32 := NativeRustc.length_hashBytes _

variable [NativeRustcArm.Host]

/-- **`b28`**: `H_msg`. -/
theorem hash_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hB : Built r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b29Offset ∧ Hashed r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b28Offset⟩ := by
  obtain ⟨hK, h21, h23, h25, hIn⟩ := hB
  have lin := Run.length_dInput r
  refine Run.hashCallD r hp hpre hc Sphincs.SphincsVerify.b28_in_code
    (j' := Sphincs.SphincsVerify.b29Offset) (by decide) run_b28 (by decide) hK (knownOK_nil m)
    (o := 12872) (d := 13520) (n := 132) rfl rfl rfl (by decide) ⟨by decide, by decide⟩
    (by decide) (bs := r.dInput) lin fun m₁ hm₁ hK₁ hkb ↦
      ⟨hkb 13520 _ (by omega) (by rw [lin]; decide) hIn, fun m₂ hK₂ hS₂ hkc₂ hH₂ ↦ .done _
        ⟨rfl, hK₂, regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h21),
          regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h23),
          regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h25), hH₂⟩⟩

end

end NativeRustcArm.SphincsVerifyProof.Digest
