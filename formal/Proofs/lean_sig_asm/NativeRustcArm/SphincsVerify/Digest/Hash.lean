module

public import NativeRustcArm.SphincsVerify.Digest.Build
public import NativeRustc.HashBytes

/-!
# `H_msg`: `b28`

`b28` builds the 120 input bytes and calls `keccak256::hash` on their copy at `16056`: the digest
`H_msg` (`Run.dg`) at `15256` (`Hashed`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

public section

variable [NativeRustcArm.Host]

/-- **`b28`**: `H_msg`. -/
theorem hash_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hA : r.AtDigest m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b29Offset ∧ Hashed r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b28Offset⟩ :=
  Run.stage r (build_a r hp hpre hA) fun _ h ↦ build_b r hp hpre hc h

end

end NativeRustcArm.SphincsVerifyProof.Digest
