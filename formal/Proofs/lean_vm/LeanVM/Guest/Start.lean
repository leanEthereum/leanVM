/-
  LeanVM.Guest.Start

  What both end theorems of the guest start from: the guest's bytecode as the verifier reads it,
  and the public input of a digest.
-/

module

import Security.GuestSoundness
public import LeanVM.Facts.Guest
import LeanVM.Guest.Bytecode
import Clean.Circuit.Basic

/-!
# The run's start

`bytecode` is the guest's stacked bytecode, `2^23` words (`16 · 2^19`), the polynomial
`NodeRelation` and the verifier read; `publicInputOf d` is the public input whose digest is `d`
(`publicDigest_publicInputOf`), and `hdrOf d` its two memory words, `main`'s header.
-/

namespace LeanVM.Guest.End

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

theorem bytecode_length : bytecode.length = 2 ^ 23 := by
  simp [bytecode, bytecodeWords, guest_logSize]

theorem publicDigest_publicInputOf (d : Digest256) : publicInputDigest (publicInputOf d) = d := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _], _ => rfl

end
end LeanVM.Guest.End
