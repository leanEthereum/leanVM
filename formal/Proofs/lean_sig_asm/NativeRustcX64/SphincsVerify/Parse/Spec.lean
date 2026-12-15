module

public import NativeRustcX64.SphincsVerify.Parse.Assemble

/-!
# The parse (x86-64): `parse_spec : ParseSpec`

From the entry: the prologue (`prologue_spec`), the 17 FORS openings (`open_loop`), the three
layers (`layer0_spec`, `layer1_spec`, `layer2_spec`), and the assembly (`asm_b23` to `asm_b28`);
at `b29` the facts give `AtHMsg`: the key at `40`, the parsed signature at `1568`, the `H_msg`
input at `8344`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

public section

/-- **The parse** (`b0` to `b28`): from the entry, `AtHMsg` at `b29`. -/
theorem parse_spec [Host] : ParseSpec := by
  intro r hp hc _ hpre m hm
  subst hm
  refine Eventually.bind (prologue_spec r hp hpre) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (open_loop r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer0_spec r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer1_spec r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer2_spec r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (asm_b23 r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, hF, hL, hq⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (asm_b24 r hp hpre hc ⟨hF, hL, hq⟩) fun ⟨m, pc⟩ ⟨hpc, hF, hL, hq⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (asm_b25 r hp hpre hc ⟨hF, hL, hq⟩) fun ⟨m, pc⟩ ⟨hpc, hF, hL, hq⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (asm_b26 r hp hpre hc ⟨hF, hL, hq⟩) fun ⟨m, pc⟩ ⟨hpc, hF, hL, hq⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (asm_b27 r hp hpre hc ⟨hF, hL, hq⟩) fun ⟨m, pc⟩ ⟨hpc, hF, hL, hq⟩ ↦ ?_
  simp only at hpc
  subst hpc
  exact asm_b28 r hp hpre hc ⟨hF, hL, hq⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
