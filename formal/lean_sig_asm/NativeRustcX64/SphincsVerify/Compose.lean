module

public import NativeRustcX64.SphincsVerify.Spec

/-!
# `sphincs_verify` from its regions

The regions' statements (`ParseSpec`, `DigestSpec`, `ForsSpec`, `LayersSpec`) compose: from the
entry the machine inevitably returns `sphincsVerifyBytes` of the raw input bytes (`run_correct`).
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs

public section

namespace Run

/-- Verification is the layers' from the FORS key. -/
theorem sphincsVerifyBytes_eq (r : Run) :
    sphincsVerifyBytes r.pkB r.msgB r.sigB = r.resultFrom 0 r.forsPk := rfl

end Run

variable [Host]

/-- A region's conclusion at a state with its pc. -/
theorem at_pc {r : Run} {j : Nat} {P : MachineData → Prop} {Q : MachineState → Prop}
    (h : ∀ m, P m → Eventually (step1 Host.exe) Q ⟨m, r.pc j⟩) :
    ∀ st : MachineState, st.pc = r.pc j ∧ P st.data → Eventually (step1 Host.exe) Q st := by
  rintro ⟨m, pc⟩ ⟨hpc, hm⟩
  cases hpc
  exact h m hm

/-- **`sphincs_verify` from its regions**: from the entry the machine inevitably returns
`sphincsVerifyBytes` of the input buffers. -/
theorem run_correct (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hl : LayerCallees) (hk : DfKept) (hpre : r.Pre) (h1 : ParseSpec) (h2 : DigestSpec)
    (h3 : ForsSpec) (h4 : LayersSpec) :
    Eventually (step1 Host.exe) (r.Done (sphincsVerifyBytes r.pkB r.msgB r.sigB))
      ⟨r.m0, Host.addrOf r.k⟩ := by
  have e1 := Eventually.dfKept hk (h1 r hp hc hk hpre r.m0 rfl)
  rw [Sphincs.SphincsVerify.b0Offset, Nat.add_zero] at e1
  refine Eventually.bind e1 fun st ⟨⟨hpc, hm⟩, hd⟩ ↦ ?_
  obtain ⟨m, pc⟩ := st
  cases hpc
  refine Eventually.bind (h2 r hp hc hk hpre m ⟨hm, hd.trans hpre.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (h3 r hp hc hk hpre m hm) (at_pc fun m hm ↦ ?_)
  rw [r.sphincsVerifyBytes_eq]
  exact h4 r hp hc hl hk hpre m hm

end

end NativeRustcX64.SphincsVerifyProof
