module

public import NativeRustcArm.SphincsVerify.Basic

/-!
# `sphincs_verify` from its regions

The regions' statements (`ParseSpec`, `DigestSpec`, `ForsSpec`, `LayersSpec`) compose: from the
entry the machine inevitably returns `sphincsVerifyBytes` of the raw input bytes (`run_correct`).
`forsSpec_of` composes `ForsSpec` from its two halves.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs

public section

namespace Run

variable (r : Run)

/-- Verification is the layers' from the FORS key. -/
theorem sphincsVerifyBytes_eq :
    sphincsVerifyBytes r.pkBytes r.msgBytes r.sigBytes = r.resultFrom 0 r.forsPk := by
  have hL : layersFrom (PublicKey.fromBytes r.pkBytes).pkSeed
      (messageDigest (PublicKey.fromBytes r.pkBytes) (Signature.fromBytes r.sigBytes).randomizer
        r.msgBytes).1 (Signature.fromBytes r.sigBytes) [0, 1, 2]
      (forsRecover (PublicKey.fromBytes r.pkBytes).pkSeed
        (messageDigest (PublicKey.fromBytes r.pkBytes)
          (Signature.fromBytes r.sigBytes).randomizer r.msgBytes).1
        (messageDigest (PublicKey.fromBytes r.pkBytes)
          (Signature.fromBytes r.sigBytes).randomizer r.msgBytes).2
        (Signature.fromBytes r.sigBytes).fors) =
      layersFrom r.seed r.idx r.sig (List.range' 0 (3 - 0)) r.forsPk := rfl
  unfold sphincsVerifyBytes verify resultFrom
  rw [hL]
  cases layersFrom r.seed r.idx r.sig (List.range' 0 (3 - 0)) r.forsPk <;> rfl

end Run

variable [NativeRustcArm.Host]

/-- A region's conclusion at a state with its pc. -/
theorem at_pc {r : Run} {j : Nat} {P : MachineData → Prop} {Q : MachineState → Prop}
    (h : ∀ m, P m → Eventually (step1 NativeRustcArm.Host.exe) Q ⟨m, r.pc j⟩) :
    ∀ st : MachineState, st.pc = r.pc j ∧ P st.data → Eventually (step1 NativeRustcArm.Host.exe) Q st := by
  rintro ⟨m, pc⟩ ⟨hpc, hm⟩
  cases hpc
  exact h m hm

/-- FORS from its trees and its key. -/
theorem forsSpec_of (ht : ForsTreesSpec) (hk : ForsKeySpec) : ForsSpec := by
  intro r hp hc hpre m hm
  exact Eventually.bind (ht r hp hc hpre m hm) (at_pc fun m' hm' ↦ hk r hp hc hpre m' hm')

/-- **`sphincs_verify` from its regions**: from the entry the machine inevitably returns
`sphincsVerifyBytes` of the raw input bytes. -/
theorem run_correct (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : AllCallees)
    (hpre : r.Pre) (h1 : ParseSpec) (h2 : DigestSpec) (h3 : ForsSpec) (h4 : LayersSpec) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (r.Done (sphincsVerifyBytes r.pkBytes r.msgBytes r.sigBytes))
      ⟨r.m0, NativeRustcArm.Host.addrOf r.k⟩ := by
  have e1 := h1 r hp hc hpre r.m0 rfl
  rw [Sphincs.SphincsVerify.b0Offset, Nat.add_zero] at e1
  refine Eventually.bind e1 (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (h2 r hp hc hpre m hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (h3 r hp hc hpre m hm) (at_pc fun m hm ↦ ?_)
  rw [r.sphincsVerifyBytes_eq]
  exact h4 r hp hc hpre m hm

end

end NativeRustcArm.SphincsVerifyProof
