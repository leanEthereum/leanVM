module

public import ProverAsm.Bus.X64.LayoutTables.ContractCallees
public import ProverAsm.Keccak.X64.Verifier
public import ProverAsm.Heavy

/-!
# The verifier's `keccak_f` meets `VerifierKeccakFSpec`

`verifierKeccakF_specIn`: `verifier::hash::keccak_f` (`ProverX64V3Clmul.Verifier.HashKeccakF.code`),
placed anywhere in the program, meets its contract (`VerifierKeccakFSpec`), each step reading only its
frame, the state and the round constants and writing only its frame and the state
(`Keccak.X64.Verifier.keccakF_specIn`); `verifierKeccakF_spec` is the contract, the check dropped.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64
open ProverAsm.Keccak.X64.Scalar (keccakFRdAt keccakFWrAt)

public section
variable [Host] {k : Nat}

/-- **The verifier's `keccak_f` meets its contract, its accesses confined**, placed anywhere in the
program. -/
theorem verifierKeccakF_specIn (hp : Placed ProverX64V3Clmul.Verifier.HashKeccakF.code k) :
    ∀ m, VerifierKeccakFPre m → Eventually
      (Runtime.step1In Host.exe (keccakFRdAt verifierKeccakFStack m) (keccakFWrAt verifierKeccakFStack m))
      (Runtime.RetOf VerifierKeccakFPost m) ⟨m, Kraken.label! verifierKeccakFLabel⟩ :=
  fun _ hpre => Keccak.X64.Verifier.keccakF_specIn hp hpre

/-- **The verifier's `keccak_f` meets its contract**, placed anywhere in the program. -/
theorem verifierKeccakF_spec (hp : Placed ProverX64V3Clmul.Verifier.HashKeccakF.code k) : VerifierKeccakFSpec :=
  fun m hpre => (verifierKeccakF_specIn hp m hpre).ofIn.step1

end

#guard_axioms verifierKeccakF_specIn
#guard_axioms verifierKeccakF_spec

end ProverAsm.Bus.X64.LayoutTables
