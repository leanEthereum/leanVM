module

public import Snark.FiatShamir.Rpm.Duplex
public import Zkvm.Verifier.Cost
public import Snark.FiatShamir.Compile.Rom.Complete
public import Zkvm.FiatShamir.WithHash

/-!
# leanVM's runs obey the duplex discipline

leanVM's seeding, verifier and honest run keep the duplex discipline of
`Snark/FiatShamir/Rpm/Duplex.lean` (`duplexVm_verifier`, `duplexVm_romHonestComp`).
-/

@[expose] public section

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

open LeanVM.Prover (Tree buildTreeWithHash parentsWithHash levelsWithHash searchM findNonceM)

open OracleComp OracleSpec

theorem hOnly_fiatShamirIvWith (bytecode : List K) :
    HOnly (fiatShamirIvWithHash callKeccak256 bytecode) := by
  simp only [fiatShamirIvWithHash]
  exact hOnly_queryH _

theorem duplexP_seedWith (bytecode : List K) (publicInput : Digest256) (h : List KeccakState) :
    DuplexP (seedWithHash callKeccak256 callKeccakF1600 bytecode publicInput) h fun seed h' ↦ seed ∈ h' := by
  simp only [seedWithHash]
  refine ((hOnly_fiatShamirIvWith bytecode).duplexP h).bind fun iv h' hh ↦ ?_
  subst hh
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_seedInput _ _ _, fun y ↦ List.mem_cons_self⟩

/-- **The verifier follows the duplex discipline.** -/
theorem duplexVm_verifier (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    DuplexVm (verifierWithHash callKeccak256 callKeccakF1600 prog input proof) [] := by
  rw [duplexVm_iff_duplexP]
  change DuplexP (verifyWithHash callKeccak256 callKeccakF1600 (bytecodeWords prog) (publicInputDigest input) proof) [] _
  simp only [verifyWithHash]
  exact (duplexP_seedWith _ _ []).bind fun seed h' hs ↦ duplexP_runProof _ hs _

/-- **The specification's honest prover of any strategy follows the duplex discipline.** -/
theorem duplexVm_romHonestComp (prog : LeanIsaProgram) (input : PublicInput) (S : Strategy)
    (fuel : ℕ) :
    DuplexVm (Rom.honestComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S fuel) [] := by
  rw [duplexVm_iff_duplexP]
  simp only [Rom.honestComp, seedRun_leanVmSeed, proveM, bind_assoc]
  exact (duplexP_seedWith _ _ []).bind fun seed h' hs ↦
    (duplexP_proveFromM _ _ _ _ _ _ _ hs).bind fun _ _ _ ↦ trivial

end LeanVM.Rpm

end
