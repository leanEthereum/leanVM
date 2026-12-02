module

public import Zkvm.EndToEnd.Sound.CutXrun
public import Zkvm.Verifier.Cost
public import Zkvm.EndToEnd.Sound.Extractor
import Zkvm.Extraction.Halting
public import Zkvm.PcsBridge.OpeningIface
public import Snark.Extraction.Merkle
public import Zkvm.EndToEnd.Sound.Theorem

/-!
# The agreement-set extractor

`extractAS D prog input H keys F π`, from the adversary's answers `H`, `F` and its proof `π`:

1. the seed (`leanVmSeed_run_option`), on the answers;
2. the cut verifier's replay (`replayU` on `leanVmProgramCut`) from the seed (`startState`), which
   returns the announced layout and rate and the opening's trace, at a state holding the roots
   read;
3. every root's word, inverted through the hash answers on the keys
   (`Extraction.committedWordC`);
4. the descent from the final polynomial (`descendTrace`), each round's near tuple decoded by `D`
   on the agreement set;
5. the stack whose blocks are level 0's tuple's low parts (`tupleStack`,
   `Pcs/Whir/Params/Opening.lean`), run as the list decoder's candidates are
   (`candidateExecution`).

It is the extractor of leanVM's cut (`Snark.cutExtractOn`, `Zkvm/EndToEnd/Instance.lean`),
whose knowledge soundness is the BCS transformation's (`Snark/Compiler/Bcs/Rom.lean`). The
replay reads at most `rootCap` roots.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open Common

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Pcs.Whir.Sound
  Snark Common Common.Parameters
open _root_.Pcs (laneBits)
open LeanVM.Protocol.Compile Snark.Rom LeanVM.Protocol.Verifier Common.Transcript
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir Pcs.Whir.Sound
open LeanVM.Protocol.Whir.Params Pcs.Whir.Params LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Common.KeccakHash

@[expose] public section

/-- The seed of `spongeSeedWith` with answers in `Option`: the bytecode's hash, then the
permutation of the initial state. -/
theorem leanVmSeed_run_option (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (bc : List K) (pd : Digest256) :
    (leanVmSeed bc pd).run H F =
      (H (versionTag ++ bc.flatMap K.toBytes)).bind fun d ↦ F (seedInput d pd) := by
  rcases hH : H (versionTag ++ bc.flatMap K.toBytes) with _ | d <;>
    simp [Seed.run, Seed.hsRun, leanVmSeed, hH, bind, pure]

/-- The state the verifier starts from on the proof `π`, at the seed. -/
def startState (π : Proof) (seed : KeccakState) : VerifierProgramState :=
  ⟨⟨seed, [], none⟩, π.stream, π.openings, []⟩

/-- At most this many roots in a run of the verifier: every commitment costs two quarters. -/
def rootCap : ℕ := leanVmCost / 2

/-! ## The extractor -/

/-- **The agreement-set extractor**, over the near-tuple decoder `D`: from the adversary's
Keccak-256 and Keccak-f answers `H`, `F` and the proof `π`, the seed and the cut verifier's replay
on them, the roots' words through `H`, the descent of the replay's trace, and the run of level 0's
stack. -/
noncomputable def extractAS (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (H : Bytes → Option Digest256) (keys : List Bytes) (F : KeccakState → Option KeccakState)
    (π : Proof) : Option (Execution prog) :=
  ((leanVmSeed (bytecodeWords prog) (publicInputDigest input)).run H F).bind fun seed ↦
  (replayU F (leanVmProgramCut (bytecodeWords prog) (publicInputDigest input))
    (startState π seed)).bind fun r ↦
  if hμ : laneBits ≤ r.1.2.1.1.stackLog then
    if 2 ^ (r.1.2.1.1.stackLog - laneBits) ≤ (codesOf r.1.2.1.1.stackLog r.1.2.1.2 0).n then
      (descendTrace D (codesOf r.1.2.1.1.stackLog r.1.2.1.2)
        (r.2.roots.map fun x ↦ (x.2.1, x.2.2, Extraction.committedWordC H keys x.1 x.2.1 x.2.2))
        r.1.2.2 0).bind fun T ↦
      if hm : T.1 = laneBits then
        Extraction.candidateExecution prog input r.1.2.1.1 (tupleStack hμ (hm ▸ T.2)).values
      else none
    else none
  else none

/-- The candidate execution of a stack read on equal variables is the stack's. -/
theorem candidateExecution_cast {prog : LeanIsaProgram} {input : PublicInput} {L : Verifier.Layout}
    {a b : ℕ} (h : a = b) (q : Column a) :
    Extraction.candidateExecution prog input L (castColumn h q).values =
      Extraction.candidateExecution prog input L q.values := by
  subst h
  rfl

end
end LeanVM.Protocol.EndToEnd.Sound
