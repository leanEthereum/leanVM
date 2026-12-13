module

public import Zkvm.Extraction.AgreementSet.Fast.UpTo
public import Zkvm.Cost.Extractor.CompiledDescent
public import Zkvm.Cost.Extractor.CompiledTranscript
public import Zkvm.Cost.Extractor.Rewrites
import Cost.Compiler
import Zkvm.Cost.Extractor.CompiledLift
import Snark.Sponge.KeccakHash

/-!
# The fast extractor compiled: the replay up to the stuck point

`AgreementSet/Fast/UpTo.lean`: the skeleton's replay up to the first permutation the dictionary misses
(`skelReplayUpToD`), the parse of the rest without the sponge
(`skelBlindD`), and the rounds the replay knows (`bodyKnownS`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash Snark.KeccakHash LeanVM.Protocol.Verifier Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound Pcs.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct

@[expose] public section

-- The levels' recursion compiled on demand, by the levels it decreases.
ram_measure LeanVM.Protocol.EndToEnd.Sound.levelsKnown := fun _ _ _ ls _ ↦ ls.length

ram_compile skelReplayUpToDC measure fun _ sk _ _ ↦ sk.length := skelReplayUpToD

ram_compile skelBlindDC measure fun sk _ _ ↦ sk.length := skelBlindD

ram_compile bodyKnownSC := bodyKnownS

end

end LeanVM.Ram.Extractor
