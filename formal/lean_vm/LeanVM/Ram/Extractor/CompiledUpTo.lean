module

public import LeanVM.Protocol.Extraction.AS.Fast.UpTo
public import LeanVM.Ram.Extractor.CompiledDescent
public import LeanVM.Ram.Extractor.CompiledTranscript
public import LeanVM.Ram.Extractor.Rewrites
import LeanVM.Ram.Compiler
import LeanVM.Ram.Extractor.CompiledLift

/-!
# The fast extractor compiled: the replay up to the stuck point

`AS/Fast/UpTo.lean`: the skeleton's replay up to the first permutation the dictionary misses
(`skelReplayUpToD`), the parse of the rest without the sponge
(`skelBlindD`), and the rounds the replay knows (`bodyKnownS`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

-- The levels' recursion compiled on demand, by the levels it decreases.
ram_measure LeanVM.Protocol.EndToEnd.Sound.levelsKnown := fun _ _ _ ls _ ↦ ls.length

ram_compile skelReplayUpToDC measure fun _ sk _ _ ↦ sk.length := skelReplayUpToD

ram_compile skelBlindDC measure fun sk _ _ ↦ sk.length := skelBlindD

ram_compile bodyKnownSC := bodyKnownS

end

end LeanVM.Ram.Extractor
