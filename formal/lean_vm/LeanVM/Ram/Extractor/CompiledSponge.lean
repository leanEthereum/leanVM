module

public import LeanVM.Ram.Extractor.CompiledGraph

/-!
# The fast extractor compiled: the seed, the skeleton's replay

`AS/Fast/Sponge.lean`: the bytecode's words, the seed (EthLib's Keccak-256 over the store's first
forward answers, its closure over the dictionary specialized) and the skeleton's replay through
them.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile bytecodeWordsFC := bytecodeWordsF

ram_compile seedDC := seedD

ram_compile skelReplayDC measure fun _ sk _ ↦ sk.length := skelReplayD

end

end LeanVM.Ram.Extractor
