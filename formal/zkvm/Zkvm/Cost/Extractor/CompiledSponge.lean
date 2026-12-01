module

public import LeanVM.Ram.LangVm
public import LeanVM.Ram.Extractor.CompiledKeccak

/-!
# The fast extractor compiled: the forward answers, the seed, the skeleton's replay

`AS/Fast/Forward.lean` and `AS/Fast/Sponge.lean`: the transcript's first forward answers into the
dictionary (`fwdIndexD`), the bytecode's words, the seed (Keccak-256 through the answers) and the
skeleton's replay through them.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile fwdIndexDC measure fun qs _ ↦ qs.length := fwdIndexD

ram_compile bytecodeWordsFC := bytecodeWordsF

ram_compile seedDC := seedD

ram_compile skelReplayDC measure fun _ sk _ ↦ sk.length := skelReplayD

end

end LeanVM.Ram.Extractor
