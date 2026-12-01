module

public import LeanVM.Ram.Extractor.CompiledDescent
public import LeanVM.Ram.Lang.Flat.Read
public import LeanVM.Ram.Lang.Flat.Encode

/-!
# The compiled code the extractor and the decoder share

The end of the shared chain (`Lib`, `CompiledDecode`, `CompiledTransforms`, `CompiledDescent`,
this module): the run's power table (`powTableD`), and what the decoder calls of the rest,
compiled by `ram_auto`: powers in `K`, a digest from its halves, the flat input's readers and
writer (`readProgram`, `readEs`, `flatE`). The decoder's chain (`Ram/Decoder/Lib.lean`) and the
extractor's (`GraphLib`, `CompiledGraph` onwards: EthLib's store, Keccak-f, the sponge, the
runner, the entry) both build on it, so neither compiles a function the other holds under the
same name. The shared chain registers neither the store's encodings nor Keccak's (`GraphLib`), and
imports neither the store (`Ram/Tables/SpongeStore.lean`) nor the extractor that reads it
(`AS/Lite.lean`, `AS/Fast/Extract.lean`): its library takes the lite layout's decoders from
`AS/LiteLayout.lean`.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Ram.Lang.Flat

@[expose] public section

ram_compile powTableDC measure fun _ _ n _ _ ↦ n := powTableD

ram_auto (@LeanVM.Ram.Lang.Rewrite.powSq K _) LeanVM.Protocol.KeccakHash.digestFromHalves

ram_measure readKs := fun _ n _ ↦ n
ram_measure readU64s := fun _ n _ ↦ n
ram_measure readEs := fun _ n _ ↦ n
ram_measure readDigests := fun _ n _ ↦ n
ram_measure readInstrs := fun _ n _ ↦ n
ram_measure readQueries := fun _ n _ ↦ n
ram_measure readOpenings := fun _ n _ ↦ n
ram_measure readPhases := fun _ n _ ↦ n

ram_auto readProgram readEs flatE

end

end LeanVM.Ram.Extractor
