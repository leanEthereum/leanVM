module

public import LeanVM.Ram.Extractor.Lib
public import LeanVM.Ram.Library
public import LeanVM.Ram.Lang.InitLib
public import LeanVM.Protocol.Extraction.AS.Lite
import LeanVM.Ram.Extractor.Rewrites
import LeanVM.Ram.Compiler
public import LeanVM.Protocol.Extraction.AS.Fast.Sponge
public import LeanVM.Ram.Rules.Words
public import LeanVM.Ram.Lang.Rewrite
public import LeanVM.Protocol.Extraction.AS.Fast.Keccak
import Clean.Circuit.Explicit

/-!
# The fast extractor compiled: Keccak-f

Keccak-f[1600] on states as vectors (`keccakFD`, `AS/Fast/Keccak.lean`): each round's θ, ρπ and
χι one `Vector.ofFn`, the round constants and rotations given.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Extraction LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile keccakFDC measure fun _ _ rcs _ ↦ rcs.length := keccakFD

end

end LeanVM.Ram.Extractor

/-!
# The fast extractor compiled: the bytecode's words

`AS/Fast/Sponge.lean`'s bytecode words (`bytecodeWordsF`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

ram_compile bytecodeWordsFC := bytecodeWordsF

end

end LeanVM.Ram.Extractor

/-!
# The fast extractor compiled: the sizes' and the body's decoders

`AS/Lite.lean`'s decoders of the announced sizes (`decSizesL`) and of the opening's trace
(`decBodyL`), and the body's skeleton (`skBodyL`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Protocol.EndToEnd.Sound.skLevels := fun _ _ _ ls ↦ ls.length
ram_measure LeanVM.Protocol.EndToEnd.Sound.decLevelsP := fun _ _ _ ls _ ↦ ls.length

ram_compile decSizesLC := decSizesL

ram_compile skBodyLC := skBodyL

ram_compile decBodyLC := decBodyL

end

end LeanVM.Ram.Extractor
