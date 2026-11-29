module

public import LeanVM.Cost.AS.Top
public import LeanVM.Cost.Decoder.Top
public import LeanVM.Cost.Flat.Read
public import LeanVM.Cost.Flat.Encode
public import LeanVM.Cost.Flat.Rules

/-!
# The flat inputs' parsers and the flat encoders, compiled

The readers of `Cost/Flat/Read.lean` and the encoders of `Cost/Flat/Encode.lean`, compiled with
`cost_compile` past both compiled chains (the agreement-set extractor's, `Cost/AS/Top.lean`, and
the guest decoder's, `Cost/Decoder/Top.lean`), so that their indices are free in both programs:

* `parseExtractorInputC` (`readExtractorInput`), `flatExecutionC` (`Flat.flatExecution`), for the
  extractor's program;
* `parseDecoderInputC` (`readDecoderInput`), `flatDecodingC` (`Flat.flatDecoding`), for the
  decoder's.

A later `cost_compile` of a function calling `parseExtractorInput` or `parseDecoderInput` calls
these (`cost_rewrite parseExtractorInput_eq`, `parseDecoderInput_eq`), as it calls the encoders.
Their bodies call only each other and two functions both chains already hold at the same index
(`List.length`, `Sphincs.layerHeight`).

Each helper is compiled by name, leaves first (`readKC`, `flatEC`, …), so that the price bounds
(`Cost/Flat/ParsePrice.lean`, `Cost/Flat/EncodePrice.lean`) cite stable names. A leanSPHINCS
signature's layer is read through `layerAt` (`Cost/Flat/Rules.lean`).
-/

namespace LeanVM.Cost.Flat

open LeanVM.Cost LeanVM.Parameters LeanVM.Semantics

public section

/-! ## The readers -/

cost_compile readU64C := readU64

cost_compile readKC := readK

cost_compile readBoolC := readBool

cost_compile readEC := readE

cost_compile readKsC measure fun _ n _ ↦ n := readKs

cost_compile readU64sC measure fun _ n _ ↦ n := readU64s

cost_compile readEsC measure fun _ n _ ↦ n := readEs

cost_compile readK4C := readK4

cost_compile readStateC := readState

cost_compile readDigestC := readDigest

cost_compile readDigestsC measure fun _ n _ ↦ n := readDigests

cost_compile readMemoryC := readMemory

cost_compile readDerefC := readDeref

cost_compile readKOutC := readKOut

cost_compile readK3C := readK3

cost_compile readKeccakC := readKeccak

cost_compile readInstrC := readInstr

cost_compile readInstrsC measure fun _ n _ ↦ n := readInstrs

cost_compile readProgramC := readProgram

cost_compile readQueryC := readQuery

cost_compile readQueriesC measure fun _ n _ ↦ n := readQueries

cost_compile readOpeningC := readOpening

cost_compile readOpeningsC measure fun _ n _ ↦ n := readOpenings

cost_compile readPhasesC measure fun _ n _ ↦ n := readPhases

cost_compile readProofC := readProof

cost_compile readExecutionC := readExecution

-- the extractor's input
cost_compile parseExtractorInputC := readExtractorInput

-- the decoder's input
cost_compile parseDecoderInputC := readDecoderInput

-- the readable parsers, through the readers
cost_rewrite parseExtractorInput_eq

cost_rewrite parseDecoderInput_eq

/-! ## The encoders -/

cost_layer_at layerAtC

cost_rewrite layers_eq_layerAt

cost_compile flatEC := flatE

cost_compile flatBitsFromC measure fun _ n _ i _ ↦ n - i := @flatBitsFrom

cost_compile flatMemoryFromC measure fun n _ i _ ↦ n - i := @flatMemoryFrom

cost_compile flatDigestC := flatDigest

cost_compile flatExecutionC := @flatExecution

cost_compile flatEsC measure fun l _ ↦ l.length := flatEs

cost_compile flatKsC measure fun l _ ↦ l.length := flatKs

cost_compile flatDigestsC measure fun l _ ↦ l.length := flatDigests

cost_compile flatEPairsC measure fun l _ ↦ l.length := flatEPairs

cost_compile flatRowsC measure fun l _ ↦ l.length := flatRows

cost_compile flatXmssClaimC := flatXmssClaim

cost_compile flatSphincsClaimC := flatSphincsClaim

cost_compile flatXmssClaimsC measure fun l _ ↦ l.length := flatXmssClaims

cost_compile flatSphincsClaimsC measure fun l _ ↦ l.length := flatSphincsClaims

cost_compile flatStatementC := flatStatement

cost_compile flatOpeningC := flatOpening

cost_compile flatOpeningsC measure fun l _ ↦ l.length := flatOpenings

cost_compile flatPhasesC measure fun l _ ↦ l.length := flatPhases

cost_compile flatProofC := flatProof

cost_compile flatChildrenC measure fun l _ ↦ l.length := flatChildren

cost_compile flatXmssLayerC := flatXmssLayer

cost_compile flatXmssLayersFromC measure fun _ i _ ↦ LeanXmss.layerCount - i := flatXmssLayersFrom

cost_compile flatXmssSignatureC := flatXmssSignature

cost_compile flatForsFromC measure fun _ i _ ↦ Sphincs.forsTreeCount - i := flatForsFrom

cost_compile flatSphincsLayerC := @flatSphincsLayer

cost_compile flatSphincsLayersFromC measure fun _ i _ ↦ Sphincs.layerCount - i :=
  flatSphincsLayersFrom

cost_compile flatSphincsSignatureC := flatSphincsSignature

cost_compile flatXmssRawsC measure fun l _ ↦ l.length := flatXmssRaws

cost_compile flatSphincsRawsC measure fun l _ ↦ l.length := flatSphincsRaws

cost_compile flatDaMatrixC := flatDaMatrix

cost_compile flatHintsC := flatHints

cost_compile flatWitnessC := flatWitness

-- a decoding
cost_compile flatDecodingC := flatDecoding

end

end LeanVM.Cost.Flat
