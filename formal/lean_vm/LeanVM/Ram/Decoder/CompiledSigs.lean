module

public import LeanVM.Ram.Decoder.CompiledWhir
public import LeanVM.Ram.Decoder.CompiledFlat
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Ram.Decoder.CompiledReplay

/-!
# The fast decoder compiled: the signatures, the DA matrix, the hints

`Guest/DecodeR/Main.lean`, `Sphincs.lean`, `Da.lean`: a raw leanXMSS and leanSPHINCS check off
their frames and the rows index (`xmssCheckR`, `sphincsCheckR`), the direct DA check's matrix
(`dvWitR`), the batching's hints (`aggHintsR`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Guest.DecodeR.logGTList := fun _ _ xs ↦ xs.length
ram_measure LeanVM.Guest.DecodeR.xChainsR := fun _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.xSibsR := fun _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.forsSecretsR := fun _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.forsSibsR := fun _ _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.forsPathsR := fun _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.spChainsR := fun _ _ _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.spSibsR := fun _ _ _ _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.layersR := fun _ _ _ _ _ _ _ n _ ↦ n
ram_measure dvRowR := fun _ _ _ _ _ _ _ _ n ↦ n
ram_measure dvRowsR := fun _ _ _ _ _ _ _ n ↦ n

/-- A word's eight bytes before `tl`: a word's bytes and a cell's, written out, so that the
readers here and the children's walks (`Ram/Decoder/CompiledWalk.lean`) share one compiled body. -/
def wordBytesOnto (w : UInt64) (tl : List UInt8) : List UInt8 :=
  (w >>> 0).toUInt8 :: (w >>> 8).toUInt8 :: (w >>> 16).toUInt8 :: (w >>> 24).toUInt8 ::
    (w >>> 32).toUInt8 :: (w >>> 40).toUInt8 :: (w >>> 48).toUInt8 :: (w >>> 56).toUInt8 :: tl

/-- A word's bytes, written out. -/
theorem wordBytes_lit (w : UInt64) : LeanVM.Protocol.KeccakHash.wordBytes w = wordBytesOnto w [] :=
  rfl

/-- A `K` word's bytes, written out. -/
theorem kToBytes_lit (a : K) : K.toBytes a = wordBytesOnto a.lane [] :=
  rfl

ram_rewrite wordBytes_lit
ram_rewrite kToBytes_lit

ram_compile wordBytesOntoC := wordBytesOnto

ram_compile xmssCheckRC := @xmssCheckR

ram_compile sphincsCheckRC := @sphincsCheckR

ram_compile dvWitRC := @dvWitR

ram_compile aggHintsRC := @aggHintsR

end

end LeanVM.Ram.Decoder
