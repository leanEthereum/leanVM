module

public import LeanVM.Ram.Decoder.CompiledWhir
public import LeanVM.Ram.Decoder.Walk
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Ram.Decoder.CompiledReplay
import LeanVM.Ram.Decoder.CompiledSigs

/-!
# The fast decoder compiled: a child's walk

`Ram/Decoder/Walk.lean`: a word's and a digest's bytes as literal lists, a phase's pruned bytes
before the back (`prunedK`), the walk of the verifier's skeleton over what a child's frame read (`skelBytesK`), the
skeleton from the bytecode's length (`decoderSkelN`), the children's walks (`kidOutsK`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Compile

@[expose] public section

ram_measure LeanVM.Protocol.Compile.firstFrom := fun _ ops _ ↦ ops.length

ram_rewrite wordBytes_lit
ram_rewrite kToBytes_lit
ram_rewrite digestBytes_lit
ram_rewrite flatMap_kToBytes

ram_compile wordBytesOntoC := wordBytesOnto

ram_compile digestBytesOntoC := digestBytesOnto

ram_compile ksBytesOntoC measure fun l _ ↦ l.length := ksBytesOnto

ram_compile levelFLC measure fun l _ ↦ l.length := levelFL

ram_compile siblingsFLC measure fun h _ _ ↦ h := siblingsFL

ram_compile rowsOntoC measure fun _ _ qs _ ↦ qs.length := rowsOnto

ram_compile prunedKC := prunedK

ram_compile finalExtraFromC measure fun _ _ _ ls ↦ ls.length := finalExtraFrom

ram_compile skWhirFullKC := skWhirFullK

ram_compile decoderSkelNC := decoderSkelN

ram_compile skelBytesKC measure fun sk _ _ _ _ ↦ sk.length := skelBytesK

ram_compile kidOutsKC measure fun _ _ _ _ _ _ _ n _ ↦ n := @kidOutsK

end

end LeanVM.Ram.Decoder
