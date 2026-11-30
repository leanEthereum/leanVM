import Cost.Library
import Guest.Cost.Rules.Flat
import Snark.Cost.Lang.Flat.Read
import Guest.Cost.Lang.Flat.Parse
import Guest.Cost.Lang.Flat.Encode

/-!
# Tests: `ram_compile` on the flat input's readers and the flat encoders

`Snark/Cost/Lang/Flat/Read.lean`'s readers and `Snark/Cost/Lang/Flat/Encode.lean`'s encoders, under fresh names; a
leanSPHINCS signature's layers read through `layerAt` and the decoder's memory vector, both
compiled by hand (`ram_given`, `Snark/Cost/Rules/Flat.lean`).
-/

namespace LeanVMTests.Ram.Chains

open LeanVM.Ram.Lang LeanVM.Parameters LeanVM.Semantics LeanVM.Ram.Lang.Flat

/-! ## The readers -/

ram_compile readKsC measure fun _ n _ ↦ n := readKs
ram_compile readDigestsC measure fun _ n _ ↦ n := readDigests
ram_compile readInstrsC measure fun _ n _ ↦ n := readInstrs
ram_compile readExecutionC := readExecution

/-! ## The encoders -/

ram_given layerAtC := LeanVM.Ram.layerAt_ramRuns
ram_rewrite layers_eq_layerAt
ram_compile flatBitsFromC measure fun _ n _ i _ ↦ n - i := @flatBitsFrom
ram_compile flatMemoryFromC measure fun n _ i _ ↦ n - i := @flatMemoryFrom
ram_compile flatExecutionC := @flatExecution
ram_compile flatForsFromC measure fun _ i _ ↦ Sphincs.forsTreeCount - i := flatForsFrom
ram_compile flatSphincsLayersFromC measure fun _ i _ ↦ Sphincs.layerCount - i :=
  flatSphincsLayersFrom
ram_compile flatSphincsSignatureC := flatSphincsSignature

/-! ## The memory vector -/

ram_given memoryVectorC := LeanVM.Ram.memoryVector_ramRuns

/-- A function of the memory vector: `memoryVectorC` called on the memory, held as data. -/
def memSize (p : ℕ × MemoryImage 2) : ℕ := (LeanVM.Ram.Lang.Flat.memoryVector p.2).toArray.size
ram_compile memSizeC := memSize

/--
info: readExecutionC.price_eq : ∀ (prog : LeanIsaProgram) (a : Array ℕ) (i : ℕ),
  readExecutionC.price prog a i =
    ((LeanVM.Ram.Price.arrSize + LeanVM.Ram.Price.op PrimitiveOperation.lessThan i a.size +
              if i < a.size then LeanVM.Ram.Price.arrGet + LeanVM.Ram.Price.ctor 1 else 0) +
            LeanVM.Ram.Price.case +
          Option.casesOn a[i]? 0 fun val ↦
            (LeanVM.Ram.Price.op PrimitiveOperation.add i 1 +
                      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Flat.readMemory.c0.price val a (i + 1) +
                    LeanVM.Ram.Price.call 3 +
                  Option.casesOn (readMemory val a (i + 1)) 0 fun val_1 ↦
                    (Prod.casesOn val_1 fun fst snd ↦
                        ((LeanVM.Ram.Price.arrSize + LeanVM.Ram.Price.op PrimitiveOperation.lessThan
                          snd a.size +
                        if snd < a.size then LeanVM.Ram.Price.arrGet + LeanVM.Ram.Price.ctor 1 else
                          0) +
                        LeanVM.Ram.Price.case +
                        Option.casesOn a[snd]? 0 fun val ↦
                        LeanVM.Ram.Price.ctor 3 + LeanVM.Ram.Price.op PrimitiveOperation.add snd 1 +
                        LeanVM.Ram.Price.ctor 2 +
                        LeanVM.Ram.Price.ctor 1 +
                        LeanVM.Ram.Price.fields 1) +
                        LeanVM.Ram.Price.case +
                        LeanVM.Ram.Price.fields 2) +
                        LeanVM.Ram.Price.case +
                      LeanVM.Ram.Price.fields 1) +
                LeanVM.Ram.Price.case +
              LeanVM.Ram.Price.fields 1) +
        LeanVM.Ram.Price.case +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @readExecutionC.price_eq
/--
info: layerAtC.costSpec : ∀ (P : MachineProgram),
  Includes P layerAtC.costDeps →
    ∀ (σ : Sphincs.Signature) (i : Sphincs.Layer),
      LeanVM.Ram.RunsBody P layerAtC.costIdx [encodeValue σ, encodeValue i] (encodeValue (layerAt σ
        i))
        (layerAtC.price σ i)
-/
#guard_msgs (whitespace := lax) in
#check @layerAtC.costSpec
/--
info: flatSphincsSignatureC.price_eq : ∀ (σ : Sphincs.Signature) (tail : List ℕ),
  flatSphincsSignatureC.price σ tail =
    LeanVM.Ram.Price.field + LeanVM.Ram.Price.closure 1 + flatSphincsLayersFromC.price σ 0 tail +
              LeanVM.Ram.Price.call 3 +
            flatForsFromC.price σ.forsOpening
              (fun a ↦ flatSphincsSignatureC.lam0.price σ a + LeanVM.Ram.Price.capture 1) 0
              (flatSphincsLayersFrom σ 0 tail) +
          LeanVM.Ram.Price.call 3 +
        LeanVM.Ram.Price.ctor 2 +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @flatSphincsSignatureC.price_eq
/--
info: memoryVectorC.costSpec : ∀ (P : MachineProgram),
  Includes P memoryVectorC.costDeps →
    ∀ {κ : ℕ} (L : MemoryImage κ),
      LeanVM.Ram.RunsBody P memoryVectorC.costIdx [encodeValue κ, encodeValue L] (encodeValue
        (memoryVector L))
        (memoryVectorC.price L)
-/
#guard_msgs (whitespace := lax) in
#check @memoryVectorC.costSpec
/--
info: memSizeC.price_eq : ∀ (p : ℕ × MemoryImage 2),
  memSizeC.price p =
    LeanVM.Ram.Price.field + memoryVectorC.price p.2 + LeanVM.Ram.Price.call 2 +
      LeanVM.Ram.Price.arrSize +
      LeanVM.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @memSizeC.price_eq

end LeanVMTests.Ram.Chains
