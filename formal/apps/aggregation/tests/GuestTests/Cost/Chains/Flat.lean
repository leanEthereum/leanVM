import Cost.Library
import Guest.Cost.Rules.Flat
import Zkvm.Cost.Lang.Flat.Read
import Guest.Cost.Lang.Flat.Parse
import Guest.Cost.Lang.Flat.Encode

/-!
# Tests: `ram_compile` on the flat input's readers and the flat encoders

`Zkvm/Cost/Lang/Flat/Read.lean`'s readers and `Zkvm/Cost/Lang/Flat/Encode.lean`'s encoders, under fresh names; a
leanSPHINCS signature's layers read through `layerAt` and the decoder's memory vector, both
compiled by hand (`ram_given`, `Zkvm/Cost/Rules/Flat.lean`).
-/

namespace CostTests.Ram.Chains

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
    ((Cost.Ram.Price.arrSize + Cost.Ram.Price.op Cost.Ram.Lang.PrimitiveOperation.lessThan i a.size +
              if i < a.size then Cost.Ram.Price.arrGet + Cost.Ram.Price.ctor 1 else 0) +
            Cost.Ram.Price.case +
          Option.casesOn a[i]? 0 fun val ↦
            (Cost.Ram.Price.op Cost.Ram.Lang.PrimitiveOperation.add i 1 +
                      Cost.Ram.Auto.LeanVM.Ram.Lang.Flat.readMemory.c0.price val a (i + 1) +
                    Cost.Ram.Price.call 3 +
                  Option.casesOn (readMemory val a (i + 1)) 0 fun val_1 ↦
                    (Prod.casesOn val_1 fun fst snd ↦
                          ((Cost.Ram.Price.arrSize +
                                      Cost.Ram.Price.op Cost.Ram.Lang.PrimitiveOperation.lessThan snd a.size +
                                    if snd < a.size then Cost.Ram.Price.arrGet + Cost.Ram.Price.ctor 1 else 0) +
                                  Cost.Ram.Price.case +
                                Option.casesOn a[snd]? 0 fun val ↦
                                  Cost.Ram.Price.ctor 3 + Cost.Ram.Price.op Cost.Ram.Lang.PrimitiveOperation.add snd 1 +
                                        Cost.Ram.Price.ctor 2 +
                                      Cost.Ram.Price.ctor 1 +
                                    Cost.Ram.Price.fields 1) +
                              Cost.Ram.Price.case +
                            Cost.Ram.Price.fields 2) +
                        Cost.Ram.Price.case +
                      Cost.Ram.Price.fields 1) +
                Cost.Ram.Price.case +
              Cost.Ram.Price.fields 1) +
        Cost.Ram.Price.case +
      Cost.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @readExecutionC.price_eq
/--
info: layerAtC.costSpec : ∀ (P : Cost.Ram.Lang.MachineProgram),
  Cost.Ram.Lang.Includes P layerAtC.costDeps →
    ∀ (σ : Sphincs.Signature) (i : Sphincs.Layer),
      Cost.Ram.RunsBody P layerAtC.costIdx [Cost.Ram.Lang.encodeValue σ, Cost.Ram.Lang.encodeValue i]
        (Cost.Ram.Lang.encodeValue (layerAt σ i)) (layerAtC.price σ i)
-/
#guard_msgs (whitespace := lax) in
#check @layerAtC.costSpec
/--
info: flatSphincsSignatureC.price_eq : ∀ (σ : Sphincs.Signature) (tail : List ℕ),
  flatSphincsSignatureC.price σ tail =
    Cost.Ram.Price.field + Cost.Ram.Price.closure 1 + flatSphincsLayersFromC.price σ 0 tail +
              Cost.Ram.Price.call 3 +
            flatForsFromC.price σ.forsOpening
              (fun a ↦ flatSphincsSignatureC.lam0.price σ a + Cost.Ram.Price.capture 1) 0
              (flatSphincsLayersFrom σ 0 tail) +
          Cost.Ram.Price.call 3 +
        Cost.Ram.Price.ctor 2 +
      Cost.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @flatSphincsSignatureC.price_eq
/--
info: memoryVectorC.costSpec : ∀ (P : Cost.Ram.Lang.MachineProgram),
  Cost.Ram.Lang.Includes P memoryVectorC.costDeps →
    ∀ {κ : ℕ} (L : MemoryImage κ),
      Cost.Ram.RunsBody P memoryVectorC.costIdx [Cost.Ram.Lang.encodeValue κ, Cost.Ram.Lang.encodeValue L]
        (Cost.Ram.Lang.encodeValue (memoryVector L)) (memoryVectorC.price L)
-/
#guard_msgs (whitespace := lax) in
#check @memoryVectorC.costSpec
/--
info: memSizeC.price_eq : ∀ (p : ℕ × MemoryImage 2),
  memSizeC.price p =
    Cost.Ram.Price.field + memoryVectorC.price p.2 + Cost.Ram.Price.call 2 +
      Cost.Ram.Price.arrSize +
      Cost.Ram.Price.body
-/
#guard_msgs (whitespace := lax) in
#check @memSizeC.price_eq

end CostTests.Ram.Chains
