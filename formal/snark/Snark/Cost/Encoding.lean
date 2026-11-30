module

public import Cost.Encoding
public import Snark.Statement.CostMachine
public import Isa.Parameters.Field

/-!
# Decoding the extractor's output

The encodings the end statement reads (`MachineEncoding`, its instances for the extractor's input
and output, `encodeLeanVmKnowledgeExtractorInput`, `decodeExecution`) are the statement's,
`Snark/Statement/CostMachine.lean`; here, the proof that decoding inverts encoding
(`decodeExecution_enc`).
-/

namespace LeanVM.Cost

open LeanVM LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile

@[expose] public section

theorem decodeE_enc (x : E) : decodeExtensionElement (encodeValue x) = some x := by
  simp only [encodeValue, decodeExtensionElement, Nat.toUInt64_eq, UInt64.ofNat_toNat,
    show ∀ a : K, K.ofLane a.lane = a from fun _ ↦ rfl, ofLimbs_limb]

theorem mapM_decodeE (l : List E) : (l.map encodeValue).mapM decodeExtensionElement = some l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.mapM_cons, decodeE_enc, ih]

/-- **Decoding inverts encoding.** -/
theorem decodeExecution_enc (prog : Semantics.LeanIsaProgram) (t : Execution prog) :
    decodeExecution prog (encodeValue t) = some t := by
  obtain ⟨κ, mem, steps⟩ := t
  have hm : ((Array.ofFn fun i ↦ encodeValue (mem i)).toList.mapM decodeExtensionElement) = some (List.ofFn mem) := by
    have : (List.ofFn fun i ↦ encodeValue (mem i)) = (List.ofFn mem).map encodeValue := by
      rw [List.map_ofFn]; rfl
    rw [Array.toList_ofFn, this, mapM_decodeE]
  show decodeExecution prog (.constructor 0 [.nat κ, .array (Array.ofFn fun i ↦ encodeValue (mem i)), .nat steps]) = _
  simp only [decodeExecution]
  rw [hm]
  simp only [List.length_ofFn, ↓reduceDIte, Option.some.injEq, Execution.mk.injEq, true_and,
    and_true, heq_eq_eq]
  funext i
  simp

end

end LeanVM.Cost
