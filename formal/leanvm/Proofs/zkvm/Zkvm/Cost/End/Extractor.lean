module

public import Zkvm.Cost.End.Budget
public import Zkvm.EndToEnd.KnowledgeSoundness
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import Zkvm.ExperimentVcv
public import Zkvm.Cost.ExtractorVcv
import Zkvm.Cost.Side

/-!
# The extractor's end theorem on the RAM

`extractorComputedByVcv (compile P) = transcriptExtractor` on every input of at most `2^128`
permutation queries whose proof the verifier can accept (`extractorComputedBy_eq`), hence
`KnowledgeSoundnessVcv (extractorComputedByVcv (compile P))` (`knowledgeSoundness_of_facts`), for
any program `P` with the facts its compilation must provide (`ExtractorFacts`) and the stack's facts
(`StackFacts`, from the layout).

Its function `0` runs from the input array to `extractorOutput (transcriptExtractor …)` (the
execution's encoding, nothing where the extraction fails) within `extractorPriceBound`, so within
the statement's budget (`extractor_total_le`);
the output decodes to the extraction (`decodeExecution_encode`).
-/

namespace LeanVM.Ram.End

open Cost.Ram

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Snark
  Common.Parameters
open Cost.Ram.Lang
open Cost.Ram.Lang (MachineProgram encodeValue)
open Common OracleComp

@[expose] public section

/-! ## The extractor's input and output -/

/-- **The extractor's output**: the execution's encoding, nothing where the extraction fails. -/
def extractorOutput {prog : LeanIsaProgram} : Option (Execution prog) → List ℕ
  | some t => Cost.Machine.encode t
  | none => []

theorem getElem_flatMap_encode_two (l : List E) (i : ℕ) (hi : i < l.length) :
    (l.flatMap Cost.Machine.encode)[2 * i]? = some (l[i].limb 0).lane.toNat ∧
      (l.flatMap Cost.Machine.encode)[2 * i + 1]? = some (l[i].limb 1).lane.toNat := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      have := ih i (by simpa using hi)
      have h2 : (Cost.Machine.encode x).length = 2 := rfl
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), h2,
        show 2 * (i + 1) - 2 = 2 * i by omega, show 2 * (i + 1) + 1 - 2 = 2 * i + 1 by omega]
      exact this

theorem length_flatMap_encode {n : ℕ} (mem : Fin n → E) :
    ((List.ofFn mem).flatMap Cost.Machine.encode).length = 2 * n := by
  simp [List.length_flatMap, Cost.Machine.encode, Function.comp_def, List.ofFn_const,
    List.sum_replicate, Nat.mul_comm]

/-- An execution's encoding: `κ`, the `2^κ` words' two limbs, the steps. -/
theorem length_encode_execution {prog : LeanIsaProgram} (t : Execution prog) :
    (Cost.Machine.encode t).length = 2 * 2 ^ t.logMemorySize + 2 := by
  change ((t.logMemorySize :: (List.ofFn t.memory).flatMap Cost.Machine.encode) ++
    [t.stepCount]).length = _
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_flatMap_encode]

/-- **The statement's decoding inverts the encoding.** -/
theorem decodeExecution_encode (prog : LeanIsaProgram) (t : Execution prog) :
    CostMachine.decodeExecution prog (Cost.Machine.encode t) = some t := by
  obtain ⟨κ, mem, steps⟩ := t
  have hl := length_flatMap_encode mem
  change CostMachine.decodeExecution prog (κ :: ((List.ofFn mem).flatMap Cost.Machine.encode ++ [steps])) =
    _
  unfold CostMachine.decodeExecution
  dsimp only
  split
  swap
  · next h => exact absurd (by simp [hl]) h
  simp only [Option.some.injEq, Execution.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun i ↦ ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := getElem_flatMap_encode_two (List.ofFn mem) i (by simp)
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    obtain ⟨_, e0⟩ := List.getElem?_eq_some_iff.1 h0
    obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.1 h1
    simp only [e0, e1, List.getElem_ofFn]
    simp [ofLimbs_limb]
  · rw [List.getElem_append_right (by omega)]
    simp [hl]

theorem decodeExecution_extractorOutput {prog : LeanIsaProgram} (x : Option (Execution prog)) :
    CostMachine.decodeExecution prog (extractorOutput x) = x := by
  cases x with
  | none => rfl
  | some t => exact decodeExecution_encode prog t

/-! ## The facts -/

/-- **The stack's facts** (the layout: the program, the memory and the stack's columns): where
the verifier accepts, the announced stack is from `2^16` to `2^30`, the program and an extracted
execution's memory fit in it. -/
structure StackFacts : Prop where
  stackLog_le : ∀ prog input π, Accepts prog input π →
    CostMachine.announcedStackLog prog π ≤ Pcs.Parameters.Whir.maxLogStack
  stackLog_ge : ∀ prog input π, Accepts prog input π →
    Pcs.Parameters.Whir.minLogStack ≤ CostMachine.announcedStackLog prog π
  logSize_le : ∀ prog input π, Accepts prog input π →
    prog.logSize ≤ CostMachine.announcedStackLog prog π
  logMemory_le : ∀ prog input T π t, Accepts prog input π →
    transcriptExtractor (prog, input) T π = some t →
    t.logMemorySize ≤ CostMachine.announcedStackLog prog π

/-- **What the compiled extractor `P` must provide**: the compilation covers it, its size within
`maxProgramSize`, its static cells and frames below `2^24`; its function `0` runs from the input
array to `extractorOutput (transcriptExtractor …)` at `price`, which, where the verifier accepts
with at most `2^128` queries, is within `extractorPriceBound`. -/
structure ExtractorFacts (P : MachineProgram) where
  supported : RamSupported P = true
  size_le : (compile P).size ≤ Cost.Machine.maxProgramSize
  layout : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24
  price : (prog : LeanIsaProgram) → PublicInput → OracleQueryLog → Proof → ℕ
  spec : ∀ prog input T π, ∃ d, RunsBodyS P 0 Dict.empty
    [encodeValue (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray]
    (encodeValue (extractorOutput (transcriptExtractor (prog, input) T π))) d
    (price prog input T π)
  price_le : ∀ prog input T π, Accepts prog input π → (permutationQueriesVcv T).length ≤ 2 ^ 128 →
    price prog input T π ≤
      extractorPriceBound (CostMachine.announcedStackLog prog π) (permutationQueriesVcv T).length

/-! ## The end theorems -/

variable {P : MachineProgram}

/-- **The compiled extractor's output** within the statement's budget: the extraction's
encoding. -/
theorem output_extractor (F : ExtractorFacts P) (hS : StackFacts) {prog : LeanIsaProgram}
    {input : PublicInput} {T : OracleQueryLog} {π : Proof}
    (hN : (permutationQueriesVcv T).length ≤ 2 ^ 128) (hacc : Accepts prog input π) :
    Cost.Machine.output (compile P)
        (CostMachine.leanVmKnowledgeExtractorBudget (CostMachine.announcedStackLog prog π)
          (permutationQueriesVcv T).length)
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π) =
      some (extractorOutput (transcriptExtractor (prog, input) T π)) := by
  obtain ⟨d, hrun⟩ := F.spec prog input T π
  have hμ := hS.stackLog_le prog input π hacc
  have hM := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (hS.logSize_le prog input π hacc)
  have hn : (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).length ≤
      inputBoundAt (CostMachine.announcedStackLog prog π) (permutationQueriesVcv T).length := by
    have := extractorInput_length_le_at queryPermutation T hacc
    unfold inputBoundAt at *
    omega
  have ho : (extractorOutput (transcriptExtractor (prog, input) T π)).length ≤
      2 * 2 ^ CostMachine.announcedStackLog prog π + 2 := by
    cases ht : transcriptExtractor (prog, input) T π with
    | none => simp [extractorOutput]
    | some t =>
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num)
        (hS.logMemory_le prog input T π t hacc ht)
      rw [extractorOutput, length_encode_execution]
      omega
  have hc := extractor_total_le (P := P) (by have := F.layout; omega)
    (hS.stackLog_ge prog input π hacc) (F.price_le prog input T π hacc hN) hn
    (ho.trans (by omega))
  exact output_of_runsBody F.supported hrun F.size_le
    (extractor_heap_le F.layout hμ hN hn (Nat.le_of_add_right_le hc)) hc

/-- **The extractor the compiled program computes is `transcriptExtractor`** on inputs of at
most `2^128` permutation queries whose proof the verifier can accept. -/
theorem extractorComputedBy_eq (F : ExtractorFacts P) (hS : StackFacts) {prog : LeanIsaProgram}
    {input : PublicInput} {T : OracleQueryLog} {π : Proof}
    (hN : (permutationQueriesVcv T).length ≤ 2 ^ 128) (hacc : Accepts prog input π) :
    extractorComputedByVcv (compile P) (prog, input) T π = transcriptExtractor (prog, input) T π := by
  change (Cost.Machine.output (compile P) _ _).bind (CostMachine.decodeExecution prog) = _
  rw [output_extractor F hS hN hacc]
  exact decodeExecution_extractorOutput _

/-- **Knowledge soundness of the compiled extractor**: it agrees with `transcriptExtractor`
(`knowledgeSoundness_holds_vcv`) on every accepted input of at most `2^128` queries. -/
theorem knowledgeSoundness_of_facts (F : ExtractorFacts P) (hS : StackFacts) :
    KnowledgeSoundnessVcv (extractorComputedByVcv (compile P)) :=
  knowledgeSoundness_of_agree_vcv (fun _ _ _ hN hacc ↦ extractorComputedBy_eq F hS hN hacc)
    knowledgeSoundness_holds_vcv

end

end LeanVM.Ram.End
