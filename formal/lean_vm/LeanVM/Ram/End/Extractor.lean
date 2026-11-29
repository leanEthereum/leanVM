module

public import LeanVM.Ram.End.Budget
public import LeanVM.Protocol.KnowledgeSoundness
public import LeanVM.Ram.Side
public import LeanVM.Ram.InputBound
import LeanVM.Facts.Encode

/-!
# The extractor's end theorem on the RAM

`extractorComputedBy (compile P) = transcriptExtractor` on every input of at most `2^128`
permutation queries whose proof the verifier can accept (`extractorComputedBy_eq`), hence
`KnowledgeSoundness (extractorComputedBy (compile P))` (`knowledgeSoundness_of_facts`), for any
program `P` with the facts its compilation must provide (`ExtractorFacts`) and the stack's facts
(`StackFacts`, from the layout).

Its function `0` runs from the input array to `extractorOutput (transcriptExtractor …)` (the
execution's encoding, nothing where the extraction fails) at a price within the components'
bounds, so within the draft budget (`extractor_total_le`), itself within the statement's
(`extractorBudget_le_statement`); the output decodes to the extraction (`decodeExecution_encode`).
-/

namespace LeanVM.Ram.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Cost (MachineProgram encodeValue)
open Common OracleComp

@[expose] public section

/-! ## The extractor's input and output -/

/-- The verifier can accept `π` (`true` is a possible verdict, over some answers). -/
abbrev Accepts (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) : Prop :=
  true ∈ support (leanVmVerifier queryPermutation prog input π)

/-- **The extractor's output**: the execution's encoding, nothing where the extraction fails. -/
def extractorOutput {prog : LeanIsaProgram} : Option (Execution prog) → List ℕ
  | some t => Machine.encode t
  | none => []

theorem getElem_flatMap_encode_two (l : List E) (i : ℕ) (hi : i < l.length) :
    (l.flatMap Machine.encode)[2 * i]? = some (l[i].limb 0).lane.toNat ∧
      (l.flatMap Machine.encode)[2 * i + 1]? = some (l[i].limb 1).lane.toNat := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      have := ih i (by simpa using hi)
      have h2 : (Machine.encode x).length = 2 := rfl
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), h2,
        show 2 * (i + 1) - 2 = 2 * i by omega, show 2 * (i + 1) + 1 - 2 = 2 * i + 1 by omega]
      exact this

theorem length_flatMap_encode {n : ℕ} (mem : Fin n → E) :
    ((List.ofFn mem).flatMap Machine.encode).length = 2 * n := by
  simp [List.length_flatMap, Machine.encode, Function.comp_def, List.ofFn_const,
    List.sum_replicate, Nat.mul_comm]

/-- An execution's encoding: `κ`, the `2^κ` words' two limbs, the steps. -/
theorem length_encode_execution {prog : LeanIsaProgram} (t : Execution prog) :
    (Machine.encode t).length = 2 * 2 ^ t.logMemorySize + 2 := by
  change ((t.logMemorySize :: (List.ofFn t.memory).flatMap Machine.encode) ++
    [t.stepCount]).length = _
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_flatMap_encode]

/-- **The statement's decoding inverts the encoding.** -/
theorem decodeExecution_encode (prog : LeanIsaProgram) (t : Execution prog) :
    Machine.decodeExecution prog (Machine.encode t) = some t := by
  obtain ⟨κ, mem, steps⟩ := t
  have hl := length_flatMap_encode mem
  change Machine.decodeExecution prog (κ :: ((List.ofFn mem).flatMap Machine.encode ++ [steps])) =
    _
  unfold Machine.decodeExecution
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
    Machine.decodeExecution prog (extractorOutput x) = x := by
  cases x with
  | none => rfl
  | some t => exact decodeExecution_encode prog t

/-- The input's program: its log-size and `12` numbers an instruction at most. -/
theorem length_encode_program_le (p : LeanIsaProgram) :
    (Machine.encode p).length ≤ 1 + 12 * 2 ^ p.logSize := by
  change ([p.logSize] ++ (List.ofFn p.instructions).flatMap Machine.encode).length ≤ _
  rw [List.length_append, List.length_flatMap]
  have := List.sum_le_length_nsmul
    ((List.ofFn p.instructions).map fun x ↦ (Machine.encode x).length) 12 (by
      simp only [List.mem_map, List.mem_ofFn]
      rintro _ ⟨x, _, rfl⟩
      cases x <;> simp [Machine.encode_E, Machine.encode_fun, Machine.encode_derefMode,
        Machine.encode_keccakOutputCells])
  simp only [List.length_map, List.length_ofFn, smul_eq_mul] at this
  simp only [List.length_singleton]
  omega

/-- **The extractor's input at the program's size**: at most `inputBoundAt ℓ N` numbers where
the verifier accepts, `ℓ` the program's log-size. -/
theorem extractorInput_length_le {prog : LeanIsaProgram} {input : PublicInput} {π : Proof}
    (T : OracleQueryLog) (h : Accepts prog input π) :
    (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length ≤
      inputBoundAt prog.logSize (permutationQueries T).length := by
  have hp := length_encode_program_le prog
  have hi : (Machine.encode input).length = 4 := by simp [Machine.encode]
  have hq : (Machine.encode (permutationQueries T)).length ≤
      1 + (permutationQueries T).length * 51 := by
    rw [Machine.encode_list, List.length_cons, List.length_flatMap]
    have := List.sum_le_length_nsmul
      ((permutationQueries T).map fun q ↦ (Machine.encode q).length) 51 (by
        simp only [List.mem_map]
        rintro _ ⟨⟨q | q, y⟩, _, rfl⟩ <;> simp [Machine.encode])
    simp only [List.length_map, smul_eq_mul] at this
    omega
  have hπ := Ram.encode_proof_length_le queryPermutation h
  unfold Machine.encodeLeanVmKnowledgeExtractorInput inputBoundAt
  simp only [List.length_append]
  omega

/-! ## The facts -/

/-- **The stack's facts** (the layout: the program, the memory and the stack's columns): where
the verifier accepts, the announced stack is at most `2^30`, the program and an extracted
execution's memory fit in it. -/
structure StackFacts : Prop where
  stackLog_le : ∀ prog input π, Accepts prog input π → Machine.announcedStackLog prog π ≤ 30
  logSize_le : ∀ prog input π, Accepts prog input π →
    prog.logSize ≤ Machine.announcedStackLog prog π
  logMemory_le : ∀ prog input T π t, Accepts prog input π →
    transcriptExtractor prog input T π = some t →
    t.logMemorySize ≤ Machine.announcedStackLog prog π

/-- **What the compiled extractor `P` must provide**: the compilation covers it, its size within
the bound, its static cells and frames below `2^24`; its function `0` runs from the input array to
`extractorOutput (transcriptExtractor …)` at `price`, which, where the verifier accepts with at
most `2^128` queries, is within the parse's (`Ext.parse` a number), the core's (`Ext.core`) and
the flattening's (`Ext.flat` a number). -/
structure ExtractorFacts (P : MachineProgram) where
  supported : RamSupported P = true
  size_le : (compile P).size ≤ leanVmKnowledgeExtractorSizeBound
  layout : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24
  price : (prog : LeanIsaProgram) → PublicInput → OracleQueryLog → Proof → ℕ
  spec : ∀ prog input T π, ∃ d, RunsBodyS P 0 Dict.empty
    [encodeValue (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray]
    (encodeValue (extractorOutput (transcriptExtractor prog input T π))) d
    (price prog input T π)
  price_le : ∀ prog input T π, Accepts prog input π → (permutationQueries T).length ≤ 2 ^ 128 →
    price prog input T π ≤
      Ext.parse * (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length +
        Ext.core (Machine.announcedStackLog prog π) (permutationQueries T).length +
        Ext.flat * (extractorOutput (transcriptExtractor prog input T π)).length

/-! ## The end theorems -/

variable {P : MachineProgram}

/-- **The compiled extractor's output**, within any budget above the draft's: the extraction's
encoding. -/
theorem outputWithin_extractor (F : ExtractorFacts P) (hS : StackFacts) {prog : LeanIsaProgram}
    {input : PublicInput} {T : OracleQueryLog} {π : Proof}
    (hN : (permutationQueries T).length ≤ 2 ^ 128) (hacc : Accepts prog input π) {B : ℕ}
    (hB : extractorBudget (Machine.announcedStackLog prog π) (permutationQueries T).length ≤ B) :
    Machine.outputWithin (compile P) leanVmKnowledgeExtractorSizeBound B
        (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π) =
      some (extractorOutput (transcriptExtractor prog input T π)) := by
  obtain ⟨d, hrun⟩ := F.spec prog input T π
  have hμ := hS.stackLog_le prog input π hacc
  have hM := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (hS.logSize_le prog input π hacc)
  have hn : (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length ≤
      inputBoundAt (Machine.announcedStackLog prog π) (permutationQueries T).length := by
    have := extractorInput_length_le T hacc
    unfold inputBoundAt at *
    omega
  have ho : (extractorOutput (transcriptExtractor prog input T π)).length ≤
      2 * 2 ^ Machine.announcedStackLog prog π + 2 := by
    cases ht : transcriptExtractor prog input T π with
    | none => simp [extractorOutput]
    | some t =>
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num)
        (hS.logMemory_le prog input T π t hacc ht)
      rw [extractorOutput, length_encode_execution]
      omega
  have hc := extractor_total_le (P := P) (by have := F.layout; omega)
    (F.price_le prog input T π hacc hN) le_rfl le_rfl le_rfl hn ho
  exact outputWithin_of_runsBody F.supported hrun F.size_le
    (extractor_heap_le F.layout hμ hN hn (Nat.le_of_add_right_le hc)) (hc.trans hB)

/-- **The extractor the compiled program computes is `transcriptExtractor`** on inputs of at
most `2^128` permutation queries whose proof the verifier can accept. -/
theorem extractorComputedBy_eq (F : ExtractorFacts P) (hS : StackFacts) {prog : LeanIsaProgram}
    {input : PublicInput} {T : OracleQueryLog} {π : Proof}
    (hN : (permutationQueries T).length ≤ 2 ^ 128) (hacc : Accepts prog input π) :
    extractorComputedBy (compile P) prog input T π = transcriptExtractor prog input T π := by
  change (Machine.outputWithin (compile P) _ _ _).bind (Machine.decodeExecution prog) = _
  rw [outputWithin_extractor F hS hN hacc
    (extractorBudget_le_statement (hS.stackLog_le prog input π hacc))]
  exact decodeExecution_extractorOutput _

/-- **Knowledge soundness of the compiled extractor**: it agrees with `transcriptExtractor`
(`knowledgeSoundness_holds`) on every accepted input of at most `2^128` queries. -/
theorem knowledgeSoundness_of_facts (F : ExtractorFacts P) (hS : StackFacts) :
    KnowledgeSoundness (extractorComputedBy (compile P)) :=
  knowledgeSoundness_of_agree (fun _ _ _ _ hN hacc ↦ extractorComputedBy_eq F hS hN hacc)
    knowledgeSoundness_holds

end

end LeanVM.Ram.End
