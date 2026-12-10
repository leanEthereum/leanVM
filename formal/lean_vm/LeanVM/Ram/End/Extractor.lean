module

public import LeanVM.Ram.End.Budget
public import LeanVM.Protocol.KnowledgeSoundness
public import LeanVM.Protocol.ExperimentVcv
public import LeanVM.Ram.ExtractorVcv
import LeanVM.Ram.Side
import LeanVM.Facts.Encode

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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (MachineProgram encodeValue)
open Common OracleComp

@[expose] public section

/-! ## The extractor's input and output -/

/-- **The extractor's output**: the execution's encoding, nothing where the extraction fails. -/
def extractorOutput {prog : LeanIsaProgram} : Option (Execution prog) → List ℕ
  | some t => CostMachine.encode t
  | none => []

theorem getElem_flatMap_encode_two (l : List E) (i : ℕ) (hi : i < l.length) :
    (l.flatMap CostMachine.encode)[2 * i]? = some (l[i].limb 0).lane.toNat ∧
      (l.flatMap CostMachine.encode)[2 * i + 1]? = some (l[i].limb 1).lane.toNat := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      have := ih i (by simpa using hi)
      have h2 : (CostMachine.encode x).length = 2 := rfl
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), h2,
        show 2 * (i + 1) - 2 = 2 * i by omega, show 2 * (i + 1) + 1 - 2 = 2 * i + 1 by omega]
      exact this

theorem length_flatMap_encode {n : ℕ} (mem : Fin n → E) :
    ((List.ofFn mem).flatMap CostMachine.encode).length = 2 * n := by
  simp [List.length_flatMap, CostMachine.encode, Function.comp_def, List.ofFn_const,
    List.sum_replicate, Nat.mul_comm]

/-- A hinted value's entry's encoding: its step's `pc` and `fp`, its `18` bytes. -/
theorem encode_keccakRow (r : Registers K × Vector UInt8 18) :
    CostMachine.encode r = r.1.pc.lane.toNat :: r.1.fp.lane.toNat :: r.2.toList.map (·.toNat) := by
  show [r.1.pc.lane.toNat, r.1.fp.lane.toNat] ++ CostMachine.encode r.2 = _
  rw [CostMachine.encode_vector]
  have e : ∀ l : List UInt8, l.flatMap CostMachine.encode = l.map (·.toNat) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [e]
  rfl

theorem length_encode_keccakRow (r : Registers K × Vector UInt8 18) :
    (CostMachine.encode r).length = 20 := by
  rw [encode_keccakRow]
  simp

/-- The entries' encodings: twenty numbers each. -/
theorem length_flatMap_encode_rows (l : List (Registers K × Vector UInt8 18)) :
    (l.flatMap CostMachine.encode).length = 20 * l.length := by
  rw [List.length_flatMap]
  simp only [length_encode_keccakRow, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- Number `c` of entry `j`'s encoding, in the entries' encodings. -/
theorem getD_flatMap_encode_rows (l : List (Registers K × Vector UInt8 18)) (j c : ℕ)
    (hj : j < l.length) (hc : c < 20) :
    (l.flatMap CostMachine.encode).getD (20 * j + c) 0 = (CostMachine.encode l[j]).getD c 0 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons r l ih =>
    simp only [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases j with
    | zero => rw [List.getElem?_append_left (by rw [length_encode_keccakRow]; omega)]; simp
    | succ j =>
      have := ih j (by simpa using hj)
      simp only [List.getD_eq_getElem?_getD] at this
      rw [List.getElem?_append_right (by rw [length_encode_keccakRow]; omega),
        length_encode_keccakRow, show 20 * (j + 1) + c - 20 = 20 * j + c by omega]
      exact this

/-- An execution's encoding: `κ`, the `2^κ` words' two limbs, the steps, the number of hinted
values and their entries' twenty numbers. -/
theorem length_encode_execution {prog : LeanIsaProgram} (t : Execution prog) :
    (CostMachine.encode t).length = 2 * 2 ^ t.logMemorySize + 3 + 20 * t.keccakFree.length := by
  change ((t.logMemorySize :: (List.ofFn t.memory).flatMap CostMachine.encode) ++
    [t.stepCount] ++ (t.keccakFree.length :: t.keccakFree.flatMap CostMachine.encode)).length = _
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_flatMap_encode, length_flatMap_encode_rows]
  omega

/-- **The statement's decoding inverts the encoding.** -/
theorem decodeExecution_encode (prog : LeanIsaProgram) (t : Execution prog) :
    CostMachine.decodeExecution prog (CostMachine.encode t) = some t := by
  obtain ⟨κ, mem, steps, rows⟩ := t
  have hl := length_flatMap_encode mem
  have hr := length_flatMap_encode_rows rows
  generalize hX : (List.ofFn mem).flatMap CostMachine.encode = X at hl
  have hR0 := getD_flatMap_encode_rows rows
  generalize hR : rows.flatMap CostMachine.encode = R at hr hR0
  have hrest : CostMachine.encode (⟨κ, mem, steps, rows⟩ : Execution prog) =
      κ :: ((X ++ [steps, rows.length]) ++ R) := by
    subst hX hR
    change κ :: ((List.ofFn mem).flatMap CostMachine.encode ++ [steps] ++
      (rows.length :: rows.flatMap CostMachine.encode)) = _
    simp
  rw [hrest]
  have hlen : (X ++ [steps, rows.length]).length = 2 * 2 ^ κ + 2 := by simp [hl]
  have hdrop : ((X ++ [steps, rows.length]) ++ R).drop (2 * 2 ^ κ + 2) = R := by
    rw [← hlen, List.drop_left]
  have hget : ((X ++ [steps, rows.length]) ++ R).getD (2 * 2 ^ κ + 1) 0 = rows.length := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega)]
    simp [hl]
  unfold CostMachine.decodeExecution
  dsimp only
  split
  swap
  · next h => exact absurd ⟨by simp [hl, hr], by rw [hdrop, hget, hr]⟩ h
  simp only [hdrop, Option.some.injEq, Execution.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun i ↦ ?_, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := getElem_flatMap_encode_two (List.ofFn mem) i (by simp)
    rw [hX] at h0 h1
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
    obtain ⟨_, e0⟩ := List.getElem?_eq_some_iff.1 h0
    obtain ⟨_, e1⟩ := List.getElem?_eq_some_iff.1 h1
    simp only [e0, e1, List.getElem_ofFn]
    cases mem i
    simp [E.limb]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp [hl]
  · apply List.ext_getElem (by simp [hr])
    intro j hj _
    simp only [List.length_map, List.length_range] at hj
    rw [hr] at hj
    have hj' : j < rows.length := by omega
    have e : ∀ c < 20, R.getD (20 * j + c) 0 = (CostMachine.encode rows[j]).getD c 0 :=
      fun c hc ↦ hR0 j c hj' hc
    simp only [List.getElem_map, List.getElem_range]
    generalize rows[j] = r at e ⊢
    obtain ⟨⟨pc, fp⟩, v⟩ := r
    have e0 := e 0 (by norm_num)
    have e1 := e 1 (by norm_num)
    rw [Nat.add_zero] at e0
    rw [e0, e1, encode_keccakRow]
    refine Prod.ext (by simp) (Vector.ext fun b hb ↦ ?_)
    rw [Vector.getElem_ofFn, show 20 * j + 2 + b = 20 * j + (2 + b) by omega, e (2 + b) (by omega),
      encode_keccakRow, show 2 + b = b + 1 + 1 by omega]
    simp [List.getD_eq_getElem?_getD, hb]

theorem decodeExecution_extractorOutput {prog : LeanIsaProgram} (x : Option (Execution prog)) :
    CostMachine.decodeExecution prog (extractorOutput x) = x := by
  cases x with
  | none => rfl
  | some t => exact decodeExecution_encode prog t

/-! ## The facts -/

/-- **The stack's facts** (the layout: the program, the memory and the stack's columns): where
the verifier accepts, the announced stack is from `2^16` to `2^30`, the program and an extracted
execution's memory and hinted values fit in it. -/
structure StackFacts : Prop where
  stackLog_le : ∀ prog input π, Accepts prog input π →
    CostMachine.announcedStackLog prog π ≤ Whir.maxLogStack
  stackLog_ge : ∀ prog input π, Accepts prog input π →
    Whir.minLogStack ≤ CostMachine.announcedStackLog prog π
  logSize_le : ∀ prog input π, Accepts prog input π →
    prog.logSize ≤ CostMachine.announcedStackLog prog π
  logMemory_le : ∀ prog input T π t, Accepts prog input π →
    transcriptExtractor prog input T π = some t →
    t.logMemorySize ≤ CostMachine.announcedStackLog prog π
  keccakFree_le : ∀ prog input T π t, Accepts prog input π →
    transcriptExtractor prog input T π = some t →
    t.keccakFree.length ≤ 2 ^ CostMachine.announcedStackLog prog π

/-- **What the compiled extractor `P` must provide**: the compilation covers it, its size within
`maxProgramSize`, its static cells and frames below `2^24`; its function `0` runs from the input
array to `extractorOutput (transcriptExtractor …)` at `price`, which, where the verifier accepts
with at most `2^128` queries, is within `extractorPriceBound`. -/
structure ExtractorFacts (P : MachineProgram) where
  supported : RamSupported P = true
  size_le : (compile P).size ≤ CostMachine.maxProgramSize
  layout : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24
  price : (prog : LeanIsaProgram) → PublicInput → OracleQueryLog → Proof → ℕ
  spec : ∀ prog input T π, ∃ d, RunsBodyS P 0 Dict.empty
    [encodeValue (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray]
    (encodeValue (extractorOutput (transcriptExtractor prog input T π))) d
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
    CostMachine.output (compile P)
        (CostMachine.leanVmKnowledgeExtractorBudget (CostMachine.announcedStackLog prog π)
          (permutationQueriesVcv T).length)
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π) =
      some (extractorOutput (transcriptExtractor prog input T π)) := by
  obtain ⟨d, hrun⟩ := F.spec prog input T π
  have hμ := hS.stackLog_le prog input π hacc
  have hM := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (hS.logSize_le prog input π hacc)
  have hn : (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).length ≤
      inputBoundAt (CostMachine.announcedStackLog prog π) (permutationQueriesVcv T).length := by
    have := extractorInput_length_le_at queryPermutation T hacc
    unfold inputBoundAt at *
    omega
  have ho : (extractorOutput (transcriptExtractor prog input T π)).length ≤
      22 * 2 ^ CostMachine.announcedStackLog prog π + 3 := by
    cases ht : transcriptExtractor prog input T π with
    | none => simp [extractorOutput]
    | some t =>
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num)
        (hS.logMemory_le prog input T π t hacc ht)
      have := hS.keccakFree_le prog input T π t hacc ht
      rw [extractorOutput, length_encode_execution]
      omega
  have hc := extractor_total_le (P := P) (by have := F.layout; omega)
    (hS.stackLog_ge prog input π hacc) (F.price_le prog input T π hacc hN) hn ho
  exact output_of_runsBody F.supported hrun F.size_le
    (extractor_heap_le F.layout hμ hN hn (Nat.le_of_add_right_le hc)) hc

/-- **The extractor the compiled program computes is `transcriptExtractor`** on inputs of at
most `2^128` permutation queries whose proof the verifier can accept. -/
theorem extractorComputedBy_eq (F : ExtractorFacts P) (hS : StackFacts) {prog : LeanIsaProgram}
    {input : PublicInput} {T : OracleQueryLog} {π : Proof}
    (hN : (permutationQueriesVcv T).length ≤ 2 ^ 128) (hacc : Accepts prog input π) :
    extractorComputedByVcv (compile P) prog input T π = transcriptExtractor prog input T π := by
  change (CostMachine.output (compile P) _ _).bind (CostMachine.decodeExecution prog) = _
  rw [output_extractor F hS hN hacc]
  exact decodeExecution_extractorOutput _

/-- **Knowledge soundness of the compiled extractor**: it agrees with `transcriptExtractor`
(`knowledgeSoundness_holds_vcv`) on every accepted input of at most `2^128` queries. -/
theorem knowledgeSoundness_of_facts (F : ExtractorFacts P) (hS : StackFacts) :
    KnowledgeSoundnessVcv (extractorComputedByVcv (compile P)) :=
  knowledgeSoundness_of_agree_vcv (fun _ _ _ _ hN hacc ↦ extractorComputedBy_eq F hS hN hacc)
    knowledgeSoundness_holds_vcv

end

end LeanVM.Ram.End
