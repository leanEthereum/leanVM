module

public import LeanVM.Cost.AS.End
public import LeanVM.Protocol.KnowledgeSoundness
public import LeanVM.Ram.Bridge
public import LeanVM.Ram.Side
public import LeanVM.Ram.InputBound
public import LeanVM.Cost.Flat.EncodePrice
public import LeanVM.Cost.Flat.Entry
public import LeanVM.Cost.FlatExtractorProgram
public import LeanVM.Ram.ExtractorSize
import all LeanVM.Protocol.Extraction.AS.Lite

/-!
# The extractor program

`Machine.knowledgeExtractorProgram`, the program of the statement's machine `LeanVM.theorems_hold`
names as the end statement's extractor (`LeanVM.extractorComputedBy`,
`Statement/CostMachine.lean`): the compiled flat extractor (`extractorFlat`: the input parsed, the
agreement-set extractor, its execution flattened; `extractorFlatC`), compiled to the RAM
(`Ram.compile`).

* its size is within `leanVmKnowledgeExtractorSizeBound` (`knowledgeExtractorProgram_size_le`);
* where the extraction succeeds, the compiled extractor's price is within
  `asBudget' μ N n = asBudget μ N + 212n + 2^36` (`flatExtractor_price_le`: the parse's `212` per
  input number, `extractL`'s `asBudget`, the flattening's `17` per number of an execution of at
  most `2^30` words), its compilation's within `ramPrice`, within the statement's budget where the
  input is at most `inputBound N` long (`ramBudget_le_statement`), its addresses below `2^192`
  where `N ≤ 2^128` (`flatExtractor_limbs_le`);
* **`extractorComputedBy_eq`**: on inputs of at most `2^128` permutation queries whose proof the
  verifier can accept (so of length at most `Ram.inputBound`, `Ram/InputBound.lean`), the
  extractor it computes is `transcriptExtractor`.
-/

namespace LeanVM.Cost

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Extraction.AS Common
open LeanVM.Extraction.Fast LeanVM.Cost.Bounds.AS LeanVM.Protocol.Whir.Sound

public section

/-- **The compiler's agreement-set extractor program**, on the value-form input
(`Cost.encodeLeanVmKnowledgeExtractorInput`). -/
@[expose] def compiledKnowledgeExtractor : MachineProgram := AS.compiledASExtractor

/-- The flat extractor's budget on this machine, at a stack of `2^μ`, `N` permutation queries and
an input of `n` numbers: `extractL`'s, the parse's `212` per number, and `2^36` for the flattening
(`17` per number of an execution of at most `2^30` words) and the entry. -/
@[expose] def asBudget' (μ N n : ℕ) : ℕ := asBudget μ N + 212 * n + 2 ^ 36

/-- An execution `finishL` returns has the memory size of the layout it runs on. -/
theorem finishL_logMemorySize {prog : LeanIsaProgram} {input : PublicInput}
    {qs : List (PermutationQuery KeccakState × KeccakState)}
    {r : (Bool × ((LayoutLite × ℕ) × WhirTrace)) × Protocol.Compile.VerifierProgramState}
    {t : Execution prog} (h : finishL prog input qs r = some t) :
    t.logMemorySize = r.1.2.1.1.logMemory := by
  unfold finishL at h
  split_ifs at h
  obtain ⟨T, -, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h
  unfold candidateRunner at h
  split_ifs at h
  unfold candidateExecutionVec at h
  dsimp only at h
  split_ifs at h
  obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

/-- **Where the extraction succeeds, `extractL`'s price is within `asBudget`** at the stack size
the proof announces, the entry's `14` included (`asPrice_le`), and the execution has at most
`2^30` words. -/
theorem extractL_price_le (P : MachineProgram) (hP : Includes P AS.extractLC.costDeps)
    (prog : LeanIsaProgram) (input : PublicInput) (T : OracleQueryLog) (π : Proof)
    (t : Execution prog) (ht : extractL prog input (permutationQueries T) π = some t) :
    machineCost P AS.extractLC.costIdx [encodeValue prog, encodeValue input,
        encodeValue (permutationQueries T), encodeValue π] + 14 ≤
      asBudget (Machine.announcedStackLog prog π) (permutationQueries T).length ∧
    Machine.announcedStackLog prog π ≤ 30 ∧ t.logMemorySize ≤ 30 := by
  obtain ⟨seed, r₁, lay, ρ, r₂, tr, h2, h3, h4, h5, hc⟩ :=
    extractL_cost P hP prog input (permutationQueries T) π ht
  obtain ⟨_, _, a, _, _, -, -, ha, -, -, h6⟩ := extractL_steps ht
  rw [AS.announced_of_decSizesL _ prog π seed h2 h3]
  obtain ⟨hF, hρ1, hρ2, hs1, hs2⟩ := decSizesL_facts h3
  obtain ⟨-, -, hsh⟩ := extract_trace h3 h5
  have hb := asPrice_le (permutationQueries T).length prog.logSize lay ρ tr r₂.2.roots
    prog.logSize_le hF hs1 hs2 hρ1 hρ2 (extract_roots h2 h3 h4) hsh
  have hm : Whir.maxLogStack = 30 := rfl
  refine ⟨by omega, by omega, ?_⟩
  rw [finishL_logMemorySize h6]
  exact (decSizesL_facts ha).1.logMemory_le

/-- **The compiled flat extractor's price within `asBudget'`** where the extraction succeeds, on
an input below `2^192` numbers: the parse (`parseExtractorInputC_price`), `extractL`
(`extractL_price_le`), the flattening (`flatExecutionC_price`) and `28` for the matches and the
entry. -/
theorem flatExtractor_price_le (prog : LeanIsaProgram) (input : PublicInput) (T : OracleQueryLog)
    (π : Proof) (t : Execution prog)
    (ht : extractL prog input (permutationQueries T) π = some t)
    (hA : (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length < 2 ^ 192) :
    machineCost compiledFlatExtractor extractorFlatC.costIdx
        [encodeValue (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray] + 2 ≤
      asBudget' (Machine.announcedStackLog prog π) (permutationQueries T).length
        (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length := by
  have hP := flatExtractor_includes
  obtain ⟨hx, -, hκ⟩ := extractL_price_le compiledFlatExtractor (by includes) prog input T π t ht
  have hp := Flat.parseExtractorInputC_price compiledFlatExtractor (by includes) prog input T π hA
  have hl : (Machine.encode t).length = 2 * 2 ^ t.logMemorySize + 2 := by
    change ((t.logMemorySize :: Machine.encode t.memory) ++ [t.stepCount]).length = _
    simp only [List.length_append, List.length_cons, List.length_nil,
      Flat.len_fn t.memory Flat.len_e]
  have h30 : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hf := Flat.flatExecutionC_price compiledFlatExtractor (by includes) t (by omega)
  rw [extractorFlatC.costEq compiledFlatExtractor hP, parseExtractorInput_encode]
  dsimp only
  rw [ht]
  dsimp only
  unfold asBudget'
  omega

end

end LeanVM.Cost

namespace LeanVM.Machine

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Cost LeanVM.Ram LeanVM.Extraction.AS Common OracleComp

public section

/-! ## The statement's decoding of an execution -/

theorem getElem_flatMap_encode_two (l : List E) (i : ℕ) (hi : i < l.length) :
    (l.flatMap encode)[2 * i]? = some (l[i].limb 0).lane.toNat ∧
      (l.flatMap encode)[2 * i + 1]? = some (l[i].limb 1).lane.toNat := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      have := ih i (by simpa using hi)
      have h2 : (encode x).length = 2 := rfl
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), h2,
        show 2 * (i + 1) - 2 = 2 * i by omega, show 2 * (i + 1) + 1 - 2 = 2 * i + 1 by omega]
      exact this

/-- **The statement's decoding inverts the encoding.** -/
theorem decodeExecution_encode (prog : LeanIsaProgram) (t : Execution prog) :
    decodeExecution prog (encode t) = some t := by
  obtain ⟨κ, mem, steps⟩ := t
  have hl : ((List.ofFn mem).flatMap encode).length = 2 * 2 ^ κ := by
    rw [Flat.length_flatMap_const Flat.len_e, List.length_ofFn]
  change decodeExecution prog (κ :: ((List.ofFn mem).flatMap encode ++ [steps])) = _
  unfold decodeExecution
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

/-! ## The program and its budget -/

/-- **The extractor's program**: the compiled flat extractor, compiled to the RAM. -/
@[expose] def knowledgeExtractorProgram : Program := Ram.compile compiledFlatExtractor

/-- **The program's size is within `leanVmKnowledgeExtractorSizeBound`.** -/
theorem knowledgeExtractorProgram_size_le :
    knowledgeExtractorProgram.size ≤ leanVmKnowledgeExtractorSizeBound := by
  rw [knowledgeExtractorProgram, Ram.extractorRam_size]
  decide

/-- The compilation covers the flat extractor. -/
theorem flatExtractor_supported : RamSupported compiledFlatExtractor = true :=
  Ram.extractorRam_supported

/-- The flat extractor's static cells and frames. -/
theorem flatExtractor_layout :
    (layoutOf compiledFlatExtractor).heapBase + (layoutOf compiledFlatExtractor).maxFrame <
      2 ^ 24 := by
  rw [Ram.extractorRam_layout]
  decide

/-- **The flat extractor's RAM price within the statement's budget**, at `a = 3`, an input of at
most `inputBound N` numbers and an output of at most `2^30` words: `76` times `asBudget'`, and the
per-number prices, within `2^7` times `asBudget` (`asBudget_le_statement`). -/
theorem ramBudget_le_statement (μ N n : ℕ) (hn : n ≤ inputBound N) :
    ramPrice compiledFlatExtractor 3 n (2 * 2 ^ 30 + 2) (asBudget' μ N n) ≤
      Machine.leanVmKnowledgeExtractorBudget μ N := by
  have hL := flatExtractor_layout
  have hA := Bounds.AS.asBudget_ge μ N
  refine le_trans ?_ (Bounds.AS.asBudget_le_statement μ N)
  unfold ramPrice priceFactor asBudget'
  unfold inputBound at hn
  rw [preludePrice_layoutOf]
  generalize Bounds.AS.asBudget μ N = A at *
  omega

/-- **The heap stays below `2^192`** on a run within `asBudget'`, at most `2^128` queries and an
input of at most `inputBound N` numbers: addresses of at most three limbs. -/
theorem flatExtractor_limbs_le {μ N n c : ℕ} (hμ : μ ≤ 30) (hN : N ≤ 2 ^ 128)
    (hn : n ≤ inputBound N) (hc : c ≤ asBudget' μ N n) :
    limbs (heapBound compiledFlatExtractor n c) ≤ 3 := by
  apply limbs_le_three
  have hL := flatExtractor_layout
  unfold inputBound at hn
  have hd : Nat.log2 (N + 2) < 129 := (Nat.log2_lt (by omega)).2 (by omega)
  have hA : asBudget' μ N n < 2 ^ 161 := by
    unfold asBudget' Bounds.AS.asBudget
    have h1 : 2 ^ max 58 (2 * μ + 9) ≤ 2 ^ 69 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (N + 2 ^ 30) * (Nat.log2 (N + 2) + 3) ^ 2 *
        (2 ^ 15 + 2 * (Nat.log2 (N + 2) + 1)) ≤ 2 ^ 129 * 2 ^ 15 * 2 ^ 16 := by
      refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) ?_) (by omega)
      calc (Nat.log2 (N + 2) + 3) ^ 2 ≤ 131 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ 2 ^ 15 := by norm_num
    omega
  have h3 : ((layoutOf compiledFlatExtractor).maxFrame + 2) * (c + 1) ≤ 2 ^ 25 * 2 ^ 161 :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold heapBound
  generalize ((layoutOf compiledFlatExtractor).maxFrame + 2) * (c + 1) = W at *
  norm_num at h3
  omega

/-- `ramPrice` grows with the output's length and the price. -/
theorem ramPrice_mono {P : Cost.MachineProgram} {a n o o' c c' : ℕ} (ho : o ≤ o') (hc : c ≤ c') :
    ramPrice P a n o c ≤ ramPrice P a n o' c' := by
  unfold ramPrice
  have := Nat.mul_le_mul_left (priceFactor a) (Nat.add_le_add_right hc 1)
  have := Nat.mul_le_mul_left (5 * a + 5) ho
  omega

/-- **The extractor `knowledgeExtractorProgram` computes is `transcriptExtractor`** on inputs of at
most `2^128` permutation queries whose proof the verifier can accept (then the input is at most
`inputBound` long, `extractorInput_length_le_of_accepts`): the compiled entry runs on the input
(`compiledFlatExtractor_costSpec`), which parses (`parseExtractorInput_encode`); where the
extraction succeeds, its compilation outputs the execution's encoding (`Ram.outputWithin_compile`)
within the statement's budget (`flatExtractor_price_le`, `ramBudget_le_statement`), its addresses
of three limbs (`flatExtractor_limbs_le`); where it fails, any output is empty
(`Ram.outputWithin_compile_eq`) and decodes to no execution. -/
theorem extractorComputedBy_eq {prog : LeanIsaProgram} {input : PublicInput}
    {T : OracleQueryLog} {π : Proof} (hN : (permutationQueries T).length ≤ 2 ^ 128)
    (hacc : true ∈ support (leanVmVerifier queryPermutation prog input π)) :
    LeanVM.extractorComputedBy knowledgeExtractorProgram prog input T π =
      transcriptExtractor prog input T π := by
  have hn := extractorInput_length_le_of_accepts T hacc
  have hrun := compiledFlatExtractor_costSpec
    (encodeLeanVmKnowledgeExtractorInput prog input T π).toArray
  rw [extractorFlat, parseExtractorInput_encode] at hrun
  show (outputWithin (Ram.compile compiledFlatExtractor) leanVmKnowledgeExtractorSizeBound
      (leanVmKnowledgeExtractorBudget (announcedStackLog prog π) (permutationQueries T).length)
      (encodeLeanVmKnowledgeExtractorInput prog input T π)).bind (decodeExecution prog) =
    extractL prog input (permutationQueries T) π
  cases ht : extractL prog input (permutationQueries T) π with
  | none =>
    simp only [ht] at hrun
    cases hout : outputWithin (Ram.compile compiledFlatExtractor)
        leanVmKnowledgeExtractorSizeBound
        (leanVmKnowledgeExtractorBudget (announcedStackLog prog π) (permutationQueries T).length)
        (encodeLeanVmKnowledgeExtractorInput prog input T π) with
    | none => rfl
    | some w =>
      rw [outputWithin_compile_eq flatExtractor_supported hrun hout]
      rfl
  | some t =>
    simp only [ht, Flat.flatExecution_eq] at hrun
    unfold inputBound at hn
    obtain ⟨-, hμ, hκ⟩ := extractL_price_le compiledFlatExtractor (by
      have := flatExtractor_includes; includes) prog input T π t ht
    have hc := flatExtractor_price_le prog input T π t ht (by omega)
    have hl : (encode t).length ≤ 2 * 2 ^ 30 + 2 := by
      have : (encode t).length = 2 * 2 ^ t.logMemorySize + 2 := by
        change ((t.logMemorySize :: encode t.memory) ++ [t.stepCount]).length = _
        simp only [List.length_append, List.length_cons, List.length_nil,
          Flat.len_fn t.memory Flat.len_e]
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hκ
      omega
    have hB := (ramPrice_mono hl hc).trans
      (ramBudget_le_statement _ _ _ (by unfold inputBound; omega))
    rw [outputWithin_compile flatExtractor_supported hrun knowledgeExtractorProgram_size_le
      (flatExtractor_limbs_le hμ hN (by unfold inputBound; omega) hc) hB]
    exact decodeExecution_encode prog t

end

end LeanVM.Machine
