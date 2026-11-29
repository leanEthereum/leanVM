module

public import LeanVM.Ram.End.Extractor
public import LeanVM.Ram.End.ExtractorSize
import LeanVM.Facts.LayoutBound
import LeanVM.Cost.AS.Glue
import LeanVM.Protocol.EndToEnd.Front.LayoutInstance

/-!
# The one-machine extractor's facts

`extractorFacts`: `ExtractorFacts extractorProgram` from its price bound (`price_le`, the one field
left to the price proofs): the compilation covers it, its size and layout
(`Ram/End/ExtractorSize.lean`), its function `0` runs from the input array to the extraction's
encoding (`extractorProgram_spec`, by `extractorFlatD_encode`) at `extractorPrice`.

`stackFacts : StackFacts`, from the verifier and the layout (`Facts/LayoutBound.lean`):

* the announced stack is at most `2^30`: `readAnnouncedSizes` admits no more
  (`announcedStackLog_le`), on any proof;
* where the verifier accepts, it read the announced sizes off the stream's head, so the proof
  announces a layout `buildLayout` gives (`built_of_accepts`), whose bytecode, of `2^logSize` rows,
  is below the stack (`logBytecode_lt_stackLog`);
* where the extraction succeeds, its execution has the memory of the layout the replay decoded,
  the announced one (`Cost.AS.announced_of_decSizesL`), below the stack
  (`logMemory_lt_stackLog`).
-/

namespace LeanVM.Ram.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Ram.Extractor
open LeanVM.Cost (encodeValue)
open Common OracleComp

/-! ## The announced stack -/

/-- A stack a stream announces is at most `2^30`. -/
theorem stackLog_le_of_announced {bc : List K} {stream : List E} {x : Verifier.Layout × ℕ}
    (h : announcedLayoutAndRate bc stream = some x) : x.1.stackLog ≤ 30 := by
  unfold announcedLayoutAndRate at h
  rw [runPure_readSizes] at h
  unfold readSizesPure at h
  obtain ⟨⟨y, s⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 hr
  cases e
  exact (sizesOf_spec hz).stack_le

/-- **The announced stack is at most `2^30`**, on any proof. -/
public theorem announcedStackLog_le (prog : LeanIsaProgram) (π : Proof) :
    Machine.announcedStackLog prog π ≤ 30 := by
  unfold Machine.announcedStackLog
  cases h : announcedLayoutAndRate (bytecodeWords prog) π.stream with
  | none => exact Nat.zero_le _
  | some x => exact stackLog_le_of_announced h

/-- The stream announces the layout its first sizes give. -/
theorem announced_eq {bc : List K} {stream : List E} {x : Verifier.Layout × ℕ}
    (hn : 2 + tables.length ≤ stream.length)
    (hx : sizesOf bc (stream.take (2 + tables.length)) = some x) :
    announcedLayoutAndRate bc stream = some x := by
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1
    (Cost.AS.readPure_of_ground (2 + tables.length) ⟨⟨default, [], none⟩, stream, [], []⟩ rfl hn)
  unfold announcedLayoutAndRate
  rw [runPure_readSizes]
  unfold readSizesPure
  rw [hr, Option.bind_some, show r.1 = stream.take (2 + tables.length) from e, hx]
  rfl

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
  (π : KeccakState → m KeccakState)

/-- A run of `n` reads then `f` reads the stream's first `n` scalars. -/
theorem run_readScalars_bind {β : Type} : ∀ (n : ℕ) (s : VerifierProgramState)
    (f : List E → VerifierProgram β) {b : β} {s' : VerifierProgramState},
    some (b, s') ∈ support (Compile.run π ((VerifierProgram.readScalars n).bind f) s) →
    n ≤ s.stream.length ∧
      ∃ s₁, some (b, s') ∈ support (Compile.run π (f (s.stream.take n)) s₁)
  | 0, s, _, _, _, h => ⟨Nat.zero_le _, s, h⟩
  | n + 1, s, f, _, _, h => by
    have e : (VerifierProgram.readScalars (n + 1)).bind f = .read fun x ↦
        (VerifierProgram.readScalars n).bind fun xs ↦ f (x :: xs) := by
      simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
        VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
      rfl
    rw [e, Compile.run] at h
    split at h
    · next x xs hst _ =>
      rw [mem_support_bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      obtain ⟨hn, s₁, h⟩ := run_readScalars_bind n _ _ h
      rw [hst]
      exact ⟨by simp only [List.length_cons] at hn ⊢; omega, s₁, h⟩
    · rw [mem_support_pure_iff] at h
      cases h

/-- A run past `readAnnouncedSizes` read sizes `sizesOf` admits off the stream's head. -/
theorem sizes_of_run {bc : List K} {β : Type} {k : Verifier.Layout × ℕ → VerifierProgram β}
    {s : VerifierProgramState} {b : β} {s' : VerifierProgramState}
    (h : some (b, s') ∈ support (Compile.run π ((readAnnouncedSizes bc).bind k) s)) :
    2 + tables.length ≤ s.stream.length ∧
      ∃ x, sizesOf bc (s.stream.take (2 + tables.length)) = some x := by
  rw [readAnnouncedSizes_eq, VerifierProgram.bind_eq, VerifierProgram.bind_assoc] at h
  obtain ⟨hn, s₁, h⟩ := run_readScalars_bind π _ _ _ h
  refine ⟨hn, ?_⟩
  cases hx : sizesOf bc (s.stream.take (2 + tables.length)) with
  | some x => exact ⟨x, rfl⟩
  | none =>
    simp only [hx] at h
    rw [show (liftOption (none : Option (Verifier.Layout × ℕ))).bind k = .fail from rfl,
      Compile.run, mem_support_pure_iff] at h
    cases h

end Run

theorem lite_of_built {bc : List K} {lm : ℕ} {rows : List ℕ} {L : Verifier.Layout}
    (h : buildLayout bc lm rows = some L) : buildLayoutLite bc lm rows = some (layoutLite L) := by
  rw [buildLayoutLite_eq, h]
  rfl

/-- **Where the verifier accepts, the proof announces a layout `buildLayout` gives.** -/
theorem built_of_accepts {prog : LeanIsaProgram} {input : PublicInput} {π : Proof}
    (h : Accepts prog input π) :
    ∃ L lm rows, buildLayoutLite (bytecodeWords prog) lm rows = some L ∧
      Machine.announcedStackLog prog π = L.stackLog := by
  unfold Accepts leanVmVerifier verifyWith runProof at h
  rw [mem_support_bind_iff] at h
  obtain ⟨_, -, h⟩ := h
  rw [mem_support_bind_iff] at h
  obtain ⟨r, hr, h⟩ := h
  split at h
  · unfold leanVmVerifierProgram verifyExecution at hr
    simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc] at hr
    obtain ⟨hn, x, hx⟩ := sizes_of_run queryPermutation hr
    refine ⟨layoutLite x.1, _, _, lite_of_built (sizesOf_spec hx).layout, ?_⟩
    unfold Machine.announcedStackLog
    rw [announced_eq hn hx]
    rfl
  · rw [mem_support_pure_iff] at h
    cases h

/-- A layout of the program's bytecode has its `2^logSize` rows. -/
theorem logBytecode_of_built {prog : LeanIsaProgram} {lm : ℕ} {rows : List ℕ} {L : LayoutLite}
    (h : buildLayoutLite (bytecodeWords prog) lm rows = some L) :
    L.logBytecode = prog.logSize := by
  unfold buildLayoutLite at h
  rw [EndToEnd.Front.log2Strict_length_bytecodeWords] at h
  dsimp only at h
  split_ifs at h
  cases h
  exact Nat.add_sub_cancel _ _

/-- The lite layout the sizes decode to is one `buildLayoutLite` gives. -/
theorem built_of_decSizesL {bc : List K} {h : List EvP} {L : LayoutLite} {ρ : ℕ}
    (hd : decSizesL bc h = some (L, ρ)) : ∃ lm rows, buildLayoutLite bc lm rows = some L := by
  unfold decSizesL at hd
  obtain ⟨ann, -, hd⟩ := Option.bind_eq_some_iff.1 hd
  unfold sizesOfL at hd
  dsimp only at hd
  split_ifs at hd
  obtain ⟨L', hL, hd⟩ := Option.bind_eq_some_iff.1 hd
  split_ifs at hd
  cases hd
  exact ⟨_, _, hL⟩

/-- An execution `finishL` returns has the memory of the layout it runs on. -/
theorem finishL_logMemorySize {prog : LeanIsaProgram} {input : PublicInput}
    {qs : List (PermutationQuery KeccakState × KeccakState)}
    {r : (Bool × ((LayoutLite × ℕ) × WhirTrace)) × VerifierProgramState}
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

/-- An extracted execution's memory is below the announced stack. -/
theorem logMemory_lt_of_extract {prog : LeanIsaProgram} {input : PublicInput} {T : OracleQueryLog}
    {π : Proof} {t : Execution prog} (ht : transcriptExtractor prog input T π = some t) :
    t.logMemorySize < Machine.announcedStackLog prog π := by
  unfold transcriptExtractor transcriptExtractorL extractL at ht
  dsimp only at ht
  obtain ⟨seed, -, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨r₁, h₁, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨⟨L, ρ⟩, ha, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨_, -, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨_, -, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨_, _, hb⟩ := built_of_decSizesL ha
  rw [finishL_logMemorySize ht, Cost.AS.announced_of_decSizesL _ prog π seed h₁ ha]
  exact logMemory_lt_stackLog hb

/-- **The stack's facts.** -/
public theorem stackFacts : StackFacts where
  stackLog_le prog _ π _ := announcedStackLog_le prog π
  logSize_le _ _ _ h := by
    obtain ⟨L, _, _, hb, he⟩ := built_of_accepts h
    rw [he, ← logBytecode_of_built hb]
    exact (logBytecode_lt_stackLog hb).le
  logMemory_le _ _ _ _ _ _ ht := (logMemory_lt_of_extract ht).le

/-! ## The program's facts -/

@[expose] public section

/-- **Function `0`'s run on an encoded input**: to the extraction's encoding. -/
theorem extractorProgram_spec (prog : LeanIsaProgram) (input : PublicInput) (T : OracleQueryLog)
    (π : Proof) :
    RunsBodyS extractorProgram 0 Dict.empty
      [encodeValue (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray]
      (encodeValue (extractorOutput (transcriptExtractor prog input T π)))
      (extractorFlatD Dict.empty
        (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray).1
      (extractorPrice (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray) := by
  have e : (extractorFlatD Dict.empty
      (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray).2 =
        extractorOutput (transcriptExtractor prog input T π) := by
    rw [extractorFlatD_encode]
    cases transcriptExtractor prog input T π <;> rfl
  rw [← e]
  exact extractorProgram_runs _

/-- **The extractor's facts**, from its price bound. -/
noncomputable def extractorFacts
    (price_le : ∀ prog input T π, Accepts prog input π → (permutationQueries T).length ≤ 2 ^ 128 →
      extractorPrice (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray ≤
        Ext.parse * (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length +
          Ext.core (Machine.announcedStackLog prog π) (permutationQueries T).length +
          Ext.flat * (extractorOutput (transcriptExtractor prog input T π)).length) :
    ExtractorFacts extractorProgram where
  supported := extractorProgram_supported
  size_le := by
    rw [extractorProgram_size]
    decide
  layout := by
    rw [extractorProgram_layout]
    decide
  price prog input T π :=
    extractorPrice (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray
  spec prog input T π := ⟨_, extractorProgram_spec prog input T π⟩
  price_le := price_le

end

end LeanVM.Ram.End
