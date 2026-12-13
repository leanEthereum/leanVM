module

public import Zkvm.Cost.End.Extractor
public import Zkvm.Cost.End.ExtractorSize
import Zkvm.Cost.Price.Extractor.LinkAsmTotal
import Zkvm.Cost.Price.Extractor.LinkPartsInst
import Zkvm.Facts.LayoutBound
import all Zkvm.Extraction.AgreementSet.Announced
import Zkvm.EndToEnd.Front.LayoutInstance
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The extractor's facts

`extractorFacts : ExtractorFacts extractorProgram`: the compilation covers it, its size and layout
(`Zkvm/Cost/End/ExtractorSize.lean`), its function `0` runs from the input array to the extraction's
encoding (`extractorProgram_spec`, by `extractorFlatD_encode`) at `extractorPrice`, within
`extractorPriceBound` (**`extractor_price_le`**, from the compiled prices' bound
`extractorFlatD_price_le` at `linkParts`).

`stackFacts : StackFacts`, from the verifier and the layout (`Facts/LayoutBound.lean`):

* the announced stack is at most `2^30`: `readAnnouncedSizes` admits no more
  (`announcedStackLog_le`), on any proof;
* where the verifier accepts, it read the announced sizes off the proof's first scalars, so the proof
  announces a layout `buildLayout` gives, of a stack of at least `2^16` (`built_of_accepts`), whose
  bytecode, of `2^logSize` rows, is below the stack (`logBytecode_lt_stackLog`);
* where the extraction succeeds, its execution's memory is below the announced stack
  (`extractFDL_logMemory_lt`, through `extractFL_eq`).
-/

namespace LeanVM.Ram.End

open Cost.Ram

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Snark Common
  Common.Parameters
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Ram.Extractor
open Cost.Ram.Lang
open Cost.Ram.Lang (encodeValue)
open Common OracleComp

/-! ## The announced stack -/

/-- A stack a proof announces is at most `2^30`. -/
theorem stackLog_le_of_announced {bc : List K} {proof : Proof} {x : Verifier.Layout × ℕ}
    (h : announcedLayoutAndRate bc proof = some x) : x.1.stackLog ≤ 30 := by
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
    CostMachine.announcedStackLog prog π ≤ 30 := by
  unfold CostMachine.announcedStackLog
  cases h : announcedLayoutAndRate (bytecodeWords prog) π with
  | none => exact Nat.zero_le _
  | some x => exact stackLog_le_of_announced h

/-- A proof announces the layout its first scalars give. -/
theorem announced_eq {bc : List K} {proof : Proof} {xs : List E} {x : Verifier.Layout × ℕ}
    (hs : Extraction.AgreementSet.takeScalars (2 + tables.length) proof = some xs)
    (hx : sizesOf bc xs = some x) : announcedLayoutAndRate bc proof = some x := by
  have h := Extraction.AgreementSet.readPure_of_ground (2 + tables.length)
    ⟨⟨default, [], none⟩, proof, [], {}⟩ rfl
  rw [hs] at h
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
  unfold announcedLayoutAndRate
  rw [runPure_readSizes]
  unfold readSizesPure
  rw [hr, Option.bind_some, show r.1 = xs from e, hx]
  rfl

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
  (π : KeccakState → m KeccakState)

/-- A run of `n` reads then `f` reads the proof's first `n` scalars. -/
theorem run_readScalars_bind {β : Type} : ∀ (n : ℕ) (s : VerifierProgramState)
    (f : List E → VerifierProgram β) {b : β} {s' : VerifierProgramState},
    some (b, s') ∈ support (Iop.run π ((VerifierProgram.readScalars n).bind f) s) →
    ∃ xs, Extraction.AgreementSet.takeScalars n s.proof = some xs ∧
      ∃ s₁, some (b, s') ∈ support (Iop.run π (f xs) s₁)
  | 0, s, _, _, _, h => ⟨[], rfl, s, h⟩
  | n + 1, s, f, _, _, h => by
    have e : (VerifierProgram.readScalars (n + 1)).bind f = .read fun x ↦
        (VerifierProgram.readScalars n).bind fun xs ↦ f (x :: xs) := by
      simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
        VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
      rfl
    rw [e, Iop.run] at h
    split at h
    · next x rest hst _ =>
      rw [mem_support_bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      obtain ⟨xs, hxs, s₁, h⟩ := run_readScalars_bind n _ _ h
      refine ⟨x :: xs, ?_, s₁, h⟩
      rw [Extraction.AgreementSet.takeScalars, hst, Option.bind_some]
      exact congrArg (Option.map (x :: ·)) hxs
    · rw [mem_support_pure_iff] at h
      cases h

/-- A run past `readAnnouncedSizes` read sizes `sizesOf` admits off the proof's first scalars. -/
theorem sizes_of_run {bc : List K} {β : Type} {k : Verifier.Layout × ℕ → VerifierProgram β}
    {s : VerifierProgramState} {b : β} {s' : VerifierProgramState}
    (h : some (b, s') ∈ support (Iop.run π ((readAnnouncedSizes bc).bind k) s)) :
    ∃ xs x, Extraction.AgreementSet.takeScalars (2 + tables.length) s.proof = some xs ∧
      sizesOf bc xs = some x := by
  rw [readAnnouncedSizes_eq, VerifierProgram.bind_eq, VerifierProgram.bind_assoc] at h
  obtain ⟨xs, hxs, s₁, h⟩ := run_readScalars_bind π _ _ _ h
  refine ⟨xs, ?_⟩
  cases hx : sizesOf bc xs with
  | some x => exact ⟨x, hxs, rfl⟩
  | none =>
    simp only [hx] at h
    rw [show (Iop.liftOption (none : Option (Verifier.Layout × ℕ))).bind k =
        VerifierProgram.fail from rfl, Iop.run, mem_support_pure_iff] at h
    cases h

end Run

theorem lite_of_built {bc : List K} {lm : ℕ} {rows : List ℕ} {L : Verifier.Layout}
    (h : buildLayout bc lm rows = some L) : buildLayoutLite bc lm rows = some (layoutLite L) := by
  rw [buildLayoutLite_eq, h]
  rfl

/-- **Where the verifier accepts, the proof announces a layout `buildLayout` gives**, of a stack
of at least `2^16`. -/
theorem built_of_accepts {prog : LeanIsaProgram} {input : PublicInput} {π : Proof}
    (h : Accepts prog input π) :
    ∃ L lm rows, buildLayoutLite (bytecodeWords prog) lm rows = some L ∧
      CostMachine.announcedStackLog prog π = L.stackLog ∧
        Pcs.Parameters.Whir.minLogStack ≤ L.stackLog := by
  change true ∈ support (verifyWith Common.queryPermutation (bytecodeWords prog)
    (publicInputDigest input) π) at h
  unfold verifyWith runProof at h
  rw [mem_support_bind_iff] at h
  obtain ⟨_, -, h⟩ := h
  rw [mem_support_bind_iff] at h
  obtain ⟨r, hr, h⟩ := h
  split at h
  · unfold leanVmVerifierProgram verifyExecution at hr
    simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc] at hr
    obtain ⟨xs, x, hxs, hx⟩ := sizes_of_run queryPermutation hr
    refine ⟨layoutLite x.1, _, _, lite_of_built (sizesOf_spec hx).layout, ?_,
      (sizesOf_spec hx).stack_ge⟩
    unfold CostMachine.announcedStackLog
    rw [announced_eq hxs hx]
    rfl
  · rw [mem_support_pure_iff] at h
    cases h

/-- A layout of the program's bytecode has its `2^logSize` rows. -/
theorem logBytecode_of_built {prog : LeanIsaProgram} {lm : ℕ} {rows : List ℕ} {L : LayoutLite}
    (h : buildLayoutLite (bytecodeWords prog) lm rows = some L) :
    L.logBytecode = prog.logSize := by
  unfold buildLayoutLite layoutOfLength at h
  rw [EndToEnd.Front.log2Strict_length_bytecodeWords] at h
  dsimp only at h
  split_ifs at h
  cases h
  exact Nat.add_sub_cancel _ _

/-- An extracted execution's memory is below the announced stack. -/
theorem logMemory_lt_of_extract {prog : LeanIsaProgram} {input : PublicInput} {T : OracleQueryLog}
    {π : Proof} {t : Execution prog} (ht : transcriptExtractor (prog, input) T π = some t) :
    t.logMemorySize < CostMachine.announcedStackLog prog π := by
  change extractML prog input (permutationQueriesVcv T) π = some t at ht
  rw [← Direct.extractFL_eq] at ht
  exact (Ram.Price.Ext.extractFDL_logMemory_lt ht).1

/-- **The stack's facts.** -/
public theorem stackFacts : StackFacts where
  stackLog_le prog _ π _ := announcedStackLog_le prog π
  stackLog_ge _ _ _ h :=
    let ⟨_, _, _, _, he, hge⟩ := built_of_accepts h
    he ▸ hge
  logSize_le _ _ _ h := by
    obtain ⟨L, _, _, hb, he, -⟩ := built_of_accepts h
    rw [he, ← logBytecode_of_built hb]
    exact (logBytecode_lt_stackLog hb).le
  logMemory_le _ _ _ _ _ _ ht := (logMemory_lt_of_extract ht).le

/-! ## The program's facts -/

@[expose] public section

/-- **Function `0`'s run on an encoded input**: to the extraction's encoding. -/
theorem extractorProgram_spec (prog : LeanIsaProgram) (input : PublicInput) (T : OracleQueryLog)
    (π : Proof) :
    RunsBodyS extractorProgram 0 Dict.empty
      [encodeValue (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray]
      (encodeValue (extractorOutput (transcriptExtractor (prog, input) T π)))
      (extractorFlatD Dict.empty
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray).1
      (extractorPrice
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray) := by
  have e : (extractorFlatD Dict.empty
      (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray).2 =
        extractorOutput (transcriptExtractor (prog, input) T π) := by
    rw [extractorFlatD_encode]
    change _ = extractorOutput (extractML prog input (permutationQueriesVcv T) π)
    cases extractML prog input (permutationQueriesVcv T) π <;> rfl
  rw [← e]
  exact extractorProgram_runs _

/-- **The compiled extractor's price**, where the verifier accepts with at most `2^128`
queries: within `extractorPriceBound`, the parts' bounds (`linkParts`) assembled. -/
theorem extractor_price_le (prog : LeanIsaProgram) (input : PublicInput) (T : OracleQueryLog)
    (π : Proof) (hacc : Accepts prog input π) (hN : (permutationQueriesVcv T).length ≤ 2 ^ 128) :
    extractorPrice (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray ≤
      extractorPriceBound (CostMachine.announcedStackLog prog π)
        (permutationQueriesVcv T).length := by
  have h := Ram.Price.Ext.extractorFlatD_price_le Ram.Price.Ext.linkParts prog input T π hacc hN
    (stackFacts.logSize_le prog input π hacc)
  have hm : mainPrice ≤ 2 ^ 12 := by decide
  unfold extractorPrice extractorPriceBound
  generalize CostMachine.announcedStackLog prog π = μ at *
  generalize (permutationQueriesVcv T).length = n at *
  have : (1740000 + 2500) * μ * 2 ^ μ = 1742500 * (μ * 2 ^ μ) := by ring
  omega

/-- **The extractor's facts.** -/
noncomputable def extractorFacts : ExtractorFacts extractorProgram where
  supported := extractorProgram_supported
  size_le := by
    rw [extractorProgram_size]
    decide
  layout := by
    rw [extractorProgram_layout]
    decide
  price prog input T π :=
    extractorPrice (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray
  spec prog input T π := ⟨_, extractorProgram_spec prog input T π⟩
  price_le := extractor_price_le

end

end LeanVM.Ram.End

namespace LeanVM.CostMachine

open Cost.Machine

/-- **The extractor's program**: the compiled extractor (`Ram.End.extractorProgram`), on the
statement's machine. -/
@[expose] public def knowledgeExtractorProgram : Program := Cost.Ram.compile Ram.End.extractorProgram

/-- **Knowledge soundness of the extractor's program.** -/
public theorem knowledgeExtractorProgram_sound :
    KnowledgeSoundnessVcv (extractorComputedByVcv knowledgeExtractorProgram) :=
  Ram.End.knowledgeSoundness_of_facts Ram.End.extractorFacts Ram.End.stackFacts

end LeanVM.CostMachine
