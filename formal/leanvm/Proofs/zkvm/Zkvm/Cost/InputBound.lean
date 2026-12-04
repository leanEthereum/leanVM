module

public import Zkvm.Statement.CostMachine
public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CompletenessChoice
import Zkvm.Facts.Encode
import Zkvm.Verifier.Cost
import Zkvm.Wire.Honest

/-!
# An accepted proof's extractor input is short

The extractor program reads its whole input, `CostMachine.encodeLeanVmKnowledgeExtractorInput`, while
its budget depends only on the announced stack size and the number of permutation queries. Where
the verifier accepts, the input is at most `inputBound N` numbers, `N` the permutation queries:

* the program: its log-size, then `2^logSize ≤ 2^30` instructions of at most `12` numbers;
* the public input: `4`; the queries: their count, then `51` numbers each (a direction and two
  states of `25` lanes);
* the proof: the verifier reads at most `leanVmCost = 54825` scalars along every run
  (`costLE_leanVmProgram`), opens at most `wireMaxPhases = 8` phases of `1` to `256` positions, of
  commitments at most `32` high and `64` wide (`Wire.wired_leanVmProgram`), and accepts only with
  the stream and the openings consumed and every opening of its commitment's shape (`runProof`,
  `openPhase`): at most `1 + 2 · 54825` numbers for the stream and `1 + 8 · (1 + 256 · 195)` for
  the openings (`proof_shape_of_accepts`).

The bound holds for the verifier over any permutation in any monad whose support is exact
(`extractorInput_length_le`), so in the experiment (`extractorInput_length_le_of_mem_support`).
-/

open Snark

namespace LeanVM.Ram

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Common
  Common.Parameters Common.Transcript
open LeanVM.Protocol.Verifier
open Cost.Machine
open Cost.Machine (Encode encode)

/-! ## The run consumes a bounded proof -/

/-- The shapes (height, width) of the roots read so far. -/
def rootShapes (roots : List (Digest256 × ℕ × ℕ)) : List (ℕ × ℕ) :=
  roots.map fun r ↦ (r.2.1, r.2.2)

theorem rootShapes_append (roots : List (Digest256 × ℕ × ℕ)) (r : Digest256 × ℕ × ℕ) :
    rootShapes (roots ++ [r]) = rootShapes roots ++ [(r.2.1, r.2.2)] := by
  simp [rootShapes]

/-- A phase within the wire bounds: at most `256` openings, each leaf at most `64` words and each
path at most `32` siblings. -/
def PhaseSmall (phase : List Opening) : Prop :=
  phase.length ≤ 256 ∧ ∀ o ∈ phase, o.leaf.length ≤ 64 ∧ o.path.length ≤ 32

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
  (π : KeccakState → m KeccakState)

theorem openPhase_shape {root : Digest256} {height width : ℕ} {ps : List ℕ} {phase : List Opening}
    {rows : List (List K)} (h : some rows ∈ support (openPhase π root height width ps phase)) :
    (∀ o ∈ phase, o.leaf.length = width ∧ o.path.length = height) ∧
      phase.map Opening.leafIndex = ps := by
  unfold openPhase at h
  split_ifs at h with hc
  · exact hc
  · rw [mem_support_pure_iff] at h
    cases h

/-- **What a run consumes**: a run of a program of cost `n` whose openings are within the wire
bounds, `w` of them left, reads at most `n` scalars and at most `w` phases, each within the wire
bounds. -/
theorem run_consumes {α : Type} {height : ℕ} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (n w : ℕ) {Q : α → Prop}
      {R : α → List (ℕ × ℕ) → ℕ → Prop} {a : α} {s' : VerifierProgramState},
      VerifierProgram.Costs height p n Q → Wire.Wired p (rootShapes s.roots) w R →
      some (a, s') ∈ support (Iop.run π p s) →
      s.stream.length ≤ n + s'.stream.length ∧
        ∃ os, s.openings = os ++ s'.openings ∧ os.length ≤ w ∧
          ∀ ph ∈ os, PhaseSmall ph := by
  intro p
  induction p with
  | ret b =>
    intro s n w Q R a s' _ _ h
    rw [Iop.run, mem_support_pure_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, [], by simp, by simp, by simp⟩
  | fail =>
    intro s n w Q R a s' _ _ h
    rw [Iop.run, mem_support_pure_iff] at h
    cases h
  | read k ih =>
    intro s n w Q R a s' hc hw h
    rw [Iop.run] at h
    split at h
    · next x xs hst _ =>
      rw [mem_support_bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      obtain ⟨h1, os, h2, h3, h4⟩ := ih x _ (n - 1) w (hc.2 x) (by exact hw x) h
      refine ⟨?_, os, h2, h3, h4⟩
      rw [hst]
      have := hc.1
      simp only [List.length_cons] at h1 ⊢
      omega
    · rw [mem_support_pure_iff] at h
      cases h
  | sample k ih =>
    intro s n w Q R a s' hc hw h
    rw [Iop.run, mem_support_bind_iff] at h
    obtain ⟨⟨c, _⟩, -, h⟩ := h
    dsimp only at h
    obtain ⟨h1, h2⟩ := ih c _ (n - 4) w (hc.2 c) (by exact hw c) h
    have h1' : s.stream.length ≤ n - 4 + s'.stream.length := h1
    exact ⟨by have := hc.1; omega, h2⟩
  | grind bits k ih =>
    intro s n w Q R a s' hc hw h
    rw [Iop.run] at h
    split at h
    · next x xs hst _ =>
      rw [mem_support_bind_iff] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := h
      dsimp only at h
      split_ifs at h
      · obtain ⟨h1, h2⟩ := ih _ (n - 5) w hc.2 (by exact hw) h
        refine ⟨?_, h2⟩
        rw [hst]
        have := hc.1
        simp only [List.length_cons] at h1 ⊢
        omega
      · rw [mem_support_pure_iff] at h
        cases h
    · rw [mem_support_pure_iff] at h
      cases h
  | commit ht wd k ih =>
    intro s n w Q R a s' hc hw h
    rw [Iop.run] at h
    split at h
    · next x0 x1 xs hst _ =>
      rw [mem_support_bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      rw [mem_support_bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      have hw' : Wire.Wired k (rootShapes s.roots ++ [(ht, wd)]) w R := hw
      obtain ⟨h1, h2⟩ := ih _ (n - 2) w hc.2.2 (by rw [rootShapes_append]; exact hw') h
      refine ⟨?_, h2⟩
      rw [hst]
      have := hc.2.1
      simp only [List.length_cons] at h1 ⊢
      omega
    · rw [mem_support_pure_iff] at h
      cases h
  | query i ps k ih =>
    intro s n w Q R a s' hc hw h
    rw [Iop.run] at h
    split at h
    · next root ht wd phase rest hri hso =>
      rw [mem_support_bind_iff] at h
      obtain ⟨r, hr, h⟩ := h
      cases r with
      | none =>
        rw [mem_support_pure_iff] at h
        cases h
      | some rows =>
        obtain ⟨hshape, hpos⟩ := openPhase_shape π hr
        obtain ⟨hw0, hq, hk⟩ := hw
        have hsh : (rootShapes s.roots).getD i (0, 0) = (ht, wd) := by
          simp [rootShapes, List.getD_eq_getElem?_getD, hri]
        rw [hsh] at hq
        obtain ⟨-, hql, hht, hwd, -⟩ := hq
        dsimp only at h
        obtain ⟨h1, os, h2, h3, h4⟩ := ih rows _ (n - VerifierProgram.openCost height ps.length)
          (w - 1) (hc.2 rows) (by exact hk rows) h
        have h1' : s.stream.length ≤ n - VerifierProgram.openCost height ps.length +
          s'.stream.length := h1
        have h2' : rest = os ++ s'.openings := h2
        refine ⟨by omega, phase :: os, ?_, ?_, ?_⟩
        · rw [hso, h2']
          rfl
        · simp only [List.length_cons]
          omega
        · intro ph hph
          rcases List.mem_cons.mp hph with rfl | hph
          · have hlen : ph.length = ps.length := by
              rw [← hpos, List.length_map]
            refine ⟨?_, fun o ho ↦ ?_⟩
            · have : wireMaxQueries = 256 := rfl
              omega
            · obtain ⟨hl, hp⟩ := hshape o ho
              have : wireMaxLeafWords = 64 := rfl
              have : wireMaxHeight = 32 := rfl
              omega
          · exact h4 ph hph
    · rw [mem_support_pure_iff] at h
      cases h

/-- An accepting `runProof` ends with the stream and the openings consumed. -/
theorem consumed_of_runProof {P : VerifierProgram Bool} {seed : KeccakState} {proof : Proof}
    (h : true ∈ support (runProof π P seed proof)) :
    ∃ s', some (true, s') ∈
        support (Iop.run π P ⟨⟨seed, [], none⟩, proof.stream, proof.openings, []⟩) ∧
      s'.stream = [] ∧ s'.openings = [] := by
  unfold runProof at h
  rw [mem_support_bind_iff] at h
  obtain ⟨r, hr, h⟩ := h
  split at h
  · next st =>
    rw [mem_support_pure_iff] at h
    have h' := h.symm
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h'
    exact ⟨st, hr, h'.1, h'.2⟩
  · rw [mem_support_pure_iff] at h
    cases h

end Run

/-! ## The bounds -/

@[expose] public section

/-- **The extractor input's length bound** at `N` permutation queries: the program's
`1 + 12 · 2^30`, the public input's `4`, the queries' `1 + 51 · N`, the proof's
`(1 + 2 · 54825) + (1 + 8 · (1 + 256 · 195)) = 509020`. -/
def inputBound (N : ℕ) : ℕ := 51 * N + 12 * 2 ^ 30 + 509026

/-- The extractor input's length bound at a program of at most `2^ℓ` instructions. -/
def inputBoundAt (ℓ N : ℕ) : ℕ := 51 * N + 12 * 2 ^ ℓ + 509026

theorem inputBoundAt_le {ℓ N : ℕ} (h : ℓ ≤ 30) : inputBoundAt ℓ N ≤ inputBound N := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  unfold inputBoundAt inputBound
  omega

/-- The verifier can accept `π` (`true` is a possible verdict, over some answers). -/
abbrev Accepts (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) : Prop :=
  true ∈ support (leanVmVerifier Common.queryPermutation prog input π)

section Accepts

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
  (π : KeccakState → m KeccakState)

/-- **An accepted proof's shape**: at most `54825` scalars, at most `8` phases, each of at most
`256` openings with leaves of at most `64` words and paths of at most `32` siblings. -/
theorem proof_shape_of_accepts {program : LeanIsaProgram} {input : PublicInput} {proof : Proof}
    (h : true ∈ support (leanVmVerifier π program input proof)) :
    proof.stream.length ≤ 54825 ∧ proof.openings.length ≤ 8 ∧
      ∀ phase ∈ proof.openings, phase.length ≤ 256 ∧
        ∀ o ∈ phase, o.leaf.length ≤ 64 ∧ o.path.length ≤ 32 := by
  change true ∈ support (verifyWith π (bytecodeWords program) (publicInputDigest input) proof) at h
  unfold verifyWith at h
  rw [mem_support_bind_iff] at h
  obtain ⟨seed, -, h⟩ := h
  obtain ⟨s', hr, hs, ho⟩ := consumed_of_runProof π h
  have hc := costLE_leanVmProgram (bytecodeWords program) (publicInputDigest input)
  have hw := Wire.wired_leanVmProgram (bytecodeWords program) (publicInputDigest input)
  obtain ⟨h1, os, h2, h3, h4⟩ := run_consumes π _ _ _ _ hc (by exact hw) hr
  rw [hs] at h1
  rw [ho, List.append_nil] at h2
  have hcost : leanVmCost = 54825 := by decide
  have hph : wireMaxPhases = 8 := rfl
  simp only [List.length_nil, Nat.add_zero] at h1
  simp only at h2
  rw [h2]
  exact ⟨by omega, by omega, h4⟩

end Accepts

end

/-! ## Encoding lengths -/

theorem flatMap_length_le {α β : Type} (f : α → List β) (c : ℕ) :
    ∀ l : List α, (∀ x ∈ l, (f x).length ≤ c) → (l.flatMap f).length ≤ l.length * c
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x List.mem_cons_self
    have := flatMap_length_le f c l fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

theorem encode_list_length_le {α : Type} [Encode α] (l : List α) (c : ℕ)
    (h : ∀ x ∈ l, (encode x).length ≤ c) : (encode l).length ≤ 1 + l.length * c := by
  show (l.length :: l.flatMap encode).length ≤ _
  have := flatMap_length_le encode c l h
  simp only [List.length_cons]
  omega

theorem encode_instruction_length_le (i : LeanIsaInstruction) : (encode i).length ≤ 12 := by
  cases i <;> simp [CostMachine.encode_E, CostMachine.encode_fun, CostMachine.encode_derefMode,
    CostMachine.encode_keccakOutputCells]

/-- The input's program: its log-size and `12` numbers an instruction at most. -/
public theorem encode_program_length_le (program : LeanIsaProgram) :
    (encode program).length ≤ 1 + 12 * 2 ^ program.logSize := by
  show (encode program.logSize ++ (List.ofFn program.instructions).flatMap encode).length ≤ _
  have h := flatMap_length_le encode 12 (List.ofFn program.instructions) fun i _ ↦
    encode_instruction_length_le i
  rw [List.length_ofFn] at h
  rw [List.length_append]
  have : (encode program.logSize).length = 1 := rfl
  omega

theorem encode_input_length (input : PublicInput) : (encode input).length = 4 := by
  simp [encode]

theorem encode_queries_length (qs : List (Common.PermutationQuery KeccakState × KeccakState)) :
    (encode qs).length ≤ 1 + qs.length * 51 :=
  encode_list_length_le qs 51 fun q _ ↦ by
    rcases q with ⟨q | q, y⟩ <;> simp [encode]

theorem encode_opening_length_le (o : Opening) (hl : o.leaf.length ≤ 64)
    (hp : o.path.length ≤ 32) : (encode o).length ≤ 195 := by
  show (encode o.leafIndex ++ encode o.leaf ++ encode o.path).length ≤ _
  have h1 := encode_list_length_le o.leaf 1 fun x _ ↦ by simp [encode]
  have h2 := encode_list_length_le o.path 4 fun x _ ↦ by simp [encode]
  simp only [List.length_append]
  have : (encode o.leafIndex).length = 1 := rfl
  omega

@[expose] public section

section Accepts

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
  (π : KeccakState → m KeccakState)

/-- **An accepted proof is at most `509020` numbers.** -/
theorem encode_proof_length_le {program : LeanIsaProgram} {input : PublicInput} {proof : Proof}
    (h : true ∈ support (leanVmVerifier π program input proof)) :
    (encode proof).length ≤ 509020 := by
  obtain ⟨hs, hn, hph⟩ := proof_shape_of_accepts π h
  show (encode proof.stream ++ encode proof.openings).length ≤ _
  have h1 := encode_list_length_le proof.stream 2 fun x _ ↦ by simp [encode]
  have h2 := encode_list_length_le proof.openings (1 + 256 * 195) fun phase hp ↦ by
    obtain ⟨hl, ho⟩ := hph phase hp
    have := encode_list_length_le phase 195 fun o hmem ↦
      encode_opening_length_le o (ho o hmem).1 (ho o hmem).2
    have := Nat.mul_le_mul_right 195 hl
    omega
  rw [List.length_append]
  have := Nat.mul_le_mul_right (1 + 256 * 195) hn
  have := Nat.mul_le_mul_right 2 hs
  omega

/-- Where the verifier accepts, the extractor's input is at most `inputBoundAt ℓ N` numbers, `ℓ`
the program's log-size. -/
theorem extractorInput_length_le_at {program : LeanIsaProgram} {input : PublicInput}
    {proof : Proof} (transcript : Common.OracleQueryLog)
    (h : true ∈ support (leanVmVerifier π program input proof)) :
    (CostMachine.encodeLeanVmKnowledgeExtractorInput program input transcript proof).length ≤
      inputBoundAt program.logSize (permutationQueries transcript).length := by
  unfold CostMachine.encodeLeanVmKnowledgeExtractorInput inputBoundAt
  have h1 := encode_program_length_le program
  have h2 := encode_input_length input
  have h3 := encode_queries_length (permutationQueries transcript)
  have h4 := encode_proof_length_le π h
  simp only [List.length_append]
  omega

/-- **Where the verifier accepts, the extractor's input is short**: at most `inputBound N`
numbers, `N` the transcript's permutation queries, for the verifier over any permutation in any
monad whose support is exact. -/
theorem extractorInput_length_le {program : LeanIsaProgram} {input : PublicInput} {proof : Proof}
    (transcript : Common.OracleQueryLog)
    (h : true ∈ support (leanVmVerifier π program input proof)) :
    (CostMachine.encodeLeanVmKnowledgeExtractorInput program input transcript proof).length ≤
      inputBound (permutationQueries transcript).length :=
  (extractorInput_length_le_at π transcript h).trans (inputBoundAt_le program.logSize_le)

end Accepts

/-- **The extractor's input is short where the experiment's verifier accepts**
(`extractorInput_length_le` over `Common.queryPermutation`), for every transcript. -/
theorem extractorInput_length_le_of_accepts {program : LeanIsaProgram} {input : PublicInput}
    {proof : Proof} (transcript : Common.OracleQueryLog)
    (h : Accepts program input proof) :
    (CostMachine.encodeLeanVmKnowledgeExtractorInput program input transcript proof).length ≤
      inputBound (permutationQueries transcript).length :=
  extractorInput_length_le Common.queryPermutation transcript h

/-- **The extractor's input is short on every accepted outcome** of the knowledge-soundness
experiment. -/
theorem extractorInput_length_le_of_mem_support
    {adversary : Snark.Adversary leanVmArgument.Statement}
    {outcome : Snark.Outcome leanVmArgument.Statement}
    (ho : outcome ∈ support (leanVmArgument.knowledgeExperiment adversary))
    (hacc : outcome.accepted = true) :
    (CostMachine.encodeLeanVmKnowledgeExtractorInput outcome.statement.1 outcome.statement.2
        outcome.transcript outcome.proof).length ≤
      inputBound (permutationQueries outcome.transcript).length := by
  refine extractorInput_length_le Common.queryPermutation _ ?_
  unfold Snark.Argument.knowledgeExperiment Common.runWithRandomPermutation at ho
  have ho := OracleComp.support_simulateQ_run'_subset _ _ _ ho
  rw [mem_support_bind_iff] at ho
  obtain ⟨⟨⟨x, proof⟩, transcript⟩, -, ho⟩ := ho
  rw [mem_support_bind_iff] at ho
  obtain ⟨accepted, hv, ho⟩ := ho
  rw [mem_support_pure_iff] at ho
  subst ho
  subst hacc
  exact hv

end

end LeanVM.Ram
