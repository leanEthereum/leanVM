module

public import Security.Snark
public import Security.LeanVm
public import Theory.Zkvm.CompletenessChoice
public import Zkvm.ExperimentVcv
public import Zkvm.Cost.ExtractorVcv
import Zkvm.Facts.Encode
import Zkvm.Verifier.Cost
import Snark.Rom.OpenWithHash
import VCVio.EvalDist.List
import Snark.Sponge.KeccakHash

/-!
# An accepted proof's extractor input is short

The extractor program reads its whole input,
`CostMachine.encodeLeanVmKnowledgeExtractorInputVcv`, while its budget depends only on the announced
stack size and the number of permutation queries. Where the verifier accepts, the input is at most
`inputBound N` numbers, `N` the permutation queries:

* the program: its log-size, then `2^logSize ≤ 2^30` instructions of at most `12` numbers;
* the public input: `4`; the queries: their count, then `51` numbers each (a direction and two
  states of `25` lanes);
* the proof: its length, then its bytes. Every run of the verifier costs at most `leanVmCost`
  quarters of a query, fewer than `2^16`, its commitments at most `costHeight = 28` high with
  rows of at most `64` words (`costLE_leanVmProgram`). A scalar is `16` bytes at a cost of at
  least `1`, and an opened position reads at most its row and a digest a level
  (`openWith_length`, over `Snark/Rom/OpenWithHash.lean`'s byte lemmas), `512 + 32 · 28` bytes at a
  cost of `4 · 29`: a run reads at most `16` bytes a quarter (`run_consumes`). The verifier accepts
  only with every byte read (`runProof`): at most `16 · leanVmCost ≤ 2^20` bytes
  (`proof_length_of_accepts`).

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
open Common.KeccakHash Snark.KeccakHash Snark.Rom

/-! ## What an opening reads -/

theorem takeScalar_length {bytes rest : Bytes} {x : E} (h : takeScalar bytes = some (x, rest)) :
    bytes.length = 16 + rest.length := by
  obtain ⟨pre, hl, rfl⟩ := takeScalar_eq_some h
  rw [List.length_append, hl]

/-- A level reads at most a digest a node. -/
theorem pairUp_length : ∀ (nodes : List (ℕ × Digest256)) {bytes rest : Bytes}
    {pairs : List (ℕ × Digest256 × Digest256)}, pairUp nodes bytes = some (pairs, rest) →
      bytes.length ≤ 32 * nodes.length + rest.length
  | [], _, _, _, h => by
    rw [pairUp] at h
    cases h
    omega
  | [(i, node)], _, _, _, h => by
    rw [pairUp] at h
    obtain ⟨⟨_, _⟩, hd, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨pre, hl, rfl⟩ := takeDigestBack_eq_some hd
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  | (i, node) :: (j, next) :: tl, bytes, rest, pairs, h => by
    rw [pairUp] at h
    split_ifs at h with hc
    · obtain ⟨⟨_, _⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have := pairUp_length tl hp
      simp only [List.length_cons]
      omega
    · obtain ⟨⟨_, b0⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_, b1⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨pre, hl, rfl⟩ := takeDigestBack_eq_some hd
      have := pairUp_length ((j, next) :: tl) hp
      simp only [List.length_append, List.length_cons] at this ⊢
      omega
termination_by nodes => nodes.length

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
  (π : KeccakState → m KeccakState)

/-- `climbLevels` reads at most a digest a node a level. -/
theorem climbLevels_length : ∀ (h : ℕ) (nodes : List (ℕ × Digest256)) {bytes rest : Bytes}
    {levels : List (List (ℕ × Digest256 × Digest256))} {top : List (ℕ × Digest256)},
    some (levels, top, rest) ∈ support (climbLevels π h nodes bytes) →
      bytes.length ≤ 32 * (h * nodes.length) + rest.length
  | 0, nodes, bytes, rest, levels, top, hs => by
    rw [climbLevels, mem_support_pure_iff] at hs
    cases hs
    omega
  | h + 1, nodes, bytes, rest, levels, top, hs => by
    rw [climbLevels] at hs
    split at hs
    · rw [mem_support_pure_iff] at hs
      cases hs
    · next pairs b1 hp =>
      rw [mem_support_bind_iff] at hs
      obtain ⟨up, hup, hs⟩ := hs
      rw [mem_support_bind_iff] at hs
      obtain ⟨r, hr, hs⟩ := hs
      split at hs
      · rw [mem_support_pure_iff] at hs
        cases hs
      · rw [mem_support_pure_iff] at hs
        cases hs
        have hl := List.length_of_mem_support_mapM _ _ _ hup
        have h1 := (pairUp_prefix nodes bytes hp).1
        have h2 := pairUp_length nodes hp
        have h3 := climbLevels_length h up hr
        have h4 := Nat.mul_le_mul_left h (hl ▸ h1 : up.length ≤ nodes.length)
        have h5 : (h + 1) * nodes.length = h * nodes.length + nodes.length := Nat.succ_mul _ _
        omega

/-- **An opening reads at most a row and a path a position.** -/
theorem openWith_length {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {bytes rest : Bytes} {os : List Opening}
    (hs : some (os, rest) ∈ support (openWith π root height width row ps bytes)) :
    bytes.length ≤ ps.length * (8 * row + 32 * height) + rest.length := by
  unfold openWith at hs
  dsimp only at hs
  split at hs
  · rw [mem_support_pure_iff] at hs
    cases hs
  · next leaves b1 hl =>
    rw [mem_support_bind_iff] at hs
    obtain ⟨nodes, hn, hs⟩ := hs
    rw [mem_support_bind_iff] at hs
    obtain ⟨r, hr, hs⟩ := hs
    split at hs
    · rw [mem_support_pure_iff] at hs
      cases hs
    · split_ifs at hs
      · rw [mem_support_pure_iff] at hs
        cases hs
        have hl' : readLeaves width row (distinctPositions ps) [] bytes = some (leaves, b1) := hl
        obtain ⟨_, rfl, hmap, -, pre, hpre, rfl⟩ := readLeaves_eq_some _ hl'
        have h1 : leaves.length = (distinctPositions ps).length := by
          rw [← hmap, List.length_map]
        have h3 := List.length_of_mem_support_mapM _ _ _ hn
        have h4 := climbLevels_length π height nodes hr
        have h5 := length_distinctPositions_le ps
        rw [h3, h1] at h4
        have h6 := Nat.mul_le_mul_left (8 * row) h5
        have h7 := Nat.mul_le_mul_left height h5
        rw [List.length_append, hpre, Nat.mul_add, Nat.mul_comm ps.length (8 * row),
          Nat.mul_comm ps.length (32 * height), Nat.mul_assoc 32]
        omega
      · rw [mem_support_pure_iff] at hs
        cases hs

/-! ## What a run reads -/

/-- The roots read are at most `height` high, their rows at most `64` words. -/
def RootsSmall (height : ℕ) (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Prop :=
  ∀ e ∈ roots, e.2.1 ≤ height ∧ e.2.2.2 ≤ 64

/-- **What a run reads**: a run of a program of cost `n`, its commitments at most `height ≥ 14`
high with rows of at most `64` words, reads at most `16 n` bytes: a scalar is `16` bytes at a
cost of at least `1`, and a position's row and path are at most `512 + 32 height` bytes at a cost
of `4 (1 + height)`. -/
theorem run_consumes {α : Type} {height : ℕ} (hh : 14 ≤ height) :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (n : ℕ) {Q : α → Prop} {a : α}
      {s' : VerifierProgramState}, VerifierProgram.Costs height p n Q →
      RootsSmall height s.roots →
      some (a, s') ∈ support (Iop.run π p s) → s.proof.length ≤ 16 * n + s'.proof.length := by
  intro p
  induction p with
  | ret b =>
    intro s n Q a s' _ _ h
    rw [Iop.run, mem_support_pure_iff] at h
    cases h
    omega
  | fail =>
    intro s n Q a s' _ _ h
    rw [Iop.run, mem_support_pure_iff] at h
    cases h
  | read k ih =>
    intro s n Q a s' hc hr h
    rw [Iop.run] at h
    split at h
    · next x rest hx _ =>
      rw [mem_support_bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      have : rest.length ≤ 16 * (n - 1) + s'.proof.length := ih x _ (n - 1) (hc.2 x) (by exact hr) h
      have := takeScalar_length hx
      have := hc.1
      omega
    · rw [mem_support_pure_iff] at h
      cases h
  | sample k ih =>
    intro s n Q a s' hc hr h
    rw [Iop.run, mem_support_bind_iff] at h
    obtain ⟨⟨c, sponge⟩, -, h⟩ := h
    have : s.proof.length ≤ 16 * (n - 4) + s'.proof.length :=
      ih c { s with sponge := sponge } (n - 4) (hc.2 c) (by exact hr) h
    have := hc.1
    omega
  | grind bits k ih =>
    intro s n Q a s' hc hr h
    rw [Iop.run] at h
    split at h
    · next x rest hx _ =>
      rw [mem_support_bind_iff] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := h
      dsimp only at h
      split_ifs at h
      · have : rest.length ≤ 16 * (n - 5) + s'.proof.length := ih _ (n - 5) hc.2 (by exact hr) h
        have := takeScalar_length hx
        have := hc.1
        omega
      · rw [mem_support_pure_iff] at h
        cases h
    · rw [mem_support_pure_iff] at h
      cases h
  | commit ht wd row k ih =>
    intro s n Q a s' hc hr h
    rw [Iop.run] at h
    split at h
    · next x0 rest0 hx0 _ =>
      split at h
      · next x1 rest1 hx1 =>
        rw [mem_support_bind_iff] at h
        obtain ⟨_, -, h⟩ := h
        rw [mem_support_bind_iff] at h
        obtain ⟨_, -, h⟩ := h
        have hr' : RootsSmall height (s.roots ++ [(digestFromHalves (x0, x1), ht, wd, row)]) := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hr e he
          · rw [List.mem_singleton] at he
            subst he
            exact ⟨hc.1, hc.2.1⟩
        have : rest1.length ≤ 16 * (n - 2) + s'.proof.length :=
          ih _ (n - 2) hc.2.2.2 (by exact hr') h
        have := takeScalar_length hx0
        have := takeScalar_length hx1
        have := hc.2.2.1
        omega
      · rw [mem_support_pure_iff] at h
        cases h
    · rw [mem_support_pure_iff] at h
      cases h
  | query i ps k ih =>
    intro s n Q a s' hc hr h
    rw [Iop.run] at h
    split at h
    · next root ht wd row hri =>
      rw [mem_support_bind_iff] at h
      obtain ⟨r, ho, h⟩ := h
      split at h
      · next os rest =>
        obtain ⟨hht, hrow⟩ := hr _ (List.mem_of_getElem? hri)
        have h1 := openWith_length π ho
        have h2 : rest.length ≤
            16 * (n - VerifierProgram.openCost height ps.length) + s'.proof.length :=
          ih _ _ (n - VerifierProgram.openCost height ps.length) (hc.2 _) (by exact hr) h
        have h3 := hc.1
        have h4 := Nat.mul_le_mul_left ps.length
          (show 8 * row + 32 * ht ≤ 64 * (1 + height) by simp only at hht hrow; omega)
        rw [show ps.length * (64 * (1 + height)) = 16 * VerifierProgram.openCost height ps.length
          by unfold VerifierProgram.openCost; ring] at h4
        omega
      · rw [mem_support_pure_iff] at h
        cases h
    · rw [mem_support_pure_iff] at h
      cases h

/-- An accepting `runProof` ends with the stream and the openings consumed. -/
theorem consumed_of_runProof {P : VerifierProgram Bool} {seed : KeccakState} {proof : Proof}
    (h : true ∈ support (runProof π P seed proof)) :
    ∃ s', some (true, s') ∈ support (Iop.run π P ⟨⟨seed, [], none⟩, proof, [], {}⟩) ∧
      s'.proof = [] := by
  unfold runProof at h
  rw [mem_support_bind_iff] at h
  obtain ⟨r, hr, h⟩ := h
  split at h
  · next st =>
    rw [mem_support_pure_iff] at h
    exact ⟨st, hr, List.isEmpty_iff.mp h.symm⟩
  · rw [mem_support_pure_iff] at h
    cases h

end Run

/-! ## The bounds -/

@[expose] public section

/-- **The extractor input's length bound** at `N` permutation queries: the program's
`1 + 12 · 2^30`, the public input's `4`, the queries' `1 + 51 · N`, the proof's
`1 + 2^20`. -/
def inputBound (N : ℕ) : ℕ := 51 * N + 12 * 2 ^ 30 + 1048583

/-- The extractor input's length bound at a program of at most `2^ℓ` instructions. -/
def inputBoundAt (ℓ N : ℕ) : ℕ := 51 * N + 12 * 2 ^ ℓ + 1048583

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

/-- **An accepted proof is at most `16 · leanVmCost ≤ 2^20` bytes.** -/
theorem proof_length_of_accepts {program : LeanIsaProgram} {input : PublicInput} {proof : Proof}
    (h : true ∈ support (leanVmVerifier π program input proof)) :
    proof.length ≤ 2 ^ 20 := by
  change true ∈ support (verifyWith π (bytecodeWords program) (publicInputDigest input) proof) at h
  unfold verifyWith at h
  rw [mem_support_bind_iff] at h
  obtain ⟨seed, -, h⟩ := h
  obtain ⟨s', hr, hs⟩ := consumed_of_runProof π h
  have hc := costLE_leanVmProgram (bytecodeWords program) (publicInputDigest input)
  have hb := run_consumes π (show 14 ≤ costHeight by decide) _ _ _ hc
    (fun _ he ↦ absurd he List.not_mem_nil) hr
  rw [hs, List.length_nil, Nat.add_zero] at hb
  exact hb.trans (show 16 * leanVmCost ≤ 2 ^ 20 by decide +kernel)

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
  cases i with
  | keccak om t b c o x f => simp [CostMachine.encode_fun, CostMachine.encode_keccakFlags]
  | _ => simp [CostMachine.encode_E, CostMachine.encode_derefMode]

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

@[expose] public section

section Accepts

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
  (π : KeccakState → m KeccakState)

/-- **An accepted proof is at most `2^20 + 1` numbers.** -/
theorem encode_proof_length_le {program : LeanIsaProgram} {input : PublicInput} {proof : Proof}
    (h : true ∈ support (leanVmVerifier π program input proof)) :
    (encode proof).length ≤ 1048577 := by
  have hl := proof_length_of_accepts π h
  rw [CostMachine.length_encode_proof]
  omega

/-- Where the verifier accepts, the extractor's input is at most `inputBoundAt ℓ N` numbers, `ℓ`
the program's log-size. -/
theorem extractorInput_length_le_at {program : LeanIsaProgram} {input : PublicInput}
    {proof : Proof} (transcript : Common.OracleQueryLog)
    (h : true ∈ support (leanVmVerifier π program input proof)) :
    (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv program input transcript proof).length ≤
      inputBoundAt program.logSize (permutationQueriesVcv transcript).length := by
  unfold CostMachine.encodeLeanVmKnowledgeExtractorInputVcv inputBoundAt
  have h1 := encode_program_length_le program
  have h2 := encode_input_length input
  have h3 := encode_queries_length (permutationQueriesVcv transcript)
  have h4 := encode_proof_length_le π h
  simp only [List.length_append]
  omega

/-- **Where the verifier accepts, the extractor's input is short**: at most `inputBound N`
numbers, `N` the transcript's permutation queries, for the verifier over any permutation in any
monad whose support is exact. -/
theorem extractorInput_length_le {program : LeanIsaProgram} {input : PublicInput} {proof : Proof}
    (transcript : Common.OracleQueryLog)
    (h : true ∈ support (leanVmVerifier π program input proof)) :
    (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv program input transcript proof).length ≤
      inputBound (permutationQueriesVcv transcript).length :=
  (extractorInput_length_le_at π transcript h).trans (inputBoundAt_le program.logSize_le)

end Accepts

/-- **The extractor's input is short where the experiment's verifier accepts**
(`extractorInput_length_le` over `Common.queryPermutation`), for every transcript. -/
theorem extractorInput_length_le_of_accepts {program : LeanIsaProgram} {input : PublicInput}
    {proof : Proof} (transcript : Common.OracleQueryLog)
    (h : Accepts program input proof) :
    (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv program input transcript proof).length ≤
      inputBound (permutationQueriesVcv transcript).length :=
  extractorInput_length_le Common.queryPermutation transcript h

/-- **The extractor's input is short on every accepted outcome** of the knowledge-soundness
experiment. -/
theorem extractorInput_length_le_of_mem_support
    {adversary : Snark.AdversaryVcv leanVmArgument.Statement}
    {outcome : Snark.OutcomeVcv leanVmArgument.Statement}
    (ho : outcome ∈ support (leanVmArgument.knowledgeExperimentVcv adversary))
    (hacc : outcome.accepted = true) :
    (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv outcome.statement.1 outcome.statement.2
        outcome.transcript outcome.proof).length ≤
      inputBound (permutationQueriesVcv outcome.transcript).length := by
  refine extractorInput_length_le Common.queryPermutation _ ?_
  unfold Snark.Argument.knowledgeExperimentVcv Common.runWithRandomPermutation at ho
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
