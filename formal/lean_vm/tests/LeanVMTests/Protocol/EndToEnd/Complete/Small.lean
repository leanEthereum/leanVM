import LeanVM.Protocol.EndToEnd.Complete.Statement
import LeanVMTests.Arithmetization.Completeness.Fixture
import LeanVM.Protocol.WithHash
import Common.Linear
import LeanVM.Protocol.EndToEnd.Complete.Rpm
import LeanVM.Protocol.EndToEnd.Complete.Fixed
import LeanVM.Protocol.ExperimentRpm
import LeanVM.Facts.CommittedSize
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# Tests: completeness

The parts, in order:

* Completeness within the budget, locked
* Completeness, exercised
-/

/-!
## Completeness within the budget, locked

Statement locks of `LeanVM/Protocol/EndToEnd/Complete/Small.lean`, with their axioms. The budget
`Execution.committedSize ≤ 2^30` holds whenever the former caps do (at most `2^19` steps, `2^23` words
of memory and `2^23` instructions: `committedSize_le_of_caps`), in particular for the one-step
trace of `Completeness.Fixture`. It also holds for a run of `2^20` steps, all `JUMP`s, which the
former caps excluded, so completeness (`Complete.completeness_le`, which `LeanVM.completeness`
restates) applies to it (`longTrace_complete`). The negative case: a `KECCAK` table of more than
`2^25` rows has no admissible sizes, whatever the rest.
-/

namespace LeanVMTests.Protocol.EndToEnd.Complete.Small

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol LeanVM.Protocol.LeanIsa LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVMTests.Arithmetization.Completeness.Fixture

/-! ### Statement locks -/

section Locks

open LeanVM.Protocol.Verifier

example {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    (hv : ValidExecution prog input t) (hkx : t.KeccakRowsExact)
    (hbudget : t.committedSize ≤ 2 ^ maxMu) :
    ∃ (w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog t.logMemorySize))
      (s : Sizes), SatisfiedBy prog input w ∧ AssignmentRepresents w t ∧
      Sizes.ofWitness w = some s ∧
      s.Admissible prog :=
  exists_admissible_witness hv hkx hbudget

example (H : Bytes → Digest256)
    (F : KeccakState → KeccakState) {prog : LeanIsaProgram} {input : PublicInput}
    {t : Execution prog} {ρ fuel : ℕ} {proof : Proof}
    (h : honestProofOf H F prog input t ρ fuel = some proof) :
    verifyWithHash (m := Id) H F (bytecodeWords prog) (publicInputDigest input) proof = true :=
  verify_honestProofOf H F h

example {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {ρ : ℕ}
    (hv : ValidExecution prog input t) (hkx : t.KeccakRowsExact)
    (hbudget : t.committedSize ≤ 2 ^ maxMu)
    (hρ : validRate ρ) (H : Bytes → Digest256) (F : KeccakState → KeccakState)
    (fuel : ℕ)
    (hpow : ∀ hist bits k sp o,
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist =
          some (.grind bits k) → findNonce F bits o sp fuel ≠ none) :
    (honestProofOf H F prog input t ρ fuel).isSome :=
  honestProofOf_isSome hv hkx hbudget hρ H F fuel hpow

example (prog : LeanIsaProgram) (s : Sizes) : (LeanVM.Protocol.LeanIsa.blocks prog s).total =
    3 * 2 ^ s.logMem + 2 ^ prog.logSize + 2 ^ (s.τ 5 + 6) + 13 * 2 ^ s.τ 0 + 13 * 2 ^ s.τ 1 +
      7 * 2 ^ s.τ 2 + 14 * 2 ^ s.τ 3 + 14 * 2 ^ s.τ 4 + 16 * 2 ^ s.τ 5 :=
  blocks_total_eq prog s

/--
info: 'LeanVM.Protocol.EndToEnd.Complete.exists_admissible_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms exists_admissible_witness

/--
info: 'LeanVM.Protocol.EndToEnd.Complete.verify_honestProofOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms verify_honestProofOf

/--
info: 'LeanVM.Protocol.EndToEnd.Complete.complete_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms complete_of_budget

end Locks

/-! ### The former caps imply the budget -/

/-- A table's height is at most `2^n` when the run has at most `2^n` steps. -/
theorem height_le {prog : LeanIsaProgram} {t : Execution prog} {rf : Registers K} {n : ℕ}
    (h : run prog t.memory t.stepCount Registers.initial = some rf) (hn : t.stepCount ≤ 2 ^ n) (op : Opcode) :
    2 ^ Nat.clog 2 (t.opcodeCount op) ≤ 2 ^ n := by
  refine Nat.pow_le_pow_right (by norm_num) (Nat.clog_le_of_le_pow ?_)
  rw [Execution.count_eq_runRows h]
  exact (Execution.runRows_le_steps h op).trans hn

/-- The `KECCAK` table's height, at least `2^9`, is at most `2^n + 2^9` with at most `2^n`
steps. -/
theorem keccakHeight_le {prog : LeanIsaProgram} {t : Execution prog} {rf : Registers K} {n : ℕ}
    (h : run prog t.memory t.stepCount Registers.initial = some rf) (hn : t.stepCount ≤ 2 ^ n) :
    2 ^ max (Nat.clog 2 (t.opcodeCount .keccak)) 9 ≤ 2 ^ n + 512 := by
  have h5 := height_le h hn .keccak
  rcases le_total (Nat.clog 2 (t.opcodeCount .keccak)) 9 with hle | hle
  · rw [max_eq_right hle]; omega
  · rw [max_eq_left hle]; omega

/-- With at most `2^n` steps, the committed size is at most
`3·2^κ + 2^logSize + 141·2^n + 40960`. -/
theorem committedSize_le {prog : LeanIsaProgram} {t : Execution prog} {rf : Registers K} {n : ℕ}
    (h : run prog t.memory t.stepCount Registers.initial = some rf) (hn : t.stepCount ≤ 2 ^ n) :
    t.committedSize ≤ 3 * 2 ^ t.logMemorySize + 2 ^ prog.logSize + 141 * 2 ^ n + 40960 := by
  have h0 := height_le h hn .xor
  have h1 := height_le h hn .mulNative
  have h2 := height_le h hn .setConstant
  have h3 := height_le h hn .deref
  have h4 := height_le h hn .jump
  have h5 := keccakHeight_le h hn
  simp only [Execution.committedSize_eq_clog, Nat.reducePow]
  omega

/-- **The former caps imply the budget**: at most `2^19` steps, `2^23` words of memory and `2^23`
instructions. -/
theorem committedSize_le_of_caps {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    (hv : ValidExecution prog input t) (hsteps : t.stepCount ≤ 2 ^ 19) (hmem : t.logMemorySize ≤ 23)
    (hcode : prog.logSize ≤ 23) : t.committedSize ≤ 2 ^ 30 := by
  have := committedSize_le hv.2.1 hsteps
  have hm : 2 ^ t.logMemorySize ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) hmem
  have hc : 2 ^ prog.logSize ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) hcode
  omega

/-- The one-step trace of `Completeness.Fixture` is within the budget, -/
theorem badTrace_budget : badTrace.committedSize ≤ 2 ^ maxMu :=
  committedSize_le_of_caps badTrace_valid (by decide) (by decide) (by decide)

/-- and has a witness at admissible sizes. -/
theorem badTrace_admissible :
    ∃ (w : Air.Flat.EnsembleWitness (leanIsaEnsemble jumpProg badTrace.logMemorySize)) (s : Sizes),
      SatisfiedBy jumpProg badInput w ∧ AssignmentRepresents w badTrace ∧
      Sizes.ofWitness w = some s ∧ s.Admissible jumpProg :=
  exists_admissible_witness badTrace_valid badTrace_exact badTrace_budget

/-! ### A run of `2^20` steps

`loopProg` has two slots, both `JUMP [g^2, g^2, g^3]`, the second the sentinel. On `loopImage`,
frame `j` (frame pointer `g^(2j)`) holds the condition and destination `1` at word `2j + 2` and
the next frame pointer `g^(2(j + 1))` at word `2j + 3`; the last frame holds the sentinel `g` and
the frame pointer `1`. So the run takes `J = 2^20` steps, all `JUMP`s, on a memory of `2^22`
words. -/

/-- The number of frames, and of steps. -/
def J : ℕ := 2 ^ 20

/-- Two slots, both `JUMP [g^2, g^2, g^3]`. -/
def loopProg : LeanIsaProgram := ⟨1,
    by decide, fun _ ↦ .jump (addressOfIndex 2) (addressOfIndex 2) (addressOfIndex 3)⟩

/-- The public input: zero. -/
def loopInput : PublicInput := ⟨fun _ ↦ 0⟩

/-- The image: the public words, then two words per frame. -/
def loopImage : MemoryImage 22 := fun n ↦
  if (n : ℕ) = 0 then loopInput.word0
  else if (n : ℕ) = 1 then loopInput.word1
  else if (n : ℕ) % 2 = 0 then (if (n : ℕ) / 2 - 1 = J - 1 then ofK g else ofK 1)
  else if (n : ℕ) / 2 - 1 = J - 1 then ofK 1 else ofK (addressOfIndex (2 * ((n : ℕ) / 2)))

/-- The execution: `J` steps on `loopImage`, its `KECCAK` table empty. -/
def longTrace : Execution loopProg := ⟨22, loopImage, J, []⟩

theorem two_pow_22 : (2 : ℕ) ^ 22 = 4 * J := by norm_num [J]

theorem loopProg_pcFinal : loopProg.pcFinal = g := pow_one g

theorem loopProg_fetch : loopProg.fetch 1 = some (.jump (addressOfIndex 2) (addressOfIndex 2)
    (addressOfIndex 3)) := by
  have h := loopProg.fetch_gpow ⟨0, by decide⟩
  rw [show addressOfIndex 0 = (1 : K) from pow_zero g] at h
  exact h

theorem one_ne_pcFinal : (1 : K) ≠ loopProg.pcFinal := by
  have := gpow_ne_pcFinal loopProg (n := 0) (by decide)
  rwa [show addressOfIndex 0 = (1 : K) from pow_zero g] at this

/-- The frame of `j`'s words, read. -/
theorem read_frame (j : ℕ) (hj : j < J) :
    loopImage.read (addressOfIndex (2 * j) * addressOfIndex 2) =
        some (if j = J - 1 then ofK g else ofK 1) ∧
      loopImage.read (addressOfIndex (2 * j) * addressOfIndex 3) =
        some (if j = J - 1 then ofK 1 else ofK (addressOfIndex (2 * (j + 1)))) := by
  have := two_pow_22
  rw [← pow_add, ← pow_add]
  refine ⟨(MemoryImage.read_gpow (by decide) loopImage ⟨2 * j + 2, by omega⟩).trans ?_,
    (MemoryImage.read_gpow (by decide) loopImage ⟨2 * j + 3, by omega⟩).trans ?_⟩
  · simp [loopImage, show (2 * j + 2) % 2 = 0 by omega]
  · have h2 : (2 * j + 3) / 2 = j + 1 := by omega
    simp [loopImage, h2, show (2 * j + 3) % 2 = 1 by omega]

/-- The `JUMP` of a frame before the last goes to slot `0` in the next frame. -/
theorem step_loop {j : ℕ} (hj : j + 1 < J) :
    run loopProg loopImage 1 ⟨1, addressOfIndex (2 * j)⟩ = some ⟨1, addressOfIndex (2 * (j +
        1))⟩ := by
  obtain ⟨hc, hf⟩ := read_frame j (by omega)
  have hne : j ≠ J - 1 := by omega
  simp only [hne, ↓reduceIte] at hc hf
  refine run_one one_ne_pcFinal ?_
  rw [step_of_fetch_eq_some (r := ⟨1, addressOfIndex (2 * j)⟩) loopProg_fetch]
  exact executeWith_jump_taken (read := loopImage.read) (c := 1) (d := 1) hc hc hf one_ne_zero

/-- The `JUMP` of the last frame goes to the sentinel with frame pointer `1`. -/
theorem step_last :
    run loopProg loopImage 1 ⟨1, addressOfIndex (2 * (J - 1))⟩ = some (Registers.final
        loopProg) := by
  obtain ⟨hc, hf⟩ := read_frame (J - 1) (by unfold J; omega)
  simp only [↓reduceIte] at hc hf
  refine run_one one_ne_pcFinal ?_
  rw [step_of_fetch_eq_some (r := ⟨1, addressOfIndex (2 * (J - 1))⟩) loopProg_fetch,
      Registers.final,
    loopProg_pcFinal]
  exact executeWith_jump_taken (read := loopImage.read) (c := g) (d := g) (f := 1) hc hc hf
    g_ne_zero

theorem run_frames : ∀ m, m < J →
    run loopProg loopImage m Registers.initial = some ⟨1, addressOfIndex (2 * m)⟩ := by
  intro m
  induction m with
  | zero => intro _; simp [Registers.initial, addressOfIndex]
  | succ m ih => intro hm; exact run_trans (ih (by omega)) (step_loop hm)

/-- The run reaches the final state. -/
theorem longTrace_run :
    run loopProg longTrace.memory longTrace.stepCount Registers.initial = some (Registers.final loopProg) := by
  have h := run_trans (run_frames (J - 1) (by unfold J; omega)) step_last
  rwa [show J - 1 + 1 = J by unfold J; omega] at h

/-- The run takes no `KECCAK` step: every slot is a `JUMP`. -/
theorem longTrace_keccakSteps :
    keccakStepsInRun loopProg longTrace.memory longTrace.stepCount Registers.initial = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun s hs ↦ ?_
  obtain ⟨-, -, -, ins, hf, hop⟩ := (keccakStepsInRun_facts _ _ longTrace_run).2 s hs
  unfold LeanIsaProgram.fetch at hf
  obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact absurd hop (by decide : Opcode.jump ≠ .keccak)

/-- **The long run is a valid execution**, -/
theorem longTrace_valid : ValidExecution loopProg loopInput longTrace := by
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, longTrace_run, ⟨[], by rw [longTrace_keccakSteps]; rfl⟩,
    by decide, trivial⟩
  · exact (MemoryImage.read_gpow (by decide) loopImage ⟨0, by decide⟩).trans (by simp [loopImage])
  · exact (MemoryImage.read_gpow (by decide) loopImage ⟨1, by decide⟩).trans (by simp [loopImage])

/-- and its `KECCAK` table holds exactly the run's `KECCAK` steps: none. -/
theorem longTrace_exact : longTrace.KeccakRowsExact := by
  show (keccakStepsInRun loopProg longTrace.memory longTrace.stepCount Registers.initial).Perm []
  rw [longTrace_keccakSteps]

/-- No instruction of `loopProg` but `JUMP` executes. -/
theorem count_eq_zero {op : Opcode} (hop : op ≠ .jump) : longTrace.opcodeCount op = 0 := by
  unfold Execution.opcodeCount
  generalize longTrace.stepCount = n
  generalize Registers.initial = r
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    unfold opcodeCountInRun
    split
    · rename_i ins _ hf _
      obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.mp hf
      simp only [show (loopProg.instructions i).opcode = .jump from rfl, Ne.symm hop,
          ↓reduceIte, ih]
    · rfl

/-- The committed size of an execution of `JUMP`s alone. Stated for any trace: on `longTrace` the
kernel would evaluate its counts, a run of `2^20` steps, when comparing the sums. -/
theorem committedSize_le_of_jumps {prog : LeanIsaProgram} (t : Execution prog)
    (h0 : ∀ op, op ≠ .jump → t.opcodeCount op = 0) {a : ℕ} (hj : 2 ^ Nat.clog 2 (t.opcodeCount
        .jump) ≤ a) :
    t.committedSize ≤ 3 * 2 ^ t.logMemorySize + 2 ^ prog.logSize + 14 * a + 41007 := by
  simp only [Execution.committedSize_eq_clog, h0 .xor (by decide), h0 .mulNative (by decide),
    h0 .setConstant (by decide), h0 .deref (by decide), h0 .keccak (by decide),
    Nat.clog_zero_right, pow_zero, show max 0 9 = 9 from rfl, Nat.reducePow]
  omega

/-- **The long run is within the budget**, -/
theorem longTrace_budget : longTrace.committedSize ≤ 2 ^ 30 := by
  refine (committedSize_le_of_jumps longTrace (fun _ ↦ count_eq_zero)
    (height_le longTrace_run (le_rfl : longTrace.stepCount ≤ 2 ^ 20) .jump)).trans ?_
  rw [show longTrace.logMemorySize = 22 from rfl, show loopProg.logSize = 1 from rfl]
  norm_num

/-- with more than `2^19` steps, -/
example : 2 ^ 19 < longTrace.stepCount := by decide

/-- so completeness covers it. -/
theorem longTrace_complete {ρ fuel : ℕ}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let z ← LeanVM.experiment (honestProverRom loopProg loopInput longTrace ρ fuel)}[
      z.rejected] ≤ LeanVM.completenessError fuel :=
  completeness_le longTrace_valid longTrace_exact longTrace_budget hρ hfuel

/-! ### The negative case -/

/-- **A `KECCAK` table of more than `2^25` rows is inadmissible**, for every program and every
other size: its height is `2^26`, and `q_keccak` alone has `2^32` cells. -/
theorem not_admissible_of_keccak (prog : LeanIsaProgram) (s : Sizes) (h : s.τ 5 = 26) :
    ¬ s.Admissible prog := by
  intro hs
  have hμ := (blocks_fits prog s).trans (Nat.pow_le_pow_right (by norm_num) hs.2.2.2)
  rw [blocks_total_eq, h] at hμ
  have : 0 < 2 ^ s.logMem := Nat.two_pow_pos _
  have : 0 < 2 ^ prog.logSize := Nat.two_pow_pos _
  unfold maxMu at hμ
  omega

end LeanVMTests.Protocol.EndToEnd.Complete.Small

/-!
## Completeness, exercised

* **An adaptive adversary**: `oneQuery q` queries `π` or `π⁻¹` once and chooses its rate from the
  answer. It meets the cost hypothesis at `Q = 1` and not at `Q = 0`, so its query is counted, and
  `completeness_holds_vcv` applies to it at `Q = 1`.
* **The event is satisfiable**: every choice it makes is in scope (the one-step trace of
  `Completeness.Fixture`).
* **The bound**: its closed form, at most `2^-255` at `Q = 2^64`, below `1` at `Q = 2^252`, and at
  least `1` from `Q = 2^254`.
* **The statement's form**: the same adversary in the statement's model (`oneQueryRpm`) meets the
  statement's cost hypothesis at `Q = 1`, `Completeness` applies to it, and the statement's bound in
  `Rat` is below `1` at `Q = 2^252`.
-/

namespace LeanVMTests.Protocol.EndToEnd.Complete.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.RpmVcv
open LeanVMTests.Arithmetization.Completeness.Fixture
open LeanVMTests.Protocol.EndToEnd.Complete.Small
open Common (PermutationQuery two_pow_mul_inv_pow inv_two_pow_le_of_le inv_two_pow_add_self)
open scoped ENNReal

/-! ### An adversary that queries the permutation before it chooses -/

/-- The fixture's statement and execution, at rate `1` or `2` by the parity of the answer's first
lane. -/
def choiceOf (y : KeccakState) : CompletenessChoice :=
  ⟨jumpProg, badInput, badTrace, if y[0] % 2 = 0 then 1 else 2⟩

/-- Query `π` or `π⁻¹` once, at `q`, then choose from the answer. -/
def oneQuery (q : PermutationQuery KeccakState) : CompletenessAdversaryVcv :=
  choiceOf <$> liftM (Common.RandomPermutationOracles.query (.inr q))

/-- **One query.** -/
theorem oneQuery_cost (q : PermutationQuery KeccakState) :
    Common.QueryCostAtMost (oneQuery q) Common.permutationCallCost 1 :=
  Common.isWeightBound_map _ (Common.isWeightBound_query _ _)

/-- **The query is counted**: the adversary does not meet the cost hypothesis at `Q = 0`. -/
theorem not_oneQuery_cost_zero (q : PermutationQuery KeccakState) :
    ¬ Common.QueryCostAtMost (oneQuery q) Common.permutationCallCost 0 := by
  intro h
  unfold oneQuery at h
  rw [← bind_pure_comp, Common.isWeightBound_query_bind_iff] at h
  exact Nat.not_succ_le_zero 0 h.1

/-- **The choice depends on the answer**: two answers give two rates. -/
example : (choiceOf (Vector.replicate 25 0)).ρ ≠ (choiceOf (Vector.replicate 25 1)).ρ := by
  decide

/-- **Every choice is in scope.** -/
theorem choiceOf_valid (y : KeccakState) : (choiceOf y).Valid := by
  refine ⟨badTrace_valid, badTrace_exact, badTrace_budget, ?_, ?_⟩ <;>
    simp only [choiceOf] <;> split <;> decide

/-- The end theorem at the adversary, for a query to `π` or to `π⁻¹`. -/
example (q : PermutationQuery KeccakState) :
    Pr{let outcome ← completenessExperimentVcv (oneQuery q)}[outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBoundVcv 1 :=
  completeness_holds_vcv (oneQuery q) 1 (oneQuery_cost q)

/-! ### The bound -/

/-- The closed form. -/
example (Q : ℕ) : completenessBoundVcv Q =
    (Q + 2 ^ 52 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320 + (Q + 2 ^ 82 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 :=
  rfl

/-- **At `2^64` queries the bound is at most `2^-255`**: `2^-256 + 2^-268` from the first
term, at most `2^-342` from the second. -/
theorem bound_two_pow_64 : completenessBoundVcv (2 ^ 64) ≤ (2 : ℝ≥0∞)⁻¹ ^ 255 := by
  have h83 : ((2 ^ 64 : ℕ) + 2 ^ 82 : ℝ≥0∞) ≤ 2 ^ 83 := by exact_mod_cast (by norm_num : _ ≤ _)
  have e : ∀ a b c : ℕ, a + b = c → (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ c = (2 : ℝ≥0∞)⁻¹ ^ b :=
    fun a b _ h ↦ h ▸ two_pow_mul_inv_pow a b
  calc completenessBoundVcv (2 ^ 64)
      ≤ (2 : ℝ≥0∞) ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 320 + (2 : ℝ≥0∞) ^ 52 * (2 : ℝ≥0∞)⁻¹ ^ 320 +
          ((2 : ℝ≥0∞) ^ 83) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by
        unfold completenessBoundVcv
        rw [Nat.cast_pow, Nat.cast_ofNat, add_mul]
        gcongr
        exact_mod_cast h83
    _ = (2 : ℝ≥0∞)⁻¹ ^ 256 + (2 : ℝ≥0∞)⁻¹ ^ 268 + (2 : ℝ≥0∞)⁻¹ ^ 342 := by
        rw [e 64 256 320 (by norm_num), e 52 268 320 (by norm_num), ← pow_mul,
          e 166 342 508 (by norm_num)]
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 + (2 : ℝ≥0∞)⁻¹ ^ 257 + (2 : ℝ≥0∞)⁻¹ ^ 257 :=
        add_le_add (add_le_add le_rfl (inv_two_pow_le_of_le (by norm_num)))
          (inv_two_pow_le_of_le (by norm_num))
    _ = (2 : ℝ≥0∞)⁻¹ ^ 255 := by
        rw [add_assoc, inv_two_pow_add_self, inv_two_pow_add_self]

example : completenessBoundVcv (2 ^ 252) < 1 :=
  completenessBound_lt_one le_rfl

/-- **From `2^254` queries the bound is at least `1`**: the stated range is within a factor of
`4` of where the bound stops saying anything. -/
theorem one_le_bound_of_two_pow_254_le {Q : ℕ} (hQ : 2 ^ 254 ≤ Q) :
    1 ≤ completenessBoundVcv Q := by
  refine le_add_left (Common.one_le_mul_inv_two_pow ?_)
  calc (2 : ℝ≥0∞) ^ 508 = ((2 : ℝ≥0∞) ^ 254) ^ 2 := by rw [← pow_mul]
    _ ≤ ((Q : ℝ≥0∞) + 2 ^ 82) ^ 2 :=
        pow_le_pow_left₀ bot_le (le_trans (by exact_mod_cast hQ) le_self_add) 2

/-! ### The statement's form -/

/-- `oneQuery` in the statement's model, at a query to `π`. -/
def oneQueryRpm (x : KeccakState) : CompletenessAdversary :=
  choiceOf <$> (Rpm.Free.ask (Rpm.Query.permutation (.forward x)) : Rpm.Comp KeccakState)

/-- **One query**, at the statement's cost. -/
theorem oneQueryRpm_cost (x : KeccakState) :
    (oneQueryRpm x).QueryCostAtMost Rpm.permutationCallCost 1 := by
  show Rpm.Free.QueryCostAtMost _
    (.query (Rpm.Query.permutation (.forward x)) fun r ↦ .pure (choiceOf r)) 1
  simp [Rpm.Free.QueryCostAtMost, Rpm.permutationCallCost]

/-- The statement's end theorem at the adversary. -/
example (x : KeccakState) :
    Rpm.Pr (Rpm.run (completenessExperiment (oneQueryRpm x)))
        (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤ completenessBound 1 :=
  completeness_of_vcv completeness_holds_vcv (oneQueryRpm x) 1 (oneQueryRpm_cost x)

set_option exponentiation.threshold 512 in
/-- The statement's bound, below `1` at `2^252` queries. -/
example : completenessBound (2 ^ 252) < 1 := by
  unfold completenessBound
  norm_num

end LeanVMTests.Protocol.EndToEnd.Complete.Rpm
