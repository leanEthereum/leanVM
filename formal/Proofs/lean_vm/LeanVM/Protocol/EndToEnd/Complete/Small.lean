/-
  LeanVM.Protocol.EndToEnd.Complete.Small

  Completeness in the ISA's terms: a valid execution whose committed size the verifier admits has a
  witness at admissible sizes, and the honest prover's proof of it is accepted.
-/

module

public import Security.LeanVmSoundness
public import Spec.Prover.Witness
public import LeanVM.Protocol.EndToEnd.Complete.Theorem
import LeanVM.Protocol.LeanIsa.Complete
import LeanVM.Arithmetization.Completeness.Theorem
public import LeanVM.Arithmetization.Completeness.Skeletons
import LeanVM.Protocol.EndToEnd.Sound.Moves
import LeanVM.Facts.CommittedSize

/-!
# Completeness for executions within the budget

The completeness theorems of `EndToEnd.Complete` (`Complete/Theorem.lean`) start from a witness at admissible sizes
(`Sizes.Admissible`), an arithmetization notion. This file closes the gap to the ISA: a valid
execution (`ValidExecution`) whose committed size (`Execution.committedSize`, stated in the ISA's
terms in `Spec/LeanVm.lean`) is at most `maxCommitted` has a witness representing it at
admissible sizes (`exists_admissible_witness`), and the honest proof of that witness
(`honestProofOf`) is accepted (`verify_honestProofOf`), and exists as soon as the proof-of-work
searches succeed (`honestProofOf_isSome`).

## The sizes of the witness

The witness is `constraintCompleteness_rows`'s: its memory is the trace's, `2^κ` words, and each
opcode table holds the run's rows of its opcode, as many as the instructions of that opcode the
execution executes (`Execution.count_eq_runRows`). The stacked size counts every committed column
at its table's height (`blocks_total_eq`):

  `4·2^logMem + 2^logSize + 2^(τ₅ + 6) + 15·2^τ₀ + 15·2^τ₁ + 8·2^τ₂ + 13·2^τ₃ + 14·2^τ₄ +
  27·2^τ₅`

(the four memory columns, `BYTECODE_FINAL_COUNTERS`, `q_keccak` of `2^6` rows per `KECCAK` row,
and the committed columns of `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP`, `KECCAK`,
`KECCAK`'s without its twenty-five input lanes, its sixty-three virtual columns and the fourteen
columns riding `q_keccak`'s spare slots), `τ_j = ⌈log₂ rows_j⌉`, and `τ₅` at least `9`
(`TABLE_LOG_FLOORS`). At the witness's sizes it is the execution's committed size
(`Execution.committedSize`), so it is within the verifier's cap exactly when that is at most
`maxCommitted`. Every table then has at most `2^29` rows and the memory at most `2^30` words, since
each table commits at least eight columns at its height and the memory four (`eight_mul_height_le`).

## Wrong readings excluded

* The budget bounds the tables, not the steps: a run of many steps fits when few are `KECCAK`
  steps, whose table is the costly one (`tests/LeanVMTests/Protocol/EndToEnd/Complete/Small.lean`
  proves a run of `2^20` steps complete).
* The honest prover is a specification: `honestProofOf` chooses its witness classically, and is
  `none` only for an invalid rate, an execution without an admissible witness, or a proof-of-work
  search that finds no nonce below the fuel.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open Air.Flat (EnsembleWitness)

@[expose] public section

/-! ## The stacked size -/

/-- The committed columns, by table: four of the memory, `BYTECODE_FINAL_COUNTERS`, `QKECCAK`,
then those of the six opcode tables (`15, 15, 8, 13, 14`, and `27` for `KECCAK`, whose virtual columns,
are `q_keccak`'s, whose virtual columns are not committed and whose columns `0 … 13`
ride `q_keccak`'s spare slots). -/
theorem committedColumns_tables : committedColumns.map (fun c ↦ c.1) =
    List.replicate 4 0 ++ [1, 2] ++ List.replicate 15 3 ++ List.replicate 15 4 ++
      List.replicate 8 5 ++ List.replicate 13 6 ++ List.replicate 14 7 ++
        List.replicate 27 8 := by
  decide +kernel

/-- **The stacked size**: every committed column at its table's height. -/
theorem blocks_total_eq (prog : LeanIsaProgram) (s : Sizes) : (LeanIsa.blocks prog s).total =
    4 * 2 ^ s.logMem + 2 ^ prog.logSize + 2 ^ (s.τ 5 + 6) + 15 * 2 ^ s.τ 0 +
      15 * 2 ^ s.τ 1 + 8 * 2 ^ s.τ 2 + 13 * 2 ^ s.τ 3 + 14 * 2 ^ s.τ 4 + 27 * 2 ^ s.τ 5 := by
  rw [Blocks.total_eq_sum]
  have h1 : ∑ b : Fin (LeanIsa.blocks prog s).n, 2 ^ (LeanIsa.blocks prog s).size b =
      ((LeanIsa.stackOrder prog s).map fun c ↦ 2 ^ kappa prog s c).sum :=
    Fin.sum_univ_fun_getElem (LeanIsa.stackOrder prog s) (fun c ↦ 2 ^ kappa prog s c)
  rw [h1, LeanIsa.stackOrder, ((List.mergeSort_perm _ _).map _).sum_eq]
  have h2 : (committedColumns.map fun c ↦ 2 ^ kappa prog s c) =
      (committedColumns.map fun c ↦ c.1).map fun j ↦ 2 ^ LeanIsa.height prog s j := by
    rw [List.map_map]
    rfl
  rw [h2, committedColumns_tables]
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, smul_eq_mul, LeanIsa.height,
    Nat.add_zero, ← Nat.add_assoc]
  rfl

/-- The stacked size is within the cap when the blocks fit on `maxCommitted` cells. -/
theorem leanIsaμ_le_of_total_le {prog : LeanIsaProgram} {s : Sizes}
    (h : (LeanIsa.blocks prog s).total ≤ LeanVM.Prover.maxCommitted) :
    leanIsaμ prog s ≤ Whir.maxLogStack :=
  max_le (Nat.clog_le_of_le_pow h) (by decide)

/-- **A table's height is at most an eighth of the committed size**: each opcode's table commits
at least eight columns at its height (`Execution.committedSize`). -/
theorem eight_mul_height_le {prog : LeanIsaProgram} (t : Execution prog) (op : Opcode) :
    8 * 2 ^ Nat.clog 2 (t.opcodeCount op) ≤ t.committedSize := by
  -- `omega` takes `2 ^ x` for an atom without its sign: the bound it needs, stated.
  have : 0 < 2 ^ prog.logSize := Nat.two_pow_pos _
  have hk : 2 ^ Nat.clog 2 (t.opcodeCount .keccak) ≤ 2 ^ max (Nat.clog 2 (t.opcodeCount
      .keccak)) 9 :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  simp only [Execution.committedSize, committedSizeOf_eq_clog]
  cases op <;> omega

/-- **A table's rows within the budget**: at most `2^maxLogRows` for a committed size of at most
`maxCommitted`. -/
theorem opcodeCount_le_of_budget {prog : LeanIsaProgram} {t : Execution prog}
    (hbudget : t.committedSize ≤ LeanVM.Prover.maxCommitted) (op : Opcode) :
    t.opcodeCount op ≤ 2 ^ maxLogRows := by
  have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (t.opcodeCount op)
  have h2 := eight_mul_height_le t op
  have h3 : LeanVM.Prover.maxCommitted ≤ 8 * 2 ^ maxLogRows := by decide
  omega

/-! ## The admissible witness -/

/-- **The stacked size at an execution's sizes is its committed size**: at the trace's memory
log-size and the run's row counts. -/
theorem total_eq_committedSize {prog : LeanIsaProgram} {t : Execution prog} {s : Sizes}
    (hmem : s.logMem = t.logMemorySize)
    (hr : ∀ j : Fin 6, s.rows j = t.opcodeCount (tableOpcode j)) :
    (LeanIsa.blocks prog s).total = t.committedSize := by
  have e : tableOpcode 0 = .xor ∧ tableOpcode 1 = .mulNative ∧ tableOpcode 2 = .setConstant ∧
      tableOpcode 3 = .deref ∧ tableOpcode 4 = .jump ∧ tableOpcode 5 = .keccak := by decide
  rw [blocks_total_eq, hmem, pow_add 2 _ 6]
  simp only [Sizes.τ, hr, e, Execution.committedSize, committedSizeOf_eq_clog]
  have f0 : tableLogFloors.getD ((0 : Fin 6) : ℕ) 0 = 0 := rfl
  have f1 : tableLogFloors.getD ((1 : Fin 6) : ℕ) 0 = 0 := rfl
  have f2 : tableLogFloors.getD ((2 : Fin 6) : ℕ) 0 = 0 := rfl
  have f3 : tableLogFloors.getD ((3 : Fin 6) : ℕ) 0 = 0 := rfl
  have f4 : tableLogFloors.getD ((4 : Fin 6) : ℕ) 0 = 0 := rfl
  have f5 : tableLogFloors.getD ((5 : Fin 6) : ℕ) 0 = 9 := rfl
  simp only [f0, f1, f2, f3, f4, f5, Nat.max_zero]
  ring

/-- **An admissible witness, under the budget.** A valid execution whose committed size is at most
`maxCommitted` has a witness representing it that satisfies leanISA's constraint system at sizes the
verifier admits. -/
theorem exists_admissible_witness {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    (hv : ValidExecution prog input t)
    (hbudget : t.committedSize ≤ LeanVM.Prover.maxCommitted) :
    ∃ (w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize)) (s : Sizes),
      SatisfiedBy prog input w ∧ AssignmentRepresents w t ∧ Sizes.ofWitness w = some s ∧
        s.Admissible prog := by
  have hcount : ∀ op, t.opcodeCount op = t.runRows op := Execution.count_eq_runRows hv.2
  have hrows : ∀ op, t.runRows op ≤ 2 ^ maxLogRows := fun op ↦ by
    rw [← hcount]
    exact opcodeCount_le_of_budget hbudget op
  obtain ⟨w, hw, hrep, hlen⟩ := constraintCompleteness_rows hv hrows
  obtain ⟨s, hs⟩ := sizes_of_satisfiedBy hw
  refine ⟨w, s, hw, hrep, hs, ?_⟩
  obtain ⟨hpos, rfl⟩ := eq_of_ofWitness hs
  -- The sizes: the trace's memory, and each table's row count that of the run.
  have hmem : (witnessSizes w hpos).logMem = t.logMemorySize := hrep.κ_eq
  have hr : ∀ j : Fin 6, (witnessSizes w hpos).rows j = t.opcodeCount (tableOpcode j) := fun j ↦
    (hlen j).trans (hcount _).symm
  have htotal : (LeanIsa.blocks prog (witnessSizes w hpos)).total = t.committedSize :=
    total_eq_committedSize hmem hr
  refine ⟨?_, ?_, fun j ↦ (hr j).trans_le (by rw [hcount]; exact hrows _), ?_⟩
  · rw [hmem]
    exact hv.1.1
  · rw [hmem]
    exact hv.1.2.1
  · exact leanIsaμ_le_of_total_le (htotal ▸ hbudget)

/-! ## The honest proof of an execution -/

/-- The honest prover's witness for an execution `t` at rate `ρ`: the rate is valid, and `w`
satisfies leanISA's constraint system at sizes `s` the verifier admits and represents `t`. -/
def HonestFor (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) (ρ : ℕ)
    (w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize)) (s : Sizes) : Prop :=
  validRate ρ ∧ SatisfiedBy prog input w ∧ Sizes.ofWitness w = some s ∧ s.Admissible prog ∧
    AssignmentRepresents w t

open Classical in
/-- **The honest proof of an execution**: the compiled honest prover's proof, with the hash `H`
and the permutation `F`, of a witness for `t` at rate `ρ` (`HonestFor`, chosen classically);
`none` when there is none, or when a proof-of-work search finds no nonce below `fuel`. A
specification. -/
noncomputable def honestProofOf (H : Bytes → Digest256)
    (F : KeccakState → KeccakState) (prog : LeanIsaProgram)
    (input : PublicInput) (t : Execution prog) (ρ fuel : ℕ) : Option Proof :=
  if h : ∃ w s, HonestFor prog input t ρ w s then
    prove H F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (leanVmProver prog h.choose_spec.choose ρ input (stackOf prog h.choose_spec.choose h.choose))
      (Id.run (seedWithHash (m := Id) H F (bytecodeWords prog) (publicInputDigest input))) fuel
  else none

/-- **The honest proof is accepted**, for every hash function and permutation: whenever the
honest prover outputs a proof, the verifier accepts it. -/
theorem verify_honestProofOf (H : Bytes → Digest256)
    (F : KeccakState → KeccakState) {prog : LeanIsaProgram}
    {input : PublicInput} {t : Execution prog} {ρ fuel : ℕ} {proof : Proof}
    (h : honestProofOf H F prog input t ρ fuel = some proof) :
    verifyWithHash (m := Id) H F (bytecodeWords prog) (publicInputDigest input) proof = true := by
  unfold honestProofOf at h
  split_ifs at h with hc
  obtain ⟨hρ, hw, hs, hadm, -⟩ := hc.choose_spec.choose_spec
  have hq := m3Honest_stackOf hw hs
  have hrun := runI_leanVmProgram hadm hρ hq (zeroPastBlocks_stackOf _)
  -- Unifying through the strategy unfolds it under Lean 4.35: name it first.
  generalize leanVmProver prog _ ρ input (stackOf prog _ hc.choose) = S at h hrun
  exact runProof_prove H F _ _ _ fuel (Sound.grindThenSample_leanVmProgram _ _)
    (fun chal ↦ (hrun chal).1) (fun chal ↦ (hrun chal).2) h

/-- **The honest prover succeeds within the budget.** For a valid execution whose committed size is
at most `maxCommitted`, at a valid rate, the honest proof exists as soon as every proof-of-work
search the verifier program asks for finds a nonce below `fuel`. -/
theorem honestProofOf_isSome {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {ρ : ℕ}
    (hv : ValidExecution prog input t)
    (hbudget : t.committedSize ≤ LeanVM.Prover.maxCommitted)
    (hρ : validRate ρ) (H : Bytes → Digest256) (F : KeccakState → KeccakState)
    (fuel : ℕ)
    (hpow : ∀ hist bits k sp,
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist =
          some (.grind bits k) → findNonce F bits sp fuel ≠ none) :
    (honestProofOf H F prog input t ρ fuel).isSome := by
  obtain ⟨w, s, hw, hrep, hs, hadm⟩ := exists_admissible_witness hv hbudget
  have hex : ∃ w s, HonestFor prog input t ρ w s := ⟨w, s, hρ, hw, hs, hadm, hrep⟩
  unfold honestProofOf
  split_ifs
  exact Option.isSome_iff_ne_none.mpr (prove_ne_none H F _ _ _ fuel hpow)

/-- **Completeness within the budget.** A valid execution whose committed size is at most
`maxCommitted`, at a valid rate: when every proof-of-work search succeeds below `fuel`, the honest
prover outputs a proof, and the verifier accepts it, for every hash function and permutation. -/
theorem complete_of_budget {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {ρ : ℕ}
    (hv : ValidExecution prog input t)
    (hbudget : t.committedSize ≤ LeanVM.Prover.maxCommitted)
    (hρ : validRate ρ) (H : Bytes → Digest256) (F : KeccakState → KeccakState) (fuel : ℕ)
    (hpow : ∀ hist bits k sp,
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist =
          some (.grind bits k) → findNonce F bits sp fuel ≠ none) :
    ∃ proof, honestProofOf H F prog input t ρ fuel = some proof ∧
      verifyWithHash (m := Id) H F (bytecodeWords prog) (publicInputDigest input) proof = true := by
  obtain ⟨proof, h⟩ := Option.isSome_iff_exists.mp
    (honestProofOf_isSome hv hbudget hρ H F fuel hpow)
  exact ⟨proof, h, verify_honestProofOf H F h⟩

end
end LeanVM.Protocol.EndToEnd.Complete
