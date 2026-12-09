module

public import LeanVM.Protocol.EndToEnd.Complete.BusLayout
import LeanVM.Protocol.EndToEnd.Front.LayoutStack
public import LeanVM.Protocol.EndToEnd.Complete.Assemble
public import LeanVM.Protocol.EndToEnd.Complete.Bus
import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanVM.Protocol.EndToEnd.Complete.Table
public import LeanVM.Protocol.EndToEnd.Complete.Ring
public import LeanVM.Protocol.EndToEnd.Complete.KeccakPhase
import LeanVM.Protocol.LeanIsa.Complete
import LeanVM.Arithmetization.Completeness.Theorem
public import LeanVM.Facts.Verifier
import Common.Log2Ceil

/-!
# Perfect completeness of the leanVM verifier

The honest prover wins every run of the verifier (`leanVmVerifierProgram`) on a valid execution.
Its one bound beyond the phases' own is the bus's depth, below `64`, so the first part bounds it
and the second assembles the theorem:

* the depth of the bus, at most `30` at admissible sizes (`busDepth_le`);
* perfect completeness, interactive and compiled (`exists_prove_verify`).
-/

namespace LeanVM.Protocol.EndToEnd.Complete

@[expose] public section

/-!
## The depth of the bus

The bus phase (`verify_bus_balance`, `crates/verifier/src/bus.rs`) grinds
`busGrindingBits(D) = grindingBits(2^D)` bits before its fingerprint, `D` the push tree's depth
(`bus_grinding_bits`, `bus.rs`), and requires `D < 64`.

* `blocks_total_eq_sum`: the stack's blocks total `Σ_c 2^κ_c` over the committed columns, grouped by
  table (`committedCount`).
* `pushTotal_le_blocks`: the push side's leaves, `1 + 2^κ + 2^ℓ + Σ_t (pushes of t)·2^τ_t`, are at
  most the stack's committed cells,
  `3·2^κ + 2^ℓ + 2^(τ_5 + 6) + Σ_t (committed columns of t)·2^τ_t`:
  each table pushes at most as many tuples per row as it commits columns (`pushes_le_committed`).
* `busDepth_le_leanIsaμ`: so the depth is at most the stack's number of variables, and on
  admissible sizes at most `30` (`busDepth_le`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front Finset

/-- The committed columns of table `j` of the instance. -/
def committedCount (j : Fin 9) : ℕ :=
  ((List.finRange (width j)).filter fun i ↦ !decide (IsVirtual ⟨j, i⟩)).length

/-- **The stack's blocks total**: `Σ_j (committed columns of j)·2^(height j)`. -/
theorem blocks_total_eq_sum (prog : LeanIsaProgram) (s : Sizes) :
    (blocks prog s).total = ∑ j : Fin 9, committedCount j * 2 ^ height prog s j := by
  rw [Blocks.total_eq_sum]
  have h1 : ∑ b : Fin (blocks prog s).n, 2 ^ (blocks prog s).size b =
      ((LeanIsa.stackOrder prog s).map fun c ↦ 2 ^ kappa prog s c).sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp [blocks])
    intro i h1 h2
    simp [blocks]
  rw [h1, LeanIsa.stackOrder, ((List.mergeSort_perm _ _).map _).sum_eq, committedColumns, columns,
    List.filter_flatMap, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← List.ofFn_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_def, List.filter_map, List.map_map, kappa, List.map_const',
    List.sum_replicate, smul_eq_mul, committedCount]

/-- **Each table pushes at most as many tuples per row as it commits columns.** -/
theorem pushes_le_committed :
    ∀ t : Fin 6, (refSide t .push).length ≤ committedCount ⟨t.val + 3, by omega⟩ := by
  decide +kernel

/-- The framework's committed columns: three of the memory, one of the bytecode, one
`QKECCAK`. -/
theorem committedCount_framework :
    committedCount 0 = 3 ∧ committedCount 1 = 1 ∧ committedCount 2 = 1 := by
  decide +kernel

/-- **The push side's leaves are at most the stack's committed cells.** -/
theorem pushTotal_le_blocks (prog : LeanIsaProgram) (s : Sizes) :
    blockTotal (sideSizes (fwLogs prog s) (pushBlocks s)) ≤ (blocks prog s).total := by
  have hsplit : ∑ j : Fin 9, committedCount j * 2 ^ height prog s j =
      3 * 2 ^ s.logMem + (2 ^ prog.logSize + (2 ^ (s.τ 5 + 6) +
        ∑ t : Fin 6, committedCount ⟨t.val + 3, by omega⟩ * 2 ^ s.τ t)) := by
    rw [Fin.sum_univ_succ (n := 8), Fin.sum_univ_succ (n := 7), Fin.sum_univ_succ (n := 6)]
    obtain ⟨c0, c1, c2⟩ := committedCount_framework
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, c0, c1, c2, one_mul]
    rfl
  rw [blockTotal_sideSizes, blocks_total_eq_sum, pushBlocks, sum_flatten_ofFn, hsplit]
  simp only [fwLogs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero,
    List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul]
  have ht : ∑ t : Fin 6, (refSide t .push).length * 2 ^ s.τ t ≤
      ∑ t : Fin 6, committedCount ⟨t.val + 3, by omega⟩ * 2 ^ s.τ t :=
    Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul (pushes_le_committed t) le_rfl
  have hm : 1 ≤ 2 ^ s.logMem := Nat.one_le_two_pow
  linarith [ht, hm, Nat.zero_le (2 ^ (s.τ 5 + 6))]

/-- **The push tree is no deeper than the stack.** -/
theorem busDepth_le_leanIsaμ (prog : LeanIsaProgram) (s : Sizes) :
    busDepth prog s ≤ leanIsaμ prog s := by
  rw [busDepth, log2Ceil_eq_clog]
  exact Nat.clog_le_of_le_pow ((pushTotal_le_blocks prog s).trans (blocks_fits prog s))

/-- On admissible sizes the push tree has depth at most `30`. -/
theorem busDepth_le {prog : LeanIsaProgram} {s : Sizes} (hs : s.Admissible prog) :
    busDepth prog s ≤ 30 :=
  (busDepth_le_leanIsaμ prog s).trans hs.2.2.2

end

/-!
## Perfect completeness of the leanVM verifier

The verifier is the program `leanVmVerifierProgram` (`LeanVM.Protocol.Verifier`), the transcription
(`Statement/Verifier/Lib.lean`) of `verify_execution`, `crates/verifier/src/lib.rs` at
leanVM. Its honest prover (`honestStrategy`) is assembled
(`Complete.Assemble`) from the phases' honest scripts: the announcement, the commitment and its
out-of-domain sample (`Complete.Sizes`), the bus (`Complete.Bus`, its depth below `64` by the
part above), the table sumcheck (`Complete.Table`), the public input (`Complete.Public`), the
Keccak phase (`Complete.KeccakPhase`, the shift sumcheck's and the Keccak reduction's honest
provers `KeccakGkr.hShift`, `KeccakGkr.hKeccak`), ring switching (`Complete.Ring`) and the WHIR
opening
(`Whir.Complete.Opening`, its completeness `Whir.Complete.openingComplete`).

* `runI_leanVmProgram`: from a stack satisfying `M3Honest` of the leanISA instance (`M3Holds`,
  and every padding row holds its table's public padding row) and zero past its blocks
  (`ZeroPastBlocks`), at admissible sizes, for a valid rate, the honest strategy wins every
  interactive run, the run shaped (`shapedI`).
* `leanVm_complete`: from a witness `w` satisfying leanISA's constraint system (`SatisfiedBy`) at
  admissible sizes, through the adaptor's completeness (`m3Honest_stackOf`).
* `exists_prove_verifyWith`: for every hash function `H` and permutation `F` the compiled honest
  prover produces a proof the compiled verifier accepts from the seed of the program and the
  public digest, as soon as every proof-of-work search finds its nonce below `fuel`
  (`exists_prove_runProof`); at Keccak-256 and Keccak-f[1600] this is the deployed verifier
  `verify` (`exists_prove_verify`).
* `leanVm_complete_of_execution`: a valid execution of at most `2^30` steps, its `KECCAK` table
  exactly its run's (`constraintCompleteness`), has a witness representing it, at sizes for which, when they are
  admissible, the honest strategy wins.

The honest prover's public statement is the public input's digest `publicInputDigest input`, whose
halves are the input's two memory words (`digestScalars_publicDigest`). No phase but the opening
carries a hypothesis.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.KeccakHash
open Air.Flat (EnsembleWitness)

/-- The honest phases of the leanVM verifier for the stack `q`. -/
noncomputable def leanVmPhases (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) :
    Phases :=
  ⟨hBus prog s q, hTable prog s q, hKeccakPhase prog s q, hRing⟩

attribute [local irreducible] Follows in
/-- The phases are honest for a stack satisfying `M3Honest` at admissible sizes. -/
theorem leanVmPhases_honest {prog : LeanIsaProgram} {s : Sizes} {input : PublicInput}
    {q : Column (leanIsaμ prog s)} (hs : s.Admissible prog) (hq : M3Honest (inst prog s) input q) :
    (leanVmPhases prog s q).Honest prog s q := by
  have hD : busDepth prog s < 64 := by have := busDepth_le hs; omega
  refine ⟨fun cs ↦ ?_, fun bus hb cs ↦ ?_, fun _ htrue z hl cs ↦ ?_, fun r hr cs ↦ ?_⟩
  · dsimp only [leanVmPhases]
    exact follows_verifyBusBalance hD hq cs
  · exact follows_tablePhase hq.1 bus hb cs
  · exact follows_keccakPhase prog s q hq.1 htrue z hl cs
  · exact follows_ringSwitch_leanIsa r hr cs

/-- The honest strategy of the leanVM verifier for the stack `q` and the rate `ρ`. -/
noncomputable def leanVmProver (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
    (q : Column (leanIsaμ prog s)) : Strategy :=
  honestStrategy prog s ρ q (leanVmPhases prog s q)

/-- **Interactive perfect completeness from the relation.** For sizes admissible for the program,
a valid rate and a stack satisfying `M3Honest` of the leanISA instance on the input and zero past
its blocks, the honest strategy makes the verifier program accept against every challenge
function, its run shaped. -/
theorem runI_leanVmProgram {prog : LeanIsaProgram} {s : Sizes}
    {input : PublicInput} {ρ : ℕ}
    {q : Column (leanIsaμ prog s)} (hs : s.Admissible prog) (hρ : validRate ρ)
    (hq : M3Honest (inst prog s) input q) (hz : ZeroPastBlocks prog s q) (chal : List Ev → E) :
    runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) (leanVmProver
        prog s ρ q)
        chal = some true ∧
      shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) (leanVmProver
          prog s ρ q)
        chal :=
  runI_leanVmProgram_of hs hρ hq.1 hz _ (leanVmPhases_honest hs hq) chal

/-- **Perfect completeness of the leanVM verifier, interactively.** A witness satisfying
leanISA's constraint system on the input, at admissible sizes, gives, for every valid rate, a
strategy that makes the verifier program on the program's bytecode and the input's digest
accept against every challenge function, its run shaped. -/
theorem leanVm_complete {prog : LeanIsaProgram} {input : PublicInput}
    {κ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog κ)} {s : Sizes} {ρ : ℕ}
    (h : SatisfiedBy prog input w) (hsz : Sizes.ofWitness w = some s) (hs : s.Admissible prog)
    (hρ : validRate ρ) :
    ∃ S : Strategy, ∀ chal : List Ev → E,
      runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal =
          some true ∧
        shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal :=
  ⟨_, runI_leanVmProgram hs hρ (m3Honest_stackOf h hsz) (zeroPastBlocks_stackOf w)⟩

/-- **Perfect completeness of the compiled leanVM verifier.** A witness satisfying leanISA's
constraint system at admissible sizes and a valid rate give, for every hash function `H` and
permutation `F`, a strategy whose compiled proof the compiled verifier accepts, from the seed of
the bytecode and the public digest, as soon as every proof-of-work search finds its nonce below
`fuel`. -/
theorem exists_prove_verifyWith (H : Bytes → Digest256)
    (F : KeccakState → KeccakState) {prog : LeanIsaProgram}
    {input : PublicInput} {κ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog κ)} {s : Sizes} {ρ : ℕ}
    (h : SatisfiedBy prog input w) (hsz : Sizes.ofWitness w = some s) (hs : s.Admissible prog)
    (hρ : validRate ρ) (fuel : ℕ)
    (hg : ∀ hist bits k sp o,
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist = some
          (.grind bits k) →
        findNonce F bits o sp fuel ≠ none) :
    ∃ S π, prove H F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S
        (Id.run (seedWithHash (m := Id) H F (bytecodeWords prog) (publicInputDigest input))) fuel =
          some π ∧
      Id.run (verifyWithHash (m := Id) H F (bytecodeWords prog) (publicInputDigest input) π) =
          true := by
  obtain ⟨S, hS⟩ := leanVm_complete h hsz hs hρ
  obtain ⟨π, hπ, hacc⟩ := exists_prove_runProof H F _ S _ fuel
    (Sound.grindThenSample_leanVmProgram _ _) (fun chal ↦ (hS chal).1) (fun chal ↦ (hS chal).2) hg
  exact ⟨S, π, hπ, hacc⟩

/-- **The deployed verifier accepts the honest proof**: `exists_prove_verifyWith` at Keccak-256
and Keccak-f[1600]. -/
theorem exists_prove_verify {prog : LeanIsaProgram} {input : PublicInput}
    {κ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog κ)} {s : Sizes} {ρ : ℕ}
    (h : SatisfiedBy prog input w) (hsz : Sizes.ofWitness w = some s) (hs : s.Admissible prog)
    (hρ : validRate ρ) (fuel : ℕ)
    (hg : ∀ hist bits k sp o,
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist = some
          (.grind bits k) →
        findNonce keccakF1600 bits o sp fuel ≠ none) :
    ∃ S π, prove keccak256 keccakF1600 (leanVmVerifierProgram (bytecodeWords prog)
        (publicInputDigest input)) S
        (seed (bytecodeWords prog) (publicInputDigest input)) fuel = some π ∧
      Verifier.verify (bytecodeWords prog) (publicInputDigest input) π = true :=
  exists_prove_verifyWith keccak256 keccakF1600 h hsz hs hρ fuel hg

/-- **From an execution.** A valid execution of at most `2^30` steps, its `KECCAK` table exactly
its run's, has a witness representing
it at some sizes; when those sizes are admissible, for every valid rate the honest strategy makes
the verifier program accept against every challenge function. -/
theorem leanVm_complete_of_execution {prog : LeanIsaProgram}
    {input : PublicInput} {t : Execution prog}
    (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hsteps : t.stepCount ≤ 2 ^ maxLogRows) :
    ∃ (w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize)) (s : Sizes),
      SatisfiedBy prog input w ∧ AssignmentRepresents w t ∧ Sizes.ofWitness w = some s ∧
      (s.Admissible prog → ∀ ρ, validRate ρ → ∃ S : Strategy, ∀ chal : List Ev → E,
        runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal =
            some true ∧
          shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S
              chal) := by
  obtain ⟨w, hw, hrep⟩ := constraintCompleteness hv hex hsteps
  obtain ⟨s, hsz⟩ := sizes_of_satisfiedBy hw
  exact ⟨w, s, hw, hrep, hsz, fun hs ρ hρ ↦ leanVm_complete hw hsz hs hρ⟩

end

end

end LeanVM.Protocol.EndToEnd.Complete
