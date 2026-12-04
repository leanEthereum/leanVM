import Zkvm.EndToEnd.Complete.Assemble
import Snark.Gadgets.SumcheckComplete
import Zkvm.EndToEnd.Complete.Gkr
import Zkvm.Verifier.Claims
import Zkvm.EndToEnd.Complete.Theorem
import Zkvm.FiatShamir.WithHash
import Zkvm.EndToEnd.Sound.Moves
import Zkvm.EndToEnd.Sound.Returns
import Zkvm.EndToEnd.Sound.Statements

-- tests/LeanVMTests/Protocol/EndToEnd/Complete/Basic.lean
section

/-!
# Completeness of the verifier program: the wire rounds, the sizes, the public input

* **Statement locks** of the generic wire sumcheck (`follows_sumcheck`), the announcement
  (`follows_readSizes`), the public-input step (`follows_publicInputPhase`) and the assembly
  (`follows_verifyExecution`, `runI_leanVmProgram_of`): a change of a hypothesis or of the
  conclusion fails here.
* **The wire round** (`#guard`, compiled): fed the honest wire (`wire`) of a coefficient list, the
  verifier's `sumcheckRoundPoly` rebuilds the list exactly when the round's check holds, in both
  modes; with the claim off by one it rebuilds a different list (the check is load-bearing).
* **The announcement**: the theorem `follows_readSizes` at a concrete program and admissible
  sizes (an inhabitant of its hypotheses), and the rate `5`, outside `validRate`, rejected.
* **The public digest**: `publicInputDigest` inverts the digest's halves on a concrete input.
-/

namespace LeanVMTests.Protocol.EndToEnd.Complete.Basic

open Iop.Prover (Script)

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Iop Snark LeanVM.Protocol.Verifier
  Common.Parameters
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Snark.SumcheckComplete
open Common.KeccakHash
open Iop.Prover (Commits Follows)

/-! ## Statement locks -/

example : ∀ (count : ℕ), 2 ≤ count → ∀ (claimOf : List E → E) (modes : List (Option E))
    (pre : List E) (cs : Commits),
    (∀ ext : List E, ext.length < modes.length →
      PolyLE (count - 1) fun x ↦ claimOf (pre ++ ext ++ [x])) →
    (∀ ext : List E, (h : ext.length < modes.length) →
      RoundSplit modes[ext.length] (claimOf (pre ++ ext)) (claimOf (pre ++ ext ++ [0]))
        (claimOf (pre ++ ext ++ [1]))) →
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ b.1.length = modes.length ∧
        b.2 = claimOf (pre ++ b.1))
      (hSumcheck count claimOf modes pre) (sumcheck (claimOf pre) count modes) cs :=
  follows_sumcheck

example : ∀ (prog : LeanIsaProgram) {s : Sizes}, s.Admissible prog → ∀ {ρ : ℕ}, validRate ρ →
    ∀ (cs : Commits), Follows (fun cs' _ b ↦ cs' = cs ∧ b = (verifierLayout prog s, ρ))
      (Script.sendList (announce s ρ)) (readAnnouncedSizes (bytecodeWords prog)) cs :=
  follows_readSizes

example : ∀ {prog : LeanIsaProgram} {s : Sizes} {input : PublicInput} {q : Column (leanIsaμ
    prog s)},
    (inst prog s).toOracle.Holds input q → ∀ (cs : Commits),
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ TrueClaims prog s q b ∧ b.length = 2) (hPub prog s q)
      (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input)) cs :=
  follows_publicInputPhase

example : ∀ {prog : LeanIsaProgram} {s : Sizes} {input : PublicInput} {ρ : ℕ}
    {q : Column (leanIsaμ prog s)}, s.Admissible prog → validRate ρ →
    (inst prog s).toOracle.Holds input q → ∀ (P : Phases), P.Honest prog s q →
    ∀ (chal : List Ev → E),
      runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
          (honestStrategy prog s ρ q P) chal = some true ∧
        shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
          (honestStrategy prog s ρ q P) chal :=
  runI_leanVmProgram_of

/-! ## The wire round -/

/-- Run a program that only reads, on a list of scalars. -/
def feed {α : Type} : VerifierProgram α → List E → Option α
  | .ret a, _ => some a
  | .read k, x :: xs => feed (k x) xs
  | _, _ => none

/-- A field element from three words (the last two summed into the upper limb). -/
def eK (a b c : ℕ) : E := E.ofLimbs (K.ofBits a) (K.ofBits (b + c))

/-- A pseudo-random coefficient list of `n` entries. -/
def coeffs (seed n : ℕ) : List E :=
  (List.range n).map fun i ↦ eK (i * 0x9E3779B97F4A7C15 + seed) (i * i + 3 * seed) (seed + 7 * i)

/-- The claim a round's check accepts for a coefficient list. -/
def claimFor (mode : Option E) (c : List E) : E :=
  match mode with
  | none => polyEval c 0 + polyEval c 1
  | some r => (1 + r) * polyEval c 0 + r * polyEval c 1

-- Fed the honest wire, the verifier rebuilds the coefficient list, in both modes and for the
-- counts the deployed program uses (`3` for the WHIR rounds, `4` for the table
-- sumcheck, `2^step + 1 ∈ {3, 5}` for the GKR layers).
#guard [3, 4, 5].all fun count ↦
  [none, some (eK 11 12 13)].all fun mode ↦
    let c := coeffs count count
    feed (sumcheckRoundPoly count (claimFor mode c) mode) (wire mode c) == some c

-- Negative: with the claim off by one, the rebuilt list is not the coefficient list.
#guard [none, some (eK 11 12 13)].all fun mode ↦
  let c := coeffs 7 4
  feed (sumcheckRoundPoly 4 (claimFor mode c + 1) mode) (wire mode c) != some c

/-! ## The announcement -/

/-- Four `XOR` instructions. -/
def prog4 : LeanIsaProgram := ⟨2, by decide, fun _ ↦ .xor 0 0 0⟩

/-- Row counts with a table as tall as the memory, and others not powers of two: heights
`2^16, 2^3, 2^16, 2^4, 2^16, 2^16`. -/
def s₁ : Sizes := ⟨16, by decide, ![65536, 5, 40000, 9, 65536, 50000]⟩

/-- The sizes are admissible for the program (their stacked size is `24 ≤ 28`). -/
theorem admissible_s₁ : s₁.Admissible prog4 := by
  refine ⟨by decide, by decide, by decide, max_le ?_ (by decide)⟩
  refine Nat.clog_le_of_le_pow ?_
  have hsum : (blocks prog4 s₁).total =
      (committedColumns.map fun c ↦ 2 ^ kappa prog4 s₁ c).sum := by
    rw [Blocks.total_eq_sum, ← ((List.mergeSort_perm committedColumns fun a b ↦
      decide (kappa prog4 s₁ b ≤ kappa prog4 s₁ a)).map _).sum_eq, ← List.sum_ofFn]
    exact congrArg List.sum
      (List.ofFn_getElem_eq_map (stackOrder prog4 s₁) fun c ↦ 2 ^ kappa prog4 s₁ c)
  rw [hsum]
  decide +kernel

/-- The announcement's completeness at a concrete program, sizes and rate. -/
example : Follows (fun cs' _ b ↦ cs' = [] ∧ b = (verifierLayout prog4 s₁, 2))
    (Script.sendList (announce s₁ 2)) (readAnnouncedSizes (bytecodeWords prog4)) [] :=
  follows_readSizes prog4 admissible_s₁ ⟨by decide, by decide⟩ []

-- The honest announcement returns the verifier's layout; the rate `5` is rejected.
#guard (feed (readAnnouncedSizes (bytecodeWords prog4)) (announce s₁ 2)).map (·.2) == some 2
#guard (feed (readAnnouncedSizes (bytecodeWords prog4)) (announce s₁ 5)).isNone

/-! ## The public digest -/

/-- A public input. -/
def input₀ : PublicInput :=
  ⟨![K.ofBits 0x0123456789ABCDEF, K.ofBits 0xFEDCBA9876543210, K.ofBits 42,
    K.ofBits 0xFFFFFFFFFFFFFFFF]⟩

#guard digestHalves (publicInputDigest input₀) == (input₀.word0, input₀.word1)

end LeanVMTests.Protocol.EndToEnd.Complete.Basic

end

-- tests/LeanVMTests/Protocol/EndToEnd/Complete/Gkr.lean
section

/-!
# The honest GKR prover: tests

* **Statement locks** of `follows_verifyGkrGrandProducts` and of the walk being the generic one
  (`verifyGkrGrandProducts_eq`).
* **The step's claims** (`#guard`, compiled) on small trees, at the generic step over three trees
  (`Snark.Piop.stepClaim`): the batched layer values at the point are the step's starting claim
  (`stepClaim_nil`); every round's claims at `0, 1` split the claim as the equality-mode round
  checks it (`stepClaim_split`); with every coordinate bound the claim is the batched children's
  products (`stepClaim_self`); the root of the tree is the leaves' product
  (`multilinearEval_up_root`).
* **Negative**: a tampered child breaks the product check, and pull leaves with another product
  than the push leaves break the shared root.
-/

namespace LeanVMTests.Protocol.EndToEnd.Complete.Gkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.Compile Common.Parameters
open LeanVM.Protocol.EndToEnd.Complete
open Iop.Prover (Commits Follows)
open Snark.Piop (up child stepClaim stepF)

/-! ## Statement lock -/

example : ∀ (D : ℕ) (L₀ L₁ L₂ : List E), L₀.length = 2 ^ D → L₁.length = 2 ^ D →
    L₂.length = 2 ^ D → L₀.prod = L₁.prod → ∀ (cs : Commits),
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ b.1 = L₂.prod ∧ b.2.1.length = D ∧
        b.2.2 = [multilinearEval L₀ b.2.1, multilinearEval L₁ b.2.1, multilinearEval L₂ b.2.1])
      (hGkr D L₀ L₁ L₂) (verifyGkrGrandProducts D) cs :=
  follows_verifyGkrGrandProducts

example : ∀ depth : ℕ, verifyGkrGrandProducts depth = (do
    let shared ← VerifierProgram.readScalar
    let count ← VerifierProgram.readScalar
    let y ← (Snark.Piop.gkrReduction Unit 3 depth).prog ((), ![shared, shared, count])
    return (count, y.2.1, y.2.2)) :=
  verifyGkrGrandProducts_eq

/-! ## Small trees -/

/-- A field element from three words. -/
def eK (a b : ℕ) : E := E.ofLimbs (K.ofBits a) (K.ofBits b)

/-- A pseudo-random list of `n` entries. -/
def tbl (seed n : ℕ) : List E :=
  (List.range n).map fun i ↦ eK (i * 0x9E3779B97F4A7C15 + seed) (i * i + 3 * seed + 7 * i)

/-- Three leaf lists of `2^3` entries, the second a permutation of the first. -/
def C₀ : List E := tbl 1 8
def C₁ : List E := (tbl 1 8).reverse
def C₂ : List E := tbl 2 8

-- The root of a tree is the product of its leaves.
#guard multilinearEval (up 3 C₀) [] == C₀.prod
#guard (up 3 C₀).prod == (up 3 C₁).prod

-- A step of two levels from a point of one coordinate: the layers' batched values are the
-- step's claim.
#guard
  let p := [eK 3 4]
  let c := eK 6 7
  polyEval [multilinearEval (up 2 C₀) p, multilinearEval (up 2 C₁) p,
    multilinearEval (up 2 C₂) p] c == stepClaim ![C₀, C₁, C₂] 2 p c []

-- Every round splits its claim as the equality-mode check reads it (a step of one level from a
-- point of two coordinates).
#guard
  let p := [eK 3 4, eK 9 10]
  let c := eK 6 7
  let x := eK 12 13
  [[], [x]].all fun pre ↦
    let r := p.getD pre.length 0
    (1 + r) * stepClaim ![C₀, C₁, C₂] 1 p c (pre ++ [0]) +
      r * stepClaim ![C₀, C₁, C₂] 1 p c (pre ++ [1]) == stepClaim ![C₀, C₁, C₂] 1 p c pre

-- With every coordinate bound, the claim is the batched products of the children the honest
-- prover sends; a tampered child breaks the check.
#guard
  let p := [eK 3 4, eK 9 10]
  let c := eK 6 7
  let x := [eK 12 13, eK 15 16]
  stepClaim ![C₀, C₁, C₂] 1 p c x == stepF ![C₀, C₁, C₂] 1 c x &&
    stepClaim ![C₀, C₁, C₂] 1 p c x !=
      polyEval [((child C₀ 1 x).set 0 1).prod, (child C₁ 1 x).prod, (child C₂ 1 x).prod] c

-- Negative: pull leaves with another product than the push leaves have another root, so the one
-- root the verifier reads cannot be both.
#guard (up 3 C₀).prod != (up 3 C₂).prod

end LeanVMTests.Protocol.EndToEnd.Complete.Gkr

end

-- tests/ZkvmTests/Protocol/EndToEnd/Complete/Theorem.lean
section

/-!
# Perfect completeness of the leanVM verifier: statement locks

Locks of the phases' simulations (`follows_verifyBusBalance`, `follows_tablePhase`,
`follows_keccakPhase`, `follows_ringSwitch_leanIsa`, `follows_verifyGkrGrandProducts` is locked in
`Complete/Gkr.lean`'s test) and of the assembled theorems (`leanVm_complete`,
`exists_prove_verifyWith`, `exists_prove_verify`, `leanVm_complete_of_execution`): a change of a
hypothesis or of the conclusion fails here. The fidelity facts the bus and the table phase rest
on are locked too (`refFlush_eval`, `refCountColumns`, `refNConstraints`): they are what makes the
verifier's tables' bus and constraints the instance's.
-/

namespace LeanVMTests.Protocol.EndToEnd.Complete.Theorem

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Snark Common
  Common.Parameters
open LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.Compile
  Common.Transcript
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open Common.KeccakHash
open Iop.Prover (Commits Follows)
open Air.Flat (EnsembleWitness)

-- Matching a statement against a theorem must not unfold the simulation into the scripts.
attribute [local irreducible] Follows

/-! ## The phases -/

example : ∀ {prog : LeanIsaProgram} {s : Sizes} {input : PublicInput} {q : Column (leanIsaμ
    prog s)},
    busDepth prog s < 64 → (inst prog s).toOracle.Honest input q → ∀ (cs : Commits),
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ BusGood prog s q b) (hBus prog s q)
      (verifyBusBalance computedBytecodeValue (verifierLayout prog s)) cs :=
  follows_verifyBusBalance

example : ∀ {prog : LeanIsaProgram} {s : Sizes} {q : Column (leanIsaμ prog s)} {input :
    PublicInput},
    (inst prog s).toOracle.Holds input q → ∀ (bus : BusResult), BusGood prog s q bus → ∀ (cs : Commits),
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ TrueClaims prog s q b ∧
        ∃ tc, b = bus.claims ++ tc ∧ tc.length = 153 ∧ ∃ z : Vector E (s.τ 5),
          tc.filter (fun c ↦ c.column ∈ keccakOutputColumns) = honestLanes prog s q z)
      (hTable prog s q bus) (tablePhaseClaims (verifierLayout prog s) bus) cs :=
  follows_tablePhase

example : ∀ (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) {input :
    PublicInput},
    (inst prog s).toOracle.Holds input q → ∀ {claims : List ColumnClaim}, TrueClaims prog s q claims →
    ∀ (z : Vector E (s.τ 5)), lanesOf claims = honestLanes prog s q z → ∀ (cs : Commits),
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧
        (∀ c ∈ b.1, TrueClaim prog s q c ∧ c.column ∉ keccakOutputColumns) ∧
        KeccakGkr.slicesTrue (s.τ 5) (qkH prog s q) b.2.1 b.2.2 ∧ b.1.length ≤ claims.length + 1)
      (hKeccakPhase prog s q claims) (keccakPhaseClaims (verifierLayout prog s) claims) cs :=
  follows_keccakPhase

example : ∀ {prog : LeanIsaProgram} {s : Sizes} {q : Column (leanIsaμ prog s)} (r : List E ×
    List E),
    KeccakGkr.slicesTrue (s.τ 5) (Front.qkAt ((blocks prog s).offset (keccakBlock prog s)) q)
      r.1 r.2 → ∀ (cs : Commits),
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧
        StackClaim.Holds (leanIsaμ prog s) (ringSwitchClaim (verifierLayout prog s) b.1 b.2) q ∧
        IsMultilinearFn (leanIsaμ prog s) (ringSwitchClaim (verifierLayout prog s) b.1 b.2).1)
      (hRing r.1 r.2) (ringSwitch r.1 r.2) cs :=
  follows_ringSwitch_leanIsa

/-! ## The fidelity of the verifier's tables -/

example : ∀ (t : Fin 6) (side : Side) (row : Fin (width (opIdx t)) → K),
    ((refSide t side).map fun coords ↦
        (List.range 16).map fun k ↦ (coords.getD k {}).evaluate (rowFn row)) =
      (((LeanIsa.flushes (opIdx t)).filter fun f ↦ decide (f.1 = side)).map
        fun f ↦ f.2.toList.map fun P ↦ ofK (P.eval row)) :=
  refFlush_eval

example : ∀ t : Fin 6,
    (tables.getD t default).countColumns = (LeanIsa.counts (opIdx t)).map (·.val) :=
  refCountColumns

example : tables.map Table.nConstraints = [0, 0, 0, 0, 2, 0] := refNConstraints

/-! ## The assembled theorems -/

example : ∀ {prog : LeanIsaProgram} {input : PublicInput} {κ : ℕ} {w : EnsembleWitness
    (leanIsaEnsemble prog κ)}
    {s : Sizes} {ρ : ℕ}, SatisfiedBy prog input w → Sizes.ofWitness w = some s →
    s.Admissible prog → validRate ρ →
    ∃ S : Strategy, ∀ chal : List Ev → E,
      runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal =
          some true ∧
        shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal :=
  leanVm_complete

example : ∀ (H : Bytes → Digest256) (F : Common.KeccakState → Common.KeccakState)
    {prog : LeanIsaProgram} {input : PublicInput}
    {κ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog κ)} {s : Sizes} {ρ : ℕ},
    SatisfiedBy prog input w → Sizes.ofWitness w = some s → s.Admissible prog → validRate ρ →
    ∀ (fuel : ℕ),
    (∀ hist bits k sp o,
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist = some
          (.grind bits k) →
        findNonce F bits o sp fuel ≠ none) →
    ∃ S π, prove H F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S
        (Id.run (seedWithHash (m := Id) H F (bytecodeWords prog) (publicInputDigest input))) fuel =
          some π ∧
      Id.run (verifyWithHash (m := Id) H F (bytecodeWords prog) (publicInputDigest input) π) =
          true :=
  exists_prove_verifyWith

example : ∀ {prog : LeanIsaProgram} {input : PublicInput} {κ : ℕ} {w : EnsembleWitness
    (leanIsaEnsemble prog κ)}
    {s : Sizes} {ρ : ℕ}, SatisfiedBy prog input w → Sizes.ofWitness w = some s →
    s.Admissible prog → validRate ρ → ∀ (fuel : ℕ),
    (∀ hist bits k sp o,
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist = some
          (.grind bits k) →
        findNonce keccakF1600 bits o sp fuel ≠ none) →
    ∃ S π, prove keccak256 keccakF1600 (leanVmVerifierProgram (bytecodeWords prog)
        (publicInputDigest input)) S
        (seed (bytecodeWords prog) (publicInputDigest input)) fuel = some π ∧
      verify (bytecodeWords prog) (publicInputDigest input) π = true :=
  exists_prove_verify

example : ∀ {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog},
    ValidExecution prog input t → LeanVM.WithinLimits t → t.stepCount ≤ 2 ^ maxLogRows →
    ∃ (w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize))
      (s : Sizes), SatisfiedBy prog input w ∧ AssignmentRepresents w t ∧
      Sizes.ofWitness w = some s ∧
      (s.Admissible prog → ∀ ρ, validRate ρ → ∃ S : Strategy, ∀ chal : List Ev → E,
        runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal =
            some true ∧
          shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal) :=
  leanVm_complete_of_execution

end LeanVMTests.Protocol.EndToEnd.Complete.Theorem

end

-- tests/LeanVMTests/Protocol/EndToEnd/Sound/Moves.lean
section

/-!
# The prover moves' tests

* **Statement locks** of `grindBits_le_of_reachable`, `grindThenSample_leanVmProgram` and
  `moves_ringSwitch`.
* **The trust audit**: `grindBits_le_of_reachable` and `grindThenSample_leanVmProgram` depend on
  `propext`, `Classical.choice` and `Quot.sound` only.
* **What is load-bearing.** The bound on the bits is the predicate's: a proof of work of `65` bits
  is not allowed at `64`, while WHIR's query grind is; a proof of work must be followed by a
  challenge (one ending a program whose follower is unconstrained is not); a commitment is not
  allowed where commitments are excluded.
-/

namespace LeanVMTests.Protocol.EndToEnd.Sound.Moves

open LeanVM.Parameters Pcs.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Iop
  LeanVM.Protocol.Verifier Pcs.Verifier Common Common.Parameters
open LeanVM.Protocol.EndToEnd.Sound
open Pcs.Whir.Sound (G64 Moves MovesOK moves_ringSwitch)
open Pcs (eBatchOf)

/-! ## Statement locks -/

example (bytecode : List K) (publicInput : Digest256) {h : List Ev}
    (hh : (leanVmVerifierProgram bytecode publicInput).Reachable h) : grindBits h ≤ 64 :=
  grindBits_le_of_reachable bytecode publicInput hh

example (bytecode : List K) (publicInput : Digest256) :
    GrindThenSample (leanVmVerifierProgram bytecode publicInput) :=
  grindThenSample_leanVmProgram bytecode publicInput

example (point s : List E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ringSwitch point s) :=
  moves_ringSwitch point s

/-! ## The trust audit -/

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.grindBits_le_of_reachable' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grindBits_le_of_reachable

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.grindThenSample_leanVmProgram' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grindThenSample_leanVmProgram

/-! ## What is load-bearing -/

/-- A proof of work of `65` bits is not allowed at `64`. -/
example : ¬ MovesOK G64 True (VerifierProgram.grindProofOfWork 65) := fun h ↦ absurd h.1 (by decide)

/-- WHIR's query proof of work is allowed at `64`. -/
example : MovesOK G64 True (VerifierProgram.grindProofOfWork Whir.queryGrindingBits) :=
  Moves.grindP fun _ ↦ by decide

/-- A proof of work ending a program whose returns admit no follower is not followed by a
challenge. -/
example : ¬ Moves G64 True (fun _ ↦ True) (fun _ ↦ False) (VerifierProgram.grindProofOfWork 3) :=
  fun h ↦ h.2.1

/-- A commitment is not allowed where commitments are excluded. -/
example : ¬ MovesOK (fun _ ↦ False) False (VerifierProgram.readCommitment 1 1) := fun h ↦ h.1

/-- The stack's root is a commitment: `commitStack` is not commitment-free on an admissible
stack. -/
example : ¬ MovesOK (fun _ ↦ False) False (commitStack 28 1) := by
  intro h
  obtain ⟨level, rest, hd⟩ : ∃ level rest, Whir.ladder 28 1 = some (level :: rest) := by
    cases hd : Whir.ladder 28 1 with
    | none => exact absurd hd (by decide)
    | some l =>
      cases l with
      | nil => exact absurd hd (by decide)
      | cons level rest => exact ⟨level, rest, rfl⟩
  unfold commitStack at h
  rw [hd] at h
  exact h.1

end LeanVMTests.Protocol.EndToEnd.Sound.Moves

end

-- tests/LeanVMTests/Protocol/EndToEnd/Sound/Returns.lean
section

/-!
# The return invariant's tests

* **Statement locks** of the bounds on the claims the bus and table phases and the public-input
  phase return.
* **The trust audit**: the bounds depend on `propext`, `Classical.choice` and `Quot.sound` only.
* **What is load-bearing**: the predicate constrains the returns (a program returning `3` does not
  return at most `2`), and a rejecting program satisfies every predicate.
-/

namespace LeanVMTests.Protocol.EndToEnd.Sound.Returns

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Iop Common Common.Parameters
open LeanVM.Protocol.EndToEnd.Sound

/-! ## Statement locks -/

example (layout : LeanVM.Protocol.Verifier.Layout) :
    RetOK (fun claims : List LeanVM.Protocol.Verifier.ColumnClaim ↦ claims.length ≤ 157)
      ((LeanVM.Protocol.Verifier.verifyBusBalance LeanVM.Protocol.Verifier.computedBytecodeValue layout).bind
        (LeanVM.Protocol.Verifier.tablePhaseClaims layout)) :=
  retOK_busTable _ layout

example (layout : LeanVM.Protocol.Verifier.Layout) (publicInput : Digest256) :
    RetOK (fun claims : List LeanVM.Protocol.Verifier.ColumnClaim ↦ claims.length ≤ 2)
      (LeanVM.Protocol.Verifier.publicInputPhase layout publicInput) :=
  retOK_publicInputPhase layout publicInput

/-! ## The trust audit -/

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.retOK_busTable' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retOK_busTable

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.retOK_publicInputPhase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retOK_publicInputPhase

/-! ## What is load-bearing -/

/-- The predicate constrains the returns: `3` is not at most `2`. -/
example : ¬ RetOK (fun n : ℕ ↦ n ≤ 2) (VerifierProgram.ret 3) := by
  intro h
  have := h [] 3 rfl
  omega

/-- The bound is on the returns, not the reads: `readN 4` returns four scalars, not three. -/
example : ¬ RetOK (fun xs : List E ↦ xs.length ≤ 3) (VerifierProgram.readScalars 4) := by
  intro h
  have := h ([0, 0, 0, 0].map Ev.read) [0, 0, 0, 0] rfl
  simp at this

/-- A rejecting program returns nothing, so it satisfies even the false predicate. -/
example : RetOK (fun _ : ℕ ↦ False) VerifierProgram.fail := RetOK.fail

end LeanVMTests.Protocol.EndToEnd.Sound.Returns

end

-- tests/ZkvmTests/Protocol/EndToEnd/Sound/Theorem.lean
section

/-!
# The end-to-end knowledge soundness's tests

* **Statement locks** of the whole program's specification, leanVM's composed polynomial IOP (its
  program is the verifier's reduction, and it is knowledge sound with no hypothesis beyond the
  sizes'), the knowledge statement and the execution statement for an adversary that
  chooses the statement, the numeric bound, and the facts that make the statement a family (roots
  are prefix-free; the bytecode and the digest name the program and the public input). The
  stacked opening enters as the interface `O : OpeningIface`, the statement's contract
  `Pcs.StackedOpeningSoundWith` with its threshold, list bound and extractor.
* **The trust audit**: the theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.
* **What is load-bearing.** The error arithmetic: `8/|E|` is within `2^-125`, `9/|E|` is not.
-/

namespace LeanVMTests.Protocol.EndToEnd.Sound.Theorem

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Common
  Common.Parameters
open LeanVM.Protocol.Compile _root_.Pcs Snark Snark.Rom LeanVM.Protocol.Verifier Common.Grinding
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
open Common.KeccakHash
open LeanVM (publicInputDigest)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Statement locks -/

noncomputable example (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput) :
    Spec (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) (fun _ ↦ False)
      (fun b h ↦ b = false ∨ stmtG O prog input h) ((2 : ℝ≥0∞)⁻¹ ^ 125) 0 0 :=
  leanVmSpec O prog input (bytecodeWords prog)

example (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes) {ρ : ℕ}
    (hs : s.Admissible prog) (hadm : Pcs.Parameters.Whir.Admissible (μs prog s) ρ) :
    (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).Refuting
      Pcs.Verifier.maxStackedClaims (μs prog s) (validOf prog input s) ((2 : ℝ≥0∞)⁻¹ ^ 125)
      ((2 : ℝ≥0∞)⁻¹ ^ 125)
      (Pcs.eBatchOf Pcs.Verifier.maxStackedClaims (O.listMax₀ (μs prog s) ρ)) :=
  leanVmLsi_refuting prog input s O hs hadm

example (layout : Layout) (pd : Digest256) :
    leanVmReduce computedBytecodeValue layout pd = (leanVmLsi layout pd).prog () :=
  leanVmReduce_eq layout pd

example (O : OpeningIface) (A : OracleComp KeccakCalls (Statement × Proof)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← romExperiment A (verifierFam leanVmSeeds anyProgram)}[z.1.2 = true ∧
      ¬ Extracted O z.1.1.1.1 z.1.1.1.2 z.2 z.1.1.2] ≤
      ((QA + 13708 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + failBound leanVmSeeds (QA + 13708)) :=
  leanVm_knowledge O A QA hA

example (O : OpeningIface) (A : OracleComp KeccakCalls (Statement × Proof)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← romExperiment A (verifierFam leanVmSeeds anyProgram)}[z.1.2 = true ∧
      ¬ ∃ (s : Sizes) (q : Column (leanIsaμ z.1.1.1.1 s)),
        extractStack O z.1.1.1.1 z.1.1.1.2 z.2 z.1.1.2 =
          some (⟨s, q⟩ : Σ s : Sizes, Column (leanIsaμ z.1.1.1.1 s)) ∧
        ∃ t, AssignmentRepresents (witnessOf z.1.1.1.1 s q) t ∧
          ValidExecution z.1.1.1.1 z.1.1.1.2 t] ≤
      ((QA + 13708 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + failBound leanVmSeeds (QA + 13708)) :=
  leanVm_execution O A QA hA

example (QA : ℕ) (hQ : QA ≤ 2 ^ 64) :
    ((QA + 13708 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + failBound leanVmSeeds (QA + 13708)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 60 :=
  leanVm_bound_le hQ

/-- The verifier of a statement and a proof is the deployed verifier of that statement. -/
example (z : Statement × Proof) :
    verifierFam leanVmSeeds anyProgram z =
      verifierComp (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
        (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2 :=
  verifierFam_leanVm z

example {x x' : Statement} {h : List Ev} (hx : stmtHistory x <+: h)
    (hx' : stmtHistory x' <+: h) : x = x' :=
  stmt_eq_of_prefix hx hx'

example : Function.Injective bytecodeWords := bytecodeWords_injective

example : Function.Injective publicInputDigest :=
  LeanVM.Protocol.EndToEnd.Complete.publicDigest_injective

/-! ## The trust audit -/

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.leanVmLsi_refuting' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leanVmLsi_refuting

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.leanVm_knowledge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leanVm_knowledge

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.leanVm_execution' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leanVm_execution

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.leanVm_bound_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leanVm_bound_le

/-! ## What is load-bearing -/

/-- `8` over `|E|` is within `2^-125`. -/
example : ((8 : ℕ) : ℝ≥0∞) / Fintype.card E ≤ εmsg := le_εmsg rfl le_rfl

/-- `9` over `|E|` is not. -/
example : ¬ ((9 : ℕ) : ℝ≥0∞) / Fintype.card E ≤ εmsg := by
  rw [not_le]
  calc εmsg = ((8 : ℕ) : ℝ≥0∞) / Fintype.card E := by
        rw [Common.Parameters.card_E, εmsg, securityBits, inv_pow_eq_div 125 128 (by norm_num)]
        norm_num
    _ < ((9 : ℕ) : ℝ≥0∞) / Fintype.card E :=
        ENNReal.div_lt_div_right (by simp) (by simp) (by norm_num)

end LeanVMTests.Protocol.EndToEnd.Sound.Theorem

end
