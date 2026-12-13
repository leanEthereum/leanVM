/-
  Zkvm.EndToEnd.Sound.Moves

  The prover moves leanVM's verifier program allows: the instances of the structural predicate
  `Moves` (`Pcs.Verifier.Moves`) on every phase of leanVM's verifier program.
-/

module

public import Pcs.Verifier.Moves
import Zkvm.Verifier.Phases
public import Zkvm.Verifier.KeccakPack
public import Zkvm.Verifier.BusEv
public import Iop.RoundByRound.Prog
import Iop.ToMathlib.List
import Zkvm.Facts.Layout
public import Snark.Piop.Field
public import Theory.Snark.Compiler.Iop
public import Theory.Pcs.Scheme

/-!
# The prover moves of the leanVM verifier

`Moves g c Q G p` (`Pcs.Verifier.Moves`, with its rules and its instances on the sumcheck, ring switching and the stacked WHIR opening) says which prover moves a program allows: every proof of work's bits in `g`, each followed by a challenge, commitments and openings only if `c`, every return satisfying `Q`.

The instances follow `leanVmVerifierProgram` (`Spec/Zkvm/Verifier/Lib.lean`)
phase by phase. Every grind is followed by a challenge: the sumcheck rounds' grinds by the round's
challenge, the bus's by the slot weights, a GKR step's by its combiner and its `y`, the table
phase's by `ξ`, the Keccak reduction's by its segment, `s` and `β`, ring switching's by its map,
WHIR's fold grinds by `(α, β)`, its query grinds by the first query sample (every
deployed level queries, `ladder_queries_pos`; a non-final level's `λ` follows its positions), a
later level's OOD grind by its point (a non-final level leaves it a variable,
`ladder_oodVarsPos`), and the commitment's OOD grind by its point, which has at least `minLogStack` coordinates (`readAnnouncedSizes`
checks it). Every grind has at most `64` bits (`grindingBits_le_sixtyFour`): the theorem
`grindBits_le_of_reachable` is the cap at which the random-oracle theorem discounts a group.

The instances hold at every bound `B ≥ grindCap` (`moves_*_le`), the bus's grind bounded at the layout
(`BusGrindLE`); the `G64` forms are those at `B = 64`. On a program's own bytecode the bus's grind
has at most `27` bits, and so has every grind (`Complete.moves_leanVm_twentySeven`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open Common

open LeanVM.Parameters Pcs.Parameters LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
  Pcs.Verifier Iop.VerifierProgram Common.Parameters
open Pcs.Whir.Sound (G64 Moves grindCap grindingBits_le_of grindingBits_le_sixtyFour ladder_oodVarsPos ladder_queries_pos le_two_pow_of_le moves_commitStack_le moves_readOod_le moves_ringSwitch_le moves_sumcheckRoundPoly_le moves_sumcheck_le moves_verifyStackedOpening_le moves_ringSwitch Moves.liftTrue)

@[expose] public section

variable {α β : Type}

/-! ## The bus's grind -/

/-- The bus's grind has at most `B` bits at `layout`, once its depth is checked. -/
def BusGrindLE (B : ℕ) (layout : Layout) : Prop :=
  (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth < 64 →
    busGrindingBits (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth ≤ B

theorem busGrindLE_sixtyFour (layout : Layout) : BusGrindLE 64 layout := fun _ ↦
  grindingBits_le_sixtyFour (Nat.pow_le_pow_right (by norm_num) (by omega))

section Phases

/- The phases' programs are large closed terms; `Moves` is kept folded so that elaborating a
rule's conclusion does not unfold the program it is about. -/
attribute [local irreducible] Moves

/-!
## Every grind at most `B` bits, `grindCap ≤ B`

Every grind but the bus's has at most `grindCap` bits; the bus's is bounded at the layout
(`BusGrindLE`). The forms at `G64` below are the instances at `B = 64`.
-/

variable {B : ℕ}

/-! ### Sumcheck and the bus -/

theorem moves_gkrStep_le (hB : grindCap ≤ B) {step : ℕ} (h1 : 1 ≤ step) (h2 : step ≤ 2) (last : Bool)
    (s : GkrState) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (gkrStep step last s) := by
  have hpow : 2 ^ step + 1 ≤ 2 ^ (B + 3) := by
    have : 2 ^ step ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) h2
    exact le_two_pow_of_le hB (by omega)
  refine Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
    (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      Moves.seq' (moves_sumcheck_le hpow _ _) fun r _ ↦ ?_)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
  obtain ⟨x, claim⟩ := r
  refine Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦
    Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB ?_))
        (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.pure trivial)
        fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by omega) _
  split <;> omega

theorem moves_gkrLayers_le (hB : grindCap ≤ B) : ∀ (n : ℕ) (s : GkrState),
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (gkrLayers n s)
  | 0, _ => Moves.pure trivial
  | 1, s => Moves.seq' (moves_gkrStep_le hB le_rfl (by norm_num) true s) fun t _ ↦
      moves_gkrLayers_le hB 0 t
  | n + 2, s => by
    simp only [gkrLayers]
    split
    · exact Moves.seq' (moves_gkrStep_le hB le_rfl (by norm_num) false s) fun t _ ↦
        moves_gkrLayers_le hB (n + 1) t
    · exact Moves.seq' (moves_gkrStep_le hB (by norm_num) le_rfl (n = 0) s) fun t _ ↦
        moves_gkrLayers_le hB n t

theorem moves_verifyGkrGrandProducts_le (hB : grindCap ≤ B) (depth : ℕ) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (verifyGkrGrandProducts depth) :=
  Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' (moves_gkrLayers_le hB depth _) fun _ _ ↦ Moves.pure trivial

theorem moves_bytecodeShare_le (hB : grindCap ≤ B) (weights bytecodeLow : List E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (bytecodeShare weights bytecodeLow) := by
  refine Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num)) _ _) fun r _ ↦ ?_
  obtain ⟨slotPoint, claim⟩ := r
  exact Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial

/-- **The bus**, at a layout whose bus grind has at most `B` bits. -/
theorem moves_verifyBusBalance_le (hB : grindCap ≤ B) (layout : Layout) (hl : BusGrindLE B layout) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (verifyBusBalance layout) := by
  refine Moves.seq' (Moves.require _) fun _ hd ↦
    Moves.seq (Moves.grindP fun _ ↦ hl hd)
      (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_verifyGkrGrandProducts_le hB _) fun r _ ↦ ?_)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by simp [busBits]) _
  obtain ⟨countRoot, point, treeValues⟩ := r
  refine Moves.seq' (Moves.require _) fun _ _ ↦ Moves.seq' (Moves.readN 2) fun _ _ ↦
    Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
      Moves.seq' (moves_bytecodeShare_le hB _ _) fun _ _ ↦ Moves.pure trivial

/-! ### The sizes, the table sumcheck and the public input -/

/-- **The announced sizes**: reads; the stack has between `minLogStack` and `maxLogStack`
variables, and the layout is the one `buildLayout` gives at the sizes read. -/
theorem moves_readSizes_le {g : ℕ → Prop} (bytecode : List K) :
    Moves g False (fun a ↦ Whir.minLogStack ≤ a.1.stackLog ∧ a.1.stackLog ≤ Whir.maxLogStack ∧
      ∃ logMemory tableRows, buildLayout bytecode logMemory tableRows = some a.1) (fun _ ↦ False)
      (readAnnouncedSizes bytecode) := by
  rw [readAnnouncedSizes_eq]
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ (Moves.liftOption _).mono (fun _ h ↦ h) id
    (fun _ hx ↦ ⟨(sizesOf_spec hx).stack_ge, (sizesOf_spec hx).stack_le, _, _, (sizesOf_spec hx).layout⟩)
    (fun _ h ↦ h)

theorem moves_tableTerms_le (constraintPowers formPowers point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E),
      Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False)
        (tableTerms constraintPowers formPowers point rows cursor final)
  | [], _, _ => Moves.pure trivial
  | (table, height, forms, weight) :: rest, cursor, final =>
    Moves.seq' (Moves.readN _) fun _ _ ↦
      Moves.seq' (moves_tableTerms_le constraintPowers formPowers point rest _ _) fun r _ ↦ by
        obtain ⟨final, rows⟩ := r
        exact Moves.pure trivial

theorem moves_tableSumcheck_le (hB : grindCap ≤ B) (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False)
      (tableSumcheck heights busForms constraintPowers formPowers equalityPoint target) := by
  refine Moves.seq' (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num)) _ _) fun r _ ↦ ?_
  obtain ⟨challenges, claim⟩ := r
  refine Moves.seq' (moves_tableTerms_le _ _ _ _ _ _) fun r _ ↦ ?_
  obtain ⟨final, evaluations⟩ := r
  exact Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial

theorem moves_tablePhase_le (hB : grindCap ≤ B) (layout : Layout) (bus : BusResult) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (tablePhase layout bus) :=
  Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
    (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ moves_tableSumcheck_le hB _ _ _ _ _ _)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_publicInputPhase_le (layout : Layout) (publicInput : Digest256) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (publicInputPhase layout publicInput) := by
  rw [publicInputPhase_eq]
  exact Moves.seq' Moves.sampleE fun _ _ ↦ Moves.liftAny _

/-! ### The Keccak reduction and ring switching -/

theorem moves_keccakPackRounds_le (hB : grindCap ≤ B) : ∀ (rs : List E) (value : E),
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (keccakPackRounds rs value)
  | [], _ => Moves.pure trivial
  | r :: rs, value =>
    Moves.seq (moves_sumcheckRoundPoly_le (le_two_pow_of_le hB (by norm_num)) _ _)
      (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_keccakPackRounds_le hB rs _) fun r _ ↦ by
          obtain ⟨value, point⟩ := r
          exact Moves.pure trivial)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_verifyKeccakLayer_le (hB : grindCap ≤ B) (logSteps step : ℕ) (claim : KeccakClaim) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (verifyKeccakLayer logSteps step claim) := by
  rw [verifyKeccakLayer_packed]
  refine Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
      (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_keccakPackRounds_le hB _ _) fun r _ ↦ ?_)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
  obtain ⟨value, point⟩ := r
  refine Moves.seq' (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num)) _ _) fun r _ ↦ ?_
  obtain ⟨localPoint, value⟩ := r
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
      (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ Moves.pure trivial)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_keccakLayers_le (hB : grindCap ≤ B) (logSteps : ℕ) :
    ∀ (steps : List ℕ) (claim : KeccakClaim),
      Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (keccakLayers logSteps steps claim)
  | [], _ => Moves.pure trivial
  | step :: steps, claim =>
    Moves.seq' (moves_verifyKeccakLayer_le hB logSteps step claim) fun c _ ↦
      moves_keccakLayers_le hB logSteps steps c

theorem moves_verifyKeccak_le (hB : grindCap ≤ B) (logSteps : ℕ) (inst : List E)
    (output inputs : List E × E) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (verifyKeccak logSteps inst output inputs) := by
  refine Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
    (fun _ _ ↦ ?_) fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by decide) _
  refine Moves.seq' (Moves.sampleN _) fun segment _ ↦ Moves.seq' Moves.readE fun committed _ ↦ ?_
  refine Moves.seq' (moves_keccakLayers_le hB _ _ _) fun claim _ ↦ ?_
  refine Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of (le_two_pow_of_le hB (by decide)))
    (fun _ _ ↦ Moves.seq' Moves.sampleE fun gamma _ ↦ ?_)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
  refine Moves.seq' (moves_sumcheck_le (le_two_pow_of_le hB (by norm_num)) _ _) fun r _ ↦ ?_
  obtain ⟨point, value⟩ := r
  exact Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.pure trivial

/-- **The batch of the `KECCAK` table's claims**: its samples. -/
theorem moves_keccakClaims {g : ℕ → Prop} (out input : List E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (keccakClaims out input) := by
  unfold keccakClaims
  exact Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.pure trivial

theorem moves_keccakPhase_le (hB : grindCap ≤ B) (layout : Layout)
    (evaluations : List (List E × List E)) :
    Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (keccakPhase layout evaluations) := by
  unfold keccakPhase
  split
  refine Moves.seq' (moves_keccakClaims _ _) fun r _ ↦ ?_
  obtain ⟨output, inputs⟩ := r
  exact moves_verifyKeccak_le hB _ _ _ _

/-! ### The WHIR opening -/

/-! ### The whole program -/

/-- **`verify_execution`**, for a check of the fixed polynomial's value that makes no prover
move, where every layout the sizes can build has its bus grind at most `B` bits. -/
theorem moves_verifyExecution_le (hB : grindCap ≤ B)
    {bytecodeValue : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves (· ≤ B) False (fun _ ↦ True) (fun _ ↦ False) (bytecodeValue w p v))
    (bytecode : List K) (publicInput : Digest256)
    (hl : ∀ logMemory tableRows layout, buildLayout bytecode logMemory tableRows = some layout →
      layout.stackLog ≤ Whir.maxLogStack → BusGrindLE B layout) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyExecution bytecodeValue bytecode publicInput) := by
  refine Moves.seq' (Moves.liftTrue (moves_readSizes_le bytecode)) fun p hp ↦ ?_
  obtain ⟨layout, logInverseRate⟩ := p
  obtain ⟨hmin, hmax, logMemory, tableRows, hbuild⟩ := hp
  have h0 : layout.stackLog ≠ 0 := by
    have : Whir.minLogStack ≤ layout.stackLog := hmin
    simp only [Whir.minLogStack] at this
    omega
  refine Moves.seq' (moves_commitStack_le _ _ _) fun _ _ ↦
    Moves.seq' (Moves.liftTrue (moves_readOod_le hB h0)) fun _ _ ↦
      Moves.seq' (Moves.liftTrue (moves_verifyBusBalance_le hB layout
        (hl _ _ _ hbuild hmax))) fun bus _ ↦
        Moves.seq' (Moves.liftTrue (moves_tablePhase_le hB layout bus)) fun _ _ ↦
          Moves.seq' (Moves.liftTrue (moves_publicInputPhase_le layout publicInput)) fun _ _ ↦
            Moves.seq' (Moves.liftTrue (moves_keccakPhase_le hB _ _)) fun r _ ↦ ?_
  obtain ⟨point, slices⟩ := r
  refine Moves.seq' (Moves.liftTrue (moves_ringSwitch_le hB point slices)) fun r _ ↦ ?_
  obtain ⟨target, weight⟩ := r
  exact Moves.seq' (moves_verifyStackedOpening_le hB _ _ _) fun _ _ ↦ Moves.liftTrue (hb _ _ _)

theorem moves_computedBytecodeValue_le {g : ℕ → Prop} (w : List K) (p : List E) (v : E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (computedBytecodeValue w p v) :=
  (Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h)

/-- **The leanVM verifier program's moves**, every grind at most `B` bits where every layout the
sizes can build has its bus grind at most `B` bits. -/
theorem moves_leanVmProgram_le (hB : grindCap ≤ B) (bytecode : List K) (publicInput : Digest256)
    (hl : ∀ logMemory tableRows layout, buildLayout bytecode logMemory tableRows = some layout →
      layout.stackLog ≤ Whir.maxLogStack → BusGrindLE B layout) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (leanVmVerifierProgram bytecode publicInput) :=
  Moves.seq' (moves_verifyExecution_le hB moves_computedBytecodeValue_le bytecode publicInput hl)
    fun _ _ ↦ Moves.pure trivial

/-! ## At `64` bits -/

/-- **The bus.** -/
theorem moves_verifyBusBalance (layout : Layout) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (verifyBusBalance layout) :=
  moves_verifyBusBalance_le (by decide) layout (busGrindLE_sixtyFour layout)

/-- **The bus with its bytecode check**, for a check that makes no prover move. -/
theorem moves_verifyBusBalanceEv {ev : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v)) (layout : Layout) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (verifyBusBalanceEv ev layout) :=
  Moves.seq' (moves_verifyBusBalance layout) fun _ _ ↦ Moves.seq' (hb _ _ _) fun _ _ ↦ Moves.pure trivial

/-- **The announced sizes**: reads; the stack has at least `minLogStack` variables. -/
theorem moves_readSizes (bytecode : List K) :
    Moves G64 False (fun a ↦ Whir.minLogStack ≤ a.1.stackLog) (fun _ ↦ False)
      (readAnnouncedSizes bytecode) :=
  (moves_readSizes_le bytecode).mono (fun _ h ↦ h) id (fun _ h ↦ h.1) (fun _ h ↦ h)

/-- **The table phase**: its grind followed by `ξ`. -/
theorem moves_tablePhase (layout : Layout) (bus : BusResult) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (tablePhase layout bus) :=
  moves_tablePhase_le (by decide) layout bus

theorem moves_publicInputPhase (layout : Layout) (publicInput : Digest256) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (publicInputPhase layout publicInput) :=
  moves_publicInputPhase_le layout publicInput

/-- **The Keccak reduction**: its first grind followed by the segment. -/
theorem moves_verifyKeccak (logSteps : ℕ) (inst : List E) (output inputs : List E × E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (verifyKeccak logSteps inst output inputs) :=
  moves_verifyKeccak_le (by decide) logSteps inst output inputs

theorem moves_keccakPhase (layout : Layout) (evaluations : List (List E × List E)) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (keccakPhase layout evaluations) :=
  moves_keccakPhase_le (by decide) layout evaluations

/-- **`verify_execution`**, for a check of the fixed polynomial's value that makes no prover
move. -/
theorem moves_verifyExecution {bytecodeValue : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (bytecodeValue w p v))
    (bytecode : List K) (publicInput : Digest256) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False)
      (verifyExecution bytecodeValue bytecode publicInput) :=
  moves_verifyExecution_le (by decide) hb bytecode publicInput
    fun _ _ layout _ _ ↦ busGrindLE_sixtyFour layout

theorem moves_computedBytecodeValue (w : List K) (p : List E) (v : E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (computedBytecodeValue w p v) :=
  moves_computedBytecodeValue_le w p v

end Phases

/-- **The leanVM verifier program's moves.** -/
theorem moves_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False) (leanVmVerifierProgram bytecode publicInput) :=
  Moves.seq' (moves_verifyExecution moves_computedBytecodeValue bytecode publicInput) fun _ _ ↦
    Moves.pure trivial

/-! ## The rows of the commitments -/

-- `Rows` and `Moves` are kept folded: unfolding them on the program would run the phases.
open Pcs.Whir.Sound in
attribute [local irreducible] Rows Moves in
/-- **`verify_execution`'s commitments carry rows that fit**, for a check of the fixed
polynomial's value that makes no prover move. -/
theorem rows_verifyExecution {bytecodeValue : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (bytecodeValue w p v))
    (bytecode : List K) (publicInput : Digest256) :
    Rows (fun _ ↦ True) (verifyExecution bytecodeValue bytecode publicInput) := by
  refine Rows.bind (Moves.rows (moves_readSizes_le bytecode)) fun p hp ↦ ?_
  obtain ⟨layout, logInverseRate⟩ := p
  obtain ⟨hmin, -, logMemory, tableRows, hbuild⟩ := hp
  have h0 : layout.stackLog ≠ 0 := by
    have : Whir.minLogStack ≤ layout.stackLog := hmin
    simp only [Whir.minLogStack] at this
    omega
  refine Rows.bind (rows_commitStack _ _ (buildLayout_stackLanes_le hbuild)) fun _ _ ↦
    Rows.bind (Moves.rows (moves_readOod_le (B := 64) (by decide) h0)) fun _ _ ↦
      Rows.bind (Moves.rows (moves_verifyBusBalance layout)) fun bus _ ↦
        Rows.bind (Moves.rows (moves_tablePhase layout bus)) fun _ _ ↦
          Rows.bind (Moves.rows (moves_publicInputPhase layout publicInput)) fun _ _ ↦
            Rows.bind (Moves.rows (moves_keccakPhase _ _)) fun r _ ↦ ?_
  obtain ⟨point, slices⟩ := r
  refine Rows.bind (Moves.rows (moves_ringSwitch point slices)) fun r _ ↦ ?_
  obtain ⟨target, weight⟩ := r
  exact Rows.bind (rows_verifyStackedOpening _ _ _) fun _ _ ↦ Moves.rows (hb _ _ _)

open Pcs.Whir.Sound in
/-- The leanVM verifier program's commitments carry rows that fit. -/
theorem rows_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    Rows (fun _ ↦ True) (leanVmVerifierProgram bytecode publicInput) :=
  Rows.bind (rows_verifyExecution moves_computedBytecodeValue bytecode publicInput) fun _ _ ↦
    (trivial : Rows (fun _ ↦ True) (VerifierProgram.ret true))

/-- **A challenge follows every proof of work of the leanVM verifier.** -/
theorem grindThenSample_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    GrindThenSample (leanVmVerifierProgram bytecode publicInput) :=
  (moves_leanVmProgram bytecode publicInput).grindThenSample

/-- **Every reachable history of the leanVM verifier ends with a proof of work of at most 64
bits.** -/
theorem grindBits_le_of_reachable (bytecode : List K) (publicInput : Digest256) {h : List Ev}
    (hh : (leanVmVerifierProgram bytecode publicInput).Reachable h) : grindBits h ≤ 64 :=
  (moves_leanVmProgram bytecode publicInput).grindBits_le hh

end
end LeanVM.Protocol.EndToEnd.Sound
