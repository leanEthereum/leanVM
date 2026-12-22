module

public import ProverAsm.Model.Orch.Prefix
public import ProverAsm.Model.Orch.End

/-!
# The orchestration's transcript agrees with the honest script until the verifier fails

`proveScript_agree_honestScript`: `prove_execution`'s transcript (`proveScript`) and the honest
script (`honestScript`) make the same moves along `verifyExecution` until the verifier returns or
fails (`Script.Agree`), so they give the same proof (`runFrom_congr`); `specProve_eq_runScript_upTo`
states the end theorem so. Unlike `proveScript_eq_honestScript`, this asks of no stage that the
verifier accept it: a stage's contract (`Stages`) is

* its moves: the Rust stage, its result forgotten, is the statement's honest prover of the phase
  (a prover-side equation);
* that it follows the verifier's phase until the phase fails, ending in the Rust value of the
  phase's result (`Script.FollowsUpTo`).

The verifier's first steps (the announced sizes, the commitment, the out-of-domain sample) are
`ProverAsm.Model.Orch.Prefix`'s, the stacked opening `tail_eq`.
-/

namespace ProverAsm.Model.Orch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open LeanVM.Prover.Script (Sim Agree FollowsUpTo VReturns)

@[expose] public section

variable {T : Types}

/-- The verifier's table sumcheck at the bus's result `bus` and `ξ` (`tablePhase` after `ξ`). -/
def tableVerifier (layout : LeanVM.Protocol.Verifier.Layout) (bus : BusResult) (xi : E) :
    VerifierProgram (List (List E × List E)) :=
  tableSumcheck layout.tableLogHeights bus.forms (powers xi nTrees) bus.point
    (dot (powers xi nTrees) bus.totals)

/-- The verifier's Keccak reduction at the table sumcheck's evaluations and the word challenges
`zs` (`keccakPhase` after its challenges). -/
def keccakVerifier (layout : LeanVM.Protocol.Verifier.Layout) (ev : List (List E × List E))
    (zs : List E) : VerifierProgram (List E × List E) :=
  verifyKeccak (layout.tableLogHeights.getD opKeccak 0) (ev.getD opKeccak ([], [])).1
    (keccakClaimsAt ev zs).1 (keccakClaimsAt ev zs).2

/-- The Keccak reduction's honest prover at the same values. -/
def keccakHonest (layout : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K))
    (ev : List (List E × List E)) (zs : List E) : Script Unit :=
  KeccakGkr.keccakProve (fun n ↦ (cols.getD qkeccak #[]).getD n 0)
    (layout.tableLogHeights.getD opKeccak 0 - 4) (ev.getD opKeccak ([], [])).1
    (keccakClaimsAt ev zs).1 (keccakClaimsAt ev zs).2

theorem keccakRest_eq (layout : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K))
    (ev : List (List E × List E)) (zs : List E) :
    keccakRest layout cols ev zs =
      Script.alongside (keccakVerifier layout ev zs) (keccakHonest layout cols ev zs) := rfl

/-- `keccakPhase`: the word challenges, then the reduction. -/
theorem keccakPhase_eq (layout : LeanVM.Protocol.Verifier.Layout) (ev : List (List E × List E)) :
    keccakPhase layout ev =
      (VerifierProgram.sampleChallenges keccakWordBits).bind (keccakVerifier layout ev) := by
  unfold keccakPhase keccakVerifier keccakClaimsAt
  generalize ev.getD opKeccak ([], []) = p
  obtain ⟨point, values⟩ := p
  show ((VerifierProgram.sampleChallenges keccakWordBits).bind fun zs ↦ VerifierProgram.ret _).bind
    _ = _
  rw [Script.vbind_assoc]
  rfl

/-- **The stages' contracts, up to the verifier's failure**, for `prove_execution` on the program
`program` with the witness `w`, against the specification's witness `W` at the rate `ρ`; `busOf`
gives `leaf::BusProof` of the verifier's bus result. Each stage makes its phase's honest moves
(`…Moves`) and follows the verifier's phase until it fails (`…Follows`); the claims' shapes are
facts of what the verifier's phases return. -/
structure Stages (C : Callees T) (logBytecode : Nat) (program : T.Program) (w : Witness T)
    (W : LeanVM.Prover.Witness) (ρ : Nat) (busOf : BusResult → BusProof) : Prop where
  logMem : w.logMem = W.layout.logMemory
  rows : w.layout.rows = W.rows
  placements : w.layout.placements = W.layout.placements
  mu : w.layout.shape.mu = W.layout.stackLog
  whirCommit : C.whirCommit w.q W.layout.stackLog ρ = stackWordFast W.layout.stackLog ρ W.stack
  oodSample : C.oodSample w.q W.layout.stackLog =
    (oodFast W.layout.stackLog W.stack).map fun ood ↦ ⟨0, ood.1, ood.2⟩
  busMoves : (C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
      (busWiring logBytecode w.layout).1 tableSpans).map (fun _ ↦ ()) = busFast W.layout W.cols
  busFollows : FollowsUpTo (fun a b ↦ b = busOf a) (verifyBusBalance W.layout)
    (C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
      (busWiring logBytecode w.layout).1 tableSpans)
  busClaims : ∀ b, (busOf b).claims = b.claims.map ColumnClaim.ofSpec
  busShape : ∀ b, VReturns (verifyBusBalance W.layout) b → ∀ c ∈ b.claims,
    c.column < globalColumnCount ∧ c.point.length = (W.layout.placement c.column).variableCount
  tableMoves : ∀ b, VReturns (verifyBusBalance W.layout) b → ∀ xi,
    (C.tableSumcheck (tableInputs w.layout.taus (busOf b) (C.columns w) tableSpans xi)
        (busOf b).point).map (fun _ ↦ ()) = tableFastAfter W.cols W.layout.tableLogHeights b xi
  tableFollows : ∀ b, VReturns (verifyBusBalance W.layout) b → ∀ xi,
    FollowsUpTo (fun ev tc ↦ tc = claimsOf ev) (tableVerifier W.layout b xi)
      (C.tableSumcheck (tableInputs w.layout.taus (busOf b) (C.columns w) tableSpans xi)
        (busOf b).point)
  tableShape : ∀ b, VReturns (verifyBusBalance W.layout) b → ∀ xi ev,
    VReturns (tableVerifier W.layout b xi) ev → TableShape W.layout ev
  keccakMoves : ∀ b, VReturns (verifyBusBalance W.layout) b → ∀ xi ev,
    VReturns (tableVerifier W.layout b xi) ev → ∀ zs,
      (w.keccakReduction.prove C (qKeccakOf w) (outputClaimOf C zs (claimsOf ev))).map
        (fun _ ↦ ()) = keccakHonest W.layout W.cols ev zs
  keccakFollows : ∀ b, VReturns (verifyBusBalance W.layout) b → ∀ xi ev,
    VReturns (tableVerifier W.layout b xi) ev → ∀ zs,
      FollowsUpTo (fun k o ↦ o = openingOf k) (keccakVerifier W.layout ev zs)
        (w.keccakReduction.prove C (qKeccakOf w) (outputClaimOf C zs (claimsOf ev)))
  openBatch : ∀ points descs, List.Forall₂ (StackRel W.layout W.layout.stackLog) points descs →
    ∀ point slices, C.openBatch W.layout.stackLog ρ w.q points
        ⟨(W.layout.placement qkeccak).index, [⟨point, some slices⟩]⟩ =
      (ringFast point slices).bind fun r ↦
        openingFast W.layout.stackLog ρ W.stack (r.claim W.layout :: descs)

/-- **`prove_execution`'s transcript agrees with the honest script until the verifier fails**:
along `verifyExecution` of a bytecode whose layout at the witness's sizes is the witness's, at a
rate in `1..=4`, with every stage making its phase's moves until the phase fails (`Stages`). -/
theorem proveScript_agree_honestScript (C : Callees T) {logBytecode : Nat} {program : T.Program}
    {w : Witness T} {W : LeanVM.Prover.Witness} {ρ : Nat} {publicInput : Digest256}
    {busOf : BusResult → BusProof} (h : Stages C logBytecode program w W ρ busOf)
    (hL : LayoutFacts W.layout) {bytecode : List K}
    (hB : buildLayout bytecode W.layout.logMemory W.rows = some W.layout) (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (bytecodeValue : List K → List E → E → VerifierProgram Unit) :
    Agree (verifyExecution bytecodeValue bytecode publicInput)
      (proveScript C logBytecode program w (digestHalves publicInput) ρ)
      (honestScript W ρ publicInput) := by
  have hann : announcePublic w.logMem w.layout.rows ρ = Script.sendList (W.announce ρ) := by
    rw [announcePublic_eq, h.logMem, h.rows]; rfl
  unfold proveScript honestScript verifyExecution
  dsimp only
  rw [hann]
  -- the announced sizes
  refine (sim_announce hB hρ).bind_agree fun a _ _ ha ↦ ?_
  subst ha
  dsimp only
  -- the commitment and its out-of-domain sample
  unfold commit
  dsimp only
  rw [h.mu, h.whirCommit, h.oodSample, Script.bind_assoc]
  refine (sim_commitStack _ _ _ _).bind_agree fun _ _ _ _ ↦ ?_
  rw [Script.map_bind, Script.map_bind]
  refine (sim_readOod _ _).bind_agree fun _ ood ood' hood ↦ ?_
  obtain ⟨hood', hood⟩ := hood
  subst ood'
  -- the bus
  rw [show (busWiring logBytecode w.layout).2 = tableSpans from rfl, ← h.busMoves]
  refine (h.busFollows.sim_alongside _).returns.bind_agree fun b b' b'' hb ↦ ?_
  obtain ⟨⟨hb', hb''⟩, hb⟩ := hb
  subst b' b''
  -- `ξ` and the table sumcheck
  rw [show Script.alongside (tablePhase W.layout b) (tableFast W.cols W.layout.tableLogHeights b) =
    _ from alongside_tablePhase W.layout W.cols b, Script.bind_assoc]
  refine Agree.sample fun xi ↦ ?_
  simp only [Script.ret_bind, Script.vret_bind]
  unfold tableRest
  rw [← h.tableMoves b hb xi]
  refine ((h.tableFollows b hb xi).sim_alongside _).returns.bind_agree fun ev ev' ev'' hev ↦ ?_
  obtain ⟨⟨hev', hev''⟩, hev⟩ := hev
  subst ev' ev''
  have hshape := h.tableShape b hb xi ev hev
  -- the public input's challenge
  rw [alongside_publicInputPhase, Script.bind_assoc]
  refine Agree.sample fun r ↦ ?_
  simp only [Script.ret_bind, Script.vret_bind, Script.vpure_bind]
  -- the `KECCAK` table's claims and the Keccak reduction
  unfold keccakOutputClaim
  rw [Script.map_bind, alongside_keccakPhase, Script.bind_assoc, keccakPhase_eq,
    Script.vbind_assoc']
  refine (sim_sampleN _).bind_agree fun zs zs' zs'' hzs ↦ ?_
  obtain ⟨hzs', hzs'', -⟩ := hzs
  subst zs' zs''
  rw [keccakRest_eq, ← h.keccakMoves b hb xi ev hev zs]
  refine ((h.keccakFollows b hb xi ev hev zs).sim_alongside _).bind_agree fun k k' k'' hk ↦ ?_
  obtain ⟨hk', hk''⟩ := hk
  subst k' k''
  -- the stacked opening
  rw [tail_eq C h.placements hL h.busClaims h.openBatch ood hood b (h.busShape b hb) ev hshape
    r k]
  exact Agree.refl _ _

/-- **The specification's prover runs `prove_execution`'s transcript**, from the stages' contracts
up to the verifier's failure: on an execution with a witness, at a rate in `1..=4`,
`LeanVM.Prover.prove` over any permutation is the run of `proveScript` from the seed. -/
theorem specProve_eq_runScript_upTo (C : Callees T) {m : Type → Type} [Monad m]
    (F : KeccakState → m KeccakState) {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness} {ρ : Nat}
    (hW : witness? prog input t = some W) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {logBytecode : Nat}
    {program : T.Program} {w : Witness T} {busOf : BusResult → BusProof}
    (h : Stages C logBytecode program w W ρ busOf) :
    LeanVM.Prover.prove F prog input t ρ =
      spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun s ↦
        runScript F
          (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
          (proveScript C logBytecode program w (digestHalves (publicInputDigest input)) ρ) s := by
  simp only [LeanVM.Prover.prove, hW, hρ, and_self, ↓reduceIte]
  refine congrArg (_ >>= ·) (funext fun s ↦ ?_)
  exact (Script.runFrom_congr F (proveScript_agree_honestScript C h (layoutFacts_of_witness hW)
    (witness_buildLayout hW) hρ _) _ _).symm

end

end ProverAsm.Model.Orch
