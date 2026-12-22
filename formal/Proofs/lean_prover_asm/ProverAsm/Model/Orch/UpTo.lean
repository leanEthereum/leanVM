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

/-- A sumcheck returns one challenge per round. -/
theorem vreturns_sumcheck {count : Nat} :
    ∀ {modes : List (Option E)} {claim : E} {r : List E × E},
      VReturns (sumcheck claim count modes) r → r.1.length = modes.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, h => by
    unfold sumcheck at h
    obtain ⟨_, -, h⟩ := Script.vreturns_bind' h
    obtain ⟨_, -, h⟩ := Script.vreturns_bind' h
    obtain ⟨⟨p, f⟩, hp, h⟩ := Script.vreturns_bind' h
    cases h
    simp [vreturns_sumcheck hp]

/-- **The verifier's reduction returns a point on `q_keccak`'s variables and `64` slices.** -/
theorem vreturns_verifyKeccak_slices {logSteps : Nat} {inst : List E} {output inputs : List E × E}
    {r : List E × List E} (h : VReturns (verifyKeccak logSteps inst output inputs) r) :
    r.1.length = logSteps + qkeccakSlotBits ∧ r.2.length = 64 := by
  unfold verifyKeccak at h
  obtain ⟨_, -, h⟩ := Script.vreturns_bind' h
  obtain ⟨_, -, h⟩ := Script.vreturns_bind' h
  obtain ⟨_, -, h⟩ := Script.vreturns_bind' h
  obtain ⟨_, -, h⟩ := Script.vreturns_bind' h
  obtain ⟨⟨point, value⟩, hp, h⟩ := Script.vreturns_bind' h
  obtain ⟨slices, hs, h⟩ := Script.vreturns_bind' h
  obtain ⟨_, -, h⟩ := Script.vreturns_bind' h
  cases h
  refine ⟨?_, Script.vreturns_readScalars hs⟩
  rw [vreturns_sumcheck hp, List.length_replicate]

/-- **The stages' contracts, up to the verifier's failure**, for `prove_execution` on the program
`program` with the witness `w`, against the specification's witness `W` at the rate `ρ`; `busRel`
relates the verifier's bus result to the Rust's `leaf::BusProof` (the Rust's forms list a product
per occurrence where the verifier merges terms, so the proof is no function of the result). Each
stage makes its phase's honest moves (`…Moves`) and follows the verifier's phase until it fails
(`…Follows`); the claims' shapes are facts of what the verifier's phases return. -/
structure Stages (C : Callees T) (logBytecode : Nat) (program : T.Program) (w : Witness T)
    (W : LeanVM.Prover.Witness) (ρ : Nat) (busRel : BusResult → BusProof → Prop) : Prop where
  logMem : w.logMem = W.layout.logMemory
  rows : w.layout.rows = W.rows
  placements : PlacementsAgree w.layout W.layout
  mu : w.layout.shape.mu = W.layout.stackLog
  whirCommit : C.whirCommit w.q W.layout.stackLog ρ = stackWordFast W.layout.stackLog ρ W.stack
  oodSample : C.oodSample w.q W.layout.stackLog =
    (oodFast W.layout.stackLog W.stack).map fun ood ↦ ⟨0, ood.1, ood.2⟩
  busMoves : (C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
      (busWiring logBytecode w.layout).1 tableSpans).map (fun _ ↦ ()) = busFast W.layout W.cols
  busFollows : FollowsUpTo busRel (verifyBusBalance W.layout)
    (C.proveBalance w.layout.push w.layout.pull w.layout.count (C.columns w) program
      (busWiring logBytecode w.layout).1 tableSpans)
  busClaims : ∀ a b, busRel a b → b.claims = a.claims.map ColumnClaim.ofSpec ∧ b.point = a.point
  busShape : ∀ a, VReturns (verifyBusBalance W.layout) a → ∀ c ∈ a.claims,
    c.column < globalColumnCount ∧ c.point.length = (W.layout.placement c.column).variableCount
  tableMoves : ∀ a b, VReturns (verifyBusBalance W.layout) a → busRel a b → ∀ xi,
    (C.tableSumcheck (tableInputs w.layout.taus b (C.columns w) tableSpans xi) b.point).map
      (fun _ ↦ ()) = tableFastAfter W.cols W.layout.tableLogHeights a xi
  tableFollows : ∀ a b, VReturns (verifyBusBalance W.layout) a → busRel a b → ∀ xi,
    FollowsUpTo (fun ev tc ↦ tc = claimsOf ev) (tableVerifier W.layout a xi)
      (C.tableSumcheck (tableInputs w.layout.taus b (C.columns w) tableSpans xi) b.point)
  tableShape : ∀ a, VReturns (verifyBusBalance W.layout) a → ∀ xi ev,
    VReturns (tableVerifier W.layout a xi) ev → TableShape W.layout ev
  keccakMoves : ∀ a, VReturns (verifyBusBalance W.layout) a → ∀ xi ev,
    VReturns (tableVerifier W.layout a xi) ev → ∀ zs,
      (w.keccakReduction.prove C (qKeccakOf w) (outputClaimOf C zs (claimsOf ev))).map
        (fun _ ↦ ()) = keccakHonest W.layout W.cols ev zs
  keccakFollows : ∀ a, VReturns (verifyBusBalance W.layout) a → ∀ xi ev,
    VReturns (tableVerifier W.layout a xi) ev → ∀ zs,
      FollowsUpTo (fun k o ↦ o = openingOf k) (keccakVerifier W.layout ev zs)
        (w.keccakReduction.prove C (qKeccakOf w) (outputClaimOf C zs (claimsOf ev)))
  openBatch : ∀ points descs, List.Forall₂ (StackRel W.layout W.layout.stackLog) points descs →
    ∀ point slices, point.length = (W.layout.placement qkeccak).variableCount →
      slices.length = 64 → C.openBatch W.layout.stackLog ρ w.q points
        ⟨(W.layout.placement qkeccak).index, [⟨point, some slices⟩]⟩ =
      (ringFast point slices).bind fun r ↦
        openingFast W.layout.stackLog ρ W.stack (r.claim W.layout :: descs)

/-- **`prove_execution`'s transcript agrees with the honest script until the verifier fails**:
along `verifyExecution` of a bytecode whose layout at the witness's sizes is the witness's, at a
rate in `1..=4`, with every stage making its phase's moves until the phase fails (`Stages`). -/
theorem proveScript_agree_honestScript (C : Callees T) {logBytecode : Nat} {program : T.Program}
    {w : Witness T} {W : LeanVM.Prover.Witness} {ρ : Nat} {publicInput : Digest256}
    {busRel : BusResult → BusProof → Prop} (h : Stages C logBytecode program w W ρ busRel)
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
  refine (h.busFollows.sim_alongside _).returns.bind_agree fun b bp b'' hb ↦ ?_
  obtain ⟨⟨hrel, hb''⟩, hb⟩ := hb
  subst b''
  -- `ξ` and the table sumcheck
  rw [show Script.alongside (tablePhase W.layout b) (tableFast W.cols W.layout.tableLogHeights b) =
    _ from alongside_tablePhase W.layout W.cols b, Script.bind_assoc]
  refine Agree.sample fun xi ↦ ?_
  simp only [Script.ret_bind, Script.vret_bind]
  unfold tableRest
  rw [← h.tableMoves b bp hb hrel xi]
  refine ((h.tableFollows b bp hb hrel xi).sim_alongside _).returns.bind_agree fun ev ev' ev'' hev ↦ ?_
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
  refine ((h.keccakFollows b hb xi ev hev zs).sim_alongside _).returns.bind_agree
    fun k k' k'' hk ↦ ?_
  obtain ⟨⟨hk', hk''⟩, hkr⟩ := hk
  subst k' k''
  -- the stacked opening
  rw [tail_eq C h.placements hL k
    (fun p d hpd ↦ h.openBatch p d hpd k.1 k.2
      (by rw [(vreturns_verifyKeccak_slices hkr).1, (buildLayout_framework hB).2.2])
      (vreturns_verifyKeccak_slices hkr).2) ood hood b bp
    (h.busClaims b bp hrel).1 (h.busShape b hb) ev hshape r]
  exact Agree.refl _ _

/-- **The specification's prover runs `prove_execution`'s transcript**, from the stages' contracts
up to the verifier's failure: on an execution with a witness, at a rate in `1..=4`,
`LeanVM.Prover.prove` over any permutation is the run of `proveScript` from the seed. -/
theorem specProve_eq_runScript_upTo (C : Callees T) {m : Type → Type} [Monad m]
    (F : KeccakState → m KeccakState) {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness} {ρ : Nat}
    (hW : witness? prog input t = some W) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {logBytecode : Nat}
    {program : T.Program} {w : Witness T} {busRel : BusResult → BusProof → Prop}
    (h : Stages C logBytecode program w W ρ busRel) :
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
