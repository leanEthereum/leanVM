module

public import LeanDa.PositionBinding
public import LeanDa.StraightBound
public import LeanDa.WithHash

@[expose] public section

/-!
# LeanDA's end theorems: completeness, position binding, the membership test's soundness

The end statements of `Statement/LeanDa.lean` name no argument system.

* **Completeness** (`leanDa_complete`), for every function `π` on the Keccak state: an honest
  opening verifies (`verifyCell_openCell`, for any hash), and a matrix of codewords commits to its
  root and passes the membership test on every challenge (`membershipCheckOpt_of_mem_code`).
* **Position binding** (`leanDa_positionBinding_rpm`): the game is the game with the hash oracle
  (`posBindingGameH`, `LeanDa.SimWorld`), each hash call unfolded into its permutation calls
  (`positionBindingGame_eq_expand`, EthLib's `Hash.Keccak.keccakToPerm`), so the bound is
  `leanDa_positionBinding_rpmH`'s (`LeanDa.PositionBinding`): a win is a collision of `H`.
* **The membership test's soundness** (`leanDa_membershipSound_rpm`). The adversary, its root and
  matrix, is a code-binding adversary that opens no cell (`memAdv`), its proof the matrix, for the
  oracle-free argument that accepts everything (`acceptAll`) and the extractor that returns the
  proof (`proofMatrix`). For them the straight-line verdict (`tailH`, `LeanDa.Straight`) is the
  game's event: the matrix commits to the root, passes the membership check at the selected
  challenge, and is not a matrix of codewords (`tailH_noOpening`). The game is EthLib's three-part
  game (`relabel_memGameH`, `Sponge.duplexGame`), moved to the random oracles by EthLib's transfer
  (`Hash.Keccak.keccak256_prEvent_duplexGame_le`); the relation's nonce search is the selection
  over the root's draws (`run'_memPost_eq`, by `run'_drawsL_select`), and EthLib's seeded-duplex
  bound (`Sponge.SeededDuplex.prEvent_challenges_le`) gives the simulated world
  (`membershipGame_le_G`), where the verdict is a bad cache (`prT_idealT_tailH_le`,
  `LeanDa.StraightBound`). Only the adversary's calls are charged: the relation's check, whose
  nonce search makes `2^64 + 2` calls on its worst path, enters the transfer's squared term alone.

This module is part of the instantiation of Benedikt Wagner's framework for erasure code
commitments (`PqDas`, ported from https://github.com/b-wagn/fv-pq-da) with LeanDA: position
binding is his vector commitment's, and the membership test's soundness his committed soundness,
by the straight-line argument built on his framework and games.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec PqDas
open EthLib.Cryptography.Sponge EthLib.Cryptography.Indifferentiability
open EthLib.Cryptography.LazyPermutation
open EthLib.Cryptography.Hash.Keccak (State Lanes4 keccak256Cost IsDuplexCall256 keccakToPerm
  keccakDuplexToPerm duplexSimulator256 duplexSimInit256 lanes4BytesEquiv)
open LeanVM.Protocol.Compile (seedInput)
open Common
open scoped ENNReal

namespace LeanDa

/-! ## Completeness -/

/-- **LeanDA is complete, for every function `π`** (`LeanDaComplete`): the honest opening verifies
for any hash, and a matrix of codewords satisfies the relation at its commitment, whatever the
root's challenge. -/
theorem leanDa_complete : LeanDaComplete := by
  intro r π hr
  refine ⟨fun cells position ↦ ?_, fun message ↦ ?_⟩
  · rw [verifyCellM_eq_withHash, commitCells_eq_withHash, openCell_eq_withHash]
    exact (congrArg Id.run (verifyCellM_id (hashOver π) r _ _ _ _)).trans
      (verifyCell_openCell (hashOver π) hr cells position)
  · have hcode : encodeMatrix message ∈ (leanDaErasureCode r).code := ⟨message, rfl⟩
    have hcomm : commitCellsMWithHash (m := Id) (keccakDigestBytes (fun x ↦ pure (π x)))
        (encodeMatrix message) = pure (commitCellsWithHash (hashOver π) (encodeMatrix message)) :=
      commitCellsM_eval (fun x ↦ x) (fun _ ↦ rfl) (fun _ _ ↦ rfl) _ _ (fun _ ↦ rfl) _
    rw [relationM_eq_withHash, commitCells_eq_withHash]
    unfold relationMWithHash
    rw [hcomm]
    simp only [Id.run_bind, Id.run_pure, decide_true, Bool.true_and]
    exact membershipCheckOpt_of_mem_code hcode _

/-! ## The oracle programs, unfolded

The statement's games query coins, `π` and `π⁻¹` and hash with Keccak-256 over `π`
(`keccakDigestBytes queryPermutation`); the proofs hold them with a Keccak-256 oracle
(`LeanDa.SimWorld`), each hash call unfolded into its permutation calls (EthLib's
`Hash.Keccak.keccakToPerm`), with the same distribution
(`Hash.Keccak.simulateQ_realImpl_keccak256Over_evalDistEq_lazy`) and the same number of
permutation calls (`Hash.Keccak.isQueryBoundP_keccakToPerm_iff`). -/

/-- The unfolding of the hash calls (`Hash.Keccak.keccakToPerm`) at LeanDA's digest type. -/
abbrev expandK : QueryImpl (GameSpec State ByteArray (Vector UInt8 32))
    (OracleComp RandomPermutationOracles) :=
  keccakToPerm

/-- The adversary's oracles among the hash-oracle model's: coins, `π` and `π⁻¹`. -/
abbrev liftK : QueryImpl RandomPermutationOracles
    (OracleComp (GameSpec State ByteArray (Vector UInt8 32))) :=
  fun t ↦ liftM ((GameSpec State ByteArray (Vector UInt8 32)).query (.inl t))

theorem expand_hK (a : List UInt8) :
    simulateQ expandK (hK a) = keccakDigestBytes queryPermutation a := by
  simp only [hK, keccakDigestBytes, simulateQ_spec_query, gameToPerm]
  rfl

theorem expand_pK (x : State) : simulateQ expandK (pK x) = queryPermutation x := by
  simp [pK, gameToPerm]
  rfl

theorem expand_verifyCellM (r : ℕ) (com : Vector UInt8 32) (p : Fin (r * 128)) (x : Cell)
    (τ : ByteOpening) :
    simulateQ expandK (verifyCellMWithHash hK r com p x τ) =
      verifyCellMWithHash (keccakDigestBytes queryPermutation) r com p x τ := by
  rw [verifyCellM_map (fun x ↦ simulateQ expandK x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [expand_hK]

theorem expand_relationM {r : ℕ} (root : Vector UInt8 32) (c : Fin (r * 128) → Cell) :
    simulateQ expandK (relationMWithHash hK pK root c) =
      relationMWithHash (keccakDigestBytes queryPermutation) queryPermutation root c := by
  simp only [relationMWithHash, simulateQ_bind, simulateQ_pure]
  rw [membershipChallengeM_map (fun x ↦ simulateQ expandK x) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _), commitCellsM_map (fun x ↦ simulateQ expandK x)
    (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _)]
  simp only [expand_hK, expand_pK]

/-! ## Position binding -/

/-- The hash-oracle argument that accepts everything. -/
def trivialArgument (r : ℕ) : ArgumentRpmH r Unit Unit where
  setup := pure ()
  prove _ _ _ := pure ()
  verify _ _ _ := pure true

/-- A position-binding adversary's output, its digests as bytes, the commitment's proof empty. -/
def positionBindingOutBytes {r : ℕ}
    (out : Lanes4 × Fin (r * 128) × Cell × CellOpening × Cell × CellOpening) :
    (Vector UInt8 32 × Unit) × Fin (r * 128) × Cell × ByteOpening × Cell × ByteOpening :=
  ((out.1.bytes, ()), out.2.1, out.2.2.1, out.2.2.2.1.toBytes, out.2.2.2.2.1,
    out.2.2.2.2.2.toBytes)

/-- **The position-binding game is the game with the hash oracle, unfolded**, for the argument
that accepts everything, the adversary lifted to the hash oracle and its digests read as bytes. -/
theorem positionBindingGame_eq_expand (r : ℕ) (adversary : PositionBindingAdversary r) :
    positionBindingGame r adversary =
      simulateQ expandK (posBindingGameH r (trivialArgument r)
        (fun _ ↦ positionBindingOutBytes <$>
          simulateQ liftK adversary)) := by
  -- The lifted adversary, unfolded, is the adversary.
  -- The adversary, lifted then unfolded, is itself.
  have hlift : simulateQ expandK (simulateQ liftK adversary) = adversary := by
    rw [← QueryImpl.simulateQ_compose]
    conv_rhs => rw [← simulateQ_id' adversary]
    congr 1
  unfold positionBindingGame posBindingGameH
  have h0 : (liftM (trivialArgument r).setup :
      OracleComp (GameSpec State ByteArray (Vector UInt8 32)) Unit) = pure () := rfl
  rw [h0, pure_bind, bind_map_left, simulateQ_bind, hlift]
  refine bind_congr fun out ↦ ?_
  obtain ⟨commitment, position, cell, opening, cell', opening'⟩ := out
  by_cases h : cell = cell' <;> simp [trivialArgument, expand_verifyCellM, verifyCellM_eq_withHash,
    positionBindingOutBytes, h]

/-- **LeanDA is position binding in the random-permutation model** (`LeanDaPositionBinding`): the
game is the game with the hash oracle, unfolded, with the same distribution and the same
permutation calls. -/
theorem leanDa_positionBinding_rpm : LeanDaPositionBinding := by
  intro r adversary Q hQ
  have hQ' : WithinCost keccak256Cost (posBindingGameH r (trivialArgument r)
      (fun _ ↦ positionBindingOutBytes <$>
        simulateQ liftK adversary)) Q := by
    rw [positionBindingGame_eq_expand] at hQ
    exact (EthLib.Cryptography.Hash.Keccak.isQueryBoundP_keccakToPerm_iff _ _).mp
      ((isQueryBound_congr (fun t b ↦ by
        rcases t with _ | _ <;> simp [permutationCallCost]; omega)
        (fun t b ↦ by rcases t with _ | _ <;> simp [permutationCallCost])).mp hQ)
  rw [positionBindingGame_eq_expand]
  exact leanDa_positionBinding_rpmH r (trivialArgument r) _ Q hQ'

/-! ## The membership test's soundness -/

section Membership

variable (r : ℕ)

/-- The oracle-free argument that accepts everything, its proof a matrix. -/
def acceptAll : Nark (Unit × Vector UInt8 32 × MembershipChallenge) (Fin (r * 128) → Cell) Unit
    (Fin (r * 128) → Cell) (fun _ _ ↦ true) where
  setup := pure ()
  prove _ _ w := w
  verify _ _ _ := true

/-- The extractor that returns the proof, a matrix. -/
def proofMatrix : Nark.Extractor (Unit × Vector UInt8 32 × MembershipChallenge)
    (Fin (r * 128) → Cell) Unit (Fin (r * 128) → Cell) :=
  fun _ _ w ↦ w

/-- A root as bytes and a matrix as a code-binding adversary's output that opens no cell. -/
def withNoOpening (out : Lanes4 × (Fin (r * 128) → Cell)) :
    CbOut r (Fin (r * 128) → Cell) := ((out.1.bytes, out.2), [])

/-- **The membership adversary as a code-binding adversary** that opens no cell: lifted to the hash
oracle, its root as bytes, and its matrix as the proof. -/
def memAdv (adversary : MembershipAdversary r) : CodeBindingAdvB r Unit (Fin (r * 128) → Cell) :=
  fun _ ↦ withNoOpening r <$> simulateQ liftK adversary

open Classical in
/-- Whether a matrix is not a matrix of codewords. -/
noncomputable def notCodeword (cells : Fin (r * 128) → Cell) : Bool :=
  !decide (cells ∈ (leanDaErasureCode r).code)

theorem notCodeword_eq_true_iff (cells : Fin (r * 128) → Cell) :
    notCodeword r cells = true ↔ ¬ IsCodewordMatrix cells := by
  classical
  have h : IsCodewordMatrix cells ↔ cells ∈ (leanDaErasureCode r).code :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩
  simp [notCodeword, h]

/-! ### The game, with its event as a verdict -/

/-- **The membership game with its event as a verdict**: the relation holds and the matrix is not
a matrix of codewords. -/
noncomputable def memGame (adversary : MembershipAdversary r) :
    OracleComp RandomPermutationOracles Bool := do
  let out ← adversary
  let ok ← relationWith queryPermutation out.1 out.2
  pure (ok && notCodeword r out.2)

/-- The same with the hash oracle. -/
noncomputable def memGameH (adversary : MembershipAdversary r) :
    OracleComp (GameSpec State ByteArray (Vector UInt8 32)) Bool := do
  let out ← simulateQ liftK adversary
  let ok ← relationMWithHash hK pK out.1.bytes out.2
  pure (ok && notCodeword r out.2)

theorem runWithRandomPermutation_map {α β : Type} (f : α → β)
    (G : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation (f <$> G) = f <$> runWithRandomPermutation G := by
  rw [runWithRandomPermutation, runWithRandomPermutation, simulateQ_map, StateT.run'_eq,
    StateT.run'_eq, StateT.run_map, Functor.map_map, Functor.map_map]

/-- **The game's event is the verdict.** -/
theorem prEvent_membershipGame (adversary : MembershipAdversary r) :
    Pr{let out ← runWithRandomPermutation (membershipGame r adversary)}[
        out.1 = true ∧ ¬ IsCodewordMatrix out.2] =
      Pr{let b ← runWithRandomPermutation (memGame r adversary)}[b = true] := by
  have e : memGame r adversary =
      (fun out : Bool × (Fin (r * 128) → Cell) ↦ out.1 && notCodeword r out.2) <$>
        membershipGame r adversary := by
    simp only [memGame, membershipGame, map_bind, map_pure]
  rw [e, runWithRandomPermutation_map, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z _ ↦ ?_
  rw [Bool.and_eq_true, notCodeword_eq_true_iff]

/-- **The game is the game with the hash oracle, unfolded.** -/
theorem memGame_eq_expand (adversary : MembershipAdversary r) :
    memGame r adversary = simulateQ expandK (memGameH r adversary) := by
  -- The lifted adversary, unfolded, is the adversary.
  -- The adversary, lifted then unfolded, is itself.
  have hlift : simulateQ expandK (simulateQ liftK adversary) = adversary := by
    rw [← QueryImpl.simulateQ_compose]
    conv_rhs => rw [← simulateQ_id' adversary]
    congr 1
  simp only [memGame, memGameH, simulateQ_bind, simulateQ_pure, hlift, expand_relationM,
    relationM_eq_withHash]

/-! ### The verifier's part: the nonce search, then the verdict -/

/-- The verdict on the challenge `z`, with the hash among coins: the matrix commits to the
root, passes the check on `z`, and is not a matrix of codewords. -/
noncomputable def memPostH (out : CbOut r (Fin (r * 128) → Cell)) (z : Option E) :
    OracleComp (RomSpec ByteArray (Vector UInt8 32)) Bool := do
  let root ← commitCellsMWithHash hH out.1.2
  pure (decide (root = out.1.1) && membershipCheckOpt z out.1.2 && notCodeword r out.1.2)

/-- The same over the verifier's oracles. -/
noncomputable def memPostR (out : CbOut r (Fin (r * 128) → Cell)) (z : Option E) :
    OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State) Bool := do
  let root ← commitCellsMWithHash hR out.1.2
  pure (decide (root = out.1.1) && membershipCheckOpt z out.1.2 && notCodeword r out.1.2)

theorem memPostR_embH (out : CbOut r (Fin (r * 128) → Cell)) (z : Option E) :
    memPostR r out z = simulateQ (romToDuplexRom (S := State)) (memPostH r out z) := by
  rw [memPostH, simulateQ_bind, commitCellsM_map (fun x ↦ simulateQ (romToDuplexRom (S := State)) x)
    (fun _ ↦ simulateQ_pure _ _) (fun x f ↦ simulateQ_bind _ x f)]
  simp only [simulateQ_embH_hH, simulateQ_pure, memPostR]

/-- **The verifier's part of the membership game**: the nonce search over its direct calls, then
the verdict on the challenge. -/
noncomputable def memPost (_ : Unit) (out : CbOut r (Fin (r * 128) → Cell)) :
    OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State) Bool :=
  membershipChallengeMWithHash hR (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32))
    out.1.1 >>= memPostR r out

theorem isWeightBound_memPostR (out : CbOut r (Fin (r * 128) → Cell)) (z : Option E) :
    QueryCostAtMost (memPostR r out z) rCalls (relCalls r) := by
  unfold memPostR
  have h := isWeightBound_commitCellsM hR rCalls 1 16
    (fun a b ↦ (isWeightBound_query rCalls (.inr (.inl ⟨(pairBytes a b).toArray⟩))).mono
      (by simp [rCalls, keccak256Cost, EthLib.Cryptography.Hash.Keccak.blockCount,
        length_pairBytes, EthLib.Cryptography.Hash.Keccak.RATE_256]))
    (fun x ↦ (isWeightBound_query rCalls (.inr (.inl ⟨(cellBytes x).toArray⟩))).mono
      (by simp [rCalls, keccak256Cost, EthLib.Cryptography.Hash.Keccak.blockCount,
        length_cellBytes, EthLib.Cryptography.Hash.Keccak.RATE_256])) out.1.2
  exact (h.bind fun _ ↦ isWeightBound_pure _ _ 0).mono (le_of_eq (by ring))

theorem isWeightBound_memPost (crs : Unit) (out : CbOut r (Fin (r * 128) → Cell)) :
    QueryCostAtMost (memPost r crs out) rCalls (nLabels + 1 + relCalls r) :=
  (isWeightBound_membershipChallengeM rCalls hR
    (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32))
    ((isWeightBound_query rCalls (.inr (.inl ⟨membershipLabel.toArray⟩))).mono
        (by simp [rCalls, label_calls]))
    (fun L ↦ isWeightBound_query rCalls (.inr (.inr L))) _).bind fun z ↦
      isWeightBound_memPostR r out z

theorem duplex_memPost (crs : Unit) (out : CbOut r (Fin (r * 128) → Cell)) :
    DuplexCallsRom IsDuplexCall256 (memPost r crs out) [] :=
  ((duplexP_membershipChallengeR _ []).bind fun z _ _ ↦ by
    rw [memPostR_embH]; exact duplexP_embH _ _).mono fun _ _ _ ↦ trivial

/-! ### The game in the three-part form -/

/-- **The membership game is EthLib's three-part game** with duplexing calls read as forward
queries, the relation's check the verifier's part. -/
theorem memGameH_eq (adversary : MembershipAdversary r) :
    memGameH r adversary =
      simulateQ (Duplex.toOne (Msg := ByteArray) (Dg := Vector UInt8 32) (A := State))
        (duplexGame (S := State) (liftM (acceptAll r).setup)
          (fun crs ↦ memAdv r adversary ((), crs)) (memPost r)) := by
  -- The adversary's queries stay its queries.
  have hadv : ∀ {γ : Type} (X : OracleComp (GameSpec State ByteArray (Vector UInt8 32)) γ),
      simulateQ (Duplex.toOne (Msg := ByteArray) (Dg := Vector UInt8 32) (A := State))
        (simulateQ advToGame X) = X := by
    intro γ X
    rw [← QueryImpl.simulateQ_compose]
    induction X using OracleComp.inductionOn with
    | pure a => simp
    | query_bind t k ih =>
      rw [simulateQ_query_bind]
      simp only [ih]
      rfl
  have h0 : (liftM (acceptAll r).setup : OracleComp (RomSpec ByteArray (Vector UInt8 32)) Unit) =
      pure () := rfl
  unfold duplexGame memGameH
  rw [h0, simulateQ_pure, pure_bind, simulateQ_bind, hadv]
  simp only [memAdv, bind_map_left]
  refine bind_congr fun out ↦ ?_
  simp only [relationMWithHash, memPost, simulateQ_bind, ← QueryImpl.simulateQ_compose]
  rw [show (Duplex.toOne ∘ₛ duplexRomToGame : QueryImpl (DuplexRomSpec ByteArray (Vector UInt8 32)
    State) _) = toK from rfl, toK_membershipChallengeM]
  simp only [bind_assoc, withNoOpening]
  refine bind_congr fun z ↦ ?_
  simp only [memPostR, simulateQ_bind, toK_commitCellsM, simulateQ_pure, pure_bind]

/-- **The membership game, unfolded, is the unfolded three-part game.** -/
theorem relabel_memGameH (adversary : MembershipAdversary r) :
    simulateQ expandK (memGameH r adversary) =
      simulateQ keccakDuplexToPerm (duplexGame (liftM (acceptAll r).setup)
        (fun crs ↦ memAdv r adversary ((), crs)) (memPost r)) := by
  rw [memGameH_eq]
  exact (simulateQ_duplexToPerm _ _).symm

/-- **The adversary, lifted, costs its permutation calls**, for any cost of the hash, which it
never asks. -/
theorem withinCost_memAdv (hashCost : ByteArray → ℕ) (adversary : MembershipAdversary r) (Q : ℕ)
    (hQ : QueryCostAtMost adversary permutationCallCost Q) (x : Unit × Unit) :
    WithinCost hashCost (memAdv r adversary x) Q := by
  unfold memAdv WithinCost
  rw [isQueryBound_map_iff]
  refine isWeightBound_simulateQ liftK permutationCallCost (queryCost hashCost) (fun t ↦ ?_) hQ
  rcases t with n | q
  · exact isWeightBound_query (queryCost hashCost) (.inl (.inl n))
  · exact isWeightBound_query (queryCost hashCost) (.inl (.inr q))

/-- The calls of the three-part game: the adversary's and the relation's check. -/
theorem isWeightBound_memGame2 (adversary : MembershipAdversary r) (Q : ℕ)
    (hQ : QueryCostAtMost adversary permutationCallCost Q) :
    WithinDuplexCost keccak256Cost (duplexGame (liftM (acceptAll r).setup)
      (fun crs ↦ memAdv r adversary ((), crs)) (memPost r)) (ksCalls r Q) := by
  have h := withinDuplexCost_duplexGame keccak256Cost (Np := 0) (Na := Q)
    (Nv := nLabels + 1 + relCalls r) (pre := liftM (acceptAll r).setup)
    (adv := fun crs ↦ memAdv r adversary ((), crs)) (post := memPost r)
    (by
      show WithinDuplexCost keccak256Cost
        (simulateQ (romToGame (S := State)) (pure () : OracleComp (RomSpec ByteArray _) Unit)) 0
      rw [simulateQ_pure]
      trivial)
    (fun x _ ↦ withinCost_memAdv r keccak256Cost adversary Q hQ _)
    (fun x _ a _ ↦ isWeightBound_hfEmbed (isWeightBound_memPost r x a))
  rwa [zero_add] at h

/-! ### The straight-line verdict of an adversary that opens no cell -/

/-- **The straight-line verdict is the game's event** for the argument that accepts everything,
the extractor that returns the proof, and no opened cell. -/
theorem tailH_noOpening (crs : Unit) (out : CbOut r (Fin (r * 128) → Cell)) (hout : out.2 = [])
    (l : MembershipChallenge) :
    tailH r (acceptAll r) (proofMatrix r) crs out l = memPostH r out (selectChal l) := by
  classical
  unfold tailH memPostH
  simp only [proofMatrix]
  refine bind_congr fun root ↦ ?_
  by_cases h1 : root = out.1.1 <;>
    by_cases h2 : membershipCheckOpt (selectChal l) out.1.2 = true <;>
    by_cases h3 : out.1.2 ∈ (leanDaErasureCode r).code <;>
    simp [acceptAll, notCodeword, firstBad, hout, h1, h2, h3]

/-- **The nonce search, then the verdict, is the root's draws, then the straight-line verdict**,
over the random oracles: the search's calls are the draws' first ones. -/
theorem run'_memPost_eq (crs : Unit) (out : CbOut r (Fin (r * 128) → Cell)) (hout : out.2 = [])
    (c : (DuplexOracleSpec ByteArray (Vector UInt8 32) State).QueryCache) :
    (simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
        (memPost r crs out)).run' c =ᵈ
      (simulateQ (DuplexOracleSpec ByteArray (Vector UInt8 32) State).romImpl
        (daDuplex.challenges out.1.1 >>= fun zs ↦ simulateQ (romToDuplexRom (S := State))
          (tailH r (acceptAll r) (proofMatrix r) crs out (drawsVec zs)))).run' c := by
  have hT : ∀ l, simulateQ (romToDuplexRom (S := State))
      (tailH r (acceptAll r) (proofMatrix r) crs out l) = memPostR r out (selectChal l) :=
    fun l ↦ by rw [tailH_noOpening r crs out hout, ← memPostR_embH]
  have e1 : (daDuplex.challenges out.1.1 >>= fun zs ↦ simulateQ (romToDuplexRom (S := State))
        (tailH r (acceptAll r) (proofMatrix r) crs out (drawsVec zs))) =
      hR membershipLabel >>= fun iv ↦
        duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)
          (seedInput (lanes4BytesEquiv.symm iv) (lanes4BytesEquiv.symm out.1.1)) >>= fun y ↦
        drawsL (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) y
          (List.range' 0 nonceCount) >>= fun zs ↦ memPostR r out (selectList zs) := by
    have e0 : (daDuplex.challenges out.1.1 >>= fun zs ↦ simulateQ (romToDuplexRom (S := State))
          (tailH r (acceptAll r) (proofMatrix r) crs out (drawsVec zs))) =
        membershipChallengeVecM hR (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32))
          out.1.1 >>= fun l ↦ memPostR r out (selectChal l) := by
      rw [membershipChallengeVecM_eq_chalP, bind_map_left]
      exact bind_congr fun zs ↦ hT _
    rw [e0, membershipChallengeVecM_eq_drawsL]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun iv ↦ bind_congr fun y ↦ ?_
    rw [drawsL]
    exact mapM_bind_congr _ _ _ _ fun zs hzs ↦ by
      rw [selectChal_drawsVec _ zs (by simpa using hzs)]
  have e2 : memPost r crs out = hR membershipLabel >>= fun iv ↦
      duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)
        (seedInput (lanes4BytesEquiv.symm iv) (lanes4BytesEquiv.symm out.1.1)) >>= fun y ↦
      grindL (duplexCallQuery (Msg := ByteArray) (Dg := Vector UInt8 32)) y
        (List.range' 0 nonceCount) >>= memPostR r out := by
    rw [memPost, membershipChallengeM_eq_grindL]
    simp only [bind_assoc]
  rw [e1, e2]
  exact (run'_bind_congr (hR membershipLabel) _ _ c fun iv c₁ ↦
    run'_bind_congr _ _ _ c₁ fun y c₂ ↦ run'_drawsL_select y _ _ c₂).symm

/-! ### From the random-permutation model to the simulated world -/

/-- **From the random-permutation model to the simulated world**: EthLib's transfer of the
three-part game, of the adversary's calls and the relation's check, the nonce search read as the
selection over the root's draws, and EthLib's seeded-duplex bound, of the adversary's calls. -/
theorem membershipGame_le_G (adversary : MembershipAdversary r) (Q : ℕ)
    (hQ : QueryCostAtMost adversary permutationCallCost Q) :
    Pr{let out ← runWithRandomPermutation (membershipGame r adversary)}[
        out.1 = true ∧ ¬ IsCodewordMatrix out.2] ≤
      prT (idealT r (memAdv r adversary) ()
        (tailH r (acceptAll r) (proofMatrix r) ())) +
        ((ksCalls r Q : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 510 + dupTerm Q := by
  have e := relabel_memGameH r adversary
  obtain ⟨G, hG⟩ : ∃ G, G = duplexGame (liftM (acceptAll r).setup)
      (fun crs ↦ memAdv r adversary ((), crs)) (memPost r) := ⟨_, rfl⟩
  replace e : simulateQ expandK (memGameH r adversary) =
      simulateQ keccakDuplexToPerm G := by
    subst hG
    exact e
  have hq : WithinDuplexCost keccak256Cost G (ksCalls r Q) := by
    subst hG
    exact isWeightBound_memGame2 r adversary Q hQ
  -- The statement's run is the real world of the three-part game.
  have hrun : Pr{let out ← runWithRandomPermutation (membershipGame r adversary)}[
        out.1 = true ∧ ¬ IsCodewordMatrix out.2] =
      Pr{let b ← duplexRealRun EthLib.Cryptography.Hash.Keccak.keccak256Over G}[b = true] := by
    rw [prEvent_membershipGame, memGame_eq_expand, runWithRandomPermutation, e]
    exact ((EthLib.Cryptography.Hash.Keccak.duplexRealRun_keccak256Over_evalDistEq_lazy
      _).prEvent_eq _).symm
  rw [hrun]
  obtain ⟨h1, -⟩ := EthLib.Cryptography.Hash.Keccak.keccak256_prEvent_duplexGame_le
    (liftM (acceptAll r).setup) (fun crs ↦ memAdv r adversary ((), crs)) (memPost r)
    (fun x a ↦ duplex_memPost r x a) (by subst hG; exact hq) (· = true)
  subst hG
  refine h1.trans ?_
  rw [add_right_comm]
  refine add_le_add ?_ le_rfl
  -- The adversary, with the simulator, asks the random oracles at most `Q` times.
  have hB : IsQueryBoundP (duplexAdversary duplexSimulator256 duplexSimInit256
      (memAdv r adversary ((), ()))) (·.isRight = true) Q :=
    isQueryBoundP_duplexAdversary EthLib.Cryptography.Hash.Keccak.asksOnce_duplexSimulator256
      (withinCost_memAdv r _ adversary Q hQ _) _
  -- The adversary, as a computation of the random oracles, opens no cell.
  obtain ⟨B, hBdef⟩ : ∃ B : OracleComp (DuplexRomSpec ByteArray (Vector UInt8 32) State)
      (Lanes4 × (Fin (r * 128) → Cell)),
      B = duplexAdversary duplexSimulator256 duplexSimInit256 (simulateQ liftK adversary) :=
    ⟨_, rfl⟩
  have hm : duplexAdversary duplexSimulator256 duplexSimInit256 (memAdv r adversary ((), ())) =
      withNoOpening r <$> B := by
    rw [hBdef]
    exact duplexAdversary_map _ _ _ _
  -- The nonce search is the selection over the root's draws.
  have key : Pr{let b ← duplexRomRun ((withNoOpening r <$> B) >>= memPost r ())}[b = true] =
      Pr{let b ← duplexRomRun ((withNoOpening r <$> B) >>= fun out ↦
        daDuplex.challenges out.1.1 >>= fun zs ↦ simulateQ (romToDuplexRom (S := State))
          (tailH r (acceptAll r) (proofMatrix r) () out (drawsVec zs)))}[b = true] := by
    rw [bind_map_left, bind_map_left]
    unfold duplexRomRun
    exact (run'_bind_congr _ _ _ ∅ fun b c ↦
      run'_memPost_eq r () (withNoOpening r b) rfl c).prEvent_eq _
  calc _ = Pr{let b ← duplexRomRun ((withNoOpening r <$> B) >>= memPost r ())}[b = true] := by
        rw [← hm]
        rfl
    _ = _ := key
    _ ≤ _ := by
      rw [← hm]
      exact daDuplex.prEvent_challenges_le daDuplex_cap _ (hB.of_imp fun t ht ↦ by
        rcases t with _ | _ | _ <;> simp_all [isDuplexCallQuery]) (fun out ↦ out.1.1)
        (fun out zs ↦ tailH r (acceptAll r) (proofMatrix r) () out (drawsVec zs))

end Membership

/-- **The terms besides the straight-line verdict's selected draws**: the transfer of `K ≤ Q + 2^65`
calls (the relation's check among them), the seeded-duplex term and the hash's bad events among
`2 Q + 2^20` hash queries are at most `(Q + 2^19)² · 2^-247`, and the membership test's two terms
at most `(Q + 2^10) · 2^-125`. -/
theorem membership_rest_le (Q K : ℕ) (hK : K ≤ Q + 2 ^ 65) :
    (K : ℝ≥0∞) ^ 2 / 2 ^ 510 + dupTerm Q +
        (((2 * Q + 2 ^ 20 : ℕ) : ℝ≥0∞) * (65 * ((2 * Q + 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
          ((Q : ℝ≥0∞) * ((2 ^ 13 - 1) / 2 ^ 138) + (2 ^ 13 - 1) / 2 ^ 128)) ≤
      ((Q : ℝ≥0∞) + 2 ^ 10) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
        ((Q : ℝ≥0∞) + 2 ^ 19) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 247 := by
  calc _ ≤ (K : ℝ≥0∞) ^ 2 / 2 ^ 510 + dupTerm Q +
        (((2 * Q + 2 ^ 20 : ℕ) : ℝ≥0∞) * (65 * ((2 * Q + 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 256) +
          ((Q : ℝ≥0∞) * (2 ^ 13 / 2 ^ 138) + 2 ^ 13 / 2 ^ 128)) := by
        gcongr <;> exact tsub_le_self
    _ ≤ _ := ?_
  unfold dupTerm
  simp only [nLabels, nonceCount]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ne_eq, ENNReal.div_eq_top,
    ENNReal.natCast_ne_top, ENNReal.pow_eq_top_iff, ENNReal.ofNat_ne_top, false_and, and_false,
    or_self, not_false_eq_true, ENNReal.mul_eq_top, pow_eq_zero_iff, OfNat.ofNat_ne_zero,
    ENNReal.add_eq_top, ENNReal.inv_eq_top, ENNReal.inv_eq_zero]
  push_cast
  have t5 : (Q : ℝ) * (2 ^ 13 / 2 ^ 138) = Q * (2 : ℝ)⁻¹ ^ 125 := by norm_num
  have t6 : (2 : ℝ) ^ 13 / 2 ^ 128 = 2 ^ 10 * (2 : ℝ)⁻¹ ^ 125 := by norm_num
  have hA : (2 : ℝ) ^ 92 * 2 ^ 256 ≤ 2 ^ 510 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hB : (2 : ℝ) ^ 94 * 2 ^ 256 ≤ 2 ^ 576 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hc : (264 : ℝ) / 2 ^ 256 ≤ (2 : ℝ)⁻¹ ^ 247 := by norm_num
  have hC0 : (0 : ℝ) < 2 ^ 256 := by positivity
  generalize (2 : ℝ) ^ 510 = A at hA ⊢
  generalize (2 : ℝ) ^ 576 = B at hB ⊢
  generalize (2 : ℝ) ^ 256 = C at hA hB hc hC0 ⊢
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  set y : ℝ := (Q : ℝ) + 2 ^ 19 with hy
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have hy2 : (0 : ℝ) ≤ y ^ 2 := sq_nonneg y
  have hK' : (K : ℝ) ≤ 2 ^ 46 * y := by
    have : (K : ℝ) ≤ Q + 2 ^ 65 := by exact_mod_cast hK
    rw [hy]; nlinarith
  have hD : (Q : ℝ) + (2 ^ 64 + 1) ≤ 2 ^ 46 * y := by rw [hy]; nlinarith
  have hD0 : (0 : ℝ) ≤ (Q : ℝ) + (2 ^ 64 + 1) := by positivity
  have hAC : (2 : ℝ) ^ 92 / A ≤ 1 / C := by rw [div_le_div_iff₀ hA0 hC0]; linarith
  have hBC : (2 : ℝ) ^ 93 / B ≤ 1 / (2 * C) := by
    rw [div_le_div_iff₀ hB0 (by positivity)]; linarith
  have t1 : (K : ℝ) ^ 2 / A ≤ y ^ 2 * (1 / C) := by
    have : (K : ℝ) ^ 2 ≤ (2 ^ 46 * y) ^ 2 := pow_le_pow_left₀ hK0 hK' 2
    calc (K : ℝ) ^ 2 / A ≤ (2 ^ 46 * y) ^ 2 / A := by gcongr
      _ = y ^ 2 * (2 ^ 92 / A) := by ring
      _ ≤ y ^ 2 * (1 / C) := mul_le_mul_of_nonneg_left hAC hy2
  have t3 : ((Q : ℝ) + (2 ^ 64 + 1)) * (2 * ((Q : ℝ) + (2 ^ 64 + 1)) * B⁻¹) ≤
      y ^ 2 * (1 / (2 * C)) := by
    calc ((Q : ℝ) + (2 ^ 64 + 1)) * (2 * ((Q : ℝ) + (2 ^ 64 + 1)) * B⁻¹)
        ≤ (2 ^ 46 * y) * (2 * (2 ^ 46 * y) * B⁻¹) := by gcongr
      _ = y ^ 2 * (2 ^ 93 / B) := by ring
      _ ≤ y ^ 2 * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hBC hy2
  have t4 : (2 * (Q : ℝ) + 2 ^ 20) * (65 * (2 * (Q : ℝ) + 2 ^ 20) / C) ≤ y ^ 2 * (260 / C) := by
    calc (2 * (Q : ℝ) + 2 ^ 20) * (65 * (2 * (Q : ℝ) + 2 ^ 20) / C) ≤
          (2 * y) * (65 * (2 * y) / C) := by gcongr <;> (rw [hy]; linarith)
      _ = y ^ 2 * (260 / C) := by ring
  have e7 : y ^ 2 * (264 / C) ≤ y ^ 2 * (2 : ℝ)⁻¹ ^ 247 := mul_le_mul_of_nonneg_left hc hy2
  have hsplit : y ^ 2 * (1 / C) + y ^ 2 * (1 / (2 * C)) + y ^ 2 * (260 / C) =
      y ^ 2 * (523 / (2 * C)) := by
    field_simp; ring
  have e8 : y ^ 2 * (523 / (2 * C)) ≤ y ^ 2 * (264 / C) := by
    refine mul_le_mul_of_nonneg_left ?_ hy2
    rw [div_le_div_iff₀ (by positivity) hC0]; linarith
  linarith [t1, t3, t4, t5, t6, e7, e8, hsplit]

/-- **LeanDA's membership test is sound in the random-permutation model**
(`LeanDaMembershipSound`), by the straight-line argument built on Benedikt Wagner's framework and
games (`LeanDa.StraightBound`), for the argument that accepts everything: EthLib's transfer to the
random oracles and its seeded-duplex bound (`membershipGame_le_G`), then the event, the
straight-line verdict of an adversary that opens no cell, is a bad cache of the world with `H`
and the draws lazily sampled (`prT_idealT_tailH_le`: the hash's bad events, a selected accepting
draw among the adversary's, and the check's one fresh try). -/
theorem leanDa_membershipSound_rpm : LeanDaMembershipSound := by
  intro r hrM adversary Q hQ
  have hN : maxRows = 32 := rfl
  have hK : ksCalls r Q ≤ Q + 2 ^ 65 := by
    unfold ksCalls relCalls nLabels nonceCount; omega
  have hG := membershipGame_le_G r adversary Q hQ
  have hB : IsQueryBoundP (duplexAdversary duplexSimulator256 duplexSimInit256
      (memAdv r adversary ((), ()))) (·.isRight = true) Q :=
    isQueryBoundP_duplexAdversary EthLib.Cryptography.Hash.Keccak.asksOnce_duplexSimulator256
      (withinCost_memAdv r _ adversary Q hQ _) _
  obtain ⟨ha, hg⟩ := isWeightBound_advSim r (memAdv r adversary) Q () hB
  have hS := prT_idealT_tailH_le r (acceptAll r) (proofMatrix r) (memAdv r adversary) Q hrM ()
    ha hg
  have hR := membership_rest_le Q (ksCalls r Q) hK
  refine hG.trans (le_trans ?_ hR)
  refine (add_le_add (add_le_add hS le_rfl) le_rfl).trans (le_of_eq ?_)
  ring

end LeanDa
