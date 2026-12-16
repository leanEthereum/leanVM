module

public import LeanVM.Pcs.Complete.Honest

/-!
# The honest opening is accepted, for every hash and permutation

For every hash `H` and permutation `F` (in `Id`), on a valid shape and coins of the honest prover's
shapes:

* `commitWithHash_eq_some`: the commitment is made;
* `runWithHash_proveWithHash`: the verifier's run inside `prove` accepts the prover's proof with
  every byte read (`follows_verifyWhir`, `run_runFromWithHash`);
* `verifyWithHash_of_proveWithHash`: so the verifier accepts every proof `prove` returns;
* `proveWithHash_eq_none`: `prove` returns none only if a proof-of-work search finds no nonce below
  the fuel, or if every pad weight `β` of some code switch is zero.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Prover (LaneRandomness SwitchRandomness Committed levelLanes encodeFirst proveWhir)
open LeanVM.Prover (buildTreeWithHash)

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- **The commitment, computed**: on levels `first :: rest`, the tree of level `0`'s lanes, its
root and the values of the words' multilinear extension at the out-of-domain points of the root. -/
theorem commitWithHash_id {shape : Shape} {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) :
    commitWithHash (M := Id) H shape words rc =
      some ⟨words, rc,
        ⟨(Id.run (buildTreeWithHash H first.logDomain
            (encodeFirst first (levelLanes first words.toArray rc)))).root,
          (multilinearEval (words.toList.map ofK) (Id.run (oodPointsWithHash H shape
              (Id.run (buildTreeWithHash H first.logDomain
                (encodeFirst first (levelLanes first words.toArray rc)))).root)).1,
            multilinearEval (words.toList.map ofK) (Id.run (oodPointsWithHash H shape
              (Id.run (buildTreeWithHash H first.logDomain
                (encodeFirst first (levelLanes first words.toArray rc)))).root)).2)⟩,
        Id.run (buildTreeWithHash H first.logDomain
          (encodeFirst first (levelLanes first words.toArray rc)))⟩ := by
  unfold commitWithHash
  rw [hl]
  rfl

theorem mapM_id_length {α β : Type} (f : α → Id β) : ∀ l : List α, (Id.run (l.mapM f)).length = l.length
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons]
    simp only [Id.run, bind, pure, List.length_cons]
    exact congrArg (· + 1) (mapM_id_length f l)

/-- The levels of a valid shape start with a first level. -/
theorem exists_ladder_cons {shape : Shape} (hs : shape.Valid) :
    ∃ first rest, ladder shape.n shape.logInvRate = some (first :: rest) := by
  obtain ⟨levels, hl, hf⟩ := ladder_facts hs
  cases levels with
  | nil => have := hf.three_le_length; simp at this
  | cons first rest => exact ⟨first, rest, hl⟩

/-- **On a valid shape the commitment is made.** -/
theorem commitWithHash_eq_some {shape : Shape} (hs : shape.Valid) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) :
    ∃ committed, commitWithHash (M := Id) H shape words rc = some committed := by
  obtain ⟨first, rest, hl⟩ := exists_ladder_cons hs
  exact ⟨_, commitWithHash_id H hl words rc⟩

/-- **The verifier's run inside `prove` accepts the prover's proof**, with every byte read: on a
valid shape with the levels `levels`, for coins of the honest prover's shapes, the prover's run of
the honest script against `verifyWhir` from any seed, when it makes a proof, gives a proof that the
verifier's run of `verifyWhir` from the same seed and the root of level `0` accepts. -/
theorem runWithHash_of_runFromWithHash {shape : Shape} (hs : shape.Valid)
    (words : Vector K (2 ^ shape.n)) (rc : LaneRandomness K) (hrc : CommitCoinsFit shape rc)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (hco : ProveCoinsFit shape coins)
    (fuel : Nat) {committed : Committed shape}
    (hc : commitWithHash (M := Id) H shape words rc = some committed)
    {levels : List Level} {first : Level} (hl : ladder shape.n shape.logInvRate = some levels)
    (hfirst : levels.head? = some first) (seed : KeccakState) {proof : Proof}
    (hp : runFromWithHash (M := Id) H F fuel
      (verifyWhir levels (inputClaims committed.commitment (committed.claimAt point)
        (Id.run (oodPointsWithHash H shape committed.commitment.root))))
      (some (proveWhir levels (levelLanes first committed.words.toArray committed.randomness)
        (inputClaims committed.commitment (committed.claimAt point)
          (Id.run (oodPointsWithHash H shape committed.commitment.root))) coins))
      ⟨seed, [], none⟩ [(committed.tree, shape.lanes)] = some proof) :
    ∃ betas s, runWithHash (M := Id) H F
        (verifyWhir levels (inputClaims committed.commitment (committed.claimAt point)
          (Id.run (oodPointsWithHash H shape committed.commitment.root))))
        ⟨⟨seed, [], none⟩, proof,
          [(committed.commitment.root, first.logDomain, shape.lanes, shape.lanes)], {}⟩ =
        some (betas, s) ∧ s.proof = [] := by
  obtain ⟨first', rest, hl'⟩ := exists_ladder_cons hs
  rw [hl] at hl'
  obtain rfl := Option.some.inj hl'
  simp only [List.head?_cons, Option.some.injEq] at hfirst
  subst hfirst
  rw [commitWithHash_id H hl words rc] at hc
  have hc' := (Option.some.inj hc).symm
  have hlen : ∀ root, (Id.run (oodPointsWithHash H shape root)).1.length = shape.n ∧
      (Id.run (oodPointsWithHash H shape root)).2.length = shape.n := fun root ↦
    ⟨(mapM_id_length _ (List.range shape.n)).trans List.length_range,
      (mapM_id_length _ (List.range shape.n)).trans List.length_range⟩
  have hwords : committed.words = words := by rw [hc']
  have hrand : committed.randomness = rc := by rw [hc']
  have hcl : ∀ c ∈ inputClaims committed.commitment (committed.claimAt point)
      (Id.run (oodPointsWithHash H shape committed.commitment.root)),
      c.1.length = shape.n ∧ multilinearEval (committed.words.toList.map ofK) c.1 = c.2 := by
    intro c hc
    simp only [inputClaims, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨by simp, rfl⟩
    · refine ⟨(hlen _).1, ?_⟩
      rw [hc']
    · refine ⟨(hlen _).2, ?_⟩
      rw [hc']
  have hf := follows_verifyWhir hs hl rfl committed.words committed.randomness
    (by rw [hrand]; exact hrc _ _ hl rfl) _ hcl coins (hco _ hl)
  have htrees : treesOf H [(first'.logDomain, shape.lanes, shape.lanes,
      encodeFirst first' (levelLanes first' committed.words.toArray committed.randomness))] =
      [(committed.tree, shape.lanes)] := by
    rw [hc']
    rfl
  have hroots : rootsOf H [(first'.logDomain, shape.lanes, shape.lanes,
      encodeFirst first' (levelLanes first' committed.words.toArray committed.randomness))] =
      [(committed.commitment.root, first'.logDomain, shape.lanes, shape.lanes)] := by
    rw [hc']
    rfl
  rw [← htrees] at hp
  obtain ⟨b, s', hrun, hs', -⟩ := run_runFromWithHash H F fuel _ _ _ hf ⟨seed, [], none⟩ rfl
    proof hp {}
  rw [hroots] at hrun
  exact ⟨b, s', hrun, hs'⟩

/-- **The verifier accepts every proof the honest prover makes.** -/
theorem verifyWithHash_of_proveWithHash {shape : Shape} (hs : shape.Valid)
    (words : Vector K (2 ^ shape.n)) (rc : LaneRandomness K) (hrc : CommitCoinsFit shape rc)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (hco : ProveCoinsFit shape coins)
    (fuel : Nat) {committed : Committed shape}
    (hc : commitWithHash (M := Id) H shape words rc = some committed) {proof : Proof}
    (hp : proveWithHash (M := Id) H F committed point coins fuel = some proof) :
    verifyWithHash (M := Id) H F shape committed.commitment (committed.claimAt point) proof =
      true := by
  obtain ⟨first, rest, hl⟩ := exists_ladder_cons hs
  have hrun := fun seed proof' ↦ runWithHash_of_runFromWithHash H F hs words rc hrc point coins hco
    fuel hc hl rfl seed (proof := proof')
  unfold proveWithHash at hp
  unfold verifyWithHash
  rw [hl] at hp ⊢
  simp only [bind, pure] at hp ⊢
  split at hp
  · cases hp
  · rename_i proof' hp'
    obtain ⟨betas, s', hr, hs'⟩ := hrun _ proof' hp'
    simp only [Id.run] at hr
    simp only [hr] at hp
    split at hp
    · cases hp
      simp [hr, hs']
    · cases hp

/-- **The honest opening never makes the verifier reject, over any permutation**: on a valid shape,
for words, coins of the honest prover's shapes and claims on `n` variables that hold of the words,
every proof the statement's prover run (`Prover.runFrom`) makes of `proveWhir` against
`verifyWhir` from a sponge with no challenge waiting and the tree of level `0` is accepted by the
statement's verifier run (`LeanPcs.run`) from the same sponge and that tree's root, with every
byte read. The openings of the run are the leaves of the trees at the positions the verifier's
challenges give (`follows_verifyWhir`, `run_runFromWithHash`). -/
theorem run_runFrom_proveWhir (π : KeccakState → KeccakState) {shape : Shape} (hs : shape.Valid)
    {levels : List Level} {first : Level} (hl : ladder shape.n shape.logInvRate = some levels)
    (hfirst : levels.head? = some first) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) (hrc : rc.Fits first) (claims : List (List E × E))
    (hcl : ∀ c ∈ claims, c.1.length = shape.n ∧
      multilinearEval (words.toList.map ofK) c.1 = c.2)
    (coins : List SwitchRandomness) (hco : CoinsFit levels coins) (fuel : Nat) (sp : Sponge)
    (hsp : sp.ground = none) {proof : Proof}
    (hp : Prover.runFrom (M := Id) π fuel (verifyWhir levels claims)
      (some (proveWhir levels (levelLanes first words.toArray rc) claims coins)) sp
      [(Id.run (LeanVM.Prover.buildTreeM π first.logDomain
        (encodeFirst first (levelLanes first words.toArray rc))), shape.lanes)] = some proof)
    (rd : Read) :
    ∃ betas s, run (M := Id) π (verifyWhir levels claims)
        ⟨sp, proof, [((Id.run (LeanVM.Prover.buildTreeM π first.logDomain
          (encodeFirst first (levelLanes first words.toArray rc)))).root, first.logDomain,
          shape.lanes, shape.lanes)], rd⟩ = some (betas, s) ∧ s.proof = [] := by
  have hf := follows_verifyWhir hs hl hfirst words rc hrc claims hcl coins hco
  rw [runFrom_eq_withHash] at hp
  obtain ⟨b, s', hrun, hs', -⟩ := run_runFromWithHash (keccak256With (m := Id) π) π fuel _ _ _ hf
    sp hsp proof (by simpa [treesOf, LeanVM.Prover.buildTreeM_eq_withHash] using hp) rd
  refine ⟨b, s', ?_, hs'⟩
  rw [run_eq_withHash]
  simpa [rootsOf, LeanVM.Prover.buildTreeM_eq_withHash] using hrun

end LeanPcs.Complete

end
