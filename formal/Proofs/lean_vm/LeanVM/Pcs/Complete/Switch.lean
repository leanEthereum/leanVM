module

public import LeanVM.Pcs.Complete.Rounds

/-!
# A code switch, honestly

Step 4 of ZOOK Construction 11.1 (`codeSwitch`) from a level to the next, after the rounds: the
prover commits the next level's lanes, sends the out-of-domain value of the folded lane and the pad,
grinds, and answers the queries from the commitment of the level. The verifier's new claim is the
pairing of its new weight with the next message `F ++ r_ood` (`follows_codeSwitch`), by WP-W's
identities (`claim_switchState`, `switchState_before`, `Prover.messageWeight_eq`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Complete
open LeanVM.Prover (Script)
open LeanPcs.Prover (SwitchRandomness levelLanes laneWeights messageWeight encodeNext)
open Finset

/-- **The lane polynomial at a leaf**, `P_lane(x)`. -/
def lanePoly (level : Level) (lane : List E) (x : Nat) : E :=
  novelEval (toCoefficientOrder level lane) (subspaceAtLeaf level x)

/-- **The lanes of an opened leaf**, as the verifier reads them: one word a lane at level `0`,
three words a lane after. -/
def leafLanes (index : Nat) (leaf : List K) : List E :=
  if index = 0 then leaf.map ofK else extRow leaf

/-- The query sampler of a level that queries, after a proof of work: it starts with a challenge. -/
theorem sampleQueries_bind_eq_sample {β : Type} (depth count : Nat) (hc : 1 ≤ count)
    (G : List Nat → PcsProgram β) :
    ∃ k, (PcsProgram.lift (sampleQueries depth count)).bind G = .sample k := by
  obtain ⟨c, rfl⟩ : ∃ c, count = c + 1 := ⟨count - 1, by omega⟩
  exact ⟨_, rfl⟩

/-- **A code switch follows the verifier's.** From a state after the rounds of `level`, the folded
weight its weight on `F`, the folded lane `F` the combination of the lanes at the fold challenges,
the claim their pairing, and the level's commitment holding the lanes' polynomials at each leaf: the
prover's code switch meets the verifier's, its commitment the next level's lanes, and the
verifier's new claim the pairing of its new weight with `F ++ r_ood`. -/
theorem follows_codeSwitch {n : Nat} {level next : Level} (hswitch : level.Switch next)
    (hq : 1 ≤ level.queries) (index : Nat) {s : WhirState} (hs : s.After n level)
    {alphas : List E} (halphas : alphas.length = level.fold) (lanes : List (List E))
    (hlen : lanes.length = 2 ^ level.fold) (hlane : ∀ lane ∈ lanes, lane.length = level.laneLen)
    (W' F : Array E) (hW' : W'.toList = (List.range level.laneLen).map (s.denoteFolded level))
    (hF : F.size = level.laneLen)
    (hFfold : ∀ c < level.laneLen, F.toList.getD c 0 =
      ∑ u ∈ range (2 ^ level.fold), (eqKernel alphas).getD u 0 * (lanes.getD u []).getD c 0)
    (hclaim : s.claim = ∑ c ∈ range level.laneLen, s.denoteFolded level c * F.toList.getD c 0)
    (rnd : SwitchRandomness) (hpad : rnd.pad.length = level.padLen) (cs : Commits)
    {rowLen : Nat} {Wl : Word} (hcs : cs[index]? = some (level.logDomain, rowLen, rowLen, Wl))
    (hleaf : ∀ x < 2 ^ level.logDomain, (Wl x).length = rowLen ∧
      leafLanes index (Wl x) = lanes.map (lanePoly level · x)) :
    Follows (fun cs' (a : List (List E) × List (List E)) (b : WhirState × List E) ↦
        cs' = cs ++ [(next.logDomain, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold,
          encodeNext next a.1 rnd.baseCaseMask)] ∧
        a.1 = levelLanes next (F.toList ++ rnd.pad).toArray rnd.nextRandomness ∧
        b.2.length = level.padLen ∧ b.1.Before n next ∧
        a.2 = laneWeights next ((List.range (level.laneLen + level.padLen)).map (b.1.denote next)) ∧
        b.1.claim = ∑ t ∈ range (level.laneLen + level.padLen),
          b.1.denote next t * (F.toList ++ rnd.pad).getD t 0)
      (Prover.codeSwitch level next (W', F) rnd)
      (codeSwitch index level next (eqKernel alphas) s) cs := by
  rw [codeSwitch_eq]
  simp only [Prover.codeSwitch, Script.commitS, Script.bind_eq, PcsProgram.bind_eq',
    PcsProgram.pure_eq', Script.bind, VerifierProgram.readCommitment, PcsProgram.liftM_eq,
    PcsProgram.lift, PcsProgram.bind, Follows]
  set lanes' := levelLanes next (F.toList ++ rnd.pad).toArray rnd.nextRandomness
  set cs1 := cs ++ [(next.logDomain, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold,
    encodeNext next lanes' rnd.baseCaseMask)]
  refine Follows.bind (R' := fun cs' (a b : List E) ↦ cs' = cs1 ∧ a = b ∧
      b.length = level.logLaneLen) (fun cs2 oodPoint b h ↦ ?_) _ _ _
    (follows_lift (cs' := []) cs1 (fun a b h ↦ ⟨rfl, h.2⟩) _ _ (noOpen_sampleChallenges _)
      (Whir.Complete.Follows.sampleN_sampleN [] _))
  obtain ⟨rfl, rfl, hood⟩ := h
  refine Follows.bind (R' := fun cs' (a b : List E) ↦ cs' = cs1 ∧ a = b ∧
      b.length = level.padLen) (fun cs2 betas b h ↦ ?_) _ _ _
    (follows_lift (cs' := []) cs1 (fun a b h ↦ ⟨rfl, h.2⟩) _ _ (noOpen_sampleChallenges _)
      (Whir.Complete.Follows.sampleN_sampleN [] _))
  obtain ⟨rfl, rfl, hbetas⟩ := h
  refine Follows.bind (R' := fun cs' (_ : Unit) (b : E) ↦ cs' = cs1 ∧
      b = dot (eqKernel oodPoint) F.toList + dot betas rnd.pad) (fun cs2 _ oodValue h ↦ ?_) _ _ _
    (follows_lift (cs' := []) cs1 (fun a b h ↦ ⟨rfl, h.2⟩) _ _ (fun _ ↦ noOpen_ret _)
      (Whir.Complete.Follows.sendE_readE _ []))
  obtain ⟨rfl, rfl⟩ := h
  simp only [Script.grindBits, VerifierProgram.grindProofOfWork, Whir.queryGrindingBits,
    OfNat.ofNat_ne_zero, ↓reduceIte, PcsProgram.lift, Script.bind, PcsProgram.bind, Follows]
  refine ⟨sampleQueries_bind_eq_sample _ _ hq _, ?_⟩
  refine Follows.bind (R' := fun cs' (a b : List Nat) ↦ cs' = cs1 ∧ a = b ∧
      ∀ q ∈ b, q < 2 ^ level.logDomain) (fun cs2 queries b h ↦ ?_) _ _ _
    (follows_lift (cs' := []) cs1 (fun a b h ↦ ⟨rfl, h.2⟩) _ _ (noOpen_sampleQueriesAux _ _ _)
      (follows_sampleQueries _ _ []))
  obtain ⟨rfl, rfl, hqs⟩ := h
  simp only [Script.sampleE, VerifierProgram.sampleChallenge, Script.queryS,
    VerifierProgram.queryOpenings, PcsProgram.lift, Script.bind, PcsProgram.bind, Follows]
  intro lam
  have hcs1 : cs1[index]? = some (level.logDomain, rowLen, rowLen, Wl) := by
    simp only [cs1, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hcs).1, hcs]
  refine ⟨_, hcs1, fun q hq ↦ ⟨hqs q hq, (hleaf q (hqs q hq)).1.ge, ?_⟩, ?_⟩
  · dsimp only
    rw [Nat.sub_self, List.replicate_zero, List.nil_append, List.take_of_length_le
      (hleaf q (hqs q hq)).1.le]
  · show _ = _ ∧ _
    have hFlen : F.toList.length = level.laneLen := by simp [hF]
    have hbatched : sumE (List.zipWith (fun leaf queryWeight ↦ queryWeight *
        dot (eqKernel alphas) (if index = 0 then List.map ofK leaf else extRow leaf))
        (List.map Wl queries) (powers lam queries.length)) =
        weightedSum (powers lam queries.length) queries fun x ↦
          novelEval (toCoefficientOrder level F.toList) (subspaceAtLeaf level x) := by
      rw [List.zipWith_map_left, sumE_zipWith_eq_weightedSum]
      refine weightedSum_congr _ _ fun x hx ↦ ?_
      have hl := (hleaf x (hqs x hx)).2
      simp only [leafLanes] at hl
      rw [hl]
      exact dot_novelEval_toCoefficientOrder level _ lanes F.toList _ hlane hFlen
        (by rw [length_eqKernel, halphas, hlen]) (fun c hc ↦ by rw [hlen]; exact hFfold c hc)
    refine ⟨rfl, rfl, hbetas, switchState_before hs hswitch hood hbetas _ _ _, ?_, ?_⟩
    · rw [hW', Prover.messageWeight_eq hs hswitch hood hbetas]
    · rw [hbatched]
      exact claim_switchState hs hswitch hood hbetas lam queries hFlen hpad hclaim rfl rfl

end LeanPcs.Complete

end
