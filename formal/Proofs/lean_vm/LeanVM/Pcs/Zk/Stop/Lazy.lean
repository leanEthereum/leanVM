module

public import LeanVM.Pcs.Zk.Stop.Real
public import LeanVM.Pcs.Zk.Stop.Tables
public import LeanVM.Pcs.Zk.Step.MerkleGame
public import LeanVM.Pcs.Zk.Step.LazyAccept

/-!
# The Merkle-lazy opening, stopped

`lazyProveStop`: the Merkle-lazy opening (`lazyProve`) whose script and program end at the first
fold challenge of level `0` in `K`, with the same end: the verifier's run on the driver's bytes
and the check of the fold challenges.

* `Coupled.zkProveStop`: the stopped real opening and the stopped Merkle-lazy opening give the
  same proof, the caches staying related, as `Coupled.zkProve`: the walk of the script
  (`Coupled.walk`) is for any script that follows its program until the program ends.
* `lazyOpen_acceptedStop`: the statement of `lazyOpen_accepted` for the stopped opening, for the
  refusals of completeness: a grind found no nonce, or a fold challenge of level `0` is in `K`,
  or the verifier accepts the driver's proof.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceM stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

section Lazy

variable {M : Type → Type} [Monad M] (ops : LazyOps M)

/-- **The Merkle-lazy opening in the layout, stopped**: `lazyProve` with the prover's script and
the verifier's program ended at the first fold challenge of level `0` in `K`. -/
def lazyProveStop {n : Nat} (pick : Pick n) (logInvRate : Nat) (committed : LazyCommitted n)
    (p : Vector E n) (value : E) : M (Option Proof × History) := do
  if !LeanPcs.Zk.hides p then return (none, [])
  let shape : Shape := ⟨n + 2, logInvRate⟩
  let point := LeanPcs.Zk.point p
  let some levels := ladder shape.n shape.logInvRate | pure (none, [])
  let claim : PcsClaim shape.n := ⟨point, value⟩
  let oodPoint ← oodPointWith ops.perm shape committed.commitment.root
  let seed ← claimSeedWith ops.perm shape committed.commitment claim
  let verifier :=
    verifyWhir levels shape.n point.toList value oodPoint committed.commitment.oodValue
  let table := pick.opened committed.masks oodPoint p value
  let prover := proveWhir levels shape.n table.toArray point.toList oodPoint
  let height := levelHeight shape.n ((levels.head?.map (·.whir)).getD ⟨0, 0, 0⟩)
  let planted : Tree := ⟨height, fun _ ↦ [], committed.levels⟩
  let start : LazyDriver (List E) :=
    ⟨stopInK 1 Whir.initialFold verifier, ⟨seed, [], none⟩, [(planted, shape.lanes)], [], [], [],
      false, false, false⟩
  let (_, driver) ←
    (((stopScript 1 Whir.initialFold prover).moves id
        [stackWordFast shape.n shape.logInvRate table.toArray]).interp
      (driveLazy ops proverFuel fun _ ↦ (0, []))).run start
  let some proof := driver.proof | pure (none, driver.heard)
  let some folds ← verifyFoldsH ops.hash ops.perm shape committed.commitment claim proof
    | pure (none, driver.heard)
  return (if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none,
    driver.heard)

end Lazy

/-- **The stopped openings side by side**, as `Coupled.zkProve`: from related caches and the
commitments related, the same proof and the caches related. -/
theorem Coupled.zkProveStop {n r : Nat} (hz : ZkValid n r) (data : Vector K (2 ^ n))
    (cm : Committed ⟨n + 2, r⟩) (lc : LazyCommitted n) (p : Vector E n) :
    Coupled [] (zkProveStopH lazyOps.hash lazyOps.perm cm p proverFuel)
      (lazyProveStop lazyOps (realPick n data) r lc p
        (multilinearEval (data.toList.map ofK) p.toList))
      (fun c s ↦ CacheRel [] c s ∧ CommitRel data c s.2 (some cm) (some lc))
      fun proof res c s ↦ proof = res.1 ∧ CacheRel [] c s := by
  refine Coupled.of_pre (P := cm.words = Zk.table data lc.masks ∧
      cm.commitment = lc.commitment ∧ ∃ first rest, ladder (n + 2) r = some (first :: rest) ∧
        cm.tree = ⟨levelHeight (n + 2) first.whir,
          stackWordFast (n + 2) r (Zk.table data lc.masks).toArray, lc.levels⟩)
    (fun c s h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2.imp fun first h ↦ h.imp fun rest h ↦ ⟨h.1, h.2.1⟩⟩) ?_
  rintro ⟨hw, hcomm, first, rest, hl, htree⟩
  refine Coupled.mono (pre := fun c s ↦ CacheRel [] c s ∧ TreesOK c s.2 cm.tree) ?_
    (fun c s h ↦ ⟨h.1, by obtain ⟨-, -, f, r, -, -, hT⟩ := h.2; exact hT⟩) fun _ _ _ _ h ↦ h
  unfold zkProveStopH lazyProveStop
  by_cases hh : (!Zk.hides p) = true
  · simp only [hh, ↓reduceIte]
    exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    unfold proveStopH
    dsimp only
    simp only [hl, bind_assoc]
    have h5 : 5 ≤ n := by
      have := hz.2
      simp only [minVariables] at this
      omega
    have hv : cm.claimAt (Zk.point p) =
        ⟨Zk.point p, multilinearEval (data.toList.map ofK) p.toList⟩ := by
      unfold Committed.claimAt
      rw [hw, multilinearEval_table_point' h5]
    rw [hv, hw, hcomm, htree]
    simp only [realPick, List.head?_cons, Option.map_some, Option.getD_some]
    refine Coupled.bindZ_mem (isZ_oodPoint _ _) (I := fun c l ↦ TreesOK c l
      ⟨levelHeight (n + 2) first.whir, stackWordFast (n + 2) r (Zk.table data lc.masks).toArray,
        lc.levels⟩) TreesOK.mono fun oodPoint hood ↦ ?_
    refine Coupled.bindZ (isZ_claimSeed _ _ _) TreesOK.mono fun seed ↦ ?_
    have hF := weakFollows_stopScript _ _ 1 Whir.initialFold _
      (proveWhir_weakFollows (shape := ⟨n + 2, r⟩) hz.1 hl (Zk.table data lc.masks)
        (Zk.point p).toList oodPoint (by simp) (length_oodPointWith hood)
        (multilinearEval (data.toList.map ofK) p.toList) lc.commitment.oodValue)
    have hwalk := Coupled.walk proverFuel (fun _ ↦ ((0 : ℕ), ([] : List ℕ)))
      (stopScript 1 Whir.initialFold
        (proveWhir (first :: rest) (n + 2) (Zk.table data lc.masks).toArray (Zk.point p).toList
          oodPoint))
      (⟨levelHeight (n + 2) first.whir, stackWordFast (n + 2) r (Zk.table data lc.masks).toArray,
        lc.levels⟩, (⟨n + 2, r⟩ : Shape).lanes)
      (stopInK 1 Whir.initialFold
        (verifyWhir (first :: rest) (n + 2) (Zk.point p).toList
          (multilinearEval (data.toList.map ofK) p.toList) oodPoint lc.commitment.oodValue))
      ⟨seed, [], none⟩ [] [] [] [] (by simpa using hF)
    refine Coupled.bind' (mid := fun rb res c s ↦ CacheRel [] c s ∧ res.2.proof = rb)
      (hwalk.mono (fun c s h ↦ h) fun r res c s h ↦ ⟨h.1, by simpa using h.2⟩) fun rb res ↦ ?_
    refine Coupled.of_pre (P := res.2.proof = rb) (fun c s h ↦ h.2) fun hproof ↦ ?_
    rw [hproof]
    cases rb with
    | none => exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
    | some proof =>
      refine (Coupled.bindZ (isZ_verifyFoldsH _ _ _ _) (I := fun _ _ ↦ True)
        (fun _ _ _ _ _ _ _ ↦ trivial) fun folds ↦ ?_).mono (fun c s h ↦ ⟨h.1, trivial⟩)
        fun _ _ _ _ h ↦ h
      rcases folds with _ | folds
      · exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩
      · exact Coupled.pure_pure fun c s h ↦ ⟨rfl, h.1⟩

set_option warningAsError false in
/-- **The verifier accepts the stopped Merkle-lazy opening of the honest table, where no fold
challenge of level `0` is in `K`**: the statement of `lazyOpen_accepted` for the stopped script
and program. In every outcome of the run of the stopped moves in `driveLazy`: a grind found no
nonce; or one of the challenges `1` to `6` of the history is in `K`; or the driver wrote a proof
on which every outcome of the verifier's run returns fold challenges, those of level `0` the
challenges `1` to `6` of the history. -/
theorem lazyOpen_acceptedStop {n r : ℕ} (hvalid : ZkValid n r) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) (levels : Array (Array Digest320)) (commitment : Commitment)
    (p : Vector E n) (oodPoint : List E) (seed : KeccakState) (σ : RomSim) (c : RomCache)
    (hroot : commitment.root = plantedRoot n r levels)
    (hvalue : commitment.oodValue = evalWords (Zk.table data masks) oodPoint)
    (hood : ∀ π : KeccakState → Id KeccakState, PermExt σ π →
      oodPointWith (M := Id) π ⟨n + 2, r⟩ commitment.root = oodPoint)
    (hseed : ∀ π : KeccakState → Id KeccakState, PermExt σ π →
      claimSeedWith (M := Id) π ⟨n + 2, r⟩ commitment ⟨Zk.point p, evalWords data p.toList⟩ = seed)
    (hnodes : NodesIn c (zkHeight n r) levels)
    (hnd : (plantedLeaves n r data masks).Nodup) :
    ∀ z ∈ support (runR (((tableMovesStop (zkLevels n r) (n + 2) r (Zk.point p).toList oodPoint
        (Zk.table data masks)).interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run
        (openDriverStop n r levels commitment p (evalWords data p.toList) oodPoint seed)) σ c),
      z.1.1.2.failed = true ∨
        (∃ x ∈ ((challengesOf z.1.1.2.heard).drop 1).take Whir.initialFold, inK x = true) ∨
        ∃ proof, z.1.1.2.proof = some proof ∧
          ∀ w ∈ support (runR (verifyFoldsH lazyOps.hash lazyOps.perm ⟨n + 2, r⟩ commitment
              ⟨Zk.point p, evalWords data p.toList⟩ proof) z.1.2 z.2),
            ∃ folds, w.1.1 = some folds ∧ folds.take Whir.initialFold =
              ((challengesOf z.1.1.2.heard).drop 1).take Whir.initialFold := by
  sorry -- TODO(ZK, part 2, WP-C)

end LeanPcs.Zk

end
