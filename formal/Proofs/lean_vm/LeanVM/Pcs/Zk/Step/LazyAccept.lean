module

public import LeanVM.Pcs.Zk.Step.LazyWalk
public import LeanVM.Pcs.Zk.Step.M2Defs
public import LeanVM.Pcs.Zk.Step.Strategy
public import LeanVM.Pcs.Complete.Deterministic
public import LeanVM.Pcs.Complete.ZkRefusalEmbed

/-!
# The verifier accepts the Merkle-lazy opening of the honest table

In the Merkle-lazy world on the honest table, the verifier's run inside the opening accepts the
proof the driver wrote, unless a grind found no nonce, and its fold challenges of level `0` are
the challenges `1` to `6` of the history of the prover's moves. So the opening is none only if
one of those six challenges is in `K`.

Two events are excepted, each of small probability. The simulator of the permutation answers a
forward call another way after an inverse call drew the state of that call (`SrcNodup` fails at
the end of the run): the out-of-domain point of the opening is then not the committed one. Two
leaves of the committed table have the same bytes (`plantedLeaves` has a duplicate): the planted
tree gives them two digests, and `H`, programmed at both, holds one.

* `lazyOpen_accepted`: the opening, from a state of the oracles that holds the nodes of the
  planted tree and answers the out-of-domain point and the seed.
* `attempt_end`, `gameStrategy_end`: the game's strategy in the environment of
  `Step/Strategy.lean`, then its end: the distinguisher decides on a proof that is none, on a
  point that hides the data, only for one of the causes of `OpenCause`.
* `refusal_causes`: for the distinguisher that counts the refusals
  (`Complete.refusalDistinguisher`), the bit is false only if every commitment was refused or
  for one of those causes.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd (laneBits)
open LeanVM.Prover (Script findNonceM stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec

/-! ## The opening -/

/-- **The verifier accepts the Merkle-lazy opening of the honest table.** On a layout that is
admitted, from a state of the oracles whose cache holds the nodes of the planted tree, and that
answers the out-of-domain point of the commitment's root and the seed of the claim, the committed
value the table's at that point, and no two leaves of the table having the same bytes: in every
outcome of the run of the prover's moves in `driveLazy`, a grind found no nonce, or the driver
wrote a proof on which every outcome of the verifier's run returns fold challenges, those of
level `0` the challenges `1` to `6` of the history. -/
theorem lazyOpen_accepted {n r : ℕ} (hvalid : ZkValid n r) (data : Vector K (2 ^ n))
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
    ∀ z ∈ support (runR (((tableMoves (zkLevels n r) (n + 2) r (Zk.point p).toList oodPoint
        (Zk.table data masks)).interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run
        (openDriver n r levels commitment p (evalWords data p.toList) oodPoint seed)) σ c),
      z.1.1.2.failed = true ∨ ∃ proof, z.1.1.2.proof = some proof ∧
        ∀ w ∈ support (runR (verifyFoldsH lazyOps.hash lazyOps.perm ⟨n + 2, r⟩ commitment
            ⟨Zk.point p, evalWords data p.toList⟩ proof) z.1.2 z.2),
          ∃ folds, w.1.1 = some folds ∧ folds.take Whir.initialFold =
            ((challengesOf z.1.1.2.heard).drop 1).take Whir.initialFold := by
  intro z hz
  obtain ⟨first, rest, hl, -, -, -, hq⟩ := LeanPcs.Complete.exists_ladder hvalid.1
  obtain ⟨first', rest', hl', hfold, -⟩ := ladder_zkValid hvalid
  obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj (hl'.symm.trans hl))
  have hzl : zkLevels n r = first' :: rest' := by simp only [zkLevels, hl', Option.getD_some]
  have hzh : zkHeight n r = levelHeight (n + 2) first'.whir := by
    simp only [zkHeight, zkLevels, hl', Option.getD_some, List.head?_cons, Option.map_some]
  have hheight : zkHeight n r = n - 4 + r := hzh.trans (levelHeight_first hvalid hl')
  have hn : 16 ≤ n := by
    have := hvalid.2
    simp only [Zk.minVariables] at this
    omega
  obtain ⟨-, π₀, -, hπ₀⟩ := exists_ext σ c
  have holen : oodPoint.length = n + 2 := by
    rw [← hood π₀ hπ₀]
    exact LeanPcs.Complete.length_oodPointWith π₀ ⟨n + 2, r⟩ commitment.root
  have hshape : RowShaped (2 ^ laneBits) (2 ^ laneBits)
      (stackWordFast (n + 2) r (Zk.table data masks).toArray) :=
    LeanPcs.Complete.rowShaped_word0 (shape := ⟨n + 2, r⟩) hvalid.1 (Zk.table data masks)
  have hlen : ∀ x, (leafBytesOf ⟨zkHeight n r,
      stackWordFast (n + 2) r (Zk.table data masks).toArray, levels⟩ x).length = 512 := by
    intro x
    show ((stackWordFast (n + 2) r (Zk.table data masks).toArray x).flatMap K.toBytes).length = 512
    rw [length_flatMap_toBytes, hshape.wellShaped x]
    rfl
  have hclash : ∀ x < 2 ^ zkHeight n r, ∀ x' < 2 ^ zkHeight n r,
      leafBytesOf ⟨zkHeight n r, stackWordFast (n + 2) r (Zk.table data masks).toArray, levels⟩ x =
        leafBytesOf ⟨zkHeight n r, stackWordFast (n + 2) r (Zk.table data masks).toArray, levels⟩
          x' →
      leafDigestOf ⟨zkHeight n r, stackWordFast (n + 2) r (Zk.table data masks).toArray, levels⟩
          x =
        leafDigestOf ⟨zkHeight n r, stackWordFast (n + 2) r (Zk.table data masks).toArray, levels⟩
          x' := by
    intro x hx x' hx' he
    rw [hheight] at hx hx'
    have hinj := List.inj_on_of_nodup_map (f := fun x ↦
      (stackWordFast (n + 2) r (Zk.table data masks).toArray x).flatMap K.toBytes)
      (l := List.range (2 ^ (n - 4 + r))) hnd
    rw [hinj (List.mem_range.mpr hx) (List.mem_range.mpr hx') he]
  have hF : LeanVM.Protocol.Whir.Complete.Follows (fun _ _ _ ↦ True)
      (proveWhir (first' :: rest') (n + 2) (Zk.table data masks).toArray (Zk.point p).toList
        oodPoint)
      (verifyWhir (first' :: rest') (n + 2) (Zk.point p).toList (evalWords data p.toList)
        oodPoint commitment.oodValue)
      (cmts ⟨zkHeight n r, stackWordFast (n + 2) r (Zk.table data masks).toArray, levels⟩
        (2 ^ laneBits) []) := by
    have h := LeanPcs.Complete.follows_verifyWhir (shape := ⟨n + 2, r⟩) hvalid.1 hl'
      (Zk.table data masks) (Zk.point p).toList oodPoint (by simp) holen
    have hcm : cmts ⟨zkHeight n r, stackWordFast (n + 2) r (Zk.table data masks).toArray, levels⟩
        (2 ^ laneBits) [] =
        [(n + 2 - laneBits + r, 2 ^ laneBits,
          stackWordFast (n + 2) r (Zk.table data masks).toArray)] := by
      show [(zkHeight n r, 2 ^ laneBits, stackWordFast (n + 2) r (Zk.table data masks).toArray)] = _
      rw [hheight, show n - 4 + r = n + 2 - laneBits + r by show n - 4 + r = n + 2 - 6 + r; omega]
    rw [multilinearEval_table_point' (by omega) data masks p] at h
    rw [hcm, hvalue]
    exact h
  have hM := LeanPcs.Complete.moves_verifyWhir (B := Whir.queryGrindingBits) le_rfl
    (first' :: rest') hq (n + 2) (Zk.point p).toList (evalWords data p.toList) oodPoint
    commitment.oodValue
  have hT := tracks_verifyWhir (p := fun w ↦ 8 * w ≠ 512)
    (fun f ↦ by show 8 * (3 * 2 ^ f) ≠ 512; omega) first' rest' hfold (n + 2)
    (Zk.point p).toList (evalWords data p.toList) oodPoint commitment.oodValue
  unfold tableMoves openDriver at hz
  rw [hzl] at hz
  rcases lazyWalk proverFuel (fun _ ↦ (0, []))
      ⟨zkHeight n r, stackWordFast (n + 2) r (Zk.table data masks).toArray, levels⟩
      (2 ^ laneBits) (⟨n + 2, r⟩ : Shape).lanes 512 hshape hlen (by norm_num) hclash
      (verifyWhir (first' :: rest') (n + 2) (Zk.point p).toList (evalWords data p.toList)
        oodPoint commitment.oodValue)
      (proveWhir (first' :: rest') (n + 2) (Zk.table data masks).toArray (Zk.point p).toList
        oodPoint) ⟨seed, [], none⟩ [] [] [] [] σ c hF hM hT (.inl rfl) hnodes
      (fun b hb ↦ absurd hb List.not_mem_nil) z hz with
    hfail | ⟨he, -, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
  · exact Or.inl hfail
  · refine Or.inr ⟨F ++ Bk, ?_, fun w hw ↦ ?_⟩
    · rw [LazyDriver.proof, hnf, hfront, hback]
      simp
    · obtain ⟨he', hc', hfz⟩ := (isHP_verifyFoldsH ⟨n + 2, r⟩ commitment
        ⟨Zk.point p, evalWords data p.toList⟩ (F ++ Bk)).frozen z.1.2 z.2 w hw
      obtain ⟨H, π, hH, hπ⟩ := exists_ext w.1.2 w.2
      have hπσ : PermExt σ π := (hπ.mono he').mono he
      have hrun' := hrun H π (hH.mono hc') (hπ.mono he')
      have hroots : vRoots ⟨zkHeight n r, stackWordFast (n + 2) r (Zk.table data masks).toArray,
          levels⟩ (2 ^ laneBits) (⟨n + 2, r⟩ : Shape).lanes [] =
          [(commitment.root, levelHeight (n + 2) first'.whir, (⟨n + 2, r⟩ : Shape).lanes,
            (⟨n + 2, r⟩ : Shape).lanes)] := by
        show [(plantedRoot n r levels, zkHeight n r, (⟨n + 2, r⟩ : Shape).lanes,
          (⟨n + 2, r⟩ : Shape).lanes)] = _
        rw [← hroot, hzh]
      rw [hroots, ← hood π hπσ, ← hseed π hπσ] at hrun'
      refine ⟨a, ?_, hQ⟩
      rw [← hfz H π hH hπ]
      unfold verifyFoldsH
      simp only [hl']
      have key : ∀ o : Option (List E × PcsState), o = some (a, st) →
          (match o with
            | some (folds, s) => if s.proof.isEmpty then some folds else none
            | none => none) = some a := by
        rintro _ rfl
        simp [hst]
      exact key _ hrun'

end LeanPcs.Zk

end
