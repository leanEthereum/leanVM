module

public import LeanVM.Pcs.Zk.Stop.LazyWalk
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

* `lazyOpen_accepted`: the driver's run and the verifier's, from a state of the oracles that holds
  the nodes of the planted tree and answers the out-of-domain point and the seed.
* `lazyProve_accepted`: the same of `lazyProve`, whose history is that of the driver's last state.
  `lazyEnd_none`: the end of an opening of `Step/Strategy.lean` is none only for a failed grind
  or a fold challenge of level `0` in `K`.
* `attempt_end`, `gameStrategy_end`: the game's strategy in the environment of
  `Step/Strategy.lean`, then its end: the distinguisher decides on a proof that is none, on a
  point that hides the data, only for one of the causes of `OpenCause`.
* `refusal_causes`, `prEvent_refusal_le`: for the distinguisher that counts the refusals
  (`Complete.refusalDistinguisher`), the bit is false only if every commitment was refused or
  for one of those causes, so the world says `false` at most as often as the strategy's run ends
  with a cause (`refusalCauses`).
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

/-- **The verifier accepts the stopped Merkle-lazy opening of the honest table, where no fold
challenge of level `0` is in `K`**: the statement of `lazyOpen_accepted` for the stopped script
and program. In every outcome of the run of the stopped moves in `driveLazy`: a grind found no
nonce; or one of the challenges `1` to `6` of the history is in `K`; or the driver wrote a proof
on which every outcome of the verifier's run returns fold challenges, those of level `0` the
challenges `1` to `6` of the history. -/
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
      z.1.1.2.failed = true ∨
        (∃ x ∈ ((challengesOf z.1.1.2.heard).drop 1).take Whir.initialFold, inK x = true) ∨
        ∃ proof, z.1.1.2.proof = some proof ∧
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
  rcases lazyWalkStop proverFuel (fun _ ↦ (0, [])) 1 Whir.initialFold
      ⟨zkHeight n r, stackWordFast (n + 2) r (Zk.table data masks).toArray, levels⟩
      (2 ^ laneBits) (⟨n + 2, r⟩ : Shape).lanes 512 hshape hlen (by norm_num) hclash
      (verifyWhir (first' :: rest') (n + 2) (Zk.point p).toList (evalWords data p.toList)
        oodPoint commitment.oodValue)
      (proveWhir (first' :: rest') (n + 2) (Zk.table data masks).toArray (Zk.point p).toList
        oodPoint) 1 Whir.initialFold ⟨seed, [], none⟩ [] [] [] [] σ c (by simp [challengesOf])
      (by simp [challengesOf]) (by simp [challengesOf]) hF hM hT (.inl rfl) hnodes
      (fun b hb ↦ absurd hb List.not_mem_nil) z hz with
    hfail | hK | ⟨he, -, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
  · exact Or.inl hfail
  · exact Or.inr (Or.inl hK)
  · refine Or.inr (Or.inr ⟨F ++ Bk, ?_, fun w hw ↦ ?_⟩)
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

/-- **A tree planted and the out-of-domain point of its root, in the run**: the cache holds the
tree's nodes, and the simulator answers the first point. -/
theorem mem_support_runR_plantStep {n r : ℕ} {σ : RomSim} {c : RomCache}
    {y : ((Array (Array Digest320) × List E × List E) × RomSim) × RomCache}
    (hy : y ∈ support (runR (plantStep n r) σ c)) :
    NodesIn y.2 (zkHeight n r) y.1.1.1 ∧ ∀ π : KeccakState → Id KeccakState, PermExt y.1.2 π →
      oodPointWith (M := Id) π ⟨n + 2, r⟩ (plantedRoot n r y.1.1.1) = y.1.1.2.1 := by
  rw [plantStep, runR_bind, mem_support_bind_iff] at hy
  obtain ⟨y₁, hy₁, hy⟩ := hy
  rw [runR_bind, mem_support_bind_iff] at hy
  obtain ⟨y₂, hy₂, hy⟩ := hy
  rw [runR_bind, mem_support_bind_iff] at hy
  obtain ⟨y₃, hy₃, hy⟩ := hy
  rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  have hN := mem_support_runR_plantLevels (zkHeight n r) hy₁
  obtain ⟨-, hc₂, hf₂⟩ := (isHP_oodPoint ⟨n + 2, r⟩ (plantedRoot n r y₁.1.1)).frozen_perm
    y₁.1.2 y₁.2 y₂ hy₂
  obtain ⟨he₃, hc₃, -⟩ := (isHP_oodPoint ⟨n + 2, r⟩ (plantedRoot n r y₁.1.1)).frozen_perm
    y₂.1.2 y₂.2 y₃ hy₃
  exact ⟨fun l hl j hj ↦ hc₃ (hc₂ (hN l hl j hj)), fun π hπ ↦ hf₂ π (hπ.mono he₃)⟩

/-- **The start of an opening, in the run**: the oracles keep what they held, and the simulator
answers the out-of-domain point and the seed. -/
theorem mem_support_runR_openStep {n r : ℕ} {commitment : Commitment} {p : Vector E n} {value : E}
    {σ : RomSim} {c : RomCache} {y : ((List E × KeccakState) × RomSim) × RomCache}
    (hy : y ∈ support (runR (openStep n r commitment p value) σ c)) :
    c ≤ y.2 ∧ EdgesLe σ y.1.2 ∧
      (∀ π : KeccakState → Id KeccakState, PermExt y.1.2 π →
        oodPointWith (M := Id) π ⟨n + 2, r⟩ commitment.root = y.1.1.1) ∧
      ∀ π : KeccakState → Id KeccakState, PermExt y.1.2 π →
        claimSeedWith (M := Id) π ⟨n + 2, r⟩ commitment ⟨Zk.point p, value⟩ = y.1.1.2 := by
  rw [openStep, runR_bind, mem_support_bind_iff] at hy
  obtain ⟨y₁, hy₁, hy⟩ := hy
  rw [runR_bind, mem_support_bind_iff] at hy
  obtain ⟨y₂, hy₂, hy⟩ := hy
  rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  obtain ⟨he₁, hc₁, hf₁⟩ := (isHP_oodPoint ⟨n + 2, r⟩ commitment.root).frozen_perm σ c y₁ hy₁
  obtain ⟨he₂, hc₂, hf₂⟩ := (isHP_claimSeed ⟨n + 2, r⟩ commitment
    ⟨Zk.point p, value⟩).frozen_perm y₁.1.2 y₁.2 y₂ hy₂
  exact ⟨hc₁.trans hc₂, he₁.trans he₂, fun π hπ ↦ hf₁ π (hπ.mono he₂), hf₂⟩

/-- **The Merkle-lazy opening of the honest table** (`lazyProve`), at a point that hides the data,
on an admitted layout, from a state of the oracles whose cache holds the nodes of the planted
tree and that answers the out-of-domain point `first` of the commitment's root, the committed
value the table's at `first`, no two leaves of the table having the same bytes. In every outcome
the history is that of a last state of the driver in which a grind found no nonce, the opening
none; or in which one of the six fold challenges of level `0`, the challenges `1` to `6` of the
history, is in `K`; or which holds a proof, the opening that proof unless one of them is in `K`. -/
theorem lazyProve_accepted {n r : ℕ} (hvalid : ZkValid n r) (data : Vector K (2 ^ n))
    (committed : LazyCommitted n) (p : Vector E n) (first : List E) (σ : RomSim) (c : RomCache)
    (hh : Zk.hides p = true)
    (hroot : committed.commitment.root = plantedRoot n r committed.levels)
    (hvalue : committed.commitment.oodValue = evalWords (Zk.table data committed.masks) first)
    (hfirst : ∀ π : KeccakState → Id KeccakState, PermExt σ π →
      oodPointWith (M := Id) π ⟨n + 2, r⟩ committed.commitment.root = first)
    (hnodes : NodesIn c (zkHeight n r) committed.levels)
    (hnd : (plantedLeaves n r data committed.masks).Nodup) :
    ∀ z ∈ support (runR (lazyProve lazyOps (realPick n data) r committed p
        (evalWords data p.toList)) σ c),
      ∃ driver : LazyDriver (List E), z.1.1.2 = driver.heard ∧
        ((driver.failed = true ∧ z.1.1.1 = none) ∨
          (∃ x ∈ ((challengesOf driver.heard).drop 1).take Whir.initialFold, inK x = true) ∨
          ∃ proof, driver.proof = some proof ∧ z.1.1.1 =
            if (((challengesOf driver.heard).drop 1).take Whir.initialFold).all
              fun x ↦ !inK x then some proof else none) := by
  intro z hz
  obtain ⟨lv, rest, hl, -⟩ := ladder_zkValid hvalid
  have hzl : zkLevels n r = lv :: rest := by simp only [zkLevels, hl, Option.getD_some]
  have e : lazyProve lazyOps (realPick n data) r committed p (evalWords data p.toList) =
      openStep n r committed.commitment p (evalWords data p.toList) >>= fun w ↦
        ((tableMoves (zkLevels n r) (n + 2) r (Zk.point p).toList w.1
          (Zk.table data committed.masks)).interp
            (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run
              (openDriver n r committed.levels committed.commitment p (evalWords data p.toList)
                w.1 w.2) >>= fun d ↦
          match d.2.proof with
          | none => pure (none, d.2.heard)
          | some proof =>
            verifyFoldsH lazyOps.hash lazyOps.perm ⟨n + 2, r⟩ committed.commitment
              ⟨Zk.point p, evalWords data p.toList⟩ proof >>= fun folds ↦
              match folds with
              | none => pure (none, d.2.heard)
              | some folds =>
                pure (if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof
                  else none, d.2.heard) := by
    unfold lazyProve
    simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl, bind_assoc, pure_bind,
      openStep, openDriver, tableMoves, zkHeight, hzl, realPick]
    refine bind_congr fun oodPoint ↦ bind_congr fun seed ↦ bind_congr fun d ↦ ?_
    cases d.2.proof with
    | none => rfl
    | some proof => exact bind_congr fun folds ↦ by cases folds <;> rfl
  rw [e, runR_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [runR_bind, mem_support_bind_iff] at hz
  obtain ⟨y₃, hy₃, hz⟩ := hz
  obtain ⟨hc₁, hle, hood, hseed⟩ := mem_support_runR_openStep hy
  obtain ⟨-, π, -, hπ⟩ := exists_ext y.1.2 y.2
  have hsame : first = y.1.1.1 := (hfirst π (hπ.mono hle)).symm.trans (hood π hπ)
  have hacc := lazyOpen_accepted hvalid data committed.masks committed.levels
    committed.commitment p y.1.1.1 y.1.1.2 y.1.2 y.2 hroot (by rw [← hsame]; exact hvalue) hood
    hseed (fun l hl' j hj ↦ hc₁ (hnodes l hl' j hj)) hnd y₃ hy₃
  refine ⟨y₃.1.1.2, ?_⟩
  cases hpr : y₃.1.1.2.proof with
  | none =>
    simp only [hpr, runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨rfl, Or.inl ⟨?_, rfl⟩⟩
    by_contra hnf
    simp [LazyDriver.proof, hnf] at hpr
  | some proof =>
    simp only [hpr] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rcases hacc with hfail | hK | ⟨proof', hproof', hacc⟩
    · simp [LazyDriver.proof, hfail] at hpr
    · refine ⟨?_, Or.inr (Or.inl hK)⟩
      rcases hw1 : w.1.1 with _ | folds <;>
        simp only [hw1, runR_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> rfl
    · obtain rfl : proof' = proof := Option.some.inj (hproof'.symm.trans hpr)
      obtain ⟨folds, hfolds, htake⟩ := hacc w hw
      rw [hfolds] at hz
      simp only [runR_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, Or.inr (Or.inr ⟨proof', rfl, by rw [htake]⟩)⟩

/-- **The end of an opening the verifier accepts**: if a grind found no nonce, or one of the six
fold challenges of level `0`, the challenges `1` to `6` of the history, is in `K`, or the
verifier's run on the driver's proof returns fold challenges, those of level `0` the challenges
`1` to `6` of the history, then the opening is none only if a grind found no nonce or one of those
six challenges is in `K`. -/
theorem lazyEnd_none {n r : ℕ} {commitment : Commitment} {p : Vector E n} {value : E}
    {driver : LazyDriver (List E)} {σ : RomSim} {c : RomCache}
    (hacc : driver.failed = true ∨
      (∃ x ∈ ((challengesOf driver.heard).drop 1).take Whir.initialFold, inK x = true) ∨
      ∃ proof, driver.proof = some proof ∧
      ∀ w ∈ support (runR (verifyFoldsH lazyOps.hash lazyOps.perm ⟨n + 2, r⟩ commitment
          ⟨Zk.point p, value⟩ proof) σ c),
        ∃ folds, w.1.1 = some folds ∧ folds.take Whir.initialFold =
          ((challengesOf driver.heard).drop 1).take Whir.initialFold) :
    ∀ u ∈ support (runR (lazyEnd n r commitment p value driver) σ c), u.1.1 = none →
      driver.failed = true ∨
        ∃ x ∈ ((challengesOf driver.heard).drop 1).take Whir.initialFold, inK x = true := by
  intro u hu hnone
  rcases hacc with hfail | hK | ⟨proof, hproof, hacc⟩
  · exact Or.inl hfail
  · exact Or.inr hK
  · simp only [lazyEnd, hproof] at hu
    rw [runR_bind, mem_support_bind_iff] at hu
    obtain ⟨w, hw, hu⟩ := hu
    obtain ⟨folds, hfolds, htake⟩ := hacc w hw
    rw [hfolds] at hu
    simp only [runR_pure, support_pure, Set.mem_singleton_iff] at hu
    rw [hu] at hnone
    by_cases hall : ((folds.take Whir.initialFold).all fun x ↦ !inK x) = true
    · simp [hall] at hnone
    · rw [List.all_eq_true] at hall
      push Not at hall
      obtain ⟨x, hx, hxK⟩ := hall
      exact Or.inr ⟨x, by rw [← htake]; exact hx, by simpa using hxK⟩

/-! ## The game's strategy in the environment -/

/-- **Why an opening of the honest table gives no proof**, from the last state of its driver and
of the simulator: a grind found no nonce; one of the six fold challenges of level `0`, the
challenges `1` to `6` of the history, is in `K`; an inverse call drew a state the simulator had
answered a forward call at; or `collide`, two leaves of a committed table with the same bytes. -/
def OpenCause (driver : LazyDriver (List E)) (σ : RomSim) (collide : Prop) : Prop :=
  driver.failed = true ∨
    (∃ x ∈ ((challengesOf driver.heard).drop 1).take Whir.initialFold, inK x = true) ∨
    ¬ SrcNodup σ ∨ collide

/-- **An accepted attempt of the game's strategy, then the end.** From a state of the game that
holds the levels of a planted tree whose nodes the cache holds, the simulator answering the
out-of-domain point `first` of its root: the commitment of the honest table on the masks `m` is
announced and opened, and at the end the distinguisher decides, with the function its choice of
the point `p` gave (`Φ`), on a proof that is none, if `p` hides the data, only for a cause of
`OpenCause`. -/
theorem attempt_end (choice : ZeroKnowledgeChoice) (hvalid : ZkValid choice.n choice.logInvRate)
    (Φ : Vector E choice.n → (Option Proof → Rpm.Comp Bool) → Prop)
    (hΦ : ∀ (commitment : Commitment) (σ : RomSim) (c : RomCache),
      ∀ y ∈ support (runR (lazyOps.lift (choice.choosePoint commitment)) σ c), Φ y.1.1.1 y.1.1.2)
    (m : Vector K (2 ^ (choice.n + 2))) (first : List E) (g : GameState choice.n) (σ : RomSim)
    (c : RomCache) (hnodes : NodesIn c (zkHeight choice.n choice.logInvRate) g.levels)
    (hfirst : ∀ π : KeccakState → Id KeccakState, PermExt σ π →
      oodPointWith (M := Id) π ⟨choice.n + 2, choice.logInvRate⟩
        (plantedRoot choice.n choice.logInvRate g.levels) = first) :
    ∀ z ∈ support (runR (((attemptMoves (realPick choice.n choice.data) choice.logInvRate m
        first).interp (gameMove choice)).run g) σ c),
      ∃ (p : Vector E choice.n) (decide : Option Proof → Rpm.Comp Bool),
        z.1.1.2.decide = some decide ∧ Φ p decide ∧
        ∀ w ∈ support (runR (gameEnd choice z.1.1.2) z.1.2 z.2),
          ∃ (proof : Option Proof) (σ' : RomSim) (c' : RomCache),
            w ∈ support (runR (lazyOps.lift (decide proof)) σ' c') ∧
            (Zk.hides p = true → proof = none → OpenCause z.1.1.2.driver z.1.2
              (¬ (plantedLeaves choice.n choice.logInvRate choice.data m).Nodup)) := by
  intro z hz
  rw [attemptMoves, Rpm.Free.interp_query, StateT.run_bind, gameMove_announce_run] at hz
  simp only [bind_assoc] at hz
  rw [runR_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have hΦy := hΦ _ σ c y hy
  have hc₁ : c ≤ y.2 := runR_cache_le (isZ_lift _) σ c y hy
  have hs₁ := runR_edges_suffix _ σ c y hy
  cases hh : Zk.hides y.1.1.1
  · simp only [hh, Bool.false_eq_true, ↓reduceIte, pure_bind, openingMoves,
      Rpm.Free.interp_pure, StateT.run_pure, runR_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨y.1.1.1, y.1.1.2, rfl, hΦy, fun w hw ↦ ⟨none, _, _, hw, fun h ↦
      absurd h (by simp [hh])⟩⟩
  · simp only [hh, ↓reduceIte, bind_assoc, pure_bind, openingMoves, interp_iopMoves,
      interp_iop_run] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y₂, hy₂, hz⟩ := hz
    obtain ⟨y₃, hy₃, rfl⟩ := mem_support_runR_map hz
    obtain ⟨hc₂, -, hood, hseed⟩ := mem_support_runR_openStep hy₂
    have hs₂ := runR_edges_suffix _ y.1.2 y.2 y₂ hy₂
    have hs₃ := runR_edges_suffix _ y₂.1.2 y₂.2 y₃ hy₃
    refine ⟨y.1.1.1, y.1.1.2, rfl, hΦy, fun w hw ↦ ?_⟩
    have hw' : w ∈ support (runR (lazyEnd choice.n choice.logInvRate
        ⟨plantedRoot choice.n choice.logInvRate g.levels,
          evalWords (Zk.table choice.data m) first⟩ y.1.1.1
        (evalWords choice.data y.1.1.1.toList) y₃.1.1.2 >>= fun proof ↦
          lazyOps.lift (y.1.1.2 proof)) y₃.1.2 y₃.2) := hw
    rw [runR_bind, mem_support_bind_iff] at hw'
    obtain ⟨u, hu, hw'⟩ := hw'
    refine ⟨u.1.1, u.1.2, u.2, hw', fun _ hnone ↦ ?_⟩
    by_cases hfl : y₃.1.1.2.failed = true
    · exact Or.inl hfl
    by_cases hK : ∃ x ∈ ((challengesOf y₃.1.1.2.heard).drop 1).take Whir.initialFold,
        inK x = true
    · exact Or.inr (Or.inl hK)
    by_cases hsrc : SrcNodup y₃.1.2
    swap
    · exact Or.inr (Or.inr (Or.inl hsrc))
    by_cases hndp : (plantedLeaves choice.n choice.logInvRate choice.data m).Nodup
    swap
    · exact Or.inr (Or.inr (Or.inr hndp))
    exfalso
    have hsrc₂ : SrcNodup y₂.1.2 := hsrc.of_suffix hs₃
    have hle : EdgesLe σ y₂.1.2 := edgesLe_of_suffix (hs₁.trans hs₂) hsrc₂
    obtain ⟨-, π, -, hπ⟩ := exists_ext y₂.1.2 y₂.2
    have hsame : first = y₂.1.1.1 := (hfirst π (hπ.mono hle)).symm.trans (hood π hπ)
    rcases lazyEnd_none (lazyOpen_accepted hvalid choice.data m g.levels
        ⟨plantedRoot choice.n choice.logInvRate g.levels,
          evalWords (Zk.table choice.data m) first⟩
        y.1.1.1 y₂.1.1.1 y₂.1.1.2 y₂.1.2 y₂.2 rfl (by rw [hsame]) hood hseed
        (fun l hl j hj ↦ hc₂ (hc₁ (hnodes l hl j hj))) hndp y₃ hy₃) u hu hnone with h | h
    · exact hfl h
    · exact hK h

/-- **The game's strategy on the honest table, then the end.** From a state of the game where no
commitment was made: at the end of the strategy's run on masks of `all`, no commitment was made,
every attempt refused; or the distinguisher decides, with the function its choice of the point
`p` gave (`Φ`), on a proof that is none, if `p` hides the data, only for a cause of `OpenCause`,
two leaves of the tables of `all` having the same bytes. -/
theorem gameStrategy_end (choice : ZeroKnowledgeChoice)
    (hvalid : ZkValid choice.n choice.logInvRate)
    (Φ : Vector E choice.n → (Option Proof → Rpm.Comp Bool) → Prop)
    (hΦ : ∀ (commitment : Commitment) (σ : RomSim) (c : RomCache),
      ∀ y ∈ support (runR (lazyOps.lift (choice.choosePoint commitment)) σ c), Φ y.1.1.1 y.1.1.2)
    (all : List (Vector K (2 ^ (choice.n + 2)))) :
    ∀ (masks : List (Vector K (2 ^ (choice.n + 2)))), (∀ m ∈ masks, m ∈ all) →
      ∀ (g : GameState choice.n) (σ : RomSim) (c : RomCache), g.decide = none →
      ∀ z ∈ support (runR (((gameStrategy (realPick choice.n choice.data) choice.logInvRate
          masks).interp (gameMove choice)).run g) σ c),
        z.1.1.2.decide = none ∨
          ∃ (p : Vector E choice.n) (decide : Option Proof → Rpm.Comp Bool),
            z.1.1.2.decide = some decide ∧ Φ p decide ∧
            ∀ w ∈ support (runR (gameEnd choice z.1.1.2) z.1.2 z.2),
              ∃ (proof : Option Proof) (σ' : RomSim) (c' : RomCache),
                w ∈ support (runR (lazyOps.lift (decide proof)) σ' c') ∧
                (Zk.hides p = true → proof = none → OpenCause z.1.1.2.driver z.1.2
                  (PlantedCollide choice.n choice.logInvRate choice.data all))
  | [], _, g, σ, c, hg, z, hz => by
    simp only [gameStrategy, Rpm.Free.interp_pure, StateT.run_pure, runR_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl hg
  | m :: rest, hall, g, σ, c, hg, z, hz => by
    rw [gameStrategy, Rpm.Free.interp_query, StateT.run_bind, gameMove_plant_run] at hz
    simp only [bind_assoc, pure_bind] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    by_cases hacc : (y.1.1.2.2.all fun x ↦ !inK x) = true
    · simp only [hacc, ↓reduceIte] at hz
      obtain ⟨hN, hfirst⟩ := mem_support_runR_plantStep hy
      obtain ⟨p, decide, h1, h2, h3⟩ := attempt_end choice hvalid Φ hΦ m y.1.1.2.1
        { g with levels := y.1.1.1 } y.1.2 y.2 hN hfirst z hz
      refine Or.inr ⟨p, decide, h1, h2, fun w hw ↦ ?_⟩
      obtain ⟨proof, σ', c', h4, h5⟩ := h3 w hw
      refine ⟨proof, σ', c', h4, fun hp hn ↦ ?_⟩
      rcases h5 hp hn with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr fun hnd ↦
          h ((List.nodup_flatMap.mp hnd).1 m (hall m List.mem_cons_self))))
    · simp only [hacc] at hz
      exact gameStrategy_end choice hvalid Φ hΦ all rest
        (fun m' hm' ↦ hall m' (List.mem_cons_of_mem _ hm')) { g with levels := y.1.1.1 } y.1.2
        y.2 hg z hz

/-! ## The distinguisher that counts the refusals -/

theorem lazyOps_lift_pure {α : Type} (a : α) : lazyOps.lift (pure a : Rpm.Comp α) = pure a := rfl

theorem lazyOps_lift_map {α β : Type} (f : α → β) (x : Rpm.Comp α) :
    lazyOps.lift (f <$> x) = f <$> lazyOps.lift x :=
  Rpm.Free.interp_map askL f x

/-- A run in the random-oracle model over the two random oracles lazily sampled is the real
run. -/
theorem mem_support_inRom_run {α : Type} {X : OracleComp LSpec α} {s : RomSim × RomCache}
    {b : α × (RomSim × RomCache)} (hb : b ∈ support ((inRom plainBase X).run s)) :
    ((b.1, b.2.1), b.2.2) ∈ support (runR X s.1 s.2) := by
  rw [inRom_run, support_map] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  exact hr

/-- The run of the game's moves in the environment is the real run of the moves in the game. -/
theorem mem_support_gameEnv_run {choice : ZeroKnowledgeChoice} {α : Type}
    (x : Rpm.Free (GMove choice.n) GMove.Answer α) (g : GameState choice.n)
    (s : RomSim × RomCache) {z : α × GameState choice.n × (RomSim × RomCache)}
    (hz : z ∈ support ((x.interp (gameEnv plainBase choice)).run (g, s))) :
    (((z.1, z.2.1), z.2.2.1), z.2.2.2) ∈
      support (runR ((x.interp (gameMove choice)).run g) s.1 s.2) := by
  have h : ((z.1, z.2.1), z.2.2) ∈
      support ((inRom plainBase ((x.interp (gameMove choice)).run g)).run s) := by
    rw [inRom_interp, support_map]
    exact ⟨z, hz, rfl⟩
  exact mem_support_inRom_run h

/-- **How the distinguisher that counts the refusals decides**, from its point `p`: false exactly
when `p` hides the data and it is given no proof; or always true. -/
def RefusalDecides {n : ℕ} (p : Vector E n) (decide : Option Proof → Rpm.Comp Bool) : Prop :=
  decide = (fun proof ↦ pure (!(Zk.hides p && proof.isNone))) ∨ decide = fun _ ↦ pure true

/-- The choice that counts the refusals decides as `RefusalDecides` says. -/
theorem refusalChoice_decides (ch : ZkCompletenessChoice) (commitment : Commitment) (σ : RomSim)
    (c : RomCache) :
    ∀ y ∈ support (runR (lazyOps.lift ((Complete.refusalChoice ch).choosePoint commitment)) σ c),
      RefusalDecides y.1.1.1 y.1.1.2 := by
  have key : ∀ choice : ZeroKnowledgeChoice,
      (choice = ⟨ch.n, ch.logInvRate, ch.data, Complete.refusalPoint ch⟩ ∨
        choice = ⟨16, 1, Vector.replicate _ 0, Complete.countPoint 16⟩) →
      ∀ y ∈ support (runR (lazyOps.lift (choice.choosePoint commitment)) σ c),
        RefusalDecides y.1.1.1 y.1.1.2 := by
    rintro choice (rfl | rfl) y hy
    · have hy' : y ∈ support (runR ((fun p ↦ (p, fun proof : Option Proof ↦
          (pure (!(Zk.hides p && proof.isNone)) : Rpm.Comp Bool))) <$>
          lazyOps.lift (ch.choosePoint commitment)) σ c) := by
        rw [← lazyOps_lift_map]
        exact hy
      obtain ⟨y', -, rfl⟩ := mem_support_runR_map hy'
      exact Or.inl rfl
    · have hy' : y ∈ support (runR (pure (Vector.replicate 16 0, fun _ ↦ pure true)) σ c) := hy
      rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy'
      subst hy'
      exact Or.inr rfl
  exact key _ (Complete.refusalChoice_cases ch)

/-- **The refusals of the Merkle-lazy world on the honest table.** For the distinguisher that
counts the refusals to a completeness adversary, from any state of the oracles: its choice is
admitted, and at the end of the strategy's run in the environment, on any masks, the bit is
false only if no commitment was made, every attempt refused; or for a cause of `OpenCause`, on
the last state of the game and of the simulator: a grind found no nonce, one of the six fold
challenges of level `0` is in `K`, an inverse call drew a state the simulator had answered a
forward call at, or two leaves of the tables of the masks have the same bytes. -/
theorem refusal_causes (adversary : ZkCompletenessAdversary) (s : RomSim × RomCache) :
    ∀ c ∈ support (choiceRun plainBase (Complete.refusalDistinguisher adversary) s),
      ZkValid c.1.n c.1.logInvRate ∧
      ∀ masks : List (Vector K (2 ^ (c.1.n + 2))),
      ∀ z ∈ support (((gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate masks).interp
          (gameEnv plainBase c.1)).run (GameState.start c.1.n, c.2)),
      ∀ b ∈ support (gamePost plainBase c.1 z), b.1 = false →
        z.2.1.decide = none ∨ OpenCause z.2.1.driver z.2.2.1
          (PlantedCollide c.1.n c.1.logInvRate c.1.data masks) := by
  intro c hc
  have hc' : ((c.1, c.2.1), c.2.2) ∈
      support (runR (Complete.refusalChoice <$> lazyOps.lift adversary) s.1 s.2) := by
    rw [← lazyOps_lift_map]
    exact mem_support_inRom_run hc
  obtain ⟨y, -, hy⟩ := mem_support_runR_map hc'
  obtain ⟨choice, s'⟩ := c
  obtain rfl : choice = Complete.refusalChoice y.1.1 := congrArg (fun t ↦ t.1.1) hy
  refine ⟨Complete.zkValid_refusalChoice _, fun masks z hz b hb hfalse ↦ ?_⟩
  have hz' := mem_support_gameEnv_run _ _ _ hz
  have hb' : ((b.1, b.2.1), b.2.2) ∈
      support (runR (gameEnd (Complete.refusalChoice y.1.1) z.2.1) z.2.2.1 z.2.2.2) :=
    mem_support_inRom_run hb
  rcases gameStrategy_end (Complete.refusalChoice y.1.1) (Complete.zkValid_refusalChoice _)
      RefusalDecides (fun cm σ c ↦ refusalChoice_decides y.1.1 cm σ c) masks masks
      (fun _ h ↦ h) (GameState.start _) s'.1 s'.2 rfl _ hz' with
    hnone | ⟨p, decide, -, hΦ, hend⟩
  · exact Or.inl hnone
  · obtain ⟨proof, σ', c', hw, hcause⟩ := hend _ hb'
    rcases hΦ with rfl | rfl
    · simp only [lazyOps_lift_pure, runR_pure, support_pure, Set.mem_singleton_iff] at hw
      have hb1 : b.1 = !(Zk.hides p && proof.isNone) := congrArg (fun t ↦ t.1.1) hw
      have h2 : (Zk.hides p && proof.isNone) = true := by
        rw [hfalse] at hb1
        simpa using hb1.symm
      rw [Bool.and_eq_true] at h2
      exact Or.inr (hcause h2.1 (Option.isNone_iff_eq_none.mp h2.2))
    · simp only [lazyOps_lift_pure, runR_pure, support_pure, Set.mem_singleton_iff] at hw
      have hb1 : b.1 = true := congrArg (fun t ↦ t.1.1) hw
      rw [hfalse] at hb1
      cases hb1

/-- The run of the strategy on the honest table in the environment, from the game's first state
and the state the distinguisher's choice left. -/
noncomputable abbrev strategyEndRun (c : ZeroKnowledgeChoice × (RomSim × RomCache))
    (masks : List (Vector K (2 ^ (c.1.n + 2)))) :
    ProbComp (Unit × GameState c.1.n × (RomSim × RomCache)) :=
  ((gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate masks).interp
    (gameEnv plainBase c.1)).run (GameState.start c.1.n, c.2)

/-- **A cause of a refusal**, of the last state of the strategy's run: no commitment was made,
every attempt refused, or a cause of `OpenCause`. -/
def RefusalCause (c : ZeroKnowledgeChoice × (RomSim × RomCache))
    (masks : List (Vector K (2 ^ (c.1.n + 2))))
    (z : Unit × GameState c.1.n × (RomSim × RomCache)) : Prop :=
  z.2.1.decide = none ∨ OpenCause z.2.1.driver z.2.2.1
    (PlantedCollide c.1.n c.1.logInvRate c.1.data masks)

/-- **Whether the strategy's run ends with a cause of a refusal**, after the distinguisher's
choice and the state it leaves: on an admitted layout the masks are drawn and the strategy on the
honest table runs in the environment. Never on another layout. -/
noncomputable def refusalCauses (c : ZeroKnowledgeChoice × (RomSim × RomCache)) : ProbComp Prop :=
  if ZkValid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦ RefusalCause c masks <$> strategyEndRun c masks
  else pure False

/-- **The Merkle-lazy world on the honest table says `false` to the distinguisher that counts the
refusals at most as often as the strategy's run ends with a cause of a refusal**: no commitment
made, a grind that found no nonce, a fold challenge of level `0` in `K`, an inverse call that drew
a state the simulator had answered a forward call at, or two leaves of the committed tables with
the same bytes. -/
theorem prEvent_refusal_le (adversary : ZkCompletenessAdversary) :
    Pr{let b ← lazyWorld false realPick (Complete.refusalDistinguisher adversary)}[b = false] ≤
      Pr{let x ← choiceRun plainBase (Complete.refusalDistinguisher adversary)
            (Common.SimState.init Common.KState320.zero, ∅) >>= refusalCauses}[x] := by
  rw [lazyWorld_eq_strategyWorld, strategyWorld, prEvent_map, strategyRun]
  have hc : ∀ c ∈ support (choiceRun plainBase (Complete.refusalDistinguisher adversary)
      (Common.SimState.init Common.KState320.zero, ∅)),
      Pr{let y ← strategyTail plainBase realPick c}[y.1 = false] ≤
        Pr{let x ← refusalCauses c}[x] := by
    intro c hc
    obtain ⟨hvalid, hcause⟩ := refusal_causes adversary _ c hc
    have hm : ∀ masks : List (Vector K (2 ^ (c.1.n + 2))),
        Pr{let y ← strategyEndRun c masks >>= gamePost plainBase c.1}[y.1 = false] ≤
          Pr{let z ← strategyEndRun c masks}[RefusalCause c masks z] := fun masks ↦
      prEvent_bind_le_prEvent_of_support (m := ProbComp) _ _ _ _ fun z hz hnot ↦
        prEvent_eq_zero_of_forall_mem_support (m := ProbComp) _ _ fun b hb hfalse ↦
          hnot (hcause masks z hz b hb hfalse)
    have h2 := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) (masksLaw (c.1.n + 2))
      (fun masks ↦ strategyEndRun c masks >>= gamePost plainBase c.1)
      (fun masks ↦ RefusalCause c masks <$> strategyEndRun c masks)
      (fun y ↦ y.1 = false) (fun x ↦ x) (fun masks _ ↦ by
        rw [prEvent_map]
        exact hm masks)
    simp only [strategyTail, refusalCauses, hvalid, ↓reduceIte]
    simpa only [id_map'] using h2
  have key := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp)
    (choiceRun plainBase (Complete.refusalDistinguisher adversary)
      (Common.SimState.init Common.KState320.zero, ∅))
    (strategyTail plainBase realPick) refusalCauses (fun y ↦ y.1 = false) (fun x ↦ x)
    (fun c hc' ↦ by simpa only [id_map'] using hc c hc')
  simpa only [id_map'] using key

end LeanPcs.Zk

end
