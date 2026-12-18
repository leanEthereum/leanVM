module

public import LeanVM.Pcs.Zk.Step.LazyOracle
public import LeanVM.Pcs.OpenPruned
import LeanVM.ToMathlib.List

/-!
# The trees of the Merkle-lazy run, in the cache of `H`

What the cache of `H` holds of the trees of an opening, and what the verifier's opening reads of
it.

* `NodesIn`, with `LeavesIn`: the cache holds the digest of every node of a tree above its
  leaves, and of its leaves. A tree built by hashing leaves both (`mem_support_runR_buildTreeH`),
  a planted tree its nodes (`mem_support_runR_plantLevels`).
* `CFrame`, `CFrame.of_program`: programming `H` at leaves of the planted tree keeps every answer
  at bytes of another length, and the digests of the leaves already programmed, if two leaves
  with the same bytes have the same digest.
* `openH_openingBytes`: in `Id`, over a hash that gives the digests of the opened leaves and of
  the nodes of a tree, the verifier's opening reads the tree's opening and returns its rows.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (sibling)
open LeanPcs.Prover
open OracleComp OracleSpec

variable {α β : Type}

/-! ## The run of a mapped computation -/

/-- The run of a computation whose value is mapped. -/
theorem mem_support_runR_map {f : α → β} {X : OracleComp LSpec α} {σ : RomSim} {c : RomCache}
    {z : (β × RomSim) × RomCache} (hz : z ∈ support (runR (f <$> X) σ c)) :
    ∃ y ∈ support (runR X σ c), z = ((f y.1.1, y.1.2), y.2) := by
  rw [map_eq_bind_pure_comp, runR_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  simp only [Function.comp_apply, runR_pure, support_pure, Set.mem_singleton_iff] at hz
  exact ⟨y, hy, hz⟩

/-- A hash in `Id` that answers as the cache gives the digest the cache holds. -/
theorem HashExt.eq_of_holds {c : RomCache} {H : Bytes → Id Digest320} (h : HashExt c H)
    {data : Bytes} {d : Digest320} (hc : c (.inl (hKey data)) = some (digest320Equiv d)) :
    H data = d :=
  (h data _ hc).trans (digest320Equiv.symm_apply_apply d)

/-! ## Hashing a tree -/

/-- Lists related entry by entry are related at each index. -/
theorem forall₂_getD {ι : Type} {R : ι → Digest320 → Prop} :
    ∀ {l : List ι} {r : List Digest320}, List.Forall₂ R l r → ∀ (i : ℕ) (h : i < l.length),
      R l[i] (r.getD i default)
  | _, _, .nil, _, h => absurd h (Nat.not_lt_zero _)
  | _, _, .cons h _, 0, _ => h
  | _, _, .cons _ t, i + 1, hi => forall₂_getD t i (Nat.lt_of_succ_lt_succ hi)

/-- **Hashes over a list, in the run**: the simulator is untouched, the cache keeps what it held,
and holds each digest. -/
theorem mem_support_runR_mapM_hash {ι : Type} (f : ι → Bytes) :
    ∀ (l : List ι) (σ : RomSim) (c : RomCache) (z : (List Digest320 × RomSim) × RomCache),
      z ∈ support (runR (l.mapM fun i ↦ lazyOps.hash (f i)) σ c) →
      z.1.2 = σ ∧ c ≤ z.2 ∧
        List.Forall₂ (fun i d ↦ z.2 (.inl (hKey (f i))) = some (digest320Equiv d)) l z.1.1
  | [], σ, c, z, hz => by
    rw [List.mapM_nil, runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, le_rfl, List.Forall₂.nil⟩
  | i :: l, σ, c, w, hw => by
    rw [List.mapM_cons, runR_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    rw [runR_bind, mem_support_bind_iff] at hw
    obtain ⟨y, hy, hw⟩ := hw
    rw [runR_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    obtain ⟨h1, h2, h3⟩ := mem_support_runR_hash hz
    obtain ⟨h4, h5, h6⟩ := mem_support_runR_mapM_hash f l _ _ y hy
    exact ⟨h4.trans h1, h2.trans h5, List.Forall₂.cons (h5 h3) h6⟩

/-- **Hashes over a range, in the run**: the simulator is untouched, the cache keeps what it
held, and holds each digest. -/
theorem mem_support_runR_range_hash (f : ℕ → Bytes) (n : ℕ) {σ : RomSim} {c : RomCache}
    {z : (Array Digest320 × RomSim) × RomCache}
    (hz : z ∈ support (runR ((Array.range n).mapM fun x ↦ lazyOps.hash (f x)) σ c)) :
    z.1.2 = σ ∧ c ≤ z.2 ∧
      ∀ x < n, z.2 (.inl (hKey (f x))) = some (digest320Equiv (z.1.1.getD x default)) := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_range] at hz
  obtain ⟨y, hy, rfl⟩ := mem_support_runR_map hz
  obtain ⟨h1, h2, h3⟩ := mem_support_runR_mapM_hash f _ _ _ y hy
  refine ⟨h1, h2, fun x hx ↦ ?_⟩
  have h := forall₂_getD h3 x (by rw [List.length_range]; exact hx)
  rw [List.getElem_range] at h
  show y.2 (.inl (hKey (f x))) = some (digest320Equiv (y.1.1.toArray.getD x default))
  rw [List.getD_toArray y.1.1 x default]
  exact h

/-- **The cache of `H` holds the nodes of a tree**: at the input of the hash for the bytes of
each two nodes side by side of a level, the node above them. -/
def NodesIn (c : RomCache) (height : ℕ) (levels : Array (Array Digest320)) : Prop :=
  ∀ l < height, ∀ j < 2 ^ (height - l - 1),
    c (.inl (hKey (digestBytes ((levels.getD l #[]).getD (2 * j) default) ++
      digestBytes ((levels.getD l #[]).getD (2 * j + 1) default)))) =
        some (digest320Equiv ((levels.getD (l + 1) #[]).getD j default))

/-- **The levels of a tree hashed in the run**: the simulator is untouched, the cache keeps what
it held, the levels start with the given one, and the cache holds every node above it. -/
theorem mem_support_runR_levelsH : ∀ (k : ℕ) (level : Array Digest320) (σ : RomSim)
    (c : RomCache) (z : (List (Array Digest320) × RomSim) × RomCache),
    z ∈ support (runR (Prover.levelsH lazyOps.hash k level) σ c) →
    z.1.2 = σ ∧ c ≤ z.2 ∧ z.1.1.getD 0 #[] = level ∧
      ∀ l < k, ∀ j < 2 ^ (k - l - 1),
        z.2 (.inl (hKey (digestBytes ((z.1.1.getD l #[]).getD (2 * j) default) ++
          digestBytes ((z.1.1.getD l #[]).getD (2 * j + 1) default)))) =
            some (digest320Equiv ((z.1.1.getD (l + 1) #[]).getD j default))
  | 0, level, σ, c, z, hz => by
    rw [Prover.levelsH, runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, le_rfl, rfl, fun l hl ↦ absurd hl (Nat.not_lt_zero _)⟩
  | k + 1, level, σ, c, w, hw => by
    rw [Prover.levelsH, runR_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    rw [runR_bind, mem_support_bind_iff] at hw
    obtain ⟨y, hy, hw⟩ := hw
    rw [runR_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    obtain ⟨h1, h2, h3⟩ := mem_support_runR_range_hash
      (fun j ↦ digestBytes (level.getD (2 * j) default) ++
        digestBytes (level.getD (2 * j + 1) default)) (2 ^ k) hz
    obtain ⟨h4, h5, h6, h7⟩ := mem_support_runR_levelsH k z.1.1 _ _ y hy
    refine ⟨h4.trans h1, h2.trans h5, rfl, fun l hl j hj ↦ ?_⟩
    cases l with
    | zero =>
      simp only [List.getD_cons_succ, h6]
      exact h5 (h3 j (by simpa using hj))
    | succ l =>
      simp only [List.getD_cons_succ]
      exact h7 l (by omega) j (by rwa [show k + 1 - (l + 1) - 1 = k - l - 1 by omega] at hj)

/-- **A tree built by hashing, in the run**: the simulator is untouched, the cache keeps what it
held, and holds the digests of the tree's leaves and of its nodes. -/
theorem mem_support_runR_buildTreeH (height : ℕ) (word : Word) {σ : RomSim} {c : RomCache}
    {z : (Tree × RomSim) × RomCache}
    (hz : z ∈ support (runR (Prover.buildTreeH lazyOps.hash height word) σ c)) :
    z.1.2 = σ ∧ c ≤ z.2 ∧ z.1.1.height = height ∧ z.1.1.word = word ∧
      LeavesIn z.2 height word z.1.1.levels ∧ NodesIn z.2 height z.1.1.levels := by
  rw [Prover.buildTreeH, runR_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [runR_bind, mem_support_bind_iff] at hz
  obtain ⟨x, hx, hz⟩ := hz
  rw [runR_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨h1, h2, h3⟩ := mem_support_runR_range_hash (fun i ↦ (word i).flatMap K.toBytes)
    (2 ^ height) hy
  obtain ⟨h4, h5, h6, h7⟩ := mem_support_runR_levelsH height y.1.1 _ _ x hx
  refine ⟨h4.trans h1, h2.trans h5, rfl, rfl, fun i hi ↦ ?_, fun l hl j hj ↦ ?_⟩
  · show x.2 (.inl (hKey ((word i).flatMap K.toBytes))) =
      some (digest320Equiv ((x.1.1.toArray.getD 0 #[]).getD i default))
    rw [List.getD_toArray x.1.1 0 #[], h6]
    exact h5 (h3 i hi)
  · show x.2 (.inl (hKey (digestBytes ((x.1.1.toArray.getD l #[]).getD (2 * j) default) ++
      digestBytes ((x.1.1.toArray.getD l #[]).getD (2 * j + 1) default)))) =
        some (digest320Equiv ((x.1.1.toArray.getD (l + 1) #[]).getD j default))
    rw [List.getD_toArray x.1.1 l #[], List.getD_toArray x.1.1 (l + 1) #[]]
    exact h7 l hl j hj

/-- **A tree planted in the run**: the cache holds its nodes. -/
theorem mem_support_runR_plantLevels (height : ℕ) {σ : RomSim} {c : RomCache}
    {z : (Array (Array Digest320) × RomSim) × RomCache}
    (hz : z ∈ support (runR (plantLevels lazyOps height) σ c)) : NodesIn z.2 height z.1.1 := by
  rw [plantLevels, runR_bind, mem_support_bind_iff] at hz
  obtain ⟨y, -, hz⟩ := hz
  rw [runR_bind, mem_support_bind_iff] at hz
  obtain ⟨x, hx, hz⟩ := hz
  rw [runR_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨-, -, -, h7⟩ := mem_support_runR_levelsH height y.1.1 _ _ x hx
  intro l hl j hj
  show x.2 (.inl (hKey (digestBytes ((x.1.1.toArray.getD l #[]).getD (2 * j) default) ++
    digestBytes ((x.1.1.toArray.getD l #[]).getD (2 * j + 1) default)))) =
      some (digest320Equiv ((x.1.1.toArray.getD (l + 1) #[]).getD j default))
  rw [List.getD_toArray x.1.1 l #[], List.getD_toArray x.1.1 (l + 1) #[]]
  exact h7 l hl j hj

/-! ## Programming `H` at opened leaves -/

theorem listForM_nil {m : Type → Type} [Monad m] {ι : Type} (f : ι → m PUnit) :
    ([] : List ι).forM f = pure ⟨⟩ := rfl

theorem listForM_cons {m : Type → Type} [Monad m] {ι : Type} (f : ι → m PUnit) (a : ι)
    (l : List ι) : (a :: l).forM f = f a >>= fun _ ↦ l.forM f := rfl

/-- **Points of `H` programmed in the run**: the simulator is untouched, the cache is as it was
off the programmed points, and it holds each programmed digest if two programmed points with the
same bytes have the same digest. -/
theorem mem_support_runR_forM_program {ι : Type} (dat : ι → Bytes) (dig : ι → Digest320) :
    ∀ (l : List ι) (σ : RomSim) (c : RomCache) (z : (Unit × RomSim) × RomCache),
      z ∈ support (runR (l.forM fun p ↦ lazyOps.program (dat p) (dig p)) σ c) →
      z.1.2 = σ ∧ (∀ t : HFS.Domain, (∀ p ∈ l, t ≠ .inl (hKey (dat p))) → z.2 t = c t) ∧
        ((∀ p ∈ l, ∀ q ∈ l, dat p = dat q → dig p = dig q) →
          ∀ p ∈ l, z.2 (.inl (hKey (dat p))) = some (digest320Equiv (dig p)))
  | [], σ, c, z, hz => by
    rw [listForM_nil, runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, fun _ _ ↦ rfl, fun _ p hp ↦ absurd hp List.not_mem_nil⟩
  | a :: l, σ, c, w, hw => by
    rw [listForM_cons, runR_bind, mem_support_bind_iff] at hw
    obtain ⟨z, hz, hw⟩ := hw
    rw [runR_program, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨h1, h2, h3⟩ := mem_support_runR_forM_program dat dig l _ _ w hw
    refine ⟨h1, fun t ht ↦ ?_, fun hcons p hp ↦ ?_⟩
    · rw [h2 t fun p hp ↦ ht p (List.mem_cons_of_mem _ hp)]
      exact QueryCache.cacheQuery_of_ne _ _ (ht a List.mem_cons_self)
    · have hcons' : ∀ p ∈ l, ∀ q ∈ l, dat p = dat q → dig p = dig q := fun p hp q hq ↦
        hcons p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
      rcases List.mem_cons.mp hp with hpa | hp
      · subst hpa
        by_cases hex : ∃ q ∈ l, dat q = dat p
        · obtain ⟨q, hq, hqp⟩ := hex
          rw [← hqp, hcons p List.mem_cons_self q (List.mem_cons_of_mem _ hq) hqp.symm]
          exact h3 hcons' q hq
        · rw [h2 (.inl (hKey (dat p))) fun q hq e ↦
            hex ⟨q, hq, (hKey_injective (Sum.inl.inj e)).symm⟩]
          exact QueryCache.cacheQuery_self _ _ _
      · exact h3 hcons' p hp

/-- **What the opening keeps of the cache of `H`**, the planted tree's leaves of `len` bytes,
`lb x` the bytes of leaf `x` and `ld x` its digest, for `x < n`: every answer at the input of the
hash for bytes of another length, and the digest of each leaf the cache holds. -/
structure CFrame (len : ℕ) (lb : ℕ → Bytes) (ld : ℕ → Digest320) (n : ℕ) (c c' : RomCache) :
    Prop where
  off : ∀ (data : Bytes) (u : Common.DigestBytes320), data.length ≠ len →
    c (.inl (hKey data)) = some u → c' (.inl (hKey data)) = some u
  leaf : ∀ x < n, c (.inl (hKey (lb x))) = some (digest320Equiv (ld x)) →
    c' (.inl (hKey (lb x))) = some (digest320Equiv (ld x))

theorem CFrame.of_le {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ} {c c' : RomCache}
    (h : c ≤ c') : CFrame len lb ld n c c' :=
  ⟨fun _ _ _ hu ↦ h hu, fun _ _ hu ↦ h hu⟩

theorem CFrame.refl (len : ℕ) (lb : ℕ → Bytes) (ld : ℕ → Digest320) (n : ℕ) (c : RomCache) :
    CFrame len lb ld n c c :=
  CFrame.of_le le_rfl

theorem CFrame.trans {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ}
    {c₁ c₂ c₃ : RomCache} (h₁ : CFrame len lb ld n c₁ c₂) (h₂ : CFrame len lb ld n c₂ c₃) :
    CFrame len lb ld n c₁ c₃ :=
  ⟨fun data u hd hu ↦ h₂.off data u hd (h₁.off data u hd hu),
    fun x hx hu ↦ h₂.leaf x hx (h₁.leaf x hx hu)⟩

/-- **`H` programmed at leaves of the planted tree, in the run**: the simulator is untouched,
the cache keeps what the opening keeps, and holds the digest of each programmed leaf, if two
leaves with the same bytes have the same digest. -/
theorem CFrame.of_program {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ}
    (hlen : ∀ x, (lb x).length = len) (hclash : ∀ x < n, ∀ x' < n, lb x = lb x' → ld x = ld x')
    (xs : List ℕ) (hxs : ∀ x ∈ xs, x < n) {σ : RomSim} {c : RomCache}
    {z : (Unit × RomSim) × RomCache}
    (hz : z ∈ support (runR (xs.forM fun x ↦ lazyOps.program (lb x) (ld x)) σ c)) :
    z.1.2 = σ ∧ CFrame len lb ld n c z.2 ∧
      ∀ x ∈ xs, z.2 (.inl (hKey (lb x))) = some (digest320Equiv (ld x)) := by
  obtain ⟨h1, h2, h3⟩ := mem_support_runR_forM_program lb ld xs σ c z hz
  have hcons : ∀ p ∈ xs, ∀ q ∈ xs, lb p = lb q → ld p = ld q := fun p hp q hq ↦
    hclash p (hxs p hp) q (hxs q hq)
  refine ⟨h1, ⟨fun data u hd hu ↦ ?_, fun x hx hc ↦ ?_⟩, h3 hcons⟩
  · rw [h2 (.inl (hKey data)) fun p _ e ↦
      hd (by rw [hKey_injective (Sum.inl.inj e)]; exact hlen p)]
    exact hu
  · by_cases hex : ∃ q ∈ xs, lb q = lb x
    · obtain ⟨q, hq, hqx⟩ := hex
      rw [← hqx, hclash x hx q (hxs q hq) hqx.symm]
      exact h3 hcons q hq
    · rw [h2 (.inl (hKey (lb x))) fun q hq e ↦
        hex ⟨q, hq, (hKey_injective (Sum.inl.inj e)).symm⟩]
      exact hc

/-- An action over a list zipped with its image is the action over the list. -/
theorem forM_zip_map {m : Type → Type} [Monad m] [LawfulMonad m] {γ : Type} (f : ℕ → γ)
    (g : ℕ × γ → m PUnit) : ∀ xs : List ℕ,
    (xs.zip (xs.map f)).forM g = xs.forM fun x ↦ g (x, f x)
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.zip_cons_cons, listForM_cons, listForM_cons, forM_zip_map f g xs]

/-! ## The verifier's opening in `Id` -/

section Open

variable (H : Bytes → Id Digest320)

private theorem mapM_id' {α β : Type} (f : α → Id β) : ∀ l : List α, l.mapM f = l.map f
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, mapM_id' f l]; rfl

/-- One level of the climb in `Id`: the level's pairs, their hashes, then the levels above. -/
theorem climbLevelsH_succ_id (height : ℕ) (nodes : List (ℕ × Digest320)) (bytes : Bytes) :
    climbLevelsH (M := Id) H (height + 1) nodes bytes =
      match pairUp nodes bytes with
      | none => none
      | some (pairs, bytes) =>
        climbLevelsH (M := Id) H height (pairs.map fun p ↦ (p.1, hashPairH H p.2.1 p.2.2))
          bytes := by
  rw [climbLevelsH]
  rcases pairUp nodes bytes with _ | ⟨pairs, b⟩
  · rfl
  · dsimp only
    rw [mapM_id']
    rfl

/-- **A labelled tree's siblings are read back**, the node digests `H`: from the nodes at `is`,
in ascending positions, each parent on the way the hash of its children, the climb reads the
levels' siblings and reaches the labelling's nodes `h` levels up. -/
theorem climbLevelsH_pruned (node : ℕ → ℕ → Digest320) :
    ∀ (h l : ℕ) (is : List ℕ) (rest : Bytes), is.Pairwise (· < ·) →
    (∀ k < h, ∀ q ∈ is, node (l + k + 1) (q / 2 ^ (k + 1)) =
      hashPairH H (node (l + k) (2 * (q / 2 ^ (k + 1))))
        (node (l + k) (2 * (q / 2 ^ (k + 1)) + 1))) →
    climbLevelsH (M := Id) H h (is.map fun i ↦ (i, node l i))
        (rest ++ (prunedSiblings node l h is).reverse.flatten) =
      some ((climbTop h is).map fun i ↦ (i, node (l + h) i), rest)
  | 0, l, is, rest, _, _ => by simp [prunedSiblings, climbTop, climbLevelsH]; rfl
  | h + 1, l, is, rest, hasc, hnode => by
    have hup : ((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))).map
        (fun p ↦ (p.1, hashPairH H p.2.1 p.2.2)) =
        (parentsOf is).map fun p ↦ (p, node (l + 1) p) := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp ↦ ?_
      obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
      have := hnode 0 (Nat.succ_pos h) q hq
      simp only [Nat.add_zero] at this
      exact congrArg (Prod.mk (q / 2)) this.symm
    have ih := climbLevelsH_pruned node h (l + 1) (parentsOf is) rest
      (parentsOf_pairwise hasc) (fun k hk q' hq' ↦ by
        obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hq'
        have := hnode (k + 1) (Nat.succ_lt_succ hk) q hq
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        rw [show l + 1 + k = l + (k + 1) by ring]
        exact this)
    rw [climbLevelsH_succ_id, prunedSiblings, List.reverse_append, List.flatten_append,
      ← List.append_assoc, pairUp_pruned (node l) is _ hasc]
    dsimp only
    rw [hup, ih, climbTop, show l + 1 + h = l + (h + 1) by ring]

/-- **`openH` in `Id`**: the leaves, their digests, the climb, the root's check and the leaves in
query order. -/
theorem openH_id_eq (root : Digest320) (height width row : ℕ) (ps : List ℕ) (bytes : Bytes) :
    openH (M := Id) H root height width row ps bytes =
      match readLeaves width row (distinctPositions ps) [] bytes with
      | none => none
      | some (leaves, bytes) =>
        match climbLevelsH (M := Id) H height
          (leaves.map fun p ↦ (p.1, hashLeafH H p.2)) bytes with
        | none => none
        | some (top, bytes) =>
          if top.all (·.2 = root) then
            some (ps.map (fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD []), bytes)
          else none := by
  unfold openH
  dsimp only
  split
  · next h =>
    have h' : readLeaves width row (distinctPositions ps) [] bytes = none := h
    rw [h']
    rfl
  · next leaves b h =>
    have h' : readLeaves width row (distinctPositions ps) [] bytes = some (leaves, b) := h
    rw [h']
    dsimp only
    rw [mapM_id']
    rfl

/-- **The pruned opening of a labelled tree is accepted**, the digests `H`: for a labelling
consistent along the paths of the positions and leaves of `width - row` zeros then `row` words,
`openH` reads `prunedBytes` and returns the leaves at the positions, with the bytes before
them. -/
theorem openH_pruned (node : ℕ → ℕ → Digest320) (leafAt : ℕ → List K) (root : Digest320)
    (height width row : ℕ) (ps : List ℕ) (rest : Bytes)
    (hleaf : ∀ q ∈ ps, ∃ words : List K, words.length = row ∧
      leafAt q = List.replicate (width - row) 0 ++ words)
    (h0 : ∀ q ∈ ps, node 0 q = hashLeafH H (leafAt q))
    (hnode : ∀ k < height, ∀ q ∈ ps, node (k + 1) (q / 2 ^ (k + 1)) =
      hashPairH H (node k (2 * (q / 2 ^ (k + 1)))) (node k (2 * (q / 2 ^ (k + 1)) + 1)))
    (hroot : ∀ q ∈ ps, node height (q / 2 ^ height) = root) :
    openH (M := Id) H root height width row ps (rest ++ prunedBytes node leafAt height row ps) =
      some (ps.map leafAt, rest) := by
  have hasc := distinctPositions_pairwise ps
  have hmem {q : ℕ} : q ∈ distinctPositions ps ↔ q ∈ ps := mem_distinctPositions
  have hleaves := readLeaves_pruned (width := width) (row := row) leafAt (distinctPositions ps) []
    (rest ++ (prunedSiblings node 0 height (distinctPositions ps)).reverse.flatten)
    fun q hq ↦ hleaf q (hmem.mp hq)
  have hnodes : (([] : List (ℕ × List K)) ++ (distinctPositions ps).map fun q ↦ (q, leafAt q)).map
      (fun p ↦ (p.1, hashLeafH H p.2)) =
      (distinctPositions ps).map fun q ↦ (q, node 0 q) := by
    rw [List.nil_append, List.map_map]
    exact List.map_congr_left fun q hq ↦ congrArg (Prod.mk q) (h0 q (hmem.mp hq)).symm
  have hclimb := climbLevelsH_pruned H node height 0 (distinctPositions ps) rest hasc
    fun k hk q hq ↦ by simpa using hnode k hk q (hmem.mp hq)
  have htop : ((climbTop height (distinctPositions ps)).map
      fun i ↦ (i, node (0 + height) i)).all (·.2 = root) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_climbTop height _ p hp
    simpa using hroot q (hmem.mp hq)
  rw [openH_id_eq, prunedBytes, List.reverse_append, List.flatten_append,
    ← List.append_assoc, hleaves]
  dsimp only
  rw [hnodes, hclimb]
  dsimp only
  simp only [htop, ↓reduceIte]
  refine congrArg some (Prod.ext (List.map_congr_left fun q hq ↦ ?_) rfl)
  have hq' := hmem.mpr hq
  have hfind : (([] : List (ℕ × List K)) ++ (distinctPositions ps).map fun q ↦ (q, leafAt q)).find?
      (·.1 = q) = some (q, leafAt q) := by
    rw [List.nil_append]
    exact find?_of_pairwise (x := (q, leafAt q)) (by simpa [Function.comp_def] using hasc)
      (List.mem_map.mpr ⟨q, hq', rfl⟩)
  rw [hfind]
  rfl

/-- **The opening of a tree is accepted in `Id`**, over a hash that gives the digests of the
opened leaves and of the tree's nodes: under the tree's root, at positions that are leaves,
`openH` reads `Tree.openingBytes` from the back and returns the rows at the positions, in query
order, with the bytes before them. -/
theorem openH_openingBytes (t : Tree) {width row : ℕ} (hw : RowShaped width row t.word)
    (ps : List ℕ) (hps : ∀ q ∈ ps, q < 2 ^ t.height)
    (hleaf : ∀ q ∈ ps, H ((t.word q).flatMap K.toBytes) = (t.levels.getD 0 #[]).getD q default)
    (hnode : ∀ l < t.height, ∀ j < 2 ^ (t.height - l - 1),
      H (digestBytes ((t.levels.getD l #[]).getD (2 * j) default) ++
        digestBytes ((t.levels.getD l #[]).getD (2 * j + 1) default)) =
          (t.levels.getD (l + 1) #[]).getD j default)
    (rest : Bytes) :
    openH (M := Id) H t.root t.height width row ps (rest ++ t.openingBytes row ps) =
      some (ps.map fun q ↦ t.word (q % 2 ^ t.height), rest) := by
  rw [LeanPcs.Prover.Tree.openingBytes_eq]
  refine openH_pruned H (fun l i ↦ (t.levels.getD l #[]).getD i default)
    (fun q ↦ t.word (q % 2 ^ t.height)) _ t.height width row ps rest
    (fun q _ ↦ hw.leaf _) (fun q hq ↦ ?_) (fun k hk q hq ↦ ?_) (fun q hq ↦ ?_)
  · have hq2 := hps q hq
    simp only [Nat.mod_eq_of_lt hq2]
    exact (hleaf q hq).symm
  · have hq2 := hps q hq
    have hj : q / 2 ^ (k + 1) < 2 ^ (t.height - k - 1) := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← pow_add, show k + 1 + (t.height - k - 1) = t.height by omega]
      exact hq2
    exact (hnode k hk _ hj).symm
  · rw [Nat.div_eq_of_lt (hps q hq)]
    rfl

end Open

end LeanPcs.Zk

end
