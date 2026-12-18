module

public import LeanVM.Pcs.Zk.Step.FreshOod

/-!
# The root of a planted tree is a fresh answer of `H`

A planted tree (`plantLevels`) draws uniform leaf digests and hashes the nodes above them through
the random oracle `H`. Its root is a fresh uniform answer of `H`, written last in the cache,
unless the pair of its two children was asked before; and so on down the rightmost path: the last
node of a level is fresh unless the last pair of the level below was asked before, and the last
leaf is a fresh draw.

* `hashRun`, `levelsRun`: the run of the hashes of a level and of the levels above it, on the
  cache alone (`runS_mapM_hash`, `runS_levelsH`); `runS_plantLevels`: the run of a planted tree.
* `LastGood`: the last pair of a level was not asked, by the cache or by the pairs before it.
* `levelsRun_root_le`: from such a level, an event of the root and the cache has at most its
  probability at a fresh uniform root, plus `(M + 1) / 2^320` for each level above the first,
  where the cache holds at most `M` answers before the root's.
* `plantRun_root_le`: the same for the planted tree, one more term for the leaves.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Draws with small point probabilities -/

/-- **A value that takes each point with probability at most `δ`** falls, through an injection,
in a list with probability at most `δ` for each of its entries. -/
theorem prEvent_mem_list_le_of_point {α β : Type} (μ : ProbComp α) {δ : ℝ≥0∞}
    (hμ : ∀ a, Pr{let x ← μ}[x = a] ≤ δ) {f : α → β} (hf : Function.Injective f) (l : List β) :
    Pr{let x ← μ}[f x ∈ l] ≤ l.length * δ := by
  have hpt : ∀ g, Pr{let x ← μ}[f x = g] ≤ δ := by
    intro g
    by_cases hg : ∃ a, f a = g
    · obtain ⟨a, rfl⟩ := hg
      exact (prEvent_mono _ _ _ fun x hx ↦ hf hx).trans (hμ a)
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx ↦ hg ⟨x, hx⟩).le.trans zero_le
  induction l with
  | nil =>
    exact (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx ↦
      List.not_mem_nil hx).le.trans zero_le
  | cons g l ih =>
    calc Pr{let x ← μ}[f x ∈ g :: l]
        ≤ Pr{let x ← μ}[f x = g ∨ f x ∈ l] := prEvent_mono _ _ _ fun x hx ↦ List.mem_cons.mp hx
      _ ≤ Pr{let x ← μ}[f x = g] + Pr{let x ← μ}[f x ∈ l] := prEvent_or_le _ _ _
      _ ≤ δ + l.length * δ := add_le_add (hpt g) ih
      _ = ((g :: l).length : ℝ≥0∞) * δ := by
        rw [List.length_cons]
        push_cast
        ring

/-- A uniform digest of `H` takes each value with probability `2^-320`. -/
theorem prEvent_uniform_sDigest_eq (d : Common.DigestBytes320) :
    Pr{let x ← $ᵗ Common.DigestBytes320}[x = d] ≤ 1 / 2 ^ 320 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Common.card_vector_uInt8,
    show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- **Two independent draws** take a pair of values with probability at most the product of the
bounds on each. -/
theorem prEvent_pair_eq_le {α β : Type} (μ : ProbComp α) (ν : ProbComp β) {δ ε : ℝ≥0∞}
    (hμ : ∀ a, Pr{let x ← μ}[x = a] ≤ δ) (hν : ∀ b, Pr{let y ← ν}[y = b] ≤ ε) (z : α × β) :
    Pr{let w ← μ >>= fun x ↦ ν >>= fun y ↦ pure (x, y)}[w = z] ≤ δ * ε := by
  refine (prEvent_bind_le_prEvent_mul_of_forall_le μ _ (· = z.1) (· = z) (ε := ε)
    (fun a _ ↦ ?_) fun a ha ↦ ?_).trans (mul_le_mul' (hμ z.1) le_rfl)
  · rw [bind_pure_comp, prEvent_map]
    exact (prEvent_mono _ _ _ fun y hy ↦ congrArg Prod.snd hy).trans (hν z.2)
  · rw [bind_pure_comp, prEvent_map]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun y _ hy ↦ ha (congrArg Prod.fst hy)

/-- A uniform lane takes each value with probability at most `2^-64`. -/
theorem prEvent_uniformLane_eq (a : UInt64) :
    Pr{let x ← uniformLane.toProbComp}[x = a] ≤ 1 / 2 ^ 64 := by
  have hinj : Function.Injective fun i : Fin (2 ^ 64 - 1 + 1) ↦ UInt64.ofNat i.val := by
    intro i j h
    have h' := congrArg UInt64.toNat h
    simp only [UInt64.toNat_ofNat'] at h'
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  rw [uniformLane, Rpm.Coins.toProbComp_map, Rpm.toProbComp_coin, prEvent_map]
  refine (SampleableType.prEvent_uniformSample_apply_eq_le
    (α := Fin (2 ^ 64 - 1 + 1)) hinj a).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, one_div]
  norm_num

/-- **A uniform digest of a planted leaf takes each value with probability at most
`2^-320`.** -/
theorem prEvent_uniformDigest_eq (t : Digest320) :
    Pr{let x ← uniformDigest.toProbComp}[x = t] ≤ 1 / 2 ^ 320 := by
  let ℓ := uniformLane.toProbComp
  let g : (((UInt64 × UInt64) × UInt64) × UInt64) × UInt64 → Digest320 :=
    fun z ↦ #v[z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2]
  have hg : Function.Injective g := by
    rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ ⟨⟨⟨⟨a', b'⟩, c'⟩, d'⟩, e'⟩ h
    have h0 := congrArg (fun v : Digest320 ↦ v[0]) h
    have h1 := congrArg (fun v : Digest320 ↦ v[1]) h
    have h2 := congrArg (fun v : Digest320 ↦ v[2]) h
    have h3 := congrArg (fun v : Digest320 ↦ v[3]) h
    have h4 := congrArg (fun v : Digest320 ↦ v[4]) h
    simp only [g] at h0 h1 h2 h3 h4
    change a = a' at h0
    change b = b' at h1
    change c = c' at h2
    change d = d' at h3
    change e = e' at h4
    rw [h0, h1, h2, h3, h4]
  have hb : ∀ {α β : Type} (c : Rpm.Coins α) (f : α → Rpm.Coins β),
      (c >>= f).toProbComp = c.toProbComp >>= fun a ↦ (f a).toProbComp :=
    fun c f ↦ Rpm.Free.interp_bind _ c f
  have hp : ∀ {α : Type} (a : α), (pure a : Rpm.Coins α).toProbComp = pure a := fun _ ↦ rfl
  have e : uniformDigest.toProbComp = g <$>
      ((((ℓ >>= fun x ↦ ℓ >>= fun y ↦ pure (x, y)) >>= fun x ↦ ℓ >>= fun y ↦ pure (x, y)) >>=
        fun x ↦ ℓ >>= fun y ↦ pure (x, y)) >>= fun x ↦ ℓ >>= fun y ↦ pure (x, y)) := by
    simp only [uniformDigest, hb, hp, map_bind, bind_assoc, pure_bind, map_pure, g, ℓ]
  have h5 := prEvent_pair_eq_le _ ℓ (prEvent_pair_eq_le _ ℓ (prEvent_pair_eq_le _ ℓ
    (prEvent_pair_eq_le ℓ ℓ prEvent_uniformLane_eq prEvent_uniformLane_eq)
    prEvent_uniformLane_eq) prEvent_uniformLane_eq) prEvent_uniformLane_eq
  have h := prEvent_mem_list_le_of_point _ h5 hg [t]
  rw [e, prEvent_map]
  refine (prEvent_mono _ _ _ fun x hx ↦ List.mem_singleton.mpr hx).trans (h.trans (le_of_eq ?_))
  simp only [List.length_singleton, Nat.cast_one, one_mul, one_div]
  rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

/-! ## The hashes of a level, on the cache -/

/-- The bytes hashed for node `j` above a level: its two children. -/
def pairBytes (level : Array Digest320) (j : Nat) : Bytes :=
  LeanPcs.digestBytes (level.getD (2 * j) default) ++
    LeanPcs.digestBytes (level.getD (2 * j + 1) default)

/-- The input of the hash for node `j` above a level: the bytes of its two children, then SHAKE's
suffix byte. -/
def pairKey (level : Array Digest320) (j : Nat) : Bytes := hKey (pairBytes level j)

/-- **The run of calls of `H` at a list of messages**, on the cache: the answers and the cache
after them. -/
noncomputable def hashRun : List Bytes → RomCache → ProbComp (List Common.DigestBytes320 × RomCache)
  | [], c => pure ([], c)
  | key :: keys, c => do
    let w ← Common.roStep (hs := HFS) (.inl key) c
    let r ← hashRun keys w.2
    pure (w.1 :: r.1, r.2)

/-- Calls of SHAKE256-320 in the game are `hashRun` at their inputs of the hash, the simulator
untouched. -/
theorem runS_mapM_hash {ι : Type} (key : ι → Bytes) (s : RomSim) :
    ∀ (l : List ι) (c : RomCache), runS (l.mapM fun j ↦ lazyOps.hash (key j)) s c =
      (fun r ↦ ((r.1.map digest320Equiv.symm, s), r.2)) <$>
        hashRun (l.map fun j ↦ hKey (key j)) c
  | [], c => by simp [hashRun, runS_pure]
  | j :: l, c => by
    rw [List.mapM_cons, runS_bind, runS_hash]
    simp only [bind_map_left, bind_pure_comp, runS_map, runS_mapM_hash key s l, List.map_cons,
      hashRun, map_bind, Functor.map_map]

/-- The answers of `hashRun` are as many as the messages, and the cache holds answers at the
messages and where it held some. -/
theorem hashRun_support : ∀ (keys : List Bytes) (c : RomCache)
    (r : List Common.DigestBytes320 × RomCache), r ∈ support (hashRun keys c) →
    r.1.length = keys.length ∧ ∀ t, r.2 t ≠ none → c t ≠ none ∨ ∃ key ∈ keys, t = .inl key
  | [], c, r, hr => by
    simp only [hashRun, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨rfl, fun t ht ↦ Or.inl ht⟩
  | key :: keys, c, r, hr => by
    simp only [hashRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨w, hw, r', hr', rfl⟩ := hr
    obtain ⟨hlen, hk⟩ := hashRun_support keys w.2 r' hr'
    refine ⟨by simp [hlen], fun t ht ↦ ?_⟩
    rcases hk t ht with h | ⟨k, hk, rfl⟩
    · by_cases e : t = .inl key
      · exact Or.inr ⟨key, List.mem_cons_self, e⟩
      · rw [(Common.roStep_support _ c hw).2.2 t e] at h
        exact Or.inl h
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, rfl⟩

/-- The cache after `hashRun` has its points among the messages and where it had them. -/
theorem keysWithin_hashRun {keys : List Bytes} {c : RomCache} {L : List HFS.Domain}
    (hL : KeysWithin c L) {r : List Common.DigestBytes320 × RomCache}
    (hr : r ∈ support (hashRun keys c)) : KeysWithin r.2 (L ++ keys.map Sum.inl) := by
  intro t ht
  rcases (hashRun_support keys c r hr).2 t ht with h | ⟨key, hkey, rfl⟩
  · exact List.mem_append_left _ (hL t h)
  · exact List.mem_append_right _ (List.mem_map_of_mem hkey)

/-- The last call of `hashRun` apart. -/
theorem hashRun_append (key : Bytes) : ∀ (keys : List Bytes) (c : RomCache),
    hashRun (keys ++ [key]) c = hashRun keys c >>= fun r ↦
      Common.roStep (hs := HFS) (.inl key) r.2 >>= fun w : Common.DigestBytes320 × RomCache ↦
        pure (r.1 ++ [w.1], w.2)
  | [], c => by simp [hashRun]
  | k :: keys, c => by
    simp only [List.cons_append, hashRun, hashRun_append key keys, bind_assoc, pure_bind]
    rfl

/-! ## The levels, on the cache -/

/-- **The run of the levels above a level**, on the cache: `Prover.levelsH` over `H`. -/
noncomputable def levelsRun :
    Nat → Array Digest320 → RomCache → ProbComp (List (Array Digest320) × RomCache)
  | 0, level, c => pure ([level], c)
  | k + 1, level, c => do
    let r ← hashRun ((List.range (2 ^ k)).map (pairKey level)) c
    let t ← levelsRun k (r.1.map digest320Equiv.symm).toArray r.2
    pure (level :: t.1, t.2)

/-- The levels of a tree in the game are `levelsRun`, the simulator untouched. -/
theorem runS_levelsH (s : RomSim) : ∀ (k : Nat) (level : Array Digest320) (c : RomCache),
    runS (levelsH lazyOps.hash k level) s c = (fun t ↦ ((t.1, s), t.2)) <$> levelsRun k level c
  | 0, level, c => by simp [levelsH, levelsRun, runS_pure]
  | k + 1, level, c => by
    have e : (Array.range (2 ^ k)).mapM (fun j ↦ hashPairH lazyOps.hash
        (level.getD (2 * j) default) (level.getD (2 * j + 1) default)) =
        List.toArray <$> (List.range (2 ^ k)).mapM fun j ↦ lazyOps.hash (pairBytes level j) := by
      rw [Array.mapM_eq_mapM_toList, Array.toList_range]
      rfl
    have ek : (fun j ↦ hKey (pairBytes level j)) = pairKey level := rfl
    rw [levelsH, e, runS_bind, runS_map, runS_mapM_hash, ek]
    simp only [bind_map_left, Functor.map_map, runS_map, runS_levelsH s k, levelsRun,
      map_bind, bind_pure_comp]

/-- Coins drawn in a row in the game are drawn as they are, the states untouched. -/
theorem runS_mapM_liftCoins {α ι : Type} (coins : Rpm.Coins α) (s : RomSim) (c : RomCache) :
    ∀ l : List ι, runS (l.mapM fun _ ↦ lazyOps.lift (Rpm.liftCoins coins)) s c =
      (fun as ↦ ((as, s), c)) <$> l.mapM fun _ ↦ coins.toProbComp
  | [] => by simp [runS_pure]
  | j :: l => by
    rw [List.mapM_cons, runS_bind, runS_liftCoins]
    simp only [bind_map_left, bind_pure_comp, runS_map, runS_mapM_liftCoins coins s c l,
      List.mapM_cons, map_bind, Functor.map_map]

/-- **The run of a planted tree**: uniform leaf digests, then the levels above them on the cache,
the simulator untouched. -/
theorem runS_plantLevels (height : Nat) (s : RomSim) (c : RomCache) :
    runS (plantLevels lazyOps height) s c =
      (fun t ↦ ((t.1.toArray, s), t.2)) <$>
        (((List.range (2 ^ height)).mapM fun _ ↦ uniformDigest.toProbComp) >>= fun leaves ↦
          levelsRun height leaves.toArray c) := by
  rw [plantLevels, Array.mapM_eq_mapM_toList, Array.toList_range, runS_bind, runS_map,
    runS_mapM_liftCoins]
  simp only [bind_map_left, Functor.map_map, runS_map, runS_levelsH, bind_pure_comp, map_bind]

/-- As many draws as asked. -/
theorem length_of_mem_support_draws_mapM {α ι : Type} (μ : ProbComp α) :
    ∀ (l : List ι) (as : List α), as ∈ support (l.mapM fun _ ↦ μ) → as.length = l.length
  | [], as, h => by
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl
  | j :: l, as, h => by
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨a, -, as', has', rfl⟩ := h
    simp [length_of_mem_support_draws_mapM μ l as' has']

/-! ## The root -/

/-- The root of the levels of a tree of a height: the first node of the level of that index. -/
def rootAt (height : Nat) (levels : List (Array Digest320)) : Digest320 :=
  (levels.toArray.getD height #[]).getD 0 default

theorem rootAt_cons (height : Nat) (level : Array Digest320) (levels : List (Array Digest320)) :
    rootAt (height + 1) (level :: levels) = rootAt height levels := by
  simp [rootAt]

/-- A pair below the last node added to a level is a pair of the level. -/
theorem pairKey_snoc_of_lt (l : List Digest320) (a : Digest320) {j : Nat}
    (h : 2 * j + 1 < l.length) : pairKey (l ++ [a]).toArray j = pairKey l.toArray j := by
  simp only [pairKey, pairBytes, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_append_left (show 2 * j < l.length by omega), List.getElem?_append_left h]

/-- The pair of the last node added to a level. -/
theorem pairKey_snoc_last (l : List Digest320) (a : Digest320) {j : Nat}
    (h : 2 * j + 1 = l.length) :
    pairKey (l ++ [a]).toArray j =
      hKey (LeanPcs.digestBytes (l.toArray.getD (2 * j) default) ++ LeanPcs.digestBytes a) := by
  simp only [pairKey, pairBytes, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_append_left (show 2 * j < l.length by omega), h]
  simp

/-- **The last pair of a level was not asked**: `H` holds no answer at the input of the hash for
the last pair of the `2^(k+1)` nodes, and no pair before it has that input. -/
def LastGood (c : RomCache) (level : Array Digest320) (k : Nat) : Prop :=
  c (.inl (pairKey level (2 ^ k - 1))) = none ∧
    ∀ j < 2 ^ k - 1, pairKey level j ≠ pairKey level (2 ^ k - 1)

/-- The point of `H` for the last pair of a level, from its last node. -/
def lastKey (l : List Digest320) (k : Nat) (a : Digest320) : HFS.Domain :=
  .inl (hKey
    (LeanPcs.digestBytes (l.toArray.getD (2 * (2 ^ k - 1)) default) ++ LeanPcs.digestBytes a))

theorem lastKey_injective (l : List Digest320) (k : Nat) : Function.Injective (lastKey l k) :=
  fun _ _ h ↦
    digestBytes_injective (List.append_cancel_left (hKey_injective (Sum.inl.inj h)))

/-- **A level whose last pair was asked** has the point of that pair in a list that does not
depend on its last node: where the cache holds answers, and the pairs before. -/
theorem mem_of_not_lastGood {c : RomCache} {L : List HFS.Domain} (hL : KeysWithin c L)
    {l : List Digest320} {a : Digest320} {k : Nat} (hl : l.length + 1 = 2 ^ (k + 1))
    (h : ¬ LastGood c (l ++ [a]).toArray k) :
    lastKey l k a ∈ L ++ (List.range (2 ^ k - 1)).map fun j ↦ Sum.inl (pairKey l.toArray j) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlast : 2 * (2 ^ k - 1) + 1 = l.length := by rw [pow_succ] at hl; omega
  rw [LastGood, pairKey_snoc_last _ _ hlast, not_and_or] at h
  rcases h with h | h
  · exact List.mem_append_left _ (hL _ h)
  · obtain ⟨j, hj, e⟩ : ∃ j, j < 2 ^ k - 1 ∧ pairKey (l ++ [a]).toArray j =
        hKey (LeanPcs.digestBytes (l.toArray.getD (2 * (2 ^ k - 1)) default) ++
          LeanPcs.digestBytes a) := by
      by_contra hc
      exact h fun j hj e ↦ hc ⟨j, hj, e⟩
    rw [pairKey_snoc_of_lt _ _ (by omega)] at e
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, congrArg _ e⟩)

/-- **The root above a level whose last pair was not asked.** Take an event of the root and the
cache that has probability at most `ε` when the root is a fresh uniform answer of `H`, written
in a cache of at most `M` answers. From a level whose last pair was not asked (`LastGood`), in a
cache that will hold at most `M` answers before the root's, the event has probability at most
`ε`, plus `(M + 1) / 2^320` for each level between: the last pair of that level asked before. -/
theorem levelsRun_root_le (M : Nat) (Q : Digest320 → RomCache → Prop) (ε : ℝ≥0∞)
    (hQ : ∀ (c2 : RomCache) (key : Bytes) (L2 : List HFS.Domain), KeysWithin c2 L2 →
      L2.length ≤ M → c2 (.inl key) = none →
      Pr{let d ← $ᵗ Common.DigestBytes320}[
        Q (digest320Equiv.symm d) (c2.cacheQuery (.inl key) d)] ≤ ε) :
    ∀ (k : Nat) (level : Array Digest320) (c : RomCache) (L : List HFS.Domain), KeysWithin c L →
      L.length + 2 ^ (k + 1) ≤ M + 2 → LastGood c level k →
      Pr{let t ← levelsRun (k + 1) level c}[Q (rootAt (k + 1) t.1) t.2] ≤
        k * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + ε := by
  intro k
  induction k with
  | zero =>
    intro level c L hL hM hg
    have h0 : c (.inl (pairKey level 0)) = none := by simpa using hg.1
    have e : levelsRun 1 level c = (fun d ↦ ([level, #[digest320Equiv.symm d]],
        c.cacheQuery (.inl (pairKey level 0)) d)) <$> ($ᵗ Common.DigestBytes320) := by
      simp [levelsRun, hashRun, Common.roStep_of_none h0]
    rw [e, prEvent_map]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine le_trans (le_of_eq ?_) (hQ c _ L hL (by omega) h0)
    refine prEvent_congr _ _ _ fun d ↦ ?_
    simp [rootAt]
  | succ k ih =>
    intro level c L hL hM hg
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
    have hp2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hrange : List.range (2 ^ (k + 1)) = List.range (2 ^ (k + 1) - 1) ++ [2 ^ (k + 1) - 1] := by
      rw [← List.range_succ]
      congr 1
      omega
    rw [levelsRun, hrange, List.map_append, List.map_cons, List.map_nil, hashRun_append,
      bind_assoc]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun r hr ↦ ?_
    obtain ⟨hlen, hkeys⟩ := hashRun_support _ c r hr
    rw [List.length_map, List.length_range] at hlen
    have hLr := keysWithin_hashRun hL hr
    have hκ : r.2 (.inl (pairKey level (2 ^ (k + 1) - 1))) = none := by
      by_contra h
      rcases hkeys _ h with h' | ⟨key, hkey, e⟩
      · exact h' hg.1
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hkey
        exact hg.2 j (List.mem_range.mp hj) (Sum.inl.inj e).symm
    rw [Common.roStep_of_none hκ]
    simp only [bind_assoc, pure_bind]
    refine (prEvent_bind_le_prEvent_add _ _
      (fun d : Common.DigestBytes320 ↦ ¬ LastGood
        (r.2.cacheQuery (.inl (pairKey level (2 ^ (k + 1) - 1))) d)
        ((r.1 ++ [d]).map digest320Equiv.symm).toArray k) _
      (ε := k * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + ε) fun d hd ↦ ?_).trans ?_
    · rw [bind_pure_comp, prEvent_map]
      simp only [rootAt_cons]
      exact ih _ _ _ (hLr.cacheQuery (.inl (pairKey level (2 ^ (k + 1) - 1))) d) (by
        simp only [List.length_cons, List.length_append, List.length_map, List.length_range]
        omega) (not_not.mp hd)
    · have hbad : Pr{let d ← $ᵗ Common.DigestBytes320}[¬ LastGood
          (r.2.cacheQuery (.inl (pairKey level (2 ^ (k + 1) - 1))) d)
          ((r.1 ++ [d]).map digest320Equiv.symm).toArray k] ≤ ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
        refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans
          ((prEvent_mem_list_le_of_point _ prEvent_uniform_sDigest_eq
            ((lastKey_injective (r.1.map digest320Equiv.symm) k).comp
              digest320Equiv.symm.injective)
            ((Sum.inl (pairKey level (2 ^ (k + 1) - 1)) ::
              (L ++ ((List.range (2 ^ (k + 1) - 1)).map (pairKey level)).map Sum.inl)) ++
              (List.range (2 ^ k - 1)).map fun j ↦
                Sum.inl (pairKey (r.1.map digest320Equiv.symm).toArray j))).trans ?_)
        · rw [List.map_append, List.map_cons, List.map_nil] at hd
          exact mem_of_not_lastGood
            (hLr.cacheQuery (.inl (pairKey level (2 ^ (k + 1) - 1))) d)
            (by rw [List.length_map]; omega) hd
        · rw [one_div, div_eq_mul_inv]
          gcongr
          simp only [List.length_cons, List.length_append, List.length_map, List.length_range]
          omega
      calc _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (k * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + ε) :=
            add_le_add hbad le_rfl
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + ε := by
          push_cast
          ring

/-- **The root of a planted tree.** Take an event of the root and the cache that has probability
at most `ε` when the root is a fresh uniform answer of `H`, written in a cache of at most `M`
answers. In a planted tree of `2^(k+1)` leaves, from a cache that will hold at most `M` answers
before the root's, the event has probability at most `ε`, plus `(M + 1) / 2^320` for each level
below the root: the last pair of that level asked before. -/
theorem plantRun_root_le (M : Nat) (Q : Digest320 → RomCache → Prop) (ε : ℝ≥0∞)
    (hQ : ∀ (c2 : RomCache) (key : Bytes) (L2 : List HFS.Domain), KeysWithin c2 L2 →
      L2.length ≤ M → c2 (.inl key) = none →
      Pr{let d ← $ᵗ Common.DigestBytes320}[
        Q (digest320Equiv.symm d) (c2.cacheQuery (.inl key) d)] ≤ ε)
    (k : Nat) (c : RomCache) (L : List HFS.Domain) (hL : KeysWithin c L)
    (hM : L.length + 2 ^ (k + 1) ≤ M + 2) :
    Pr{let t ← ((List.range (2 ^ (k + 1))).mapM fun _ ↦ uniformDigest.toProbComp) >>=
        fun leaves ↦ levelsRun (k + 1) leaves.toArray c}[Q (rootAt (k + 1) t.1) t.2] ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + ε := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
  have hrange : List.range (2 ^ (k + 1)) = List.range (2 ^ (k + 1) - 1) ++ [2 ^ (k + 1) - 1] := by
    rw [← List.range_succ]
    congr 1
    omega
  rw [hrange, List.mapM_append]
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun init hinit ↦ ?_
  have hlen := length_of_mem_support_draws_mapM _ _ _ hinit
  rw [List.length_range] at hlen
  refine (prEvent_bind_le_prEvent_add _ _
    (fun a : Digest320 ↦ ¬ LastGood c (init ++ [a]).toArray k) _
    (ε := k * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + ε) fun a ha ↦ ?_).trans ?_
  · exact levelsRun_root_le M Q ε hQ k _ c L hL hM (not_not.mp ha)
  · have hbad : Pr{let a ← uniformDigest.toProbComp}[¬ LastGood c (init ++ [a]).toArray k] ≤
        ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
      refine (prEvent_mono _ _ _ fun a ha ↦ ?_).trans
        ((prEvent_mem_list_le_of_point _ prEvent_uniformDigest_eq (lastKey_injective init k)
          (L ++ (List.range (2 ^ k - 1)).map fun j ↦ Sum.inl (pairKey init.toArray j))).trans ?_)
      · exact mem_of_not_lastGood hL (by omega) ha
      · rw [one_div, div_eq_mul_inv]
        gcongr
        simp only [List.length_append, List.length_map, List.length_range]
        omega
    calc _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (k * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + ε) :=
          add_le_add hbad le_rfl
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) + ε := by
        push_cast
        ring

end LeanPcs.Zk

end
