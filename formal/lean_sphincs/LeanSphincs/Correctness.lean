module

public import LeanSphincs.Signer

/-!
# Correctness of 160-bit leanSPHINCS

An honest signature produced by `LeanSphincs.Signer` (`keygen`, `signWithKey`, `sign`) verifies
under the statement's verifier (`Statement/LeanSphincs.lean`: `verify`, `verifyWithKeccak`) for
any state transition function `π : KeccakState → KeccakState`, and in particular for
`Keccak-f[1600]`.

All theorems are conditional on signing returning `some signature` (both the randomizer search and
each layer's WOTS+C counter search are bounded by `attemptLimit = 2^32`, so signing can return
`none`). The known-answer executable `signature-kat` is the only evidence that signing returns
`some`.
-/

namespace Sphincs

open HashSig (HashInput Message bigEndian address)
open HashSig.OverPermutation (shake256 rateBytes squeezeWith)
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (wordBytes digestBytes)

/-! ## Pure `Id` monad, `List`, and length helpers -/

private theorem id_pure {α : Type} (a : α) : Id.run (pure (f := Id) a) = a := rfl

private theorem id_bind {α β : Type} (a : Id α) (f : α → Id β) :
    Id.run (a >>= f) = Id.run (f (Id.run a)) := rfl

private theorem id_map {α β : Type} (f : α → β) (a : Id α) :
    Id.run (f <$> a) = f (Id.run a) := rfl

private theorem id_ite {α : Type} (p : Prop) [Decidable p] (a b : Id α) :
    Id.run (if p then a else b) = if p then Id.run a else Id.run b := by
  split <;> rfl

private theorem foldlM_id {α β : Type} (f : β → α → β) :
    ∀ (xs : List α) (init : β),
      Id.run (xs.foldlM (m := Id) f init) = xs.foldl f init
  | [], _ => rfl
  | x :: rest, init => foldlM_id f rest (f init x)

private theorem mapM_id {α β : Type} (f : α → β) :
    ∀ (xs : List α), Id.run (xs.mapM (m := Id) f) = xs.map f
  | [] => rfl
  | x :: rest => by
    rw [List.mapM_cons, id_bind, id_bind, id_pure]
    exact congrArg (f x :: ·) (mapM_id f rest)

private theorem mem_of_mem_zipIdx {α : Type} {xs : List α} {x : α} {i : Nat} :
    ∀ {k : Nat}, (x, i) ∈ xs.zipIdx k → x ∈ xs := by
  induction xs with
  | nil => intro k h; simp at h
  | cons a rest ih =>
    intro k h
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih hrest)

private theorem getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, hi]

private theorem getD_eq_default {α : Type} (xs : List α) (i : Nat) (d : α) (hi : xs.length ≤ i) :
    xs.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none hi]

private theorem getLastD_eq_getElem {α : Type} :
    ∀ (xs : List α) (d : α) (h : 0 < xs.length), xs.getLastD d = xs[xs.length - 1]
  | [], _, h => by simp at h
  | [_], _, _ => rfl
  | _ :: b :: rest, d, _ => by
    have ih := getLastD_eq_getElem (b :: rest) d (by simp)
    simpa [List.getLastD] using ih

private theorem toList_ofFn_getD {α : Type} {n : Nat} (xs : List α) (d : α) (h : xs.length = n) :
    (Vector.ofFn (n := n) fun i ↦ xs.getD i.val d).toList = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp only [Vector.toList_ofFn, List.getElem_ofFn]
    exact getD_eq_getElem xs i d hi2

private theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := by
  simp [wordBytes]

private theorem digestBytes_length (d : Vector UInt64 4) : (digestBytes d).length = 32 := by
  unfold digestBytes
  rw [List.length_flatMap]
  have hmap : d.toList.map (fun w ↦ (wordBytes w).length) = List.replicate 4 8 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_replicate, wordBytes_length]
  rw [hmap]
  decide

private theorem keccak_length (π : KeccakState → KeccakState) (data : HashInput) :
    (Id.run (keccak (m := Id) π data)).length = 32 := by
  unfold keccak
  rw [id_map]
  exact digestBytes_length _

private theorem tweakableHash_length (π : KeccakState → KeccakState) (P addr x : HashInput) :
    (Id.run (tweakableHash (m := Id) π P addr x)).length = valueBytes := by
  unfold tweakableHash
  rw [id_map, List.length_take, keccak_length]
  rfl

private theorem rateBytes_length (state : KeccakState) : (rateBytes state).length = 136 := by
  unfold rateBytes
  rw [List.length_flatMap]
  have hmap :
      (List.range 17).map (fun i ↦ (wordBytes (LeanVM.Semantics.Keccak.lane state i)).length) =
      List.replicate 17 8 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_replicate, wordBytes_length]
  rw [hmap]
  decide

private theorem squeezeWith_length (π : KeccakState → KeccakState) :
    ∀ (more : Nat) (state : KeccakState),
      (Id.run (squeezeWith (m := Id) π more state)).length = (more + 1) * 136
  | 0, state => by
    unfold squeezeWith
    rw [id_pure, rateBytes_length]
  | more + 1, state => by
    unfold squeezeWith
    rw [id_bind, id_bind, id_pure, List.length_append, rateBytes_length]
    have ih := squeezeWith_length π more (π state)
    change 136 + (Id.run (squeezeWith (m := Id) π more (π state))).length = (more + 1 + 1) * 136
    rw [ih]
    omega

private theorem shake256_length (π : KeccakState → KeccakState) (input : HashInput) (n : Nat) :
    (Id.run (shake256 (m := Id) π input n)).length = n := by
  unfold shake256
  rw [id_bind, id_bind, id_pure, List.length_take, squeezeWith_length]
  change min n (((n - 1) / 136 + 1) * 136) = n
  omega

private theorem bigEndian_length (width x : Nat) : (bigEndian width x).length = width := by
  simp [bigEndian]

/-! ## Chunking and flattening -/

private theorem length_flatten_const {α : Type} {xs : List (List α)} {s : Nat}
    (h : ∀ x ∈ xs, x.length = s) : xs.flatten.length = xs.length * s := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.flatten_cons, List.length_append, h x (by simp),
      ih (fun y hy => h y (by simp [hy])), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem take_drop_flatten_const {α : Type} {xs : List (List α)} {s : Nat}
    (h : ∀ x ∈ xs, x.length = s) :
    ∀ (i : Nat) (hi : i < xs.length), (xs.flatten.drop (s * i)).take s = xs[i] := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x rest ih =>
    intro i hi
    have hx : x.length = s := h x (by simp)
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have hmul : s * (i' + 1) = x.length + s * i' := by
        rw [Nat.mul_succ, hx, Nat.add_comm]
      rw [List.flatten_cons, hmul, ← List.drop_drop,
        List.drop_append_of_le_length (Nat.le_refl _),
        List.drop_of_length_le (Nat.le_refl _), List.nil_append]
      exact ih (fun y hy => h y (by simp [hy])) i' hi'

private theorem mul_add_sub_one_div {k s : Nat} (hs : 0 < s) :
    (k * s + s - 1) / s = k := by
  have h1 : k * s + s - 1 = k * s + (s - 1) := by omega
  rw [h1, Nat.mul_comm k s, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega), Nat.add_zero]

private theorem chunks_length {x : HashInput} {k s : Nat} (hs : 0 < s) (hx : x.length = k * s) :
    (chunks x s).length = k := by
  unfold chunks
  rw [List.length_map, List.length_range, hx]
  exact mul_add_sub_one_div hs

private theorem length_mem_chunks {x : HashInput} {k s : Nat} (hs : 0 < s) (hx : x.length = k * s)
    {c : HashInput} (hc : c ∈ chunks x s) : c.length = s := by
  unfold chunks at hc
  rw [List.mem_map] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  rw [List.mem_range, hx, mul_add_sub_one_div hs] at hi
  rw [List.length_take, List.length_drop, hx]
  have hle : s * i + s ≤ k * s := by
    calc s * i + s = (i + 1) * s := by rw [Nat.succ_mul, Nat.mul_comm]
      _ ≤ k * s := Nat.mul_le_mul_right s hi
  omega

private theorem chunks_flatten {xs : List HashInput} {s : Nat} (hs : 0 < s)
    (hxs : ∀ x ∈ xs, x.length = s) : chunks xs.flatten s = xs := by
  have hlen : (chunks xs.flatten s).length = xs.length :=
    chunks_length hs (length_flatten_const hxs)
  apply List.ext_getElem hlen
  intro i hi1 hi2
  simp only [chunks, List.getElem_map, List.getElem_range]
  exact take_drop_flatten_const hxs i hi2

private theorem secrets_length (π : KeccakState → KeccakState) (P S : HashInput) (count : Nat)
    (addr : HashInput) :
    (Id.run (secrets (m := Id) π P S count addr)).length = count := by
  unfold secrets
  rw [id_map]
  exact chunks_length (by decide) (shake256_length π _ _)

private theorem length_mem_secrets (π : KeccakState → KeccakState) (P S : HashInput) (count : Nat)
    (addr : HashInput) {c : HashInput} (hc : c ∈ Id.run (secrets (m := Id) π P S count addr)) :
    c.length = valueBytes := by
  unfold secrets at hc
  rw [id_map] at hc
  exact length_mem_chunks (by decide) (shake256_length π _ _) hc

private theorem length_getD_of_mem {α : Type} {xs : List (List α)} {s i : Nat}
    (h : ∀ x ∈ xs, x.length = s) (hi : i < xs.length) :
    (xs.getD i []).length = s := by
  rw [getD_eq_getElem _ _ _ hi]
  exact h xs[i] (List.getElem_mem hi)

/-! ## Merkle levels and path climbing -/

private theorem nat_xor_one_even {n : Nat} (he : n % 2 = 0) : n.xor 1 = n + 1 := by
  change n ^^^ 1 = n + 1
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    have h0 : n.testBit 0 = false := by
      rw [Nat.testBit_zero]; exact decide_eq_false (by omega)
    have h1 : (n + 1).testBit 0 = true := by
      rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
    simp [h0, h1]
  | succ k' =>
    have h1 : (1 : Nat).testBit (k' + 1) = false := by
      rw [Nat.testBit_succ]; simp
    have hdiv : (n + 1) / 2 = n / 2 := by omega
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hdiv]

private theorem nat_xor_one_odd {n : Nat} (ho : n % 2 = 1) : n.xor 1 = n - 1 := by
  change n ^^^ 1 = n - 1
  have hm : (n - 1) % 2 = 0 := by omega
  have h1 : (n - 1) ^^^ 1 = n := by
    have := nat_xor_one_even hm
    change (n - 1) ^^^ 1 = (n - 1) + 1 at this
    omega
  conv => lhs; rw [← h1]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem merkleLevels_length (node : Nat → Nat → HashInput → HashInput) :
    ∀ (h : Nat) (leaves : List HashInput),
      (Id.run (merkleLevels (m := Id) node h leaves)).length = h + 1
  | 0, leaves => rfl
  | h + 1, leaves => by
    conv => lhs; unfold merkleLevels
    rw [id_bind, id_bind, id_pure, List.length_append, merkleLevels_length node h leaves]
    simp

private theorem merkleLevels_zero (node : Nat → Nat → HashInput → HashInput) :
    ∀ (h : Nat) (leaves : List HashInput),
      (Id.run (merkleLevels (m := Id) node h leaves)).getD 0 [] = leaves
  | 0, leaves => rfl
  | h + 1, leaves => by
    conv => lhs; unfold merkleLevels
    rw [id_bind, id_bind, id_pure]
    have hpos : 0 < (Id.run (merkleLevels (m := Id) node h leaves)).length := by
      rw [merkleLevels_length]; omega
    rw [getD_eq_getElem _ _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hpos, ← getD_eq_getElem _ _ _ hpos]
    exact merkleLevels_zero node h leaves

private theorem merkleLevels_getD_lt (node : Nat → Nat → HashInput → HashInput)
    (h : Nat) (leaves : List HashInput) {z : Nat} (hz : z ≤ h) :
    (Id.run (merkleLevels (m := Id) node (h + 1) leaves)).getD z [] =
      (Id.run (merkleLevels (m := Id) node h leaves)).getD z [] := by
  conv => lhs; unfold merkleLevels
  rw [id_bind, id_bind, id_pure]
  have hlt : z < (Id.run (merkleLevels (m := Id) node h leaves)).length := by
    rw [merkleLevels_length]; omega
  rw [getD_eq_getElem _ _ _ (by rw [List.length_append]; omega),
    List.getElem_append_left hlt, ← getD_eq_getElem _ _ _ hlt]

private theorem merkleLevels_getLastD (node : Nat → Nat → HashInput → HashInput)
    (h : Nat) (leaves : List HashInput) :
    (Id.run (merkleLevels (m := Id) node h leaves)).getLastD [] =
      (Id.run (merkleLevels (m := Id) node h leaves)).getD h [] := by
  have hlen := merkleLevels_length node h leaves
  rw [getLastD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ _ (by omega)]
  congr 1; omega

private theorem merkleLevels_getD_top (node : Nat → Nat → HashInput → HashInput)
    (h : Nat) (leaves : List HashInput) :
    (Id.run (merkleLevels (m := Id) node (h + 1) leaves)).getD (h + 1) [] =
      let low := (Id.run (merkleLevels (m := Id) node h leaves)).getD h []
      (List.range (low.length / 2)).map fun i ↦
        node (h + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) []) := by
  conv => lhs; unfold merkleLevels
  rw [id_bind, id_bind, id_pure]
  have hlen := merkleLevels_length node h leaves
  rw [getD_eq_getElem _ _ _ (by rw [List.length_append, hlen]; simp),
    List.getElem_append_right (by omega)]
  simp only [hlen, Nat.sub_self, List.getElem_cons_zero, merkleLevels_getLastD, mapM_id]

private theorem merkleLevels_level_length (node : Nat → Nat → HashInput → HashInput)
    {m : Nat} {leaves : List HashInput} (hlen : leaves.length = 2 ^ m) :
    ∀ (h : Nat) (_hh : h ≤ m) (z : Nat) (_hz : z ≤ h),
      ((Id.run (merkleLevels (m := Id) node h leaves)).getD z []).length = 2 ^ (m - z)
  | 0, _, z, hz => by
    have hz0 : z = 0 := by omega
    subst hz0
    rw [merkleLevels_zero, Nat.sub_zero]
    exact hlen
  | h + 1, hh, z, hz => by
    by_cases hzh : z ≤ h
    · rw [merkleLevels_getD_lt node h leaves hzh]
      exact merkleLevels_level_length node hlen h (by omega) z hzh
    · have hzeq : z = h + 1 := by omega
      subst hzeq
      rw [merkleLevels_getD_top]
      dsimp only
      rw [List.length_map, List.length_range,
        merkleLevels_level_length node hlen h (by omega) h (Nat.le_refl _)]
      have hpow : 2 ^ (m - h) = 2 * 2 ^ (m - (h + 1)) := by
        have hsub : m - h = (m - (h + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_div_cancel_left _ (by omega)]

private theorem merkleLevels_level_step (node : Nat → Nat → HashInput → HashInput)
    {m : Nat} {leaves : List HashInput} (hlen : leaves.length = 2 ^ m) :
    ∀ (h : Nat) (_hh : h ≤ m) (z : Nat) (_hz : z < h) (i : Nat) (_hi : i < 2 ^ (m - (z + 1))),
      ((Id.run (merkleLevels (m := Id) node h leaves)).getD (z + 1) []).getD i [] =
        node (z + 1) i
          (((Id.run (merkleLevels (m := Id) node h leaves)).getD z []).getD (2 * i) [] ++
           ((Id.run (merkleLevels (m := Id) node h leaves)).getD z []).getD (2 * i + 1) [])
  | 0, _, _, hz, _, _ => absurd hz (Nat.not_lt_zero _)
  | h + 1, hh, z, hz, i, hi => by
    by_cases hzh : z + 1 ≤ h
    · rw [merkleLevels_getD_lt node h leaves hzh,
        merkleLevels_getD_lt node h leaves (by omega)]
      exact merkleLevels_level_step node hlen h (by omega) z (by omega) i hi
    · have hzeq : z = h := by omega
      subst z
      rw [merkleLevels_getD_top, merkleLevels_getD_lt node h leaves (Nat.le_refl _)]
      dsimp only
      have hlow :
          ((Id.run (merkleLevels (m := Id) node h leaves)).getD h []).length = 2 ^ (m - h) :=
        merkleLevels_level_length node hlen h (by omega) h (Nat.le_refl _)
      have hhalf : ((Id.run (merkleLevels (m := Id) node h leaves)).getD h []).length / 2 =
          2 ^ (m - (h + 1)) := by
        rw [hlow]
        have hsub : m - h = (m - (h + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
      rw [hhalf, getD_eq_getElem _ _ _ (by simp; omega)]
      simp

private theorem merkleLevels_mem_length (node : Nat → Nat → HashInput → HashInput)
    (hnode : ∀ z i x, (node z i x).length = valueBytes)
    {leaves : List HashInput} (hl : ∀ x ∈ leaves, x.length = valueBytes) :
    ∀ (h z : Nat), z ≤ h →
      ∀ x ∈ (Id.run (merkleLevels (m := Id) node h leaves)).getD z [], x.length = valueBytes
  | 0, z, hz, x, hx => by
    have hz0 : z = 0 := by omega
    subst hz0
    rw [merkleLevels_zero] at hx
    exact hl x hx
  | h + 1, z, hz, x, hx => by
    by_cases hzh : z ≤ h
    · rw [merkleLevels_getD_lt node h leaves hzh] at hx
      exact merkleLevels_mem_length node hnode hl h z hzh x hx
    · have hzeq : z = h + 1 := by omega
      subst hzeq
      rw [merkleLevels_getD_top] at hx
      dsimp only at hx
      rw [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact hnode _ _ _

private theorem climb_eq_foldl (node : Nat → Nat → HashInput → HashInput) (val : HashInput)
    (index : Nat) (path : List HashInput) :
    Id.run (climb (m := Id) node val index path) =
      (path.zipIdx 0).foldl
        (fun value (sib, z) ↦
          node (z + 1) (index / 2 ^ (z + 1))
            (if index / 2 ^ z % 2 = 0 then value ++ sib else sib ++ value)) val := by
  unfold climb
  exact foldlM_id _ _ _

private theorem climb_append (node : Nat → Nat → HashInput → HashInput) (val : HashInput)
    (index : Nat) (p1 p2 : List HashInput) :
    Id.run (climb (m := Id) node val index (p1 ++ p2)) =
      (p2.zipIdx p1.length).foldl
        (fun value (sib, z) ↦
          node (z + 1) (index / 2 ^ (z + 1))
            (if index / 2 ^ z % 2 = 0 then value ++ sib else sib ++ value))
        (Id.run (climb (m := Id) node val index p1)) := by
  rw [climb_eq_foldl, climb_eq_foldl, List.zipIdx_append, Nat.zero_add, List.foldl_append]

private theorem climb_merkleLevels_prefix (node : Nat → Nat → HashInput → HashInput)
    {h : Nat} {leaves : List HashInput} (hlen : leaves.length = 2 ^ h)
    {leaf : Nat} (hleaf : leaf < 2 ^ h) :
    ∀ (k : Nat) (_hk : k ≤ h),
      let levels := Id.run (merkleLevels (m := Id) node h leaves)
      let path := (List.range k).map fun z ↦ (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
      Id.run (climb (m := Id) node (leaves.getD leaf []) leaf path) =
        (levels.getD k []).getD (leaf / 2 ^ k) []
  | 0, _ => by
    dsimp only
    rw [climb_eq_foldl, merkleLevels_zero]
    simp
  | k + 1, hk => by
    dsimp only
    rw [List.range_succ, List.map_append, List.map_singleton, climb_append]
    have ih := climb_merkleLevels_prefix node hlen hleaf k (by omega)
    dsimp only at ih
    rw [ih]
    simp only [List.length_map, List.length_range, List.zipIdx_singleton, List.foldl_cons,
      List.foldl_nil]
    have hi : leaf / 2 ^ (k + 1) < 2 ^ (h - (k + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      have : h - (k + 1) + (k + 1) = h := by omega
      rwa [this]
    have hstep := merkleLevels_level_step node hlen h (Nat.le_refl _) k (by omega)
      (leaf / 2 ^ (k + 1)) hi
    have hdiv2 : leaf / 2 ^ (k + 1) = (leaf / 2 ^ k) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [hstep]
    by_cases he : leaf / 2 ^ k % 2 = 0
    · simp only [he, ↓reduceIte]
      have h2i : leaf / 2 ^ k = 2 * (leaf / 2 ^ (k + 1)) := by omega
      have hxor : (leaf / 2 ^ k).xor 1 = 2 * (leaf / 2 ^ (k + 1)) + 1 := by
        rw [nat_xor_one_even he]; omega
      rw [hxor, ← h2i]
    · have ho : leaf / 2 ^ k % 2 = 1 := by omega
      simp only [he, ↓reduceIte]
      have h2i : leaf / 2 ^ k = 2 * (leaf / 2 ^ (k + 1)) + 1 := by omega
      have hxor : (leaf / 2 ^ k).xor 1 = 2 * (leaf / 2 ^ (k + 1)) := by
        rw [nat_xor_one_odd ho]; omega
      rw [hxor, ← h2i]

private theorem climb_merkleLevels (node : Nat → Nat → HashInput → HashInput)
    {h : Nat} {leaves : List HashInput} (hlen : leaves.length = 2 ^ h)
    {leaf : Nat} (hleaf : leaf < 2 ^ h) :
    let levels := Id.run (merkleLevels (m := Id) node h leaves)
    let path := (List.range h).map fun z ↦ (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    Id.run (climb (m := Id) node (leaves.getD leaf []) leaf path) =
      (levels.getD h []).getD 0 [] := by
  have h1 := climb_merkleLevels_prefix node hlen hleaf h (Nat.le_refl _)
  dsimp only at h1 ⊢
  rwa [Nat.div_eq_of_lt hleaf] at h1

private theorem climb_append_surrogates (node : Nat → Nat → HashInput → HashInput)
    (val : HashInput) {leaf : Nat} (hleaf : leaf < 2 ^ keptHeight)
    {path : List HashInput} (hpath : path.length = keptHeight) (surrogates : List HashInput) :
    Id.run (climb (m := Id) node val leaf (path ++ surrogates)) =
      Id.run (surrogates.zipIdx.foldlM (m := Id)
        (fun root (surrogate, j) ↦ node (keptHeight + j + 1) 0 (root ++ surrogate))
        (Id.run (climb (m := Id) node val leaf path))) := by
  rw [climb_append, hpath, foldlM_id]
  have hgen : ∀ (l : List HashInput) (start : Nat) (acc : HashInput),
      (l.zipIdx (keptHeight + start)).foldl
        (fun value (sib, z) ↦
          node (z + 1) (leaf / 2 ^ (z + 1))
            (if leaf / 2 ^ z % 2 = 0 then value ++ sib else sib ++ value)) acc =
      (l.zipIdx start).foldl
        (fun root (surrogate, j) ↦ node (keptHeight + j + 1) 0 (root ++ surrogate)) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons s rest ih =>
      intro start acc
      simp only [List.zipIdx_cons, List.foldl_cons]
      have hpow1 : 2 ^ keptHeight ≤ 2 ^ (keptHeight + start) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow2 : 2 ^ keptHeight ≤ 2 ^ (keptHeight + start + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hz1 : leaf / 2 ^ (keptHeight + start) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hleaf hpow1)
      have hz2 : leaf / 2 ^ (keptHeight + start + 1) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hleaf hpow2)
      simp only [hz1, hz2, Nat.zero_mod, ↓reduceIte]
      have hidx : keptHeight + start + 1 = keptHeight + (start + 1) := by omega
      rw [hidx]
      exact ih (start + 1) _
  simpa using hgen surrogates 0 (Id.run (climb (m := Id) node val leaf path))

private theorem xor_one_lt_pow {h leaf z : Nat} (hleaf : leaf < 2 ^ h) (hz : z < h) :
    (leaf / 2 ^ z).xor 1 < 2 ^ (h - z) := by
  have hdiv : leaf / 2 ^ z < 2 ^ (h - z) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    have : h - z + z = h := by omega
    rwa [this]
  have h2 : 2 ^ (h - z) = 2 * 2 ^ (h - z - 1) := by
    have hsub : h - z = (h - z - 1) + 1 := by omega
    conv => lhs; rw [hsub]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2] at hdiv ⊢
  generalize leaf / 2 ^ z = q at hdiv ⊢
  by_cases he : q % 2 = 0
  · rw [nat_xor_one_even he]; omega
  · rw [nat_xor_one_odd (by omega)]; omega

private theorem merklePath_mem_length (node : Nat → Nat → HashInput → HashInput)
    (hnode : ∀ z i x, (node z i x).length = valueBytes)
    {h : Nat} {leaves : List HashInput} (hlen : leaves.length = 2 ^ h)
    (hmem : ∀ x ∈ leaves, x.length = valueBytes) {leaf : Nat} (hleaf : leaf < 2 ^ h) :
    let levels := Id.run (merkleLevels (m := Id) node h leaves)
    let path := (List.range h).map fun z ↦ (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    ∀ p ∈ path, p.length = valueBytes := by
  intro levels path p hp
  simp only [path, List.mem_map, List.mem_range] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  have hlz : (levels.getD z []).length = 2 ^ (h - z) :=
    merkleLevels_level_length node hlen h (Nat.le_refl _) z (by omega)
  have hlt := xor_one_lt_pow hleaf hz
  exact length_getD_of_mem
    (merkleLevels_mem_length node hnode hmem h z (by omega))
    (by rw [hlz]; exact hlt)

/-! ## WOTS+C -/

private theorem chain_eq_foldl (π : KeccakState → KeccakState) (P : HashInput)
    (layer tree leaf i : Nat) (val : HashInput) (start stop : Nat) :
    Id.run (chain (m := Id) π P layer tree leaf i val start stop) =
      (List.range' start (stop - start)).foldl
        (fun v j ↦ Id.run (tweakableHash (m := Id) π P
          (address layer tree AddressType.chain leaf i j) v)) val := by
  unfold chain
  exact foldlM_id _ _ _

private theorem chain_length (π : KeccakState → KeccakState) (P : HashInput)
    (layer tree leaf i : Nat) (val : HashInput) (hval : val.length = valueBytes)
    (start stop : Nat) :
    (Id.run (chain (m := Id) π P layer tree leaf i val start stop)).length = valueBytes := by
  rw [chain_eq_foldl]
  generalize List.range' start (stop - start) = steps
  induction steps generalizing val with
  | nil => exact hval
  | cons j rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (tweakableHash_length π _ _ _)

private theorem chain_compose (π : KeccakState → KeccakState) (P : HashInput)
    (layer tree leaf i : Nat) (val : HashInput) {start mid stop : Nat}
    (h1 : start ≤ mid) (h2 : mid ≤ stop) :
    Id.run (chain (m := Id) π P layer tree leaf i
      (Id.run (chain (m := Id) π P layer tree leaf i val start mid)) mid stop) =
    Id.run (chain (m := Id) π P layer tree leaf i val start stop) := by
  rw [chain_eq_foldl, chain_eq_foldl, chain_eq_foldl, ← List.foldl_append]
  have hrange : List.range' start (mid - start) ++ List.range' mid (stop - mid) =
      List.range' start (stop - start) := by
    have h := List.range'_append (s := start) (m := mid - start) (n := stop - mid) (step := 1)
    have hadd : start + 1 * (mid - start) = mid := by omega
    have hsum : mid - start + (stop - mid) = stop - start := by omega
    rw [hadd, hsum] at h
    exact h
  rw [hrange]

private theorem digits_getD_le (π : KeccakState → KeccakState) (P : HashInput)
    (layer tree leaf : Nat) (M counter : HashInput) (i : Nat) :
    (Id.run (digits (m := Id) π P layer tree leaf M counter)).getD i 0 ≤ chainLength - 1 := by
  unfold digits
  rw [id_bind, id_map, id_pure]
  by_cases hi : i < chainCount
  · rw [getD_eq_getElem _ _ _ (by simp [hi])]
    simp only [List.getElem_map, List.getElem_range]
    change _ % 16 ≤ 15
    omega
  · rw [getD_eq_default _ _ _ (by simp; omega)]
    decide

private theorem wotsCounter_spec (π : KeccakState → KeccakState) (P : HashInput)
    (layer tree leaf : Nat) (M : HashInput) :
    ∀ (attempts c0 c : Nat) (x : List Nat),
      Id.run (wotsCounter (m := Id) π P layer tree leaf M attempts c0) = some (c, x) →
      Id.run (digits (m := Id) π P layer tree leaf M (bigEndian 4 c)) = x ∧ x.sum = targetSum
  | 0, _, _, _, h => by cases h
  | attempts + 1, c0, c, x, h => by
    unfold wotsCounter at h
    rw [id_bind] at h
    by_cases hsum :
        (Id.run (digits (m := Id) π P layer tree leaf M (bigEndian 4 c0))).sum = targetSum
    · simp only [hsum, ↓reduceIte, id_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hsum⟩
    · simp only [hsum, ↓reduceIte] at h
      exact wotsCounter_spec π P layer tree leaf M attempts (c0 + 1) c x h

private theorem wotsPublicKey_length (π : KeccakState → KeccakState) (P S : HashInput)
    (layer tree leaf : Nat) :
    (Id.run (wotsPublicKey (m := Id) π P S layer tree leaf)).length = valueBytes := by
  unfold wotsPublicKey
  rw [id_bind, id_bind]
  exact tweakableHash_length π _ _ _

private theorem wotsSign_spec (π : KeccakState → KeccakState) (P S : HashInput)
    (layer tree leaf : Nat) (M wots : HashInput)
    (h : Id.run (wotsSign (m := Id) π P S layer tree leaf M) = some wots) :
    wots.length = 4 + chainCount * valueBytes ∧
      Id.run (wotsPublicKeyFromSignature (m := Id) π P layer tree leaf M wots) =
        some (Id.run (wotsPublicKey (m := Id) π P S layer tree leaf)) := by
  unfold wotsSign at h
  rw [id_bind] at h
  cases hc : Id.run (wotsCounter (m := Id) π P layer tree leaf M attemptLimit 0) with
  | none =>
    rw [hc] at h
    cases h
  | some cx =>
    rcases cx with ⟨c, x⟩
    rw [hc] at h
    dsimp only at h
    rw [id_bind, id_bind, id_pure] at h
    injection h with hwots_eq
    obtain ⟨hdig, hsum⟩ := wotsCounter_spec π P layer tree leaf M attemptLimit 0 c x hc
    let starts := Id.run (wotsSecrets (m := Id) π P S layer tree leaf)
    let values := Id.run (starts.zipIdx.mapM (m := Id) fun (start, i) ↦
      chain (m := Id) π P layer tree leaf i start 0 (x.getD i 0))
    have hstarts_len : starts.length = chainCount := secrets_length π P S chainCount _
    have hstarts_mem : ∀ s ∈ starts, s.length = valueBytes :=
      fun s hs => length_mem_secrets π P S chainCount _ hs
    have hval_eq : values = starts.zipIdx.map fun (start, i) ↦
        Id.run (chain (m := Id) π P layer tree leaf i start 0 (x.getD i 0)) :=
      mapM_id _ _
    have hval_len : values.length = chainCount := by
      rw [hval_eq, List.length_map, List.length_zipIdx, hstarts_len]
    have hval_mem : ∀ v ∈ values, v.length = valueBytes := by
      intro v hv
      rw [hval_eq, List.mem_map] at hv
      obtain ⟨⟨st, i⟩, hmem, rfl⟩ := hv
      have hst : st ∈ starts := mem_of_mem_zipIdx hmem
      exact chain_length π P layer tree leaf i st (hstarts_mem st hst) 0 _
    have hflat_len : values.flatten.length = chainCount * valueBytes := by
      rw [length_flatten_const hval_mem, hval_len]
    have hwots_len : wots.length = 4 + chainCount * valueBytes := by
      rw [← hwots_eq, List.length_append, bigEndian_length, hflat_len]
    refine ⟨hwots_len, ?_⟩
    unfold wotsPublicKeyFromSignature wotsPublicKey
    rw [id_bind, id_bind, id_bind]
    have htake : wots.take 4 = bigEndian 4 c := by
      rw [← hwots_eq, List.take_append_of_le_length (by rw [bigEndian_length]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [bigEndian_length]; exact Nat.le_refl _)]
    have hdrop : wots.drop 4 = values.flatten := by
      rw [← hwots_eq, List.drop_append_of_le_length (by rw [bigEndian_length]; exact Nat.le_refl _),
        List.drop_of_length_le (by rw [bigEndian_length]; exact Nat.le_refl _), List.nil_append]
    rw [htake, hdrop, hdig]
    simp only [hsum, ne_eq, not_true_eq_false, ↓reduceIte, id_bind, id_map]
    rw [chunks_flatten (by decide) hval_mem]
    have hends : Id.run (values.zipIdx.mapM (m := Id) fun (value, i) ↦
          chain (m := Id) π P layer tree leaf i value (x.getD i 0) (chainLength - 1)) =
        Id.run (starts.zipIdx.mapM (m := Id) fun (start, i) ↦
          chain (m := Id) π P layer tree leaf i start 0 (chainLength - 1)) := by
      rw [mapM_id, mapM_id]
      have hlen_eq : (values.zipIdx.map fun (value, i) ↦
            Id.run (chain (m := Id) π P layer tree leaf i value (x.getD i 0)
              (chainLength - 1))).length =
          (starts.zipIdx.map fun (start, i) ↦
            Id.run (chain (m := Id) π P layer tree leaf i start 0 (chainLength - 1))).length := by
        simp only [List.length_map, List.length_zipIdx, hval_len, hstarts_len]
      apply List.ext_getElem hlen_eq
      intro i hi1 hi2
      have hi_st : i < starts.length := by
        simp only [List.length_map, List.length_zipIdx] at hi2; exact hi2
      have hi_val : i < values.length := by rw [hval_len, ← hstarts_len]; exact hi_st
      rw [List.getElem_map, List.getElem_map, List.getElem_zipIdx, List.getElem_zipIdx]
      simp only [Nat.zero_add]
      have hvi : values[i]'hi_val =
          Id.run (chain (m := Id) π P layer tree leaf i (starts[i]'hi_st) 0 (x.getD i 0)) := by
        have hget : ∀ (xs : List HashInput) (h : values = xs) (h' : i < xs.length),
            values[i]'hi_val = xs[i]'h' := by intro xs h h'; subst h; rfl
        rw [hget _ hval_eq (by simp only [List.length_map, List.length_zipIdx]; exact hi_st),
          List.getElem_map, List.getElem_zipIdx]
        simp only [Nat.zero_add]
      rw [hvi]
      have hle : x.getD i 0 ≤ chainLength - 1 := by
        rw [← hdig]
        exact digits_getD_le π P layer tree leaf M (bigEndian 4 c) i
      exact chain_compose π P layer tree leaf i (starts[i]'hi_st) (Nat.zero_le _) hle
    rw [hends]

/-! ## FORS -/

private def forsTreeData (π : KeccakState → KeccakState) (P S : HashInput) (tree leaf c s : Nat) :
    HashInput × HashInput :=
  let node := forsNode (m := Id) π P tree leaf c
  let sk := Id.run (secrets (m := Id) π P S (2 ^ forsTreeHeight)
    (address 0 tree AddressType.forsPrf leaf 0 (c * 2 ^ forsTreeHeight)))
  let leaves := sk.zipIdx.map fun (x, j) ↦ node 0 j x
  let levels := Id.run (merkleLevels (m := Id) node forsTreeHeight leaves)
  let path := (List.range forsTreeHeight).map fun z ↦
    (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
  ((levels.getD forsTreeHeight []).getD 0 [], sk.getD s [] ++ path.flatten)

private theorem forsTreeData_spec (π : KeccakState → KeccakState) (P S : HashInput)
    (tree leaf c s : Nat) (hs : s < 2 ^ forsTreeHeight) :
    let (root, opening) := forsTreeData π P S tree leaf c s
    let node := forsNode (m := Id) π P tree leaf c
    opening.length = (forsTreeHeight + 1) * valueBytes ∧
      Id.run (climb (m := Id) node (node 0 s (opening.take valueBytes)) s
        (chunks (opening.drop valueBytes) valueBytes)) = root := by
  dsimp only [forsTreeData]
  let node := forsNode (m := Id) π P tree leaf c
  let sk := Id.run (secrets (m := Id) π P S (2 ^ forsTreeHeight)
    (address 0 tree AddressType.forsPrf leaf 0 (c * 2 ^ forsTreeHeight)))
  let leaves := sk.zipIdx.map fun (x, j) ↦ node 0 j x
  let levels := Id.run (merkleLevels (m := Id) node forsTreeHeight leaves)
  let path := (List.range forsTreeHeight).map fun z ↦
    (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
  have hsk_len : sk.length = 2 ^ forsTreeHeight := secrets_length π P S _ _
  have hsk_mem : ∀ x ∈ sk, x.length = valueBytes := fun x hx => length_mem_secrets π P S _ _ hx
  have hsk_s : (sk.getD s []).length = valueBytes := length_getD_of_mem hsk_mem (by omega)
  have hnode_len : ∀ z i x, (node z i x).length = valueBytes :=
    fun z i x => tweakableHash_length π _ _ _
  have hleaves_len : leaves.length = 2 ^ forsTreeHeight := by
    simp [leaves, hsk_len]
  have hleaves_mem : ∀ x ∈ leaves, x.length = valueBytes := by
    intro x hx
    simp only [leaves, List.mem_map] at hx
    obtain ⟨⟨_, j⟩, _, rfl⟩ := hx
    exact hnode_len 0 j _
  have hpath_mem : ∀ p ∈ path, p.length = valueBytes :=
    merklePath_mem_length node hnode_len hleaves_len hleaves_mem hs
  have hpath_len : path.length = forsTreeHeight := by simp [path]
  have hflat_len : path.flatten.length = forsTreeHeight * valueBytes := by
    rw [length_flatten_const hpath_mem, hpath_len]
  constructor
  · change (sk.getD s [] ++ path.flatten).length = (forsTreeHeight + 1) * valueBytes
    rw [List.length_append, hsk_s, hflat_len, Nat.succ_mul, Nat.add_comm]
  · have htake : (sk.getD s [] ++ path.flatten).take valueBytes = sk.getD s [] := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (sk.getD s [] ++ path.flatten).drop valueBytes = path.flatten := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    change Id.run (climb (m := Id) node
      (node 0 s ((sk.getD s [] ++ path.flatten).take valueBytes)) s
      (chunks ((sk.getD s [] ++ path.flatten).drop valueBytes) valueBytes)) =
      (levels.getD forsTreeHeight []).getD 0 []
    rw [htake, hdrop, chunks_flatten (by decide) hpath_mem]
    have hleaf_eq : node 0 s (sk.getD s []) = leaves.getD s [] := by
      rw [getD_eq_getElem sk s [] (by omega), getD_eq_getElem leaves s [] (by omega)]
      simp [leaves]
    rw [hleaf_eq]
    exact climb_merkleLevels node hleaves_len hs

private theorem forsSign_fold (π : KeccakState → KeccakState) (P S : HashInput) (tree leaf : Nat) :
    ∀ (xs : List (Nat × Nat)) (accR accS : HashInput),
      Id.run (xs.foldlM (m := Id) (fun (roots, sig) (s, c) ↦ do
        let node := forsNode (m := Id) π P tree leaf c
        let sk ← secrets (m := Id) π P S (2 ^ forsTreeHeight)
          (address 0 tree AddressType.forsPrf leaf 0 (c * 2 ^ forsTreeHeight))
        let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
        let levels ← merkleLevels (m := Id) node forsTreeHeight leaves
        let path := (List.range forsTreeHeight).map fun z ↦
          (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
        pure (roots ++ (levels.getD forsTreeHeight []).getD 0 [],
          sig ++ sk.getD s [] ++ path.flatten)) (accR, accS)) =
      (accR ++ (xs.map fun (s, c) ↦ (forsTreeData π P S tree leaf c s).1).flatten,
       accS ++ (xs.map fun (s, c) ↦ (forsTreeData π P S tree leaf c s).2).flatten)
  | [], accR, accS => by
    rw [foldlM_id]
    simp
  | (s, c) :: rest, accR, accS => by
    rw [List.foldlM_cons, id_bind]
    have hstep : Id.run (do
        let node := forsNode (m := Id) π P tree leaf c
        let sk ← secrets (m := Id) π P S (2 ^ forsTreeHeight)
          (address 0 tree AddressType.forsPrf leaf 0 (c * 2 ^ forsTreeHeight))
        let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
        let levels ← merkleLevels (m := Id) node forsTreeHeight leaves
        let path := (List.range forsTreeHeight).map fun z ↦
          (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
        pure (accR ++ (levels.getD forsTreeHeight []).getD 0 [],
          accS ++ sk.getD s [] ++ path.flatten)) =
        (accR ++ (forsTreeData π P S tree leaf c s).1,
         accS ++ (forsTreeData π P S tree leaf c s).2) := by
      simp only [id_bind, id_pure, mapM_id, forsTreeData, List.append_assoc]
    rw [hstep, forsSign_fold π P S tree leaf rest]
    simp [List.append_assoc]

private theorem forsSign_spec (π : KeccakState → KeccakState) (P S : HashInput)
    (tree leaf : Nat) (indices : List Nat)
    (hlen : indices.length = forsTreeCount)
    (hlt : ∀ s ∈ indices, s < 2 ^ forsTreeHeight) :
    (Id.run (forsSign (m := Id) π P S tree leaf indices)).2.length =
        forsTreeCount * (forsTreeHeight + 1) * valueBytes ∧
      Id.run (forsPublicKeyFromSignature (m := Id) π P tree leaf indices
        (Id.run (forsSign (m := Id) π P S tree leaf indices)).2) =
        (Id.run (forsSign (m := Id) π P S tree leaf indices)).1 := by
  let openings := indices.zipIdx.map fun (s, c) ↦ (forsTreeData π P S tree leaf c s).2
  let roots := indices.zipIdx.map fun (s, c) ↦ (forsTreeData π P S tree leaf c s).1
  have hopen_mem : ∀ o ∈ openings, o.length = (forsTreeHeight + 1) * valueBytes := by
    intro o ho
    simp only [openings, List.mem_map] at ho
    obtain ⟨⟨s, c⟩, hmem, rfl⟩ := ho
    have hs : s ∈ indices := mem_of_mem_zipIdx hmem
    exact (forsTreeData_spec π P S tree leaf c s (hlt s hs)).1
  have hopen_len : openings.length = forsTreeCount := by
    simp only [openings, List.length_map, List.length_zipIdx, hlen]
  have hsig_len : openings.flatten.length = forsTreeCount * (forsTreeHeight + 1) * valueBytes := by
    rw [length_flatten_const hopen_mem, hopen_len, Nat.mul_assoc]
  have hpair_eq : Id.run (forsSign (m := Id) π P S tree leaf indices) =
      (Id.run (tweakableHash (m := Id) π P
        (address 0 tree AddressType.forsRoots leaf) roots.flatten),
       openings.flatten) := by
    unfold forsSign
    rw [id_bind, forsSign_fold]
    simp only [List.nil_append, id_bind, id_pure]
    rfl
  rw [hpair_eq]
  refine ⟨hsig_len, ?_⟩
  unfold forsPublicKeyFromSignature
  rw [id_bind, chunks_flatten (by decide) hopen_mem, mapM_id]
  have hroots_eq : ((indices.zip openings).zipIdx.map fun ((s, opening), c) ↦
      show Id HashInput from do
        let node := forsNode (m := Id) π P tree leaf c
        let leafHash ← node 0 s (opening.take valueBytes)
        climb (m := Id) node leafHash s (chunks (opening.drop valueBytes) valueBytes)) = roots := by
    have hroots_len : ((indices.zip openings).zipIdx.map fun ((s, opening), c) ↦
        show Id HashInput from do
          let node := forsNode (m := Id) π P tree leaf c
          let leafHash ← node 0 s (opening.take valueBytes)
          climb (m := Id) node leafHash s (chunks (opening.drop valueBytes) valueBytes)).length =
        roots.length := by
      simp only [List.length_map, List.length_zipIdx, List.length_zip, hopen_len, hlen,
        Nat.min_self, roots]
    apply List.ext_getElem hroots_len
    intro i hi1 hi2
    have hi_ind : i < indices.length := by
      simp only [roots, List.length_map, List.length_zipIdx] at hi2; exact hi2
    rw [List.getElem_map, List.getElem_zipIdx, List.getElem_zip]
    simp only [Nat.zero_add, openings, roots, List.getElem_map, List.getElem_zipIdx]
    have hs : indices[i]'hi_ind < 2 ^ forsTreeHeight :=
      hlt (indices[i]'hi_ind) (List.getElem_mem hi_ind)
    exact (forsTreeData_spec π P S tree leaf i (indices[i]'hi_ind) hs).2
  rw [hroots_eq]

/-! ## Layers and top-level correctness -/

private theorem messageDigest_spec (π : KeccakState → KeccakState) (R P root message : HashInput) :
    let (index, indices) := Id.run (messageDigest (m := Id) π R P root message)
    index < 2 ^ 30 ∧ indices.length = forsTreeCount ∧ ∀ s ∈ indices, s < 2 ^ forsTreeHeight := by
  unfold messageDigest
  rw [id_bind, id_pure]
  refine ⟨?_, by simp, ?_⟩
  · have h1 : toNat (((Id.run (keccak (m := Id) π
        (messageDigestInput R P root message))).drop 22).take 4) % 2 ^ 25 < 2 ^ 25 :=
      Nat.mod_lt _ (by decide)
    have h2 : ((Id.run (keccak (m := Id) π
        (messageDigestInput R P root message))).getD 26 0).toNat % 2 ^ 5 < 2 ^ 5 :=
      Nat.mod_lt _ (by decide)
    omega
  · intro s hs
    simp only [List.mem_map, List.mem_range] at hs
    obtain ⟨c, _, rfl⟩ := hs
    exact Nat.mod_lt _ (by decide)

private theorem randomizer_spec (π : KeccakState → KeccakState) (key : SigningKey)
    (message : HashInput) :
    ∀ (attempts R0 : Nat) (R : HashInput) (index : Nat) (indices : List Nat),
      Id.run (randomizer (m := Id) π key message attempts R0) = some (R, index, indices) →
      R.length = valueBytes ∧
        Id.run (messageDigest (m := Id) π R key.publicSeed key.root message) = (index, indices) ∧
        (position index topLayer).2 < 2 ^ keptHeight
  | 0, _, _, _, _, h => by cases h
  | attempts + 1, R0, R, index, indices, h => by
    unfold randomizer at h
    rw [id_bind] at h
    by_cases hkept : (position (Id.run (messageDigest (m := Id) π (bigEndian valueBytes R0)
        key.publicSeed key.root message)).1 topLayer).2 < 2 ^ keptHeight
    · simp only [hkept, ↓reduceIte, id_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨bigEndian_length _ _, rfl, hkept⟩
    · simp only [hkept, ↓reduceIte] at h
      exact randomizer_spec π key message attempts ((R0 + 1) % 2 ^ (8 * valueBytes))
        R index indices h

private theorem signLayer_lower_spec (π : KeccakState → KeccakState) (key : SigningKey)
    (index layer : Nat) (hl : layer < topLayer) (M sig root : HashInput)
    (h : Id.run (signLayer (m := Id) π key index layer M) = some (sig, root)) :
    sig.length = 4 + chainCount * valueBytes + 5 * valueBytes ∧
      Id.run (verifyLayer (m := Id) π key.publicSeed index layer M sig) = some root := by
  unfold signLayer at h
  rw [id_bind] at h
  let tree := (position index layer).1
  let leaf := (position index layer).2
  cases hw : Id.run (wotsSign (m := Id) π key.publicSeed key.seed layer tree leaf M) with
  | none =>
    rw [hw] at h
    cases h
  | some wots =>
    rw [hw] at h
    simp only [hl, ↓reduceIte, id_bind, id_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hsig, hroot⟩ := h
    obtain ⟨hw_len, hw_ver⟩ := wotsSign_spec π key.publicSeed key.seed layer tree leaf M wots hw
    have hh5 : layerHeights.getD layer 0 = 5 := by
      have : layer = 0 ∨ layer = 1 := by unfold topLayer at hl; omega
      rcases this with rfl | rfl <;> rfl
    let height := layerHeights.getD layer 0
    let node := treeNode (m := Id) π key.publicSeed layer tree
    let leaves := Id.run ((List.range (2 ^ height)).mapM (m := Id) fun j ↦
      wotsPublicKey (m := Id) π key.publicSeed key.seed layer tree j)
    let levels := Id.run (merkleLevels (m := Id) node height leaves)
    let path := (List.range height).map fun z ↦
      (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    have hleaf : leaf < 2 ^ height := by
      change (position index layer).2 < 2 ^ (layerHeights.getD layer 0)
      unfold position
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hleaves_eq : leaves = (List.range (2 ^ height)).map fun j ↦
        Id.run (wotsPublicKey (m := Id) π key.publicSeed key.seed layer tree j) :=
      mapM_id _ _
    have hleaves_len : leaves.length = 2 ^ height := by
      rw [hleaves_eq, List.length_map, List.length_range]
    have hnode_len : ∀ z i x, (node z i x).length = valueBytes :=
      fun _ _ _ => tweakableHash_length π _ _ _
    have hleaves_mem : ∀ x ∈ leaves, x.length = valueBytes := by
      intro x hx
      rw [hleaves_eq, List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact wotsPublicKey_length π _ _ _ _ _
    have hpath_mem : ∀ p ∈ path, p.length = valueBytes :=
      merklePath_mem_length node hnode_len hleaves_len hleaves_mem hleaf
    have hpath_len : path.length = 5 := by
      rw [show path.length = height from by simp [path]]
      exact hh5
    have hflat_len : path.flatten.length = 5 * valueBytes := by
      rw [length_flatten_const hpath_mem, hpath_len]
    constructor
    · rw [← hsig, List.length_append, hw_len, hflat_len]
    · unfold verifyLayer
      rw [id_bind]
      have htake : sig.take (4 + chainCount * valueBytes) = wots := by
        rw [← hsig, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdrop : sig.drop (4 + chainCount * valueBytes) = path.flatten := by
        rw [← hsig, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
          List.nil_append]
      rw [htake, hdrop, hw_ver]
      dsimp only
      rw [id_map, chunks_flatten (by decide) hpath_mem]
      have hpk_eq : Id.run (wotsPublicKey (m := Id) π key.publicSeed key.seed layer tree leaf) =
          leaves.getD leaf [] := by
        rw [hleaves_eq, getD_eq_getElem _ leaf [] (by simp [hleaf]),
          List.getElem_map, List.getElem_range]
      rw [hpk_eq, climb_merkleLevels node hleaves_len hleaf, hroot]

private theorem position_top_tree {index : Nat} (hidx : index < 2 ^ 30) :
    (position index topLayer).1 = 0 := by
  unfold position topLayer layerHeights
  have hsum : ([5, 5, 20].take 2).sum = 10 := by decide
  have hget : [5, 5, 20].getD 2 0 = 20 := by decide
  rw [hsum, hget]
  dsimp only
  omega

private theorem signLayer_top_spec (π : KeccakState → KeccakState) (S : HashInput)
    (index : Nat) (hidx : index < 2 ^ 30) (hkept : (position index topLayer).2 < 2 ^ keptHeight)
    (M sig rootOut : HashInput)
    (h : Id.run (signLayer (m := Id) π (Id.run (keygenBytes (m := Id) π S)).2 index topLayer M) =
      some (sig, rootOut)) :
    sig.length = 4 + chainCount * valueBytes + topHeight * valueBytes ∧
      Id.run (verifyLayer (m := Id) π (Id.run (keygenBytes (m := Id) π S)).2.publicSeed
        index topLayer M sig) = some (Id.run (keygenBytes (m := Id) π S)).2.root := by
  unfold keygenBytes at h ⊢
  simp only [id_bind, id_pure] at h ⊢
  unfold signLayer at h
  rw [id_bind] at h
  let o := Id.run (shake256 (m := Id) π
    (schemeTag ++ List.replicate 8 0 ++ bigEndian 1 keptHeight ++
      address 0 0 AddressType.keys ++ S) (valueBytes + 32))
  let P := o.take valueBytes
  let node := treeNode (m := Id) π P topLayer 0
  let leaves := Id.run ((List.range (2 ^ keptHeight)).mapM (m := Id) fun j ↦
    wotsPublicKey (m := Id) π P S topLayer 0 j)
  let kept := Id.run (merkleLevels (m := Id) node keptHeight leaves)
  let surrogates := Id.run (secrets (m := Id) π P S (topHeight - keptHeight)
    (address topLayer 0 AddressType.surrogate))
  let leaf := (position index topLayer).2
  have htree : (position index topLayer).1 = 0 := position_top_tree hidx
  cases hw : Id.run (wotsSign (m := Id) π P S topLayer (position index topLayer).1 leaf M) with
  | none =>
    rw [hw] at h
    cases h
  | some wots =>
    rw [hw] at h
    simp only [Nat.lt_irrefl, ↓reduceIte, id_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hsig, _⟩ := h
    obtain ⟨hw_len, hw_ver⟩ :=
      wotsSign_spec π P S topLayer (position index topLayer).1 leaf M wots hw
    have hleaves_eq : leaves = (List.range (2 ^ keptHeight)).map fun j ↦
        Id.run (wotsPublicKey (m := Id) π P S topLayer 0 j) :=
      mapM_id _ _
    have hleaves_len : leaves.length = 2 ^ keptHeight := by
      rw [hleaves_eq, List.length_map, List.length_range]
    have hnode_len : ∀ z i x, (node z i x).length = valueBytes :=
      fun _ _ _ => tweakableHash_length π _ _ _
    have hleaves_mem : ∀ x ∈ leaves, x.length = valueBytes := by
      intro x hx
      rw [hleaves_eq, List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact wotsPublicKey_length π _ _ _ _ _
    let path := (List.range keptHeight).map fun z ↦
      (kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    have hpath_mem : ∀ p ∈ path, p.length = valueBytes :=
      merklePath_mem_length node hnode_len hleaves_len hleaves_mem hkept
    have hpath_len : path.length = keptHeight := by simp [path]
    have hsurr_len : surrogates.length = topHeight - keptHeight :=
      secrets_length π P S (topHeight - keptHeight) _
    have hsurr_mem : ∀ s ∈ surrogates, s.length = valueBytes :=
      fun s hs => length_mem_secrets π P S (topHeight - keptHeight) _ hs
    have hall_mem : ∀ p ∈ path ++ surrogates, p.length = valueBytes := by
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hpath_mem p hp1
      · exact hsurr_mem p hp2
    have hflat_eq : path.flatten ++ surrogates.flatten = (path ++ surrogates).flatten := by
      rw [List.flatten_append]
    have htail_len : (path ++ surrogates).flatten.length = topHeight * valueBytes := by
      rw [length_flatten_const hall_mem, List.length_append, hpath_len, hsurr_len]
      have : keptHeight + (topHeight - keptHeight) = topHeight := by decide
      rw [this]
    constructor
    · rw [← hsig, List.append_assoc, hflat_eq, List.length_append, hw_len, htail_len]
    · unfold verifyLayer
      rw [id_bind]
      have htake : sig.take (4 + chainCount * valueBytes) = wots := by
        rw [← hsig, List.append_assoc, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      have hdrop : sig.drop (4 + chainCount * valueBytes) = (path ++ surrogates).flatten := by
        rw [← hsig, List.append_assoc, hflat_eq, List.drop_append_of_le_length (by omega),
          List.drop_of_length_le (by omega), List.nil_append]
      rw [htake, hdrop, hw_ver]
      dsimp only
      rw [id_map, htree, chunks_flatten (by decide) hall_mem]
      have hpk_eq :
          Id.run (wotsPublicKey (m := Id) π P S topLayer 0 leaf) = leaves.getD leaf [] := by
        have hlt : leaf < ((List.range (2 ^ keptHeight)).map fun j ↦
            Id.run (wotsPublicKey (m := Id) π P S topLayer 0 j)).length := by
          rw [List.length_map, List.length_range]; exact hkept
        rw [hleaves_eq, getD_eq_getElem _ leaf [] hlt, List.getElem_map, List.getElem_range]
      rw [hpk_eq, climb_append_surrogates node _ hkept hpath_len surrogates,
        climb_merkleLevels node hleaves_len hkept]

private theorem keygenBytes_lengths (π : KeccakState → KeccakState) (S : HashInput) :
    (Id.run (keygenBytes (m := Id) π S)).1 =
        (Id.run (keygenBytes (m := Id) π S)).2.publicSeed ++
        (Id.run (keygenBytes (m := Id) π S)).2.root ∧
      (Id.run (keygenBytes (m := Id) π S)).2.publicSeed.length = valueBytes ∧
      (Id.run (keygenBytes (m := Id) π S)).2.root.length = valueBytes ∧
      (Id.run (keygenBytes (m := Id) π S)).1.length = 2 * valueBytes := by
  unfold keygenBytes
  simp only [id_bind, id_pure]
  let o := Id.run (shake256 (m := Id) π
    (schemeTag ++ List.replicate 8 0 ++ bigEndian 1 keptHeight ++
      address 0 0 AddressType.keys ++ S) (valueBytes + 32))
  have ho_len : o.length = valueBytes + 32 := shake256_length π _ _
  have hP_len : (o.take valueBytes).length = valueBytes := by
    rw [List.length_take, ho_len]; omega
  let node := treeNode (m := Id) π (o.take valueBytes) topLayer 0
  let leaves := Id.run ((List.range (2 ^ keptHeight)).mapM (m := Id) fun j ↦
    wotsPublicKey (m := Id) π (o.take valueBytes) S topLayer 0 j)
  let kept := Id.run (merkleLevels (m := Id) node keptHeight leaves)
  let surrogates := Id.run (secrets (m := Id) π (o.take valueBytes) S (topHeight - keptHeight)
    (address topLayer 0 AddressType.surrogate))
  have hleaves_eq : leaves = (List.range (2 ^ keptHeight)).map fun j ↦
      Id.run (wotsPublicKey (m := Id) π (o.take valueBytes) S topLayer 0 j) :=
    mapM_id _ _
  have hleaves_len : leaves.length = 2 ^ keptHeight := by
    rw [hleaves_eq, List.length_map, List.length_range]
  have hleaves_mem : ∀ x ∈ leaves, x.length = valueBytes := by
    intro x hx
    rw [hleaves_eq, List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact wotsPublicKey_length π _ _ _ _ _
  have hnode_len : ∀ z i x, (node z i x).length = valueBytes :=
    fun _ _ _ => tweakableHash_length π _ _ _
  have hroot0_len : ((kept.getD keptHeight []).getD 0 []).length = valueBytes := by
    have hl : (kept.getD keptHeight []).length = 1 := by
      have := merkleLevels_level_length node hleaves_len keptHeight (Nat.le_refl _) keptHeight
        (Nat.le_refl _)
      simpa using this
    exact length_getD_of_mem
      (merkleLevels_mem_length node hnode_len hleaves_mem keptHeight keptHeight (Nat.le_refl _))
      (by omega)
  have hfold_len : ∀ (xs : List (HashInput × Nat)) (acc : HashInput),
      acc.length = valueBytes →
      (xs.foldl (fun r (surr, j) ↦ node (keptHeight + j + 1) 0 (r ++ surr)) acc).length =
        valueBytes := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons p rest ih =>
      intro acc _
      exact ih _ (hnode_len _ _ _)
  have hroot_len : (Id.run (surrogates.zipIdx.foldlM (m := Id)
      (fun r (surr, j) ↦ node (keptHeight + j + 1) 0 (r ++ surr))
      ((kept.getD keptHeight []).getD 0 []))).length = valueBytes := by
    rw [foldlM_id]
    exact hfold_len _ _ hroot0_len
  refine ⟨trivial, hP_len, hroot_len, ?_⟩
  rw [List.length_append, hP_len, hroot_len]
  omega

private theorem verifyBytes_signBytes (π : KeccakState → KeccakState) (S message sig : HashInput)
    (hsign : Id.run (signBytes (m := Id) π (Id.run (keygenBytes (m := Id) π S)).2 message) =
      some sig) :
    sig.length = signatureByteCount ∧
      Id.run (verifyBytes (m := Id) π
        (Id.run (keygenBytes (m := Id) π S)).1 message sig) = true := by
  obtain ⟨hpk_eq, hP_len, hroot_len, hpk_len⟩ := keygenBytes_lengths π S
  unfold signBytes at hsign
  rw [id_ite] at hsign
  split at hsign
  · rw [id_pure] at hsign; cases hsign
  rename_i hmsg
  have hmsg_len : message.length = 40 := by omega
  rw [id_bind, id_bind] at hsign
  let key := (Id.run (keygenBytes (m := Id) π S)).2
  let r0 := toNat ((Id.run (keccak (m := Id) π
    (key.prfKey ++ key.publicSeed ++ messageFrame ++ message))).take valueBytes)
  cases hrand : Id.run (randomizer (m := Id) π key message attemptLimit r0) with
  | none =>
    rw [hrand] at hsign
    cases hsign
  | some rii =>
    rcases rii with ⟨R, index, indices⟩
    rw [hrand] at hsign
    dsimp only at hsign
    rw [id_bind] at hsign
    obtain ⟨hR_len, hmd, hkept⟩ :=
      randomizer_spec π key message attemptLimit r0 R index indices hrand
    have hmd_props := messageDigest_spec π R key.publicSeed key.root message
    rw [hmd] at hmd_props
    obtain ⟨hidx, hind_len, hind_lt⟩ := hmd_props
    obtain ⟨hfors_len, hfors_ver⟩ := forsSign_spec π key.publicSeed key.seed
      (position index 0).1 (position index 0).2 indices hind_len hind_lt
    rw [id_bind] at hsign
    cases hs0 : Id.run (signLayer (m := Id) π key index 0
        (Id.run (forsSign (m := Id) π key.publicSeed key.seed
          (position index 0).1 (position index 0).2 indices)).1) with
    | none =>
      rw [hs0] at hsign
      cases hsign
    | some sm0 =>
      rcases sm0 with ⟨sig0, M1⟩
      rw [hs0] at hsign
      dsimp only at hsign
      rw [id_bind] at hsign
      obtain ⟨hsig0_len, hver0⟩ := signLayer_lower_spec π key index 0 (by decide) _ sig0 M1 hs0
      cases hs1 : Id.run (signLayer (m := Id) π key index 1 M1) with
      | none =>
        rw [hs1] at hsign
        cases hsign
      | some sm1 =>
        rcases sm1 with ⟨sig1, M2⟩
        rw [hs1] at hsign
        dsimp only at hsign
        rw [id_bind] at hsign
        obtain ⟨hsig1_len, hver1⟩ := signLayer_lower_spec π key index 1 (by decide) M1 sig1 M2 hs1
        cases hs2 : Id.run (signLayer (m := Id) π key index 2 M2) with
        | none =>
          rw [hs2] at hsign
          cases hsign
        | some sm2 =>
          rcases sm2 with ⟨sig2, M3⟩
          rw [hs2] at hsign
          dsimp only at hsign
          rw [id_pure] at hsign
          injection hsign with hsig_eq
          obtain ⟨hsig2_len, hver2⟩ := signLayer_top_spec π S index hidx hkept M2 sig2 M3 hs2
          have hver2' : Id.run (verifyLayer (m := Id) π key.publicSeed index 2 M2 sig2) =
              some key.root := hver2
          have hsig_len : sig.length = signatureByteCount := by
            rw [← hsig_eq, List.length_append, List.length_append, List.length_append,
              List.length_append, hR_len, hfors_len, hsig0_len, hsig1_len, hsig2_len]
            decide
          refine ⟨hsig_len, ?_⟩
          unfold verifyBytes
          rw [id_ite]
          split
          · rename_i hbad
            omega
          have hpk_take :
              (Id.run (keygenBytes (m := Id) π S)).1.take valueBytes = key.publicSeed := by
            rw [hpk_eq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hpk_drop : (Id.run (keygenBytes (m := Id) π S)).1.drop valueBytes = key.root := by
            rw [hpk_eq, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
              List.nil_append]
          let fors := (Id.run (forsSign (m := Id) π key.publicSeed key.seed
            (position index 0).1 (position index 0).2 indices)).2
          have hfors_len' : fors.length = forsTreeCount * (forsTreeHeight + 1) * valueBytes :=
            hfors_len
          have hsig_R : sig.take valueBytes = R := by
            rw [← hsig_eq, List.append_assoc, List.append_assoc, List.append_assoc,
              List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hsig_afterR : sig.drop valueBytes = fors ++ sig0 ++ sig1 ++ sig2 := by
            rw [← hsig_eq, List.append_assoc, List.append_assoc, List.append_assoc,
              List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
              List.nil_append, ← List.append_assoc, ← List.append_assoc]
          have hsig_fors : (sig.drop valueBytes).take
              (forsTreeCount * (forsTreeHeight + 1) * valueBytes) = fors := by
            rw [hsig_afterR, List.append_assoc, List.append_assoc,
              List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          let s0Offset := valueBytes + forsTreeCount * (forsTreeHeight + 1) * valueBytes
          have hsig_s0 : sig.drop s0Offset = sig0 ++ sig1 ++ sig2 := by
            rw [← List.drop_drop, hsig_afterR, List.append_assoc, List.append_assoc,
              List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
              List.nil_append, ← List.append_assoc]
          let lower := 4 + chainCount * valueBytes + 5 * valueBytes
          have hsig_0 : (sig.drop s0Offset).take lower = sig0 := by
            rw [hsig_s0, List.append_assoc, List.take_append_of_le_length (by omega),
              List.take_of_length_le (by omega)]
          have hsig_s1 : (sig.drop s0Offset).drop lower = sig1 ++ sig2 := by
            rw [hsig_s0, List.append_assoc, List.drop_append_of_le_length (by omega),
              List.drop_of_length_le (by omega), List.nil_append]
          have hsig_1 : ((sig.drop s0Offset).drop lower).take lower = sig1 := by
            rw [hsig_s1, List.take_append_of_le_length (by omega),
              List.take_of_length_le (by omega)]
          have hsig_2 : ((sig.drop s0Offset).drop lower).drop lower = sig2 := by
            rw [hsig_s1, List.drop_append_of_le_length (by omega),
              List.drop_of_length_le (by omega), List.nil_append]
          rw [id_bind, hpk_take, hpk_drop, hsig_R, hmd]
          dsimp only
          rw [id_bind, hsig_fors, hfors_ver, id_bind, hsig_0, hver0]
          dsimp only
          rw [id_bind, hsig_1, hver1]
          dsimp only
          rw [id_bind, hsig_2, hver2']
          dsimp only
          rw [id_pure]
          exact beq_self_eq_true _

/-! ## Public correctness theorems -/

/-- For any state transition function `π : KeccakState → KeccakState`, every signature that
`signWithKey` returns for a key pair generated by `keygen` verifies under `verify`.

Conditional on `signWithKey` returning `some signature`; `signature-kat` is the only evidence
that signing returns `some`. -/
public theorem verify_keygen_signWithKey (π : KeccakState → KeccakState)
    (secretKey : SecretKey) (message : Message) (signature : Signature) :
    let (pk, sk) := Id.run (keygen (m := Id) π secretKey)
    Id.run (signWithKey (m := Id) π sk message) = some signature →
    Id.run (verify (m := Id) π pk message signature) = true := by
  dsimp only
  unfold keygen signWithKey verify
  simp only [id_bind, id_pure, id_map]
  intro hsign
  cases hsb : Id.run (signBytes (m := Id) π
      (Id.run (keygenBytes (m := Id) π secretKey.bytes.toList)).2 message.bytes.toList) with
  | none =>
    rw [hsb] at hsign
    cases hsign
  | some sigBytes =>
    rw [hsb] at hsign
    simp only [Option.map_some, Option.some.injEq] at hsign
    obtain ⟨hsig_len, hver⟩ := verifyBytes_signBytes π secretKey.bytes.toList
      message.bytes.toList sigBytes hsb
    have hpk_len : (Id.run (keygenBytes (m := Id) π secretKey.bytes.toList)).1.length = 40 :=
      (keygenBytes_lengths π secretKey.bytes.toList).2.2.2
    have hpk_bytes : (PublicKey.ofBytes
        (Id.run (keygenBytes (m := Id) π secretKey.bytes.toList)).1).bytes.toList =
        (Id.run (keygenBytes (m := Id) π secretKey.bytes.toList)).1 :=
      toList_ofFn_getD _ _ hpk_len
    have hsig_bytes : signature.bytes.toList = sigBytes := by
      rw [← hsign]
      exact toList_ofFn_getD _ _ hsig_len
    rw [hpk_bytes, hsig_bytes]
    exact hver

/-- For any state transition function `π : KeccakState → KeccakState`, every signature that `sign`
returns verifies under `verify` against the public key produced by `keygen`.

Conditional on `sign` returning `some signature`; `signature-kat` is the only evidence that
signing returns `some`. -/
public theorem verify_keygen_sign (π : KeccakState → KeccakState)
    (secretKey : SecretKey) (message : Message) (signature : Signature)
    (h : Id.run (sign (m := Id) π secretKey message) = some signature) :
    Id.run (verify (m := Id) π (Id.run (keygen (m := Id) π secretKey)).1 message signature) =
      true := by
  unfold sign at h
  rw [id_bind] at h
  exact verify_keygen_signWithKey π secretKey message signature h

/-- Every signature that `sign` returns over `Keccak-f[1600]` verifies under `verifyWithKeccak`
against the public key produced by `keygen`.

Conditional on `sign` returning `some signature`; `signature-kat` is the only evidence that
signing returns `some`. -/
public theorem verifyWithKeccak_keygen_sign
    (secretKey : SecretKey) (message : Message) (signature : Signature)
    (h : Id.run (sign (m := Id) LeanVM.Semantics.keccakF1600 secretKey message) = some signature) :
    verifyWithKeccak (Id.run (keygen (m := Id) LeanVM.Semantics.keccakF1600 secretKey)).1
      message signature = true :=
  verify_keygen_sign LeanVM.Semantics.keccakF1600 secretKey message signature h

end Sphincs
