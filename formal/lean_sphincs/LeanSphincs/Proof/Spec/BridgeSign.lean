module

public import LeanSphincs.Proof.Spec.Codec
import all Batteries.Data.List.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Rpm Concrete Seeded

/-! The signer of `Scheme/Spec.lean`, with fixed hash functions and the key of a seed, returns the
bytes of the proofs' signature. -/

/-! ### Lists and the identity monad -/

private theorem sign_toChunks_nil {α : Type} (n : ℕ) : ([] : List α).toChunks n = [] := by
  cases n <;> rfl

private theorem sign_toChunks_go {α : Type} (n : ℕ) :
    ∀ (xs : List α) (acc₁ : Array α) (acc₂ : Array (List α)), 0 < acc₁.size → acc₁.size ≤ n →
      List.toChunks.go n xs acc₁ acc₂ = acc₂.toList ++ (acc₁.toList ++ xs.take (n - acc₁.size)) ::
        (xs.drop (n - acc₁.size)).toChunks n := by
  intro xs
  induction xs with
  | nil =>
    intro acc₁ acc₂ _ _
    simp [List.toChunks.go, sign_toChunks_nil]
  | cons x xs ih =>
    intro acc₁ acc₂ h0 hn
    rw [List.toChunks.go]
    by_cases h : acc₁.size = n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h2 : (x :: xs).toChunks (m + 1) = List.toChunks.go (m + 1) xs #[x] #[] := rfl
      simp only [h, beq_self_eq_true, ↓reduceIte, Nat.sub_self, List.take_zero, List.append_nil,
        List.drop_zero, h2]
      rw [ih _ _ (by simp) (by simp), ih _ _ (by simp) (by simp)]
      simp
    · have hbeq : (acc₁.size == n) = false := by simpa using h
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih _ _ (by simp) (by simp; omega)]
      have : n - acc₁.size = (n - (acc₁.push x).size) + 1 := by simp; omega
      rw [this]
      simp

/-- A nonempty list in chunks of `n`: its first `n` elements, then the chunks of the rest. -/
theorem sign_toChunks_cons {α : Type} (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl
  have h2 : (x :: xs).toChunks (m + 1) = List.toChunks.go (m + 1) xs #[x] #[] := rfl
  rw [h2, sign_toChunks_go _ _ _ _ (by simp) (by simp)]
  simp

/-- A list of `c` chunks of `k` elements. -/
theorem sign_toChunks_eq {α : Type} (k : ℕ) (hk : 0 < k) : ∀ (c : ℕ) (l : List α), l.length = c * k →
    l.toChunks k = (List.range c).map fun i ↦ (l.drop (k * i)).take k
  | 0, l, hl => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    cases k <;> rfl
  | c + 1, l, hl => by
    have hne : l ≠ [] := by
      rintro rfl
      simp at hl
      omega
    rw [sign_toChunks_cons k hk l hne,
      sign_toChunks_eq k hk c (l.drop k) (by simp [hl, Nat.succ_mul]),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Nat.mul_succ, Nat.add_comm]

theorem sign_mapM_id {α β : Type} (f : α → Id β) (l : List α) : l.mapM f = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl

theorem sign_foldlM_id {α β : Type} (f : β → α → Id β) (l : List α) (b : β) :
    l.foldlM f b = l.foldl f b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldlM_cons]; exact ih (f b a)

/-- A list over `Fin n` as a list over `range n`. -/
theorem sign_map_range_eq_ofFn {α : Type} {n : ℕ} (g : ℕ → α) (f : Fin n → α)
    (h : ∀ i : Fin n, g i.val = f i) : (List.range n).map g = List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact h ⟨i, by simpa using h2⟩

theorem sign_getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD]

theorem sign_zipIdx_ofFn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).zipIdx = List.ofFn fun i : Fin n ↦ (f i, i.val) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zipIdx]

theorem sign_sequenceFin_id {α : Type} : ∀ {n : ℕ} (c : Fin n → Id α), sequenceFin c = fun i ↦ c i
  | 0, c => funext fun i ↦ i.elim0
  | n + 1, c => by
    have h : sequenceFin c = Fin.cases (c 0) (sequenceFin fun i : Fin n ↦ c i.succ) := rfl
    rw [h, sign_sequenceFin_id]
    funext i
    cases i using Fin.cases <;> rfl

/-! ### Bytes -/

@[simp] theorem sign_length_bytesLE (n : ℕ) (v : BitVec (8 * n)) : (bytesLE n v).length = n := by
  simp [bytesLE]

theorem sign_getElem_bytesLE (n : ℕ) (v : BitVec (8 * n)) (i : ℕ) (h : i < (bytesLE n v).length) :
    (bytesLE n v)[i] = UInt8.ofBitVec (v.extractLsb' (8 * i) 8) := by
  simp [bytesLE]

/-- Bytes `s` to `s + k - 1` of a bit vector are the bytes of its bits from `8 s`. -/
theorem sign_bytesLE_extract (n : ℕ) (v : BitVec (8 * n)) (s k : ℕ) (h : s + k ≤ n) :
    ((bytesLE n v).drop s).take k = bytesLE k (v.extractLsb' (8 * s) (8 * k)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < k := by simpa [bytesLE_length] using h2
    rw [List.getElem_take, List.getElem_drop, sign_getElem_bytesLE, sign_getElem_bytesLE]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h3 : 8 * i + j < 8 * k := by omega
    simp only [BitVec.getLsbD_extractLsb', hj, h3, decide_true, Bool.true_and]
    congr 1; omega

theorem sign_toNat_getD_bytesLE (n : ℕ) (v : BitVec (8 * n)) (i : ℕ) (h : i < n) :
    ((bytesLE n v).getD i 0).toNat = v.toNat / 2 ^ (8 * i) % 256 := by
  have hl : i < (bytesLE n v).length := by rw [sign_length_bytesLE]; exact h
  rw [List.getD_eq_getElem _ _ hl, sign_getElem_bytesLE, UInt8.toNat_ofBitVec,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem sign_byte_mod_pow (n i M : ℕ) (h : 8 * i + 8 ≤ M) :
    n % 2 ^ M / 2 ^ (8 * i) % 256 = n / 2 ^ (8 * i) % 256 := by
  obtain ⟨r, rfl⟩ : ∃ r, M = 8 * i + (8 + r) := ⟨M - (8 * i + 8), by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_add, show (256 : ℕ) = 2 ^ 8 by norm_num,
    Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl : (2 : ℕ) ^ 8 ∣ 2 ^ 8 * 2 ^ r)]

theorem sign_two_pow_mul (k : ℕ) : 2 ^ (8 * k) = 256 ^ k := by
  rw [pow_mul]; norm_num

/-- `be` is the big-endian encoding of the proofs. -/
theorem sign_be_eq (w x : ℕ) : be w x = bytesBE w (BitVec.ofNat (8 * w) x) := by
  unfold be bytesBE
  rw [List.map_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < w := by simpa using h1
    rw [sign_getElem_bytesLE, List.getElem_map, List.getElem_range]
    apply UInt8.toNat_inj.mp
    change (BitVec.ofNat 8 (x / 256 ^ i)).toNat =
      (BitVec.extractLsb' (8 * i) 8 (BitVec.ofNat (8 * w) x)).toNat
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      sign_byte_mod_pow x i (8 * w) (by omega), sign_two_pow_mul]

theorem sign_toNat_append (x y : Bytes) : toNat (x ++ y) = toNat x * 256 ^ y.length + toNat y := by
  have aux : ∀ (y : Bytes) (a : ℕ), y.foldl (fun n byte ↦ 256 * n + byte.toNat) a =
      a * 256 ^ y.length + y.foldl (fun n byte ↦ 256 * n + byte.toNat) 0 := by
    intro y
    induction y with
    | nil => intro a; simp
    | cons b y ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons, ih, ih (256 * 0 + b.toNat), List.length_cons, pow_succ]
      ring
  rw [toNat, List.foldl_append, aux]
  rfl

theorem sign_toNat_lt (x : Bytes) : toNat x < 256 ^ x.length := by
  induction x using List.reverseRecOn with
  | nil => simp [toNat]
  | append_singleton x b ih =>
    have hb : toNat [b] = b.toNat := by simp [toNat]
    have hlt := b.toNat_lt
    have h := sign_toNat_append x [b]
    simp only [List.length_singleton, pow_one] at h
    rw [h, hb, List.length_append, List.length_singleton, pow_succ]
    generalize 256 ^ x.length = p at *
    omega

/-- The number of a byte string: its bytes weighted from the last one. -/
theorem sign_toNat_eq_sum (x : Bytes) :
    toNat x = ∑ i ∈ Finset.range x.length, (x.getD (x.length - 1 - i) 0).toNat * 256 ^ i := by
  induction x using List.reverseRecOn with
  | nil => simp [toNat]
  | append_singleton x b ih =>
    have h := sign_toNat_append x [b]
    simp only [List.length_singleton, pow_one] at h
    rw [h, List.length_append, List.length_singleton, Finset.sum_range_succ', ih, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < x.length := Finset.mem_range.mp hi
      rw [show x.length + 1 - 1 - (i + 1) = x.length - 1 - i by omega,
        List.getD_append _ _ _ _ (by omega), pow_succ]
      ring
    · simp [toNat]

/-- The number of bytes `s` to `s + c - 1` of a bit vector. -/
theorem sign_toNat_slice (n : ℕ) (v : BitVec (8 * n)) (s c : ℕ) (h : s + c ≤ n) :
    toNat (((bytesLE n v).drop s).take c) =
      ∑ i ∈ Finset.range c, (v.toNat / 2 ^ (8 * (s + (c - 1 - i))) % 256) * 256 ^ i := by
  have hlen : (((bytesLE n v).drop s).take c).length = c := by simp; omega
  rw [sign_toNat_eq_sum, hlen]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < c := Finset.mem_range.mp hi
  congr 1
  rw [← sign_toNat_getD_bytesLE n v _ (by omega)]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [ite_eq_left (by omega)]

theorem sign_toNat_take (x : Bytes) (c : ℕ) :
    toNat (x.take c) = toNat x / 256 ^ (x.length - c) := by
  have h1 := sign_toNat_append (x.take c) (x.drop c)
  rw [List.take_append_drop, List.length_drop] at h1
  have h2 := sign_toNat_lt (x.drop c)
  rw [List.length_drop] at h2
  rw [h1]
  generalize 256 ^ (x.length - c) = p at *
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]

theorem sign_zipIdx_map_range {α : Type} (g : ℕ → α) (n : ℕ) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i ↦ (g i, i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zipIdx]

/-- A fold that appends to two accumulators. -/
theorem sign_foldl_ofFn_pair {α : Type} : ∀ {n : ℕ} (step : Bytes × Bytes → α → Bytes × Bytes)
    (a : Fin n → α) (f g : Fin n → Bytes)
    (_ : ∀ acc i, step acc (a i) = (acc.1 ++ f i, acc.2 ++ g i)) (acc : Bytes × Bytes),
    (List.ofFn a).foldl step acc = (acc.1 ++ (List.ofFn f).flatten, acc.2 ++ (List.ofFn g).flatten)
  | 0, step, a, f, g, hstep, acc => by simp
  | n + 1, step, a, f, g, hstep, acc => by
    rw [List.ofFn_succ, List.foldl_cons, hstep,
      sign_foldl_ofFn_pair step (fun i ↦ a i.succ) (fun i ↦ f i.succ) (fun i ↦ g i.succ)
        (fun acc i ↦ hstep acc i.succ),
      List.ofFn_succ (f := f), List.ofFn_succ (f := g)]
    simp [List.append_assoc]

/-- A fold that appends to two empty accumulators. -/
theorem sign_foldl_ofFn_pair_nil {α : Type} {n : ℕ} (step : Bytes × Bytes → α → Bytes × Bytes)
    (a : Fin n → α) (f g : Fin n → Bytes)
    (hstep : ∀ acc i, step acc (a i) = (acc.1 ++ f i, acc.2 ++ g i)) :
    (List.ofFn a).foldl step ([], []) = ((List.ofFn f).flatten, (List.ofFn g).flatten) := by
  rw [sign_foldl_ofFn_pair step a f g hstep]
  rfl

theorem sign_flatten_ofFn_three (f : Fin 3 → Bytes) : (List.ofFn f).flatten = f 0 ++ f 1 ++ f 2 := by
  simp [List.ofFn_succ]

theorem sign_toNat_bytesLE32 (o : BitVec (8 * 32)) :
    toNat (bytesLE 32 o) = ∑ j ∈ Finset.range 32, (o.toNat / 256 ^ j % 256) * 256 ^ (31 - j) := by
  have h := sign_toNat_slice 32 o 0 32 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by simp)] at h
  rw [h, ← Finset.sum_range_reflect (fun j ↦ (o.toNat / 256 ^ j % 256) * 256 ^ (31 - j)) 32]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < 32 := Finset.mem_range.mp hi
  simp only [Nat.zero_add, sign_two_pow_mul]
  rw [show 31 - (32 - 1 - i) = i by omega]

theorem sign_bind_id {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

theorem sign_pure_id {α : Type} (a : α) : (pure a : Id α) = a := rfl

theorem sign_map_id {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

theorem sign_flatMap_ofFn {α β : Type} {n : ℕ} (e : Fin n → α) (g : α → List β) :
    (List.ofFn e).flatMap g = (List.ofFn fun i ↦ g (e i)).flatten := by
  rw [List.flatMap_def, List.map_ofFn]
  rfl

/-! ### The parameters and the hashes -/

/-- A kept height and a signature limit that `Params.hyper18` accepts. -/
class Par where
  b : ℕ
  limit : ℕ
  hb : 5 * (3 - 1) + b ≤ 28

/-- The proofs' parameters with a kept height. -/
@[reducible] instance Par.params [Par] : Params :=
  .hyper18 28 3 5 Par.b 16 10 Par.limit (hb := Par.hb)

variable [Par] [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id]

/-- The spec's hashes are the hash calls of the proofs' algorithms run in `Id`, SHAKE256 a table. -/
structure Agree (H : Hashes Id) (T : HashInput → ShakeOutput) : Prop where
  keccak : ∀ x, H.keccak256 x = bytesLE 32 ((oracleHash (m := Id) x))
  shake : ∀ x length, length ≤ 18432 → H.shake256 x length = (bytesLE shakeBytes (T x)).take length
  call : ∀ c : HashInput × ShakeRead,
    (HasQuery.query (spec := ShakeCallSpec) (m := Id) c) = shakePrefix c.2 (T c.1)

variable {H : Hashes Id} {T : HashInput → ShakeOutput}

theorem sign_shakeBytes : shakeBytes = 18432 := (by decide : 18 * max 36 (2 ^ 10) = 18432)

theorem sign_take_bytesLE (o : HashOutput) :
    (bytesLE 32 o).take 18 = bytesLE hashBytes (truncateHash o) :=
  sign_bytesLE_extract 32 o 0 18 (by omega)

/-- The tweakable hash. -/
theorem sign_th_bridge (hH : Agree H T) (P : PublicParameter) (d : HashDomain) (x : HashInput) :
    Gen.th H (bytesLE hashBytes P) (tweakBytes d) x =
      bytesLE hashBytes ((tweakableHash (m := Id) P d x)) := by
  show (H.keccak256 (bytesLE hashBytes P ++ tweakBytes d ++ x)).take 18 = _
  rw [hH.keccak]
  exact sign_take_bytesLE _

theorem sign_adrs_eq (layer tree typ keypair word2 word3 : ℕ) :
    adrs layer tree typ keypair word2 word3 = fieldBytes ⟨BitVec.ofNat 8 layer, BitVec.ofNat 64 tree,
      BitVec.ofNat 8 typ, BitVec.ofNat 32 keypair, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩ := by
  simp only [adrs, fieldBytes, sign_be_eq]

/-- An address of a tree of a layer. -/
theorem sign_adrs_treeFields (typ : ℕ) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : ℕ) :
    adrs (layerAddress lay) tree.val typ keypair word2 word3 =
      fieldBytes (treeFields typ lay tree keypair word2 word3) :=
  sign_adrs_eq ..

/-- `count` secrets of one SHAKE256 call. -/
theorem sign_secrets_bridge (hH : Agree H T) (P S address : Bytes) (count : ℕ) (hc : count ≤ 1024) :
    Gen.secrets H P S count address =
      (List.range count).map fun i ↦ bytesLE hashBytes (secretOf i (T (P ++ address ++ S))) := by
  show (H.shake256 (P ++ address ++ S) (count * 18)).toChunks 18 = _
  have hsb := sign_shakeBytes
  rw [hH.shake _ _ (by omega), sign_toChunks_eq 18 (by omega) count _ (by simp; omega)]
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' : i < count := List.mem_range.mp hi
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega),
    sign_bytesLE_extract shakeBytes _ (18 * i) 18 (by omega), (Nat.mul_assoc 8 18 i).symm]
  rfl

/-- A walk along a chain. -/
theorem sign_chain_bridge (hH : Agree H T) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (c : ChainIndex) (start : ℕ) (value : Digest) :
    ∀ steps : ℕ, start + steps ≤ 15 →
      Gen.chain H (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val c.val
          (bytesLE hashBytes value) start (start + steps) =
        bytesLE hashBytes ((chainWalk (m := Id) P lay tree leaf c start steps value)) := by
  intro steps
  unfold Gen.chain
  rw [sign_foldlM_id, Nat.add_sub_cancel_left]
  induction steps with
  | zero => intro _; rfl
  | succ steps ih =>
    intro h
    have hstep : start + steps < chainLength - 1 := by show _ < 15; omega
    have hw : (chainWalk (m := Id) P lay tree leaf c start (steps + 1) value) =
        (tweakableHash (m := Id) P (.chain lay tree leaf c ⟨start + steps, hstep⟩)
          (bytesLE hashBytes ((chainWalk (m := Id) P lay tree leaf c start steps value)))) := by
      show (if hs : start + steps < chainLength - 1 then
        tweakableHash (m := Id) P (.chain lay tree leaf c ⟨start + steps, hs⟩)
          (bytesLE hashBytes (chainWalk (m := Id) P lay tree leaf c start steps value)) else pure 0) = _
      simp only [hstep, ↓reduceDIte]
    rw [List.range'_concat, List.foldl_concat, ih (by omega), Nat.one_mul, hw, ← sign_th_bridge hH]
    congr 1
    exact sign_adrs_treeFields 0 lay tree leaf.val c.val (start + steps)

/-- The chain starts of a one-time key. -/
theorem sign_wotsSecrets_bridge (hH : Agree H T) (P : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    Gen.wotsSecrets H (bytesLE hashBytes P) (bytesLE 32 seed) (layerAddress lay) tree.val leaf.val =
      List.ofFn fun c : ChainIndex ↦ bytesLE hashBytes ((otsSecrets (m := Id) P lay tree leaf seed) c) := by
  unfold Gen.wotsSecrets
  rw [sign_secrets_bridge hH _ _ _ _ (by decide)]
  refine sign_map_range_eq_ofFn _ _ fun c ↦ ?_
  show _ = bytesLE hashBytes (secretOf c.val ((HasQuery.query (spec := ShakeCallSpec) (m := Id)
    (keygenHashInput P (.ots lay tree leaf) seed, ShakeRead.chains))))
  rw [hH.call, secretOf_shakePrefix_chains, sign_adrs_treeFields]
  rfl

/-- The public key of a one-time key. -/
theorem sign_wotsPk_leaf (hH : Agree H T) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Gen.wotsPk H (bytesLE hashBytes P) (bytesLE 32 seed) (layerAddress lay) tree.val leaf.val =
      bytesLE hashBytes ((leafHash (m := Id) P lay tree leaf
        ((oneTimePublicKey (m := Id) P lay tree leaf seed)))) := by
  have hpk : (oneTimePublicKey (m := Id) P lay tree leaf seed) = fun c ↦
      (chainWalk (m := Id) P lay tree leaf c 0 15 ((otsSecrets (m := Id) P lay tree leaf seed) c)) :=
    sign_sequenceFin_id _
  unfold Gen.wotsPk
  simp only [sign_bind_id, sign_mapM_id]
  rw [sign_wotsSecrets_bridge hH, sign_zipIdx_ofFn, List.map_ofFn]
  have hends : ((fun x : Bytes × ℕ ↦ Gen.chain H (bytesLE hashBytes P) (layerAddress lay) tree.val
      leaf.val x.2 x.1 0 (W - 1)) ∘ fun c : ChainIndex ↦
        (bytesLE hashBytes ((otsSecrets (m := Id) P lay tree leaf seed) c), c.val)) =
      fun c ↦ bytesLE hashBytes ((oneTimePublicKey (m := Id) P lay tree leaf seed) c) := by
    funext c
    rw [hpk]
    exact sign_chain_bridge hH P lay tree leaf c 0 _ 15 (by omega)
  refine Eq.trans ?_ (sign_th_bridge hH P (.leaf lay tree leaf) _)
  show Gen.th H _ _ (List.ofFn ((fun x : Bytes × ℕ ↦ Gen.chain H (bytesLE hashBytes P)
    (layerAddress lay) tree.val leaf.val x.2 x.1 0 (W - 1)) ∘ fun c : ChainIndex ↦
      (bytesLE hashBytes ((otsSecrets (m := Id) P lay tree leaf seed) c), c.val))).flatten = _
  rw [hends, leafPayload, sign_flatMap_ofFn]
  congr 1
  exact sign_adrs_treeFields 1 lay tree leaf.val 0 0

/-- A leaf of a layer's tree. -/
theorem sign_wotsPk_bridge (hH : Agree H T) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (j : ℕ) (hj : j < 2 ^ 18) :
    Gen.wotsPk H (bytesLE hashBytes P) (bytesLE 32 seed) (layerAddress lay) tree.val j =
      bytesLE hashBytes ((Seeded.treeNode (m := Id) P lay tree seed 0 j)) := by
  have hleaf : (leafOfNat j).val = j := Nat.mod_eq_of_lt hj
  have h := sign_wotsPk_leaf hH P lay tree (leafOfNat j) seed
  rw [hleaf] at h
  exact h

/-- The digits of what a one-time key signs. -/
theorem sign_digits_bridge (hH : Agree H T) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (M : HashInput) (c : ℕ) :
    Gen.digits H (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val M (be 4 c) =
      List.ofFn fun i : ChainIndex ↦ (TargetSum.outputEncoding ((oracleHash (m := Id)
        (tweakableHashInput P (.encoding lay tree leaf)
          (M ++ bytesBE 4 (BitVec.ofNat counterBits c))))) i).val := by
  have hin : bytesLE hashBytes P ++ adrs (layerAddress lay) tree.val ENCODING leaf.val ++ M ++ be 4 c =
      tweakableHashInput P (.encoding lay tree leaf) (M ++ bytesBE 4 (BitVec.ofNat counterBits c)) := by
    rw [sign_be_eq, tweakableHashInput, List.append_assoc]
    congr 2
    exact sign_adrs_treeFields 7 lay tree leaf.val 0 0
  unfold Gen.digits
  simp only [sign_bind_id, sign_pure_id, sign_map_id]
  rw [hin, hH.keccak, sign_toNat_bytesLE32]
  exact sign_map_range_eq_ofFn _ _ fun i ↦ rfl

/-! ### WOTS+C signing -/

/-- The opened chain values of the spec for the digits `x`. -/
def specValues (H : Hashes Id) (P S : Bytes) (layer tree leaf : ℕ) (x : List ℕ) : Bytes :=
  ((List.zipIdx (Gen.wotsSecrets (F := Id) H P S layer tree leaf)).map fun (si : Bytes × ℕ) ↦
    (Gen.chain H P layer tree leaf si.2 si.1 0 (x.getD si.2 0) : Bytes)).flatten

/-- The chain values that the spec opens for an encoding are those of the proofs. -/
theorem sign_specValues_bridge (hH : Agree H T) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (e : Encoding) :
    specValues H (bytesLE hashBytes P) (bytesLE 32 seed) (layerAddress lay) tree.val leaf.val
        (List.ofFn fun i : ChainIndex ↦ (e i).val) =
      (List.ofFn fun c : ChainIndex ↦ bytesLE hashBytes ((chainWalk (m := Id) P lay tree leaf c 0
        (e c).val ((otsSecrets (m := Id) P lay tree leaf seed) c)))).flatten := by
  unfold specValues
  rw [sign_wotsSecrets_bridge hH, sign_zipIdx_ofFn, List.map_ofFn]
  congr 2
  funext c
  have hget : (List.ofFn fun i : ChainIndex ↦ (e i).val).getD c.val 0 = (e c).val :=
    sign_getD_ofFn _ c 0
  have hle : (e c).val ≤ 15 := Nat.le_of_lt_succ (e c).isLt
  show Gen.chain H _ _ _ _ c.val _ 0 ((List.ofFn fun i : ChainIndex ↦ (e i).val).getD c.val 0) = _
  rw [hget]
  have h := sign_chain_bridge hH P lay tree leaf c 0 ((otsSecrets (m := Id) P lay tree leaf seed) c)
    (e c).val (by omega)
  rw [Nat.zero_add] at h
  exact h

/-- One attempt of the proofs' counter search, in `Id`. -/
theorem sign_otsSignFrom_succ (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (M : HashInput) (attempts c : ℕ) :
    (otsSignFrom (m := Id) P lay tree leaf seed M (attempts + 1) c) =
      if TargetSum.Valid (TargetSum.outputEncoding ((oracleHash (m := Id) (tweakableHashInput P
          (.encoding lay tree leaf) (M ++ bytesBE 4 (BitVec.ofNat counterBits c)))))) then
        some (BitVec.ofNat counterBits c, fun chain ↦ (chainWalk (m := Id) P lay tree leaf chain 0
          (TargetSum.outputEncoding ((oracleHash (m := Id) (tweakableHashInput P
            (.encoding lay tree leaf) (M ++ bytesBE 4 (BitVec.ofNat counterBits c))))) chain).val
          ((otsSecrets (m := Id) P lay tree leaf seed) chain)))
      else (otsSignFrom (m := Id) P lay tree leaf seed M attempts (c + 1)) := by
  have henc : (encode P lay tree leaf M (BitVec.ofNat counterBits c) : Id (Option Encoding)) =
      TargetSum.decodeOutput ((oracleHash (m := Id) (tweakableHashInput P
          (.encoding lay tree leaf) (M ++ bytesBE 4 (BitVec.ofNat counterBits c))))) := rfl
  rw [otsSignFrom, henc]
  generalize (oracleHash (m := Id) (tweakableHashInput P
          (.encoding lay tree leaf) (M ++ bytesBE 4 (BitVec.ofNat counterBits c)))) = o
  by_cases hv : TargetSum.Valid (TargetSum.outputEncoding o)
  · rw [TargetSum.decodeOutput, ite_eq_left hv, ite_eq_left hv]
    generalize TargetSum.outputEncoding o = e
    simp only [sign_bind_id, sign_sequenceFin_id]
    rfl
  · rw [TargetSum.decodeOutput, ite_eq_right hv, ite_eq_right hv]
    rfl

/-- The two counter searches make the same attempts. -/
theorem sign_wotsCounter_bridge (hH : Agree H T) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (M : HashInput) : ∀ attempts c : ℕ,
    Option.map (fun cx : ℕ × List ℕ ↦ be 4 cx.1 ++ specValues H (bytesLE hashBytes P) (bytesLE 32 seed)
        (layerAddress lay) tree.val leaf.val cx.2)
      (Gen.wotsCounter H (bytesLE hashBytes P) (layerAddress lay) tree.val leaf.val M attempts c) =
    Option.map (fun cv : Counter × (ChainIndex → Digest) ↦
        bytesBE 4 cv.1 ++ (List.ofFn cv.2).flatMap (bytesLE hashBytes))
      ((otsSignFrom (m := Id) P lay tree leaf seed M attempts c))
  | 0, c => rfl
  | attempts + 1, c => by
    rw [sign_otsSignFrom_succ, Gen.wotsCounter]
    simp only [sign_bind_id, sign_pure_id]
    rw [sign_digits_bridge hH, List.sum_ofFn]
    by_cases hv : TargetSum.Valid (TargetSum.outputEncoding ((oracleHash (m := Id) (tweakableHashInput P
          (.encoding lay tree leaf) (M ++ bytesBE 4 (BitVec.ofNat counterBits c))))))
    · have hv' : (∑ i : ChainIndex, (TargetSum.outputEncoding ((oracleHash (m := Id) (tweakableHashInput P
          (.encoding lay tree leaf) (M ++ bytesBE 4 (BitVec.ofNat counterBits c))))) i).val) = Spec.T := hv
      rw [ite_eq_left hv, ite_eq_left hv']
      simp only [Option.map_some]
      rw [sign_specValues_bridge hH, sign_be_eq, sign_flatMap_ofFn]
      rfl
    · have hv' : ¬(∑ i : ChainIndex, (TargetSum.outputEncoding ((oracleHash (m := Id) (tweakableHashInput P
          (.encoding lay tree leaf) (M ++ bytesBE 4 (BitVec.ofNat counterBits c))))) i).val) = Spec.T := hv
      rw [ite_eq_right hv, ite_eq_right hv']
      exact sign_wotsCounter_bridge hH P lay tree leaf seed M attempts (c + 1)

/-- The WOTS+C signature: the counter and the chain values. -/
theorem sign_wotsSign_bridge (hH : Agree H T) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (M : HashInput) :
    Gen.wotsSign H (bytesLE hashBytes P) (bytesLE 32 seed) (layerAddress lay) tree.val leaf.val M =
      Option.map (fun cv : Counter × (ChainIndex → Digest) ↦
          bytesBE 4 cv.1 ++ (List.ofFn cv.2).flatMap (bytesLE hashBytes))
        ((otsSign (m := Id) P lay tree leaf seed M)) := by
  have hA : encodingAttemptLimit = ATTEMPTS := rfl
  unfold otsSign
  rw [hA, ← sign_wotsCounter_bridge hH P lay tree leaf seed M ATTEMPTS 0]
  unfold Gen.wotsSign
  simp only [sign_bind_id, sign_mapM_id]
  generalize Gen.wotsCounter H _ _ _ _ _ ATTEMPTS 0 = r
  rcases r with _ | ⟨c, x⟩ <;> rfl

/-! ### Trees -/

theorem sign_getD_map_range {α : Type} (g : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map g).getD i d = g i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The levels of a tree whose leaves and nodes are the encodings of `v`. -/
theorem sign_merkle_levels (node : ℕ → ℕ → Bytes → Id Bytes) (h : ℕ) (v : ℕ → ℕ → Digest)
    (hnode : ∀ z i, z < h → i < 2 ^ (h - (z + 1)) →
      node (z + 1) i (bytesLE hashBytes (v z (2 * i)) ++ bytesLE hashBytes (v z (2 * i + 1))) =
        bytesLE hashBytes (v (z + 1) i)) :
    ∀ k, k ≤ h → Gen.merkle node k ((List.range (2 ^ h)).map fun i ↦ bytesLE hashBytes (v 0 i)) =
      (List.range (k + 1)).map fun z ↦
        (List.range (2 ^ (h - z))).map fun i ↦ bytesLE hashBytes (v z i)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Gen.merkle]
    simp only [sign_bind_id, sign_pure_id, sign_mapM_id]
    rw [sign_merkle_levels node h v hnode k (by omega), List.range_succ (n := k + 1), List.map_append,
      List.map_singleton]
    congr 1
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat, List.length_map,
      List.length_range]
    have hpow : 2 ^ (h - k) = 2 ^ (h - (k + 1)) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow, Nat.mul_div_cancel _ (by omega)]
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' : i < 2 ^ (h - (k + 1)) := List.mem_range.mp hi
    rw [← hpow, sign_getD_map_range _ _ _ _ (by omega), sign_getD_map_range _ _ _ _ (by omega)]
    exact hnode k i (by omega) hi'

/-- A node of the levels of a tree. -/
theorem sign_levels_getD (h : ℕ) (v : ℕ → ℕ → Digest) (z i : ℕ) (hz : z ≤ h) (hi : i < 2 ^ (h - z)) :
    (((List.range (h + 1)).map fun z ↦
      (List.range (2 ^ (h - z))).map fun i ↦ bytesLE hashBytes (v z i)).getD z []).getD i [] =
      bytesLE hashBytes (v z i) := by
  rw [sign_getD_map_range _ _ _ _ (by omega), sign_getD_map_range _ _ _ _ hi]

/-- The sibling of a leaf's ancestor at height `z` is a node of the tree. -/
theorem sign_sibling_lt (h leaf z : ℕ) (hleaf : leaf < 2 ^ h) (hz : z < h) :
    (leaf / 2 ^ z).xor 1 < 2 ^ (h - z) := by
  have hlt : leaf / 2 ^ z < 2 ^ (h - z) := by
    apply Nat.div_lt_of_lt_mul
    rwa [← pow_add, Nat.add_sub_cancel' hz.le]
  exact Nat.xor_lt_two_pow hlt (Nat.one_lt_two_pow (by omega))

/-! ### The digest and the randomizer -/

theorem sign_forsMessageBytes : forsMessageBytes = 20 := by
  have h1 : forsTrees = 16 := rfl
  have h2 : forsHeight = 10 := rfl
  rw [forsMessageBytes, h1, h2]

theorem sign_bottomHeight : bottomHeight = 5 := rfl

theorem sign_treeIndexBytes : treeIndexBytes = 3 := by
  have h1 : totalHeight = 28 := rfl
  rw [treeIndexBytes, sign_bottomHeight, h1]

theorem sign_leafIndexBytes : leafIndexBytes = 1 := by
  rw [leafIndexBytes, sign_bottomHeight]

theorem sign_digestBytes : digestBytes = 24 := by
  rw [digestBytes, sign_treeIndexBytes, sign_leafIndexBytes, sign_forsMessageBytes]

theorem sign_digestCalls : digestCalls = 1 := by
  rw [digestCalls, sign_digestBytes]

theorem sign_messageDigestBits : messageDigestBits = 192 := by
  rw [messageDigestBits, sign_digestBytes]

theorem sign_context : CONTEXT = messageContext := by decide +kernel

theorem sign_frame (msg : Message) : FRAME ++ bytesLE 36 msg = framedMessage msg := by
  rw [framedMessage, FRAME, sign_context]

/-- The digest of the proofs is cut from one call. -/
theorem sign_messageDigest_eq (P : PublicParameter) (root : Digest) (msg : Message) (r : Randomness) :
    messageDigest (m := Id) P root msg r = truncateMessageDigest fun _ : DigestCall ↦
      oracleHash (m := Id) (messageDigestInput P root msg r) := by
  unfold messageDigest
  simp only [sign_bind_id]
  rw [sign_sequenceFin_id]
  rfl

theorem sign_digestByte (o : HashOutput) (j : ℕ) (hj : j < 24) :
    digestByte (truncateMessageDigest fun _ : DigestCall ↦ o) j = o.toNat / 2 ^ (8 * j) % 256 := by
  have hval : digestValue (fun _ : DigestCall ↦ o) = o.toNat := by
    have h1 := digestValue_mod (fun _ : DigestCall ↦ o)
    have h2 := digestValue_lt (fun _ : DigestCall ↦ o)
    rw [sign_digestCalls, Nat.mul_one] at h2
    rw [Nat.mod_eq_of_lt h2] at h1
    exact h1
  rw [digestByte, truncateMessageDigest, BitVec.toNat_ofNat, hval, sign_messageDigestBits,
    sign_byte_mod_pow _ _ _ (by omega)]

/-- A field of the digest is the number of its bytes. -/
theorem sign_digestInt (o : HashOutput) (s c : ℕ) (h : s + c ≤ 24) :
    digestInt (truncateMessageDigest fun _ : DigestCall ↦ o) s c =
      toNat (((bytesLE 32 o).drop s).take c) := by
  rw [sign_toNat_slice 32 o s c (by omega), digestInt,
    Fin.sum_univ_eq_sum_range (fun i ↦ digestByte (truncateMessageDigest fun _ : DigestCall ↦ o)
      (s + (c - 1 - i)) * 256 ^ i) c]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < c := Finset.mem_range.mp hi
  rw [sign_digestByte o _ (by omega)]

/-- The index and the FORS leaves of a digest. -/
theorem sign_digest_bridge (hH : Agree H T) (P : PublicParameter) (root : Digest) (msg : Message)
    (r : Randomness) :
    Gen.digest H (bytesBE hashBytes r) (bytesLE hashBytes P) (bytesLE hashBytes root) (bytesLE 36 msg) =
      ((digestIndex (messageDigest (m := Id) P root msg r)).val,
        List.ofFn fun κ : FTree ↦ (digestLeaves (messageDigest (m := Id) P root msg r) κ).val) := by
  have hin : bytesBE hashBytes r ++ bytesLE hashBytes P ++ bytesLE hashBytes root ++ FRAME ++
      bytesLE 36 msg = messageDigestInput P root msg r := by
    rw [messageDigestInput, ← sign_frame, List.append_assoc]
  unfold Gen.digest
  simp only [sign_bind_id, sign_pure_id]
  rw [hin, hH.keccak, sign_messageDigest_eq]
  generalize oracleHash (m := Id) (messageDigestInput P root msg r) = o
  have h20 := sign_digestInt o 0 20 (by omega)
  have h3 := sign_digestInt o 20 3 (by omega)
  have h1 := sign_digestInt o 23 1 (by omega)
  rw [List.drop_zero] at h20
  have hb : digestInt (truncateMessageDigest fun _ : DigestCall ↦ o) 23 1 =
      ((bytesLE 32 o).getD 23 0).toNat := by
    rw [sign_toNat_getD_bytesLE 32 o 23 (by omega), ← sign_digestByte o 23 (by omega), digestInt]
    simp
  refine congrArg₂ Prod.mk ?_ ?_
  · show _ = digestTree _ * 2 ^ bottomHeight + digestKeypair _
    rw [digestTree, digestKeypair, sign_forsMessageBytes, sign_treeIndexBytes, sign_leafIndexBytes,
      sign_bottomHeight, h3, hb]
    rfl
  · refine sign_map_range_eq_ofFn _ _ fun κ ↦ ?_
    show _ = digestInt _ 0 forsMessageBytes / 2 ^ (8 * forsMessageBytes - forsHeight * (κ.val + 1)) %
      2 ^ forsHeight
    rw [sign_forsMessageBytes, h20]
    rfl

/-- The spec's test of the kept leaves is the proofs' `Landed`. -/
theorem sign_landed_iff (index : Index) : (position index.val 2).2 < 2 ^ Par.b ↔ Landed index := by
  have hlt : index.val < 2 ^ 28 := index.isLt
  have h1 : (position index.val 2).2 = index.val / 2 ^ 10 % 2 ^ 18 := rfl
  have h2 : index.val / 2 ^ 10 < 2 ^ 18 := by omega
  rw [h1, Nat.mod_eq_of_lt h2]
  show _ ↔ index.val / 2 ^ (10 + Par.b) = 0
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos Par.b
  omega

theorem sign_ofNat_succ (w R : ℕ) : BitVec.ofNat w ((R + 1) % 2 ^ w) = BitVec.ofNat w R + 1 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- One attempt of the proofs' randomizer search, in `Id`. -/
theorem sign_signDigestLoop_succ (sk : Seeded.SecretKey) (msg : Message) (attempts : ℕ)
    (r : Randomness) :
    signDigestLoop (m := Id) sk msg (attempts + 1) r =
      if Landed (digestIndex (messageDigest (m := Id) sk.parameter sk.root msg r)) then
        some (r, digestIndex (messageDigest (m := Id) sk.parameter sk.root msg r))
      else signDigestLoop (m := Id) sk msg attempts (r + 1) := by
  have hatt : signAttempt (m := Id) sk msg r =
      if Landed (blockIndex (oracleHash (m := Id) (messageDigestInput sk.parameter sk.root msg r))) then
        some (blockIndex (oracleHash (m := Id) (messageDigestInput sk.parameter sk.root msg r)))
      else none := rfl
  rw [signDigestLoop, hatt, sign_messageDigest_eq, digestIndex_truncate]
  generalize blockIndex (oracleHash (m := Id) (messageDigestInput sk.parameter sk.root msg r)) = i
  by_cases hl : Landed i
  · rw [ite_eq_left hl, ite_eq_left hl]
    rfl
  · rw [ite_eq_right hl, ite_eq_right hl]
    rfl

/-- A randomizer that the proofs' search returns lands, with the index of its digest. -/
theorem sign_signDigestLoop_some (sk : Seeded.SecretKey) (msg : Message) :
    ∀ (attempts : ℕ) (r0 r : Randomness) (i : Index),
      signDigestLoop (m := Id) sk msg attempts r0 = some (r, i) →
        i = digestIndex (messageDigest (m := Id) sk.parameter sk.root msg r) ∧ Landed i
  | 0, r0, r, i, h => by
    have h0 : signDigestLoop (m := Id) sk msg 0 r0 = none := rfl
    rw [h0] at h
    cases h
  | attempts + 1, r0, r, i, h => by
    rw [sign_signDigestLoop_succ] at h
    by_cases hl : Landed (digestIndex (messageDigest (m := Id) sk.parameter sk.root msg r0))
    · rw [ite_eq_left hl] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, hl⟩
    · rw [ite_eq_right hl] at h
      exact sign_signDigestLoop_some sk msg attempts (r0 + 1) r i h

/-- The two randomizer searches make the same attempts. -/
theorem sign_randomizer_bridge (hH : Agree H T) (sk : Seeded.SecretKey) (msg : Message) :
    ∀ attempts R : ℕ,
      Gen.randomizer H (encSecretKey Par.b sk) (bytesLE 36 msg) attempts R =
        Option.map (fun ri : Randomness × Index ↦ (bytesBE hashBytes ri.1, ri.2.val,
            List.ofFn fun κ : FTree ↦
              (digestLeaves (messageDigest (m := Id) sk.parameter sk.root msg ri.1) κ).val))
          (signDigestLoop (m := Id) sk msg attempts (BitVec.ofNat digestBits R))
  | 0, R => rfl
  | attempts + 1, R => by
    have hbe : be N R = bytesBE hashBytes (BitVec.ofNat digestBits R) := sign_be_eq 18 R
    have hnext : BitVec.ofNat digestBits ((R + 1) % 2 ^ (8 * N)) = BitVec.ofNat digestBits R + 1 :=
      sign_ofNat_succ digestBits R
    have hd := sign_digest_bridge hH sk.parameter sk.root msg (BitVec.ofNat digestBits R)
    rw [Gen.randomizer, sign_signDigestLoop_succ]
    simp only [sign_bind_id, sign_pure_id]
    rw [hbe]
    show (match Gen.digest H (bytesBE hashBytes (BitVec.ofNat digestBits R))
        (bytesLE hashBytes sk.parameter) (bytesLE hashBytes sk.root) (bytesLE 36 msg) with
      | (index, indices) => if (position index 2).2 < 2 ^ Par.b then
          some (bytesBE hashBytes (BitVec.ofNat digestBits R), index, indices)
        else Gen.randomizer H (encSecretKey Par.b sk) (bytesLE 36 msg) attempts
          ((R + 1) % 2 ^ (8 * N))) = _
    rw [hd]
    by_cases hl : Landed (digestIndex (messageDigest (m := Id) sk.parameter sk.root msg
        (BitVec.ofNat digestBits R)))
    · rw [ite_eq_left hl]
      simp only [ite_eq_left ((sign_landed_iff _).mpr hl)]
      rfl
    · rw [ite_eq_right hl]
      simp only [ite_eq_right (fun h ↦ hl ((sign_landed_iff _).mp h))]
      rw [sign_randomizer_bridge hH sk msg attempts ((R + 1) % 2 ^ (8 * N)), hnext]

/-! ### FORS -/

/-- A secret of a FORS tree. -/
theorem sign_forsSecrets_apply (hH : Agree H T) (P : PublicParameter) (index : Index)
    (seed : MasterSeed) (κ : FTree) (lf : FLeaf) :
    forsSecrets (m := Id) P index κ seed lf =
      secretOf lf.val (T (keygenHashInput P (.fors index κ) seed)) := by
  show secretOf lf.val (HasQuery.query (spec := ShakeCallSpec) (m := Id)
    (keygenHashInput P (.fors index κ) seed, ShakeRead.leaves)) = _
  rw [hH.call, secretOf_shakePrefix_leaves]

/-- The secrets of a FORS tree. -/
theorem sign_fors_secrets (hH : Agree H T) (P : PublicParameter) (index : Index) (seed : MasterSeed)
    (κ : FTree) :
    Gen.secrets H (bytesLE hashBytes P) (bytesLE 32 seed) (2 ^ 10)
        (adrs 0 (instanceTree index).val FORS_PRF (instanceKeypair index).val 0 (κ.val * 2 ^ 10)) =
      (List.range (2 ^ 10)).map fun j ↦
        bytesLE hashBytes (secretOf j (T (keygenHashInput P (.fors index κ) seed))) := by
  have hi : forsTreeIndex κ 0 0 = κ.val * 2 ^ 10 := by
    unfold forsTreeIndex
    simp only [show forsHeight = 10 from rfl, Nat.sub_zero, Nat.add_zero]
  have hadr : adrs 0 (instanceTree index).val FORS_PRF (instanceKeypair index).val 0 (κ.val * 2 ^ 10) =
      fieldBytes (keygenDomainFields (.fors index κ)) := by
    rw [← hi]
    exact sign_adrs_treeFields 6 bottomLayer (instanceTree index) (instanceKeypair index).val 0
      (forsTreeIndex κ 0 0)
  rw [sign_secrets_bridge hH _ _ _ _ (by decide), hadr]
  rfl

theorem sign_fors_leafHash (hH : Agree H T) (P : PublicParameter) (index : Index) (seed : MasterSeed)
    (κ : FTree) (lf : FLeaf) (j : ℕ) (hj : lf.val = j) :
    Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val (instanceKeypair index).val κ.val 0 j
        (bytesLE hashBytes (secretOf j (T (keygenHashInput P (.fors index κ) seed)))) =
      bytesLE hashBytes (forsLeafHash (m := Id) P index κ lf
        (forsSecrets (m := Id) P index κ seed lf)) := by
  subst hj
  rw [forsLeafHash, ← sign_th_bridge hH, sign_forsSecrets_apply hH]
  show Gen.th H _ (adrs 0 (instanceTree index).val FORS_TREE (instanceKeypair index).val 0
    (κ.val * 2 ^ (A - 0) + lf.val)) _ = _
  congr 1
  exact sign_adrs_treeFields 3 bottomLayer (instanceTree index) (instanceKeypair index).val 0
    (κ.val * 2 ^ (forsHeight - 0) + lf.val)

/-- A leaf of a FORS tree. -/
theorem sign_fors_leaf (hH : Agree H T) (P : PublicParameter) (index : Index) (seed : MasterSeed)
    (κ : FTree) (j : ℕ) (hj : j < 2 ^ 10) :
    Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val (instanceKeypair index).val κ.val 0 j
        (bytesLE hashBytes (secretOf j (T (keygenHashInput P (.fors index κ) seed)))) =
      bytesLE hashBytes (Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) 0 j) :=
  sign_fors_leafHash hH P index seed κ ⟨j % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j
    (Nat.mod_eq_of_lt hj)

theorem sign_fors_nodeHash (hH : Agree H T) (P : PublicParameter) (index : Index)
    (κ : FTree) (level : FLevel) (node : FLeaf) (i : ℕ) (hi : node.val = i) (left right : Digest) :
    Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val (instanceKeypair index).val κ.val
        (level.val + 1) i (bytesLE hashBytes left ++ bytesLE hashBytes right) =
      bytesLE hashBytes (tweakableHash (m := Id) P (.forsNode index κ level node)
        (nodePayload left right)) := by
  subst hi
  rw [← sign_th_bridge hH]
  show Gen.th H _ (adrs 0 (instanceTree index).val FORS_TREE (instanceKeypair index).val (level.val + 1)
    (κ.val * 2 ^ (A - (level.val + 1)) + node.val)) _ = _
  congr 1
  exact sign_adrs_treeFields 3 bottomLayer (instanceTree index) (instanceKeypair index).val
    (level.val + 1) (κ.val * 2 ^ (forsHeight - (level.val + 1)) + node.val)

/-- A node of a FORS tree. -/
theorem sign_fors_node (hH : Agree H T) (P : PublicParameter) (index : Index) (seed : MasterSeed)
    (κ : FTree) (z i : ℕ) (hz : z < 10) (hi : i < 2 ^ (10 - (z + 1))) :
    Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val (instanceKeypair index).val κ.val
        (z + 1) i
        (bytesLE hashBytes (Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) z
            (2 * i)) ++
          bytesLE hashBytes (Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) z
            (2 * i + 1))) =
      bytesLE hashBytes (Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed)
        (z + 1) i) := by
  have hz' : z < forsHeight := hz
  have hi10 : i < 2 ^ 10 := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))
  have hv : Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) (z + 1) i =
      tweakableHash (m := Id) P (.forsNode index κ ⟨z, hz'⟩
          ⟨i % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
        (nodePayload (Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) z (2 * i))
          (Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) z (2 * i + 1))) := by
    rw [Seeded.forsNode]
    simp only [sign_bind_id, hz', ↓reduceDIte]
  rw [hv]
  exact sign_fors_nodeHash hH P index κ ⟨z, hz'⟩ ⟨i % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    i (Nat.mod_eq_of_lt hi10) _ _

/-- The levels of a FORS tree. -/
theorem sign_fors_levels (hH : Agree H T) (P : PublicParameter) (index : Index) (seed : MasterSeed)
    (κ : FTree) :
    Gen.merkle (F := Id) (Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val
        (instanceKeypair index).val κ.val) 10
      (List.map (fun x : Bytes × ℕ ↦ Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val
          (instanceKeypair index).val κ.val 0 x.2 x.1)
        (List.zipIdx (Gen.secrets (F := Id) H (bytesLE hashBytes P) (bytesLE 32 seed) (2 ^ 10)
          (adrs 0 (instanceTree index).val FORS_PRF (instanceKeypair index).val 0 (κ.val * 2 ^ 10))))) =
    (List.range (10 + 1)).map fun z ↦ (List.range (2 ^ (10 - z))).map fun i ↦
      bytesLE hashBytes (Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) z i) := by
  rw [sign_fors_secrets hH, sign_zipIdx_map_range, List.map_map]
  have hleaves : List.map ((fun x : Bytes × ℕ ↦ Gen.forsNode H (bytesLE hashBytes P)
      (instanceTree index).val (instanceKeypair index).val κ.val 0 x.2 x.1) ∘ fun j ↦
        (bytesLE hashBytes (secretOf j (T (keygenHashInput P (.fors index κ) seed))), j))
      (List.range (2 ^ 10)) = (List.range (2 ^ 10)).map fun i ↦ bytesLE hashBytes
        (Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) 0 i) :=
    List.map_congr_left fun j hj ↦ sign_fors_leaf hH P index seed κ j (List.mem_range.mp hj)
  rw [hleaves]
  exact sign_merkle_levels _ 10
    (fun z i ↦ Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) z i)
    (fun z i hz hi ↦ sign_fors_node hH P index seed κ z i hz hi) 10 (le_refl _)

/-- The opening of a FORS tree, in `Id`. -/
theorem sign_treeOpen_eq (P : PublicParameter) (index : Index) (seed : MasterSeed) (κ : FTree)
    (lf : FLeaf) :
    treeOpen (m := Id) P index κ lf seed = ⟨forsSecrets (m := Id) P index κ seed lf, fun level ↦
      Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) level.val
        (Nat.xor (lf.val / 2 ^ level.val) 1)⟩ := by
  unfold treeOpen
  simp only [sign_bind_id, sign_pure_id, sign_sequenceFin_id]

/-- The root of a FORS tree, in `Id`. -/
theorem sign_forsRoot_eq (P : PublicParameter) (index : Index) (seed : MasterSeed) (κ : FTree) :
    forsRoot (m := Id) P index κ seed = Seeded.forsNode (m := Id) P index κ
      (forsSecrets (m := Id) P index κ seed) 10 0 := by
  unfold forsRoot
  simp only [sign_bind_id]
  rfl

/-- One tree of the spec's FORS signer: its root and its opening. -/
theorem sign_fors_step (hH : Agree H T) (P : PublicParameter) (index : Index) (seed : MasterSeed)
    (κ : FTree) (lf : FLeaf) (acc : Bytes × Bytes) :
    (acc.1 ++ (List.getD (Gen.merkle (F := Id) (Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val
          (instanceKeypair index).val κ.val) 10
        (List.map (fun x : Bytes × ℕ ↦ Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val
            (instanceKeypair index).val κ.val 0 x.2 x.1)
          (List.zipIdx (Gen.secrets (F := Id) H (bytesLE hashBytes P) (bytesLE 32 seed) (2 ^ 10)
            (adrs 0 (instanceTree index).val FORS_PRF (instanceKeypair index).val 0
              (κ.val * 2 ^ 10)))))) 10 []).getD 0 [],
      acc.2 ++ List.getD (Gen.secrets (F := Id) H (bytesLE hashBytes P) (bytesLE 32 seed) (2 ^ 10)
          (adrs 0 (instanceTree index).val FORS_PRF (instanceKeypair index).val 0 (κ.val * 2 ^ 10)))
          lf.val [] ++
        (List.map (fun z ↦ (List.getD (Gen.merkle (F := Id) (Gen.forsNode H (bytesLE hashBytes P)
            (instanceTree index).val (instanceKeypair index).val κ.val) 10
          (List.map (fun x : Bytes × ℕ ↦ Gen.forsNode H (bytesLE hashBytes P) (instanceTree index).val
              (instanceKeypair index).val κ.val 0 x.2 x.1)
            (List.zipIdx (Gen.secrets (F := Id) H (bytesLE hashBytes P) (bytesLE 32 seed) (2 ^ 10)
              (adrs 0 (instanceTree index).val FORS_PRF (instanceKeypair index).val 0
                (κ.val * 2 ^ 10)))))) z []).getD ((lf.val / 2 ^ z).xor 1) [])
          (List.range 10)).flatten) =
    (acc.1 ++ bytesLE hashBytes (forsRoot (m := Id) P index κ seed),
      acc.2 ++ serializeTree (treeOpen (m := Id) P index κ lf seed)) := by
  have hlf : lf.val < 2 ^ 10 := lf.isLt
  have hpath : List.map (fun z ↦ (List.getD ((List.range (10 + 1)).map fun z ↦
        (List.range (2 ^ (10 - z))).map fun i ↦ bytesLE hashBytes (Seeded.forsNode (m := Id) P index κ
          (forsSecrets (m := Id) P index κ seed) z i)) z []).getD ((lf.val / 2 ^ z).xor 1) [])
      (List.range 10) = List.ofFn fun level : Fin forsHeight ↦ bytesLE hashBytes
        (Seeded.forsNode (m := Id) P index κ (forsSecrets (m := Id) P index κ seed) level.val
          (Nat.xor (lf.val / 2 ^ level.val) 1)) :=
    sign_map_range_eq_ofFn _ _ fun level ↦
      sign_levels_getD 10 _ level.val _ (Nat.le_of_lt level.isLt)
        (sign_sibling_lt 10 lf.val level.val hlf level.isLt)
  rw [sign_fors_levels hH, sign_fors_secrets hH, sign_levels_getD 10 _ 10 0 (le_refl _) (by decide),
    sign_getD_map_range _ _ _ _ hlf, hpath, sign_treeOpen_eq, serializeTree, sign_flatMap_ofFn,
    sign_forsSecrets_apply hH, List.append_assoc, sign_forsRoot_eq]

/-- The FORS key and the FORS openings. -/
theorem sign_forsSign_bridge (hH : Agree H T) (P : PublicParameter) (index : Index) (seed : MasterSeed)
    (leaves : FTree → FLeaf) :
    Gen.forsSign H (bytesLE hashBytes P) (bytesLE 32 seed) (instanceTree index).val
        (instanceKeypair index).val (List.ofFn fun κ : FTree ↦ (leaves κ).val) =
      (bytesLE hashBytes (forsKey (m := Id) P index seed),
        (List.ofFn fun κ : FTree ↦ serializeTree (forsOpen (m := Id) P index leaves seed κ)).flatten) := by
  have hA : A = 10 := rfl
  have hkey : forsKey (m := Id) P index seed = tweakableHash (m := Id) P (.forsRoots index)
      (rootsPayload fun κ ↦ forsRoot (m := Id) P index κ seed) := by
    unfold forsKey
    simp only [sign_bind_id, sign_sequenceFin_id]
    rfl
  have hopen : forsOpen (m := Id) P index leaves seed =
      fun κ ↦ treeOpen (m := Id) P index κ (leaves κ) seed := sign_sequenceFin_id _
  have hopen2 : (fun κ : FTree ↦ serializeTree (forsOpen (m := Id) P index leaves seed κ)) =
      fun κ ↦ serializeTree (treeOpen (m := Id) P index κ (leaves κ) seed) :=
    funext fun κ ↦ by rw [hopen]
  unfold Gen.forsSign
  simp only [sign_bind_id, sign_pure_id, sign_foldlM_id, sign_mapM_id]
  rw [hA, sign_zipIdx_ofFn, sign_foldl_ofFn_pair_nil _ _
    (fun κ : FTree ↦ bytesLE hashBytes (forsRoot (m := Id) P index κ seed))
    (fun κ : FTree ↦ serializeTree (treeOpen (m := Id) P index κ (leaves κ) seed))
    (fun acc κ ↦ sign_fors_step hH P index seed κ (leaves κ) acc)]
  have hadr : adrs 0 (instanceTree index).val FORS_ROOTS (instanceKeypair index).val =
      tweakBytes (.forsRoots index) :=
    sign_adrs_treeFields 4 bottomLayer (instanceTree index) (instanceKeypair index).val 0 0
  rw [hkey, hopen2, rootsPayload, sign_flatMap_ofFn, ← sign_th_bridge hH, hadr]

/-! ### A layer -/

/-! ### A layer below the top -/

/-- An inner node of a layer's tree. -/
theorem lower_treeNode (hH : Agree H T) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (z i : ℕ) :
    Gen.treeNode H (bytesLE hashBytes P) (layerAddress lay) tree.val (z + 1) i
        (bytesLE hashBytes (Seeded.treeNode (m := Id) P lay tree seed z (2 * i)) ++
          bytesLE hashBytes (Seeded.treeNode (m := Id) P lay tree seed z (2 * i + 1))) =
      bytesLE hashBytes (Seeded.treeNode (m := Id) P lay tree seed (z + 1) i) := by
  have hv : Seeded.treeNode (m := Id) P lay tree seed (z + 1) i =
      tweakableHash (m := Id) P (.node lay tree (z + 1) i)
        (nodePayload (Seeded.treeNode (m := Id) P lay tree seed z (2 * i))
          (Seeded.treeNode (m := Id) P lay tree seed z (2 * i + 1))) := by
    rw [Seeded.treeNode]
    simp only [sign_bind_id]
  rw [hv, ← sign_th_bridge hH]
  show Gen.th H _ (adrs (layerAddress lay) tree.val TREE 0 (z + 1) i) _ = _
  congr 1
  exact sign_adrs_treeFields 2 lay tree 0 (z + 1) i

/-- The levels of the tree of a layer, rebuilt from its one-time keys. -/
theorem lower_levels (hH : Agree H T) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (h : ℕ) (hh : h ≤ 18) :
    Gen.merkle (F := Id) (Gen.treeNode H (bytesLE hashBytes P) (layerAddress lay) tree.val) h
        ((List.range (2 ^ h)).map fun j ↦ Gen.wotsPk (F := Id) H (bytesLE hashBytes P) (bytesLE 32 seed)
          (layerAddress lay) tree.val j) =
      (List.range (h + 1)).map fun z ↦ (List.range (2 ^ (h - z))).map fun i ↦
        bytesLE hashBytes (Seeded.treeNode (m := Id) P lay tree seed z i) := by
  have hleaves : ((List.range (2 ^ h)).map fun j ↦ Gen.wotsPk (F := Id) H (bytesLE hashBytes P)
      (bytesLE 32 seed) (layerAddress lay) tree.val j) =
      (List.range (2 ^ h)).map fun i ↦ bytesLE hashBytes (Seeded.treeNode (m := Id) P lay tree seed 0 i) :=
    List.map_congr_left fun j hj ↦ sign_wotsPk_bridge hH P lay tree seed j
      (lt_of_lt_of_le (List.mem_range.mp hj) (Nat.pow_le_pow_right (by omega) hh))
  rw [hleaves]
  exact sign_merkle_levels _ h (fun z i ↦ Seeded.treeNode (m := Id) P lay tree seed z i)
    (fun z i _ _ ↦ lower_treeNode hH P lay tree seed z i) h (le_refl _)

/-- The path of a whole tree, in `Id`: the siblings are nodes of the tree. -/
theorem lower_treePath (P : PublicParameter) (lay : Layer) (hlay : lay.val ≠ 0) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) :
    treePath (m := Id) P lay tree seed leaf = fun level ↦
      Seeded.treeNode (m := Id) P lay tree seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1) := by
  have hk : keptHeight lay = layerHeight lay := ite_eq_right hlay
  unfold treePath
  simp only [sign_bind_id, sign_sequenceFin_id]
  funext level
  have hlevel : level.val < keptHeight lay := by rw [hk]; exact level.isLt
  rw [ite_eq_left hlevel]

/-- The root of a whole tree, in `Id`: its top node. -/
theorem lower_treeRoot (P : PublicParameter) (lay : Layer) (hlay : lay.val ≠ 0) (tree : TreeIndex)
    (seed : MasterSeed) :
    treeRoot (m := Id) P lay tree seed =
      Seeded.treeNode (m := Id) P lay tree seed (layerHeight lay) 0 := by
  have hk : keptHeight lay = layerHeight lay := ite_eq_right hlay
  unfold treeRoot
  simp only [sign_bind_id]
  rw [hk, Nat.sub_self]
  rfl

omit [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id] in
/-- `position` at a layer below the top is the proofs' tree and leaf of the layer. -/
theorem lower_position (index : Index) (lay : Layer) (hlay : lay.val ≠ 0) :
    position index.val (layerAddress lay) =
      ((treeIndexAt index lay).val, (leafIndexAt index lay).val) := by
  have h1 : numLayers = 3 := rfl
  have h2 : lowerHeight = 5 := rfl
  have hl := lay.isLt
  have hcases : lay.val = 1 ∨ lay.val = 2 := by omega
  simp only [position, Concrete.treeIndexAt, Concrete.leafIndexAt, heightBelow, layerHeight,
    layerAddress, h1, h2, LAYERS]
  rcases hcases with h | h <;> simp [h, Nat.div_div_eq_div_mul]

omit [Par] [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id] in
/-- The spec's signer of a layer below the top, in `Id`. -/
theorem lower_signLayer_eq (sk : SecretKey) (index layer : ℕ) (M : Bytes) (tree leaf height : ℕ)
    (hl : layer < 2) (hpos : position index layer = (tree, leaf))
    (hheight : LAYERS.getD layer 0 = height) :
    Gen.signLayer H sk index layer M =
      Option.map (fun wots : Bytes ↦
          (wots ++ ((List.range height).map fun z ↦
              (List.getD (Gen.merkle (F := Id) (Gen.treeNode H sk.P layer tree) height
                ((List.range (2 ^ height)).map fun j ↦ Gen.wotsPk (F := Id) H sk.P sk.S layer tree j))
                z []).getD ((leaf / 2 ^ z).xor 1) []).flatten,
            (List.getD (Gen.merkle (F := Id) (Gen.treeNode H sk.P layer tree) height
              ((List.range (2 ^ height)).map fun j ↦ Gen.wotsPk (F := Id) H sk.P sk.S layer tree j))
              height []).getD 0 []))
        (Gen.wotsSign H sk.P sk.S layer tree leaf M) := by
  unfold Gen.signLayer
  rw [hpos]
  simp only [sign_bind_id, sign_pure_id, sign_mapM_id, hl, ↓reduceIte, hheight]
  generalize Gen.wotsSign H _ _ _ _ _ _ = r
  rcases r with _ | w <;> rfl

/-- A layer below the top: the WOTS+C signature, the path of the rebuilt tree, and its root. -/
theorem sign_signLayer_lower' (hH : Agree H T) (sk : Seeded.SecretKey) (index : Index) (lay : Layer)
    (hlay : lay.val ≠ 0) (M : HashInput) :
    Gen.signLayer H (encSecretKey Par.b sk) index.val (layerAddress lay) M =
      Option.map (fun cv : Counter × (ChainIndex → Digest) ↦
          (serializeLayer (⟨cv.1, cv.2, layerPath (m := Id) sk lay (treeIndexAt index lay)
              (leafIndexAt index lay)⟩ : LayerSignature lay),
            bytesLE hashBytes (treeRoot (m := Id) sk.parameter lay (treeIndexAt index lay) sk.seed)))
        (otsSign (m := Id) sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
          sk.seed M) := by
  have hnum : numLayers = 3 := rfl
  have hlow : lowerHeight = 5 := rfl
  have hlt := lay.isLt
  have hheight : layerHeight lay = 5 := by
    rw [layerHeight, ite_eq_right hlay, hlow]
  have hadr : layerAddress lay = numLayers - 1 - lay.val := rfl
  have hl : layerAddress lay < 2 := by omega
  have hL : LAYERS.getD (layerAddress lay) 0 = layerHeight lay := by
    have hcases : layerAddress lay = 0 ∨ layerAddress lay = 1 := by omega
    rw [hheight]
    rcases hcases with h | h <;> rw [h] <;> rfl
  have hleaf : (leafIndexAt index lay).val < 2 ^ layerHeight lay := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpathP : layerPath (m := Id) sk lay (treeIndexAt index lay) (leafIndexAt index lay) =
      fun level ↦ Seeded.treeNode (m := Id) sk.parameter lay (treeIndexAt index lay) sk.seed level.val
        (Nat.xor ((leafIndexAt index lay).val / 2 ^ level.val) 1) := by
    rw [← lower_treePath sk.parameter lay hlay]
    unfold layerPath
    rw [ite_eq_right hlay]
  have hpath : List.map (fun z ↦ (List.getD ((List.range (layerHeight lay + 1)).map fun z ↦
        (List.range (2 ^ (layerHeight lay - z))).map fun i ↦ bytesLE hashBytes
          (Seeded.treeNode (m := Id) sk.parameter lay (treeIndexAt index lay) sk.seed z i)) z []).getD
          (((leafIndexAt index lay).val / 2 ^ z).xor 1) [])
      (List.range (layerHeight lay)) = List.ofFn fun level : Fin (layerHeight lay) ↦ bytesLE hashBytes
        (Seeded.treeNode (m := Id) sk.parameter lay (treeIndexAt index lay) sk.seed level.val
          (Nat.xor ((leafIndexAt index lay).val / 2 ^ level.val) 1)) :=
    sign_map_range_eq_ofFn _ _ fun level ↦
      sign_levels_getD (layerHeight lay) _ level.val _ (Nat.le_of_lt level.isLt)
        (sign_sibling_lt (layerHeight lay) (leafIndexAt index lay).val level.val hleaf level.isLt)
  rw [lower_signLayer_eq _ _ _ _ _ _ _ hl (lower_position index lay hlay) hL]
  show Option.map _ (Gen.wotsSign (F := Id) H (bytesLE hashBytes sk.parameter) (bytesLE 32 sk.seed)
    (layerAddress lay) (treeIndexAt index lay).val (leafIndexAt index lay).val M) = _
  rw [sign_wotsSign_bridge hH]
  generalize otsSign (m := Id) sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
    sk.seed M = r
  rw [Option.map_map]
  refine congrArg (fun f ↦ Option.map f r) (funext fun cv ↦ ?_)
  show (_ ++ (List.map (fun z ↦ (List.getD (Gen.merkle (F := Id) (Gen.treeNode H
      (bytesLE hashBytes sk.parameter) (layerAddress lay) (treeIndexAt index lay).val) (layerHeight lay)
      ((List.range (2 ^ layerHeight lay)).map fun j ↦ Gen.wotsPk (F := Id) H
        (bytesLE hashBytes sk.parameter) (bytesLE 32 sk.seed) (layerAddress lay)
        (treeIndexAt index lay).val j)) z []).getD (((leafIndexAt index lay).val / 2 ^ z).xor 1) [])
      (List.range (layerHeight lay))).flatten,
    (List.getD (Gen.merkle (F := Id) (Gen.treeNode H
      (bytesLE hashBytes sk.parameter) (layerAddress lay) (treeIndexAt index lay).val) (layerHeight lay)
      ((List.range (2 ^ layerHeight lay)).map fun j ↦ Gen.wotsPk (F := Id) H
        (bytesLE hashBytes sk.parameter) (bytesLE 32 sk.seed) (layerAddress lay)
        (treeIndexAt index lay).val j)) (layerHeight lay) []).getD 0 []) = _
  rw [lower_levels hH _ _ _ _ _ (by omega),
    sign_levels_getD (layerHeight lay) _ (layerHeight lay) 0 (le_refl _)
      (by rw [Nat.sub_self]; exact Nat.one_pos),
    hpath, lower_treeRoot _ _ hlay, serializeLayer, hpathP]
  simp only [sign_flatMap_ofFn]

/-! ### The top layer -/

omit [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id] in
theorem top_layerHeight : layerHeight topLayer = 18 := rfl

omit [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id] in
theorem top_keptHeight : keptHeight topLayer = Par.b := by
  show 5 * (3 - 1) + Par.b - 5 * (3 - 1 - 0) = Par.b
  omega

omit [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id] in
/-- `position` at the top layer is the proofs' tree and leaf. -/
theorem top_position (index : Index) :
    position index.val 2 = ((treeIndexAt index topLayer).val, (leafIndexAt index topLayer).val) := by
  have h1 : position index.val 2 = (index.val / 2 ^ 10 / 2 ^ 18, index.val / 2 ^ 10 % 2 ^ 18) := rfl
  have h2 : (treeIndexAt index topLayer).val = index.val / 2 ^ (10 + 18) := rfl
  have h3 : (leafIndexAt index topLayer).val = index.val / 2 ^ 10 % 2 ^ 18 := rfl
  rw [h1, h2, h3, pow_add, Nat.div_div_eq_div_mul]

omit [Par] [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id] in
/-- The spec's top layer for any key: the WOTS+C signature, then the path read from the key. -/
theorem top_signLayer_eq (k : SecretKey) (index : ℕ) (M : Bytes) :
    Gen.signLayer H k index 2 M =
      Option.map (fun wots : Bytes ↦ (wots ++ ((List.range k.b).map fun z ↦
          (k.kept.getD z []).getD (((position index 2).2 / 2 ^ z).xor 1) []).flatten ++
            k.surrogates.flatten, k.root))
        (Gen.wotsSign (F := Id) H k.P k.S 2 (position index 2).1 (position index 2).2 M) := by
  unfold Gen.signLayer
  simp only [sign_bind_id, sign_pure_id]
  generalize position index 2 = p
  rcases p with ⟨tree, leaf⟩
  generalize Gen.wotsSign (F := Id) H k.P k.S 2 tree leaf M = r
  rcases r with _ | w <;> rfl

/-- The path that the spec reads from the encoded key is the encoding of the proofs' kept path. -/
theorem top_path (sk : Seeded.SecretKey) (leaf : LeafIndex) (hleaf : leaf.val < 2 ^ Par.b) :
    ((List.range Par.b).map fun z ↦ ((encSecretKey Par.b sk).kept.getD z []).getD
        ((leaf.val / 2 ^ z).xor 1) []).flatten ++ (encSecretKey Par.b sk).surrogates.flatten =
      (List.ofFn (keptPath sk.kept sk.surrogates topLayer leaf)).flatMap (bytesLE hashBytes) := by
  have hb : Par.b ≤ 18 := by have := Par.hb; omega
  have hn : Par.b + (18 - Par.b) = layerHeight topLayer := by rw [top_layerHeight]; omega
  have hofn : (List.range (Par.b + (18 - Par.b))).map (fun z ↦
        if z < Par.b then bytesLE hashBytes (sk.kept z (Nat.xor (leaf.val / 2 ^ z) 1))
        else bytesLE hashBytes (sk.surrogates z)) =
      List.ofFn fun level : Fin (layerHeight topLayer) ↦
        bytesLE hashBytes (keptPath sk.kept sk.surrogates topLayer leaf level) := by
    rw [hn]
    refine sign_map_range_eq_ofFn _ _ fun level ↦ ?_
    unfold keptPath
    rw [top_keptHeight]
    by_cases h : level.val < Par.b
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [List.flatMap_def, List.map_ofFn]
  show _ = (List.ofFn fun level : Fin (layerHeight topLayer) ↦
        bytesLE hashBytes (keptPath sk.kept sk.surrogates topLayer leaf level)).flatten
  rw [← hofn, List.range_add, List.map_append, List.flatten_append, List.map_map]
  congr 2
  · refine List.map_congr_left fun z hz ↦ ?_
    have hz' : z < Par.b := List.mem_range.mp hz
    rw [ite_eq_left hz']
    exact sign_levels_getD Par.b (fun z i ↦ sk.kept z i) z _ (Nat.le_of_lt hz')
      (sign_sibling_lt Par.b leaf.val z hleaf hz')
  · refine List.map_congr_left fun j _ ↦ ?_
    show _ = if Par.b + j < Par.b then _ else _
    rw [ite_eq_right (by omega)]

/-- The top layer at a kept instance: the WOTS+C signature, the path read from the kept nodes and
the surrogates of the key, and the key's root. -/
theorem sign_signLayer_top' (hH : Agree H T) (sk : Seeded.SecretKey) (index : Index)
    (hland : Landed index) (M : HashInput) :
    Gen.signLayer H (encSecretKey Par.b sk) index.val (layerAddress topLayer) M =
      Option.map (fun cv : Counter × (ChainIndex → Digest) ↦
          (serializeLayer (⟨cv.1, cv.2, layerPath (m := Id) sk topLayer (treeIndexAt index topLayer)
              (leafIndexAt index topLayer)⟩ : LayerSignature topLayer),
            bytesLE hashBytes sk.root))
        (otsSign (m := Id) sk.parameter topLayer (treeIndexAt index topLayer)
          (leafIndexAt index topLayer) sk.seed M) := by
  have hleaf : (leafIndexAt index topLayer).val < 2 ^ Par.b := by
    have h := (sign_landed_iff index).mpr hland
    rw [top_position] at h
    exact h
  have hpath : layerPath (m := Id) sk topLayer (treeIndexAt index topLayer)
      (leafIndexAt index topLayer) =
        keptPath sk.kept sk.surrogates topLayer (leafIndexAt index topLayer) := rfl
  show Gen.signLayer H (encSecretKey Par.b sk) index.val 2 M = _
  rw [top_signLayer_eq, top_position]
  show Option.map _ (Gen.wotsSign (F := Id) H (bytesLE hashBytes sk.parameter) (bytesLE 32 sk.seed)
    (layerAddress topLayer) (treeIndexAt index topLayer).val (leafIndexAt index topLayer).val M) = _
  rw [sign_wotsSign_bridge hH, Option.map_map]
  refine congrArg (fun f ↦ Option.map f _) (funext fun cv ↦ ?_)
  refine Prod.ext ?_ rfl
  show bytesBE 4 cv.1 ++ (List.ofFn cv.2).flatMap (bytesLE hashBytes) ++
    ((List.range Par.b).map fun z ↦ ((encSecretKey Par.b sk).kept.getD z []).getD
      (((leafIndexAt index topLayer).val / 2 ^ z).xor 1) []).flatten ++
        (encSecretKey Par.b sk).surrogates.flatten = _
  rw [hpath, serializeLayer, List.append_assoc, top_path sk _ hleaf]

/-- A layer below the top: the WOTS+C signature, the path of the rebuilt tree, and its root. -/
theorem sign_signLayer_lower (hH : Agree H T) (sk : Seeded.SecretKey) (index : Index) (lay : Layer)
    (hlay : lay.val ≠ 0) (M : HashInput) :
    Gen.signLayer H (encSecretKey Par.b sk) index.val (layerAddress lay) M =
      Option.map (fun cv : Counter × (ChainIndex → Digest) ↦
          (serializeLayer (⟨cv.1, cv.2, layerPath (m := Id) sk lay (treeIndexAt index lay)
              (leafIndexAt index lay)⟩ : LayerSignature lay),
            bytesLE hashBytes (treeRoot (m := Id) sk.parameter lay (treeIndexAt index lay) sk.seed)))
        (otsSign (m := Id) sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
          sk.seed M) :=
  sign_signLayer_lower' hH sk index lay hlay M

/-- The top layer at a kept instance: the WOTS+C signature, the path read from the kept nodes and
the surrogates of the key, and the key's root. -/
theorem sign_signLayer_top (hH : Agree H T) (sk : Seeded.SecretKey) (index : Index)
    (hland : Landed index) (M : HashInput) :
    Gen.signLayer H (encSecretKey Par.b sk) index.val (layerAddress topLayer) M =
      Option.map (fun cv : Counter × (ChainIndex → Digest) ↦
          (serializeLayer (⟨cv.1, cv.2, layerPath (m := Id) sk topLayer (treeIndexAt index topLayer)
              (leafIndexAt index topLayer)⟩ : LayerSignature topLayer),
            bytesLE hashBytes sk.root))
        (otsSign (m := Id) sk.parameter topLayer (treeIndexAt index topLayer)
          (leafIndexAt index topLayer) sk.seed M) :=
  sign_signLayer_top' hH sk index hland M

/-! ### The assembly -/

/-- Computations in `Id` that all succeed, run in order. -/
theorem sign_sequenceDep_some : ∀ {n : ℕ} {α : Fin n → Type} (c : (i : Fin n) → Id (Option (α i)))
    (v : (i : Fin n) → α i), (∀ i, c i = some (v i)) → sequenceDep c = some v
  | 0, _, c, v, _ => by
    have h0 : sequenceDep c = some (fun i ↦ Fin.elim0 i) := rfl
    rw [h0]
    congr 1
    funext i
    exact i.elim0
  | n + 1, α, c, v, h => by
    have ih := sign_sequenceDep_some (fun i : Fin n ↦ c i.succ) (fun i ↦ v i.succ) (fun i ↦ h i.succ)
    rw [sequenceDep, h 0]
    simp only [sign_bind_id]
    rw [ih]
    simp only [sign_pure_id]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

/-- Computations in `Id` of which one fails, run in order. -/
theorem sign_sequenceDep_none : ∀ {n : ℕ} {α : Fin n → Type} (c : (i : Fin n) → Id (Option (α i)))
    (i : Fin n), c i = none → sequenceDep c = none
  | 0, _, _, i, _ => i.elim0
  | n + 1, α, c, i, h => by
    rw [sequenceDep]
    rcases hc : c 0 with _ | head
    · rfl
    · have hi : i ≠ 0 := by
        rintro rfl
        rw [hc] at h
        cases h
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      have ih := sign_sequenceDep_none (α := fun i ↦ α i.succ) (fun i : Fin n ↦ c i.succ) j h
      simp only [sign_bind_id]
      rw [ih]
      rfl

/-- The spec's signer when its randomizer search fails. -/
theorem sign_spec_none_rand (H : Hashes Id) (sk : SecretKey) (m : Bytes) (hm : m.length = MSG_LEN)
    (hr : Gen.randomizer H sk m ATTEMPTS
      (toNat (List.take N (H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)))) = none) :
    Gen.sign H sk m = none := by
  unfold Gen.sign
  generalize ATTEMPTS = fuel at hr ⊢
  rw [ite_eq_right (not_not.mpr hm)]
  simp only [sign_bind_id]
  rw [hr]
  rfl

/-- The spec's signer after its randomizer search: FORS, then the three layers from the bottom. -/
theorem sign_spec_some (H : Hashes Id) (sk : SecretKey) (m : Bytes) (hm : m.length = MSG_LEN)
    {R : Bytes} {index : ℕ} {indices : List ℕ} {M fors : Bytes}
    (hr : Gen.randomizer H sk m ATTEMPTS
      (toNat (List.take N (H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)))) = some (R, index, indices))
    (hf : Gen.forsSign H sk.P sk.S (position index 0).1 (position index 0).2 indices = (M, fors)) :
    Gen.sign H sk m =
      (Gen.signLayer H sk index 0 M).bind fun s0 ↦
        (Gen.signLayer H sk index 1 s0.2).bind fun s1 ↦
          (Gen.signLayer H sk index 2 s1.2).bind fun s2 ↦
            some (R ++ fors ++ s0.1 ++ s1.1 ++ s2.1) := by
  unfold Gen.sign
  generalize ATTEMPTS = fuel at hr ⊢
  rw [ite_eq_right (not_not.mpr hm)]
  simp only [sign_bind_id]
  rw [hr]
  simp only [sign_pure_id]
  rw [hf]
  dsimp only
  rcases Gen.signLayer H sk index 0 M with _ | ⟨sig0, M0⟩
  · rfl
  simp only [Option.bind_some]
  rcases Gen.signLayer H sk index 1 M0 with _ | ⟨sig1, M1⟩
  · rfl
  simp only [Option.bind_some]
  rcases Gen.signLayer H sk index 2 M1 with _ | ⟨sig2, M2⟩ <;> rfl

/-- The spec's signer when the bottom layer fails. -/
theorem sign_spec_none0 (H : Hashes Id) (sk : SecretKey) (m : Bytes) (hm : m.length = MSG_LEN)
    {R : Bytes} {index : ℕ} {indices : List ℕ} {M fors : Bytes}
    (hr : Gen.randomizer H sk m ATTEMPTS
      (toNat (List.take N (H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)))) = some (R, index, indices))
    (hf : Gen.forsSign H sk.P sk.S (position index 0).1 (position index 0).2 indices = (M, fors))
    (h0 : Gen.signLayer H sk index 0 M = none) : Gen.sign H sk m = none := by
  rw [sign_spec_some H sk m hm hr hf, h0]
  rfl

/-- The spec's signer when the middle layer fails. -/
theorem sign_spec_none1 (H : Hashes Id) (sk : SecretKey) (m : Bytes) (hm : m.length = MSG_LEN)
    {R : Bytes} {index : ℕ} {indices : List ℕ} {M fors sig0 M0 : Bytes}
    (hr : Gen.randomizer H sk m ATTEMPTS
      (toNat (List.take N (H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)))) = some (R, index, indices))
    (hf : Gen.forsSign H sk.P sk.S (position index 0).1 (position index 0).2 indices = (M, fors))
    (h0 : Gen.signLayer H sk index 0 M = some (sig0, M0))
    (h1 : Gen.signLayer H sk index 1 M0 = none) : Gen.sign H sk m = none := by
  rw [sign_spec_some H sk m hm hr hf, h0, Option.bind_some, h1]
  rfl

/-- The spec's signer when the top layer fails. -/
theorem sign_spec_none2 (H : Hashes Id) (sk : SecretKey) (m : Bytes) (hm : m.length = MSG_LEN)
    {R : Bytes} {index : ℕ} {indices : List ℕ} {M fors sig0 M0 sig1 M1 : Bytes}
    (hr : Gen.randomizer H sk m ATTEMPTS
      (toNat (List.take N (H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)))) = some (R, index, indices))
    (hf : Gen.forsSign H sk.P sk.S (position index 0).1 (position index 0).2 indices = (M, fors))
    (h0 : Gen.signLayer H sk index 0 M = some (sig0, M0))
    (h1 : Gen.signLayer H sk index 1 M0 = some (sig1, M1))
    (h2 : Gen.signLayer H sk index 2 M1 = none) : Gen.sign H sk m = none := by
  rw [sign_spec_some H sk m hm hr hf, h0, Option.bind_some, h1, Option.bind_some, h2]
  rfl

/-- The spec's signature: the randomizer, the FORS openings, then the three layers. -/
theorem sign_spec_all (H : Hashes Id) (sk : SecretKey) (m : Bytes) (hm : m.length = MSG_LEN)
    {R : Bytes} {index : ℕ} {indices : List ℕ} {M fors sig0 M0 sig1 M1 sig2 M2 : Bytes}
    (hr : Gen.randomizer H sk m ATTEMPTS
      (toNat (List.take N (H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)))) = some (R, index, indices))
    (hf : Gen.forsSign H sk.P sk.S (position index 0).1 (position index 0).2 indices = (M, fors))
    (h0 : Gen.signLayer H sk index 0 M = some (sig0, M0))
    (h1 : Gen.signLayer H sk index 1 M0 = some (sig1, M1))
    (h2 : Gen.signLayer H sk index 2 M1 = some (sig2, M2)) :
    Gen.sign H sk m = some (R ++ fors ++ sig0 ++ sig1 ++ sig2) := by
  rw [sign_spec_some H sk m hm hr hf, h0, Option.bind_some, h1, Option.bind_some, h2]
  rfl

/-- The proofs' base randomizer, in `Id`. -/
theorem sign_deriveRandomizer_eq (prf : HashOutput) (P : PublicParameter) (msg : Message) :
    deriveRandomizer (m := Id) prf P msg =
      truncateHashBE (oracleHash (m := Id) (randomizerHashInput prf P msg)) := by
  rw [deriveRandomizer, sign_bind_id]
  rfl

theorem sign_sequenceLayers_eq {α : Layer → Type} (c : (lay : Layer) → Id (Option (α lay))) :
    sequenceLayers c = sequenceDep c := rfl

attribute [local irreducible] otsSign sequenceLayers Seeded.signLayer signDigestLoop layerMessage
  layerPath forsOpen messageDigest deriveRandomizer Gen.signLayer Gen.forsSign Gen.randomizer treeRoot
  forsKey

/-- The proofs' signer when its randomizer search fails. -/
theorem sign_proofs_none_rand (sk : Seeded.SecretKey) (msg : Message)
    (hr : signDigestLoop (m := Id) sk msg digestAttemptLimit
      (deriveRandomizer (m := Id) sk.prf sk.parameter msg) = none) :
    Seeded.sign (m := Id) sk msg = none := by
  rw [Seeded.sign]
  generalize digestAttemptLimit = fuel at hr ⊢
  rw [sign_bind_id, sign_bind_id, hr]
  rfl

set_option linter.auxLemma false in
/-- The proofs' signer after its randomizer search, in any monad. -/
def signRest {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]
    (sk : Seeded.SecretKey) (msg : Message) (r : Randomness) : m (Option Signature) := do
  let digest ← messageDigest sk.parameter sk.root msg r
  let opening ← forsOpen sk.parameter (digestIndex digest) (digestLeaves digest) sk.seed
  let s ← sequenceLayers (fun lay ↦ Seeded.signLayer sk (digestIndex digest) lay)
  Seeded.sign.match_1 (fun _ ↦ m (Option Signature)) s
    (fun layers ↦ pure (some ⟨r, opening, layers⟩)) (fun _ ↦ pure none)

set_option linter.auxLemma false in
/-- The proofs' signer is its randomizer search, then `signRest`. -/
theorem sign_eq_signRest {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]
    (sk : Seeded.SecretKey) (msg : Message) :
    Seeded.sign (m := m) sk msg = (do
      let base ← deriveRandomizer sk.prf sk.parameter msg
      let x ← signDigestLoop sk msg digestAttemptLimit base
      Seeded.sign.match_3 (fun _ ↦ m (Option Signature)) x
        (fun r _ ↦ signRest sk msg r) (fun _ ↦ pure none)) := rfl

/-- The proofs' signer after its randomizer search: the FORS openings and the layers. -/
theorem sign_proofs_some (sk : Seeded.SecretKey) (msg : Message) {r : Randomness} {i : Index}
    (hr : signDigestLoop (m := Id) sk msg digestAttemptLimit
      (deriveRandomizer (m := Id) sk.prf sk.parameter msg) = some (r, i)) :
    Seeded.sign (m := Id) sk msg =
      Option.map (fun layers ↦ (⟨r, forsOpen (m := Id) sk.parameter
          (digestIndex (messageDigest (m := Id) sk.parameter sk.root msg r))
          (digestLeaves (messageDigest (m := Id) sk.parameter sk.root msg r)) sk.seed, layers⟩ : Signature))
        (sequenceLayers (m := Id) fun lay ↦ Seeded.signLayer (m := Id) sk
          (digestIndex (messageDigest (m := Id) sk.parameter sk.root msg r)) lay) := by
  rw [sign_eq_signRest]
  generalize digestAttemptLimit = fuel at hr ⊢
  rw [sign_bind_id, sign_bind_id, hr]
  show signRest (m := Id) sk msg r = _
  rw [signRest, sign_bind_id, sign_bind_id, sign_bind_id]
  generalize sequenceLayers (m := Id) _ = s
  rcases s with _ | layers <;> rfl

/-- The middle layer. -/
def midLayer : Layer := ⟨1, (by decide : 1 < 3)⟩

theorem sign_layer_cases (lay : Layer) : lay = topLayer ∨ lay = midLayer ∨ lay = bottomLayer := by
  obtain ⟨v, hv⟩ := lay
  have hv3 : v < 3 := hv
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Fin.ext (show 2 = 3 - 1 from rfl)))

/-- The proofs' signature of a layer, in `Id`. -/
theorem sign_signLayer_eq (sk : Seeded.SecretKey) (index : Index) (lay : Layer) :
    Seeded.signLayer (m := Id) sk index lay =
      Option.map (fun cv : Counter × (ChainIndex → Digest) ↦ (⟨cv.1, cv.2, layerPath (m := Id) sk lay
          (treeIndexAt index lay) (leafIndexAt index lay)⟩ : LayerSignature lay))
        (otsSign (m := Id) sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay) sk.seed
          (layerMessage (m := Id) sk index lay)) := by
  rw [Seeded.signLayer]
  rw [sign_bind_id, sign_bind_id]
  rcases otsSign (m := Id) sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay) sk.seed
    (layerMessage (m := Id) sk index lay) with _ | ⟨c, v⟩ <;> rfl

/-- The bottom layer signs the FORS key. -/
theorem sign_layerMessage_bottom (sk : Seeded.SecretKey) (index : Index) :
    layerMessage (m := Id) sk index bottomLayer =
      bytesLE hashBytes (forsKey (m := Id) sk.parameter index sk.seed) := by
  have hnot : ¬((bottomLayer : Layer).val + 1 < numLayers) := by
    show ¬(3 - 1 + 1 < 3)
    omega
  unfold layerMessage keyMessage
  simp only [hnot, ↓reduceDIte, sign_bind_id, sign_pure_id]
  rw [Completeness.childTree_path_bottom]
  rfl

/-- A layer above the bottom signs the root of the tree below. -/
theorem sign_layerMessage_above (sk : Seeded.SecretKey) (index : Index) (lay : Layer)
    (hbelow : lay.val + 1 < numLayers) :
    layerMessage (m := Id) sk index lay =
      bytesLE hashBytes (treeRoot (m := Id) sk.parameter ⟨lay.val + 1, hbelow⟩
        (treeIndexAt index ⟨lay.val + 1, hbelow⟩) sk.seed) := by
  unfold layerMessage keyMessage
  simp only [hbelow, ↓reduceDIte, sign_bind_id, sign_pure_id]
  rw [Completeness.childTree_path_above index lay hbelow]
  rfl

theorem sign_layerMessage_mid (sk : Seeded.SecretKey) (index : Index) :
    layerMessage (m := Id) sk index midLayer =
      bytesLE hashBytes (treeRoot (m := Id) sk.parameter bottomLayer
        (treeIndexAt index bottomLayer) sk.seed) :=
  sign_layerMessage_above sk index midLayer (by show 1 + 1 < 3; decide)

theorem sign_layerMessage_top (sk : Seeded.SecretKey) (index : Index) :
    layerMessage (m := Id) sk index topLayer =
      bytesLE hashBytes (treeRoot (m := Id) sk.parameter midLayer
        (treeIndexAt index midLayer) sk.seed) :=
  sign_layerMessage_above sk index topLayer (by show 0 + 1 < 3; decide)

theorem sign_position_bottom (index : Index) :
    position index.val 0 = ((instanceTree index).val, (instanceKeypair index).val) := by
  show (index.val / 2 ^ 0 / 2 ^ 5, index.val / 2 ^ 0 % 2 ^ 5) = (index.val / 2 ^ 5, index.val % 2 ^ 5)
  rw [pow_zero, Nat.div_one]

/-- The base randomizer. -/
theorem sign_base (o : HashOutput) :
    BitVec.ofNat digestBits (toNat (List.take 18 (bytesLE 32 o))) = truncateHashBE o := by
  have h1 : (2 : ℕ) ^ (hashOutputBits - digestBits) = 256 ^ (32 - 18) := by
    show (2 : ℕ) ^ (256 - 144) = 256 ^ (32 - 18)
    norm_num
  rw [truncateHashBE, sign_toNat_take, sign_toNat_bytesLE32, sign_length_bytesLE, h1]
  rfl

/-- A randomizer that the proofs' search returns is the one that the spec's search returns. -/
theorem sign_randomizer_some (hH : Agree H T) (sk : Seeded.SecretKey) (msg : Message)
    (attempts R : ℕ) (r : Randomness) (i : Index)
    (h : signDigestLoop (m := Id) sk msg attempts (BitVec.ofNat digestBits R) = some (r, i)) :
    Gen.randomizer H (encSecretKey Par.b sk) (bytesLE 36 msg) attempts R =
      some (bytesBE hashBytes r, i.val, List.ofFn fun κ : FTree ↦
        (digestLeaves (messageDigest (m := Id) sk.parameter sk.root msg r) κ).val) := by
  rw [sign_randomizer_bridge hH, h]
  rfl

/-- The bridge for a kept height and any secret key. -/
theorem sign_bridge_par (hH : Agree H T) (sk : Seeded.SecretKey) (msg : Message) :
    Gen.sign H (encSecretKey Par.b sk) (encMessage msg) =
      Option.map encSignature (Seeded.sign (m := Id) sk msg) := by
  have hm : (encMessage msg).length = MSG_LEN := sign_length_bytesLE 36 msg
  have hin : (encSecretKey Par.b sk).prf ++ (encSecretKey Par.b sk).P ++ FRAME ++ encMessage msg =
      randomizerHashInput sk.prf sk.parameter msg := by
    show bytesLE 32 sk.prf ++ bytesLE hashBytes sk.parameter ++ FRAME ++ bytesLE 36 msg = _
    rw [randomizerHashInput, ← sign_frame, List.append_assoc]
  have hbase : BitVec.ofNat digestBits (toNat (List.take N (H.keccak256
      ((encSecretKey Par.b sk).prf ++ (encSecretKey Par.b sk).P ++ FRAME ++ encMessage msg)))) =
      deriveRandomizer (m := Id) sk.prf sk.parameter msg := by
    rw [hin, hH.keccak, sign_deriveRandomizer_eq]
    exact sign_base _
  have hfuel : signDigestLoop (m := Id) sk msg digestAttemptLimit =
      signDigestLoop (m := Id) sk msg ATTEMPTS := rfl
  rcases hloop : signDigestLoop (m := Id) sk msg digestAttemptLimit
      (deriveRandomizer (m := Id) sk.prf sk.parameter msg) with _ | ⟨r, i⟩
  · have hrand := sign_randomizer_bridge hH sk msg ATTEMPTS (toNat (List.take N (H.keccak256
      ((encSecretKey Par.b sk).prf ++ (encSecretKey Par.b sk).P ++ FRAME ++ encMessage msg))))
    rw [hbase, ← hfuel, hloop] at hrand
    rw [sign_spec_none_rand H _ _ hm hrand, sign_proofs_none_rand sk msg hloop]
    rfl
  · have hrand := sign_randomizer_some hH sk msg ATTEMPTS (toNat (List.take N (H.keccak256
      ((encSecretKey Par.b sk).prf ++ (encSecretKey Par.b sk).P ++ FRAME ++ encMessage msg)))) r i
      (by rw [hbase, ← hfuel]; exact hloop)
    obtain ⟨rfl, hland⟩ := sign_signDigestLoop_some sk msg _ _ r i hloop
    rw [sign_proofs_some sk msg hloop]
    clear hloop hbase hin hfuel
    generalize messageDigest (m := Id) sk.parameter sk.root msg r = dg at hrand hland ⊢
    generalize digestIndex dg = index at hrand hland ⊢
    generalize digestLeaves dg = leaves at hrand ⊢
    have hF : Gen.forsSign H (encSecretKey Par.b sk).P (encSecretKey Par.b sk).S
        (position index.val 0).1 (position index.val 0).2 (List.ofFn fun κ : FTree ↦ (leaves κ).val) =
        (layerMessage (m := Id) sk index bottomLayer, (List.ofFn fun κ : FTree ↦
          serializeTree (forsOpen (m := Id) sk.parameter index leaves sk.seed κ)).flatten) := by
      rw [sign_position_bottom, sign_layerMessage_bottom]
      exact sign_forsSign_bridge hH sk.parameter index sk.seed leaves
    have hL2 : Gen.signLayer H (encSecretKey Par.b sk) index.val 0
        (layerMessage (m := Id) sk index bottomLayer) =
        Option.map (fun cv : Counter × (ChainIndex → Digest) ↦
          (serializeLayer (⟨cv.1, cv.2, layerPath (m := Id) sk bottomLayer
              (treeIndexAt index bottomLayer) (leafIndexAt index bottomLayer)⟩ :
              LayerSignature bottomLayer),
            layerMessage (m := Id) sk index midLayer))
        (otsSign (m := Id) sk.parameter bottomLayer (treeIndexAt index bottomLayer)
          (leafIndexAt index bottomLayer) sk.seed (layerMessage (m := Id) sk index bottomLayer)) := by
      rw [sign_layerMessage_mid]
      exact sign_signLayer_lower hH sk index bottomLayer (by show 3 - 1 ≠ 0; decide) _
    have hL1 : Gen.signLayer H (encSecretKey Par.b sk) index.val 1
        (layerMessage (m := Id) sk index midLayer) =
        Option.map (fun cv : Counter × (ChainIndex → Digest) ↦
          (serializeLayer (⟨cv.1, cv.2, layerPath (m := Id) sk midLayer
              (treeIndexAt index midLayer) (leafIndexAt index midLayer)⟩ : LayerSignature midLayer),
            layerMessage (m := Id) sk index topLayer))
        (otsSign (m := Id) sk.parameter midLayer (treeIndexAt index midLayer)
          (leafIndexAt index midLayer) sk.seed (layerMessage (m := Id) sk index midLayer)) := by
      rw [sign_layerMessage_top]
      exact sign_signLayer_lower hH sk index midLayer (by show 1 ≠ 0; decide) _
    have hL0 : Gen.signLayer H (encSecretKey Par.b sk) index.val 2
        (layerMessage (m := Id) sk index topLayer) =
        Option.map (fun cv : Counter × (ChainIndex → Digest) ↦
          (serializeLayer (⟨cv.1, cv.2, layerPath (m := Id) sk topLayer
              (treeIndexAt index topLayer) (leafIndexAt index topLayer)⟩ : LayerSignature topLayer),
            bytesLE hashBytes sk.root))
        (otsSign (m := Id) sk.parameter topLayer (treeIndexAt index topLayer)
          (leafIndexAt index topLayer) sk.seed (layerMessage (m := Id) sk index topLayer)) :=
      sign_signLayer_top hH sk index hland _
    have hS2 := sign_signLayer_eq sk index bottomLayer
    have hS1 := sign_signLayer_eq sk index midLayer
    have hS0 := sign_signLayer_eq sk index topLayer
    generalize otsSign (m := Id) sk.parameter bottomLayer (treeIndexAt index bottomLayer)
      (leafIndexAt index bottomLayer) sk.seed (layerMessage (m := Id) sk index bottomLayer) = o2
      at hL2 hS2
    generalize otsSign (m := Id) sk.parameter midLayer (treeIndexAt index midLayer)
      (leafIndexAt index midLayer) sk.seed (layerMessage (m := Id) sk index midLayer) = o1
      at hL1 hS1
    generalize otsSign (m := Id) sk.parameter topLayer (treeIndexAt index topLayer)
      (leafIndexAt index topLayer) sk.seed (layerMessage (m := Id) sk index topLayer) = o0
      at hL0 hS0
    generalize layerPath (m := Id) sk bottomLayer (treeIndexAt index bottomLayer)
      (leafIndexAt index bottomLayer) = p2 at hL2 hS2
    generalize layerPath (m := Id) sk midLayer (treeIndexAt index midLayer)
      (leafIndexAt index midLayer) = p1 at hL1 hS1
    generalize layerPath (m := Id) sk topLayer (treeIndexAt index topLayer)
      (leafIndexAt index topLayer) = p0 at hL0 hS0
    generalize forsOpen (m := Id) sk.parameter index leaves sk.seed = fo at hF ⊢
    rcases o2 with _ | cv2
    · have hseq : sequenceLayers (m := Id) (fun lay ↦ Seeded.signLayer (m := Id) sk index lay) =
          none := by
        rw [sign_sequenceLayers_eq]
        exact sign_sequenceDep_none _ bottomLayer hS2
      rw [sign_spec_none0 H _ _ hm hrand hF hL2, hseq]
      rfl
    rcases o1 with _ | cv1
    · have hseq : sequenceLayers (m := Id) (fun lay ↦ Seeded.signLayer (m := Id) sk index lay) =
          none := by
        rw [sign_sequenceLayers_eq]
        exact sign_sequenceDep_none _ midLayer hS1
      rw [sign_spec_none1 H _ _ hm hrand hF hL2 hL1, hseq]
      rfl
    rcases o0 with _ | cv0
    · have hseq : sequenceLayers (m := Id) (fun lay ↦ Seeded.signLayer (m := Id) sk index lay) =
          none := by
        rw [sign_sequenceLayers_eq]
        exact sign_sequenceDep_none _ topLayer hS0
      rw [sign_spec_none2 H _ _ hm hrand hF hL2 hL1 hL0, hseq]
      rfl
    have hall : ∀ lay : Layer, ∃ L, Seeded.signLayer (m := Id) sk index lay = some L := by
      intro lay
      rcases sign_layer_cases lay with rfl | rfl | rfl
      · exact ⟨_, hS0⟩
      · exact ⟨_, hS1⟩
      · exact ⟨_, hS2⟩
    choose layers hlayers using hall
    have hseq : sequenceLayers (m := Id) (fun lay ↦ Seeded.signLayer (m := Id) sk index lay) =
        some layers := by
      rw [sign_sequenceLayers_eq]
      exact sign_sequenceDep_some _ layers hlayers
    have e2 : layers bottomLayer = ⟨cv2.1, cv2.2, p2⟩ :=
      Option.some.inj ((hlayers bottomLayer).symm.trans hS2)
    have e1 : layers midLayer = ⟨cv1.1, cv1.2, p1⟩ :=
      Option.some.inj ((hlayers midLayer).symm.trans hS1)
    have e0 : layers topLayer = ⟨cv0.1, cv0.2, p0⟩ :=
      Option.some.inj ((hlayers topLayer).symm.trans hS0)
    have hu0 : layerUp ((0 : Fin 3) : ℕ) = bottomLayer := rfl
    have hu1 : layerUp ((1 : Fin 3) : ℕ) = midLayer := rfl
    have hu2 : layerUp ((2 : Fin 3) : ℕ) = topLayer := rfl
    rw [sign_spec_all H _ _ hm hrand hF hL2 hL1 hL0, hseq]
    show some _ = some (serializeSignature ⟨r, fo, layers⟩)
    rw [serializeSignature, sign_flatten_ofFn_three, hu0, hu1, hu2]
    simp only [e2, e1, e0, List.append_assoc]

/-- The kept height and the limit of a profile. -/
@[reducible] def Profile.par (p : Profile) : Par := ⟨p.b, p.limit, by cases p <;> decide⟩

omit [Par] [HasQuery HashSpec Id] [HasQuery ShakeCallSpec Id] in
theorem sign_bridge (p : Profile) (H : Hashes Id) (f : QueryImpl HashSpec Id)
    (T : @HashInput → @ShakeOutput p.params) (hH : @HashesAgree p.params H f T) (seed : MasterSeed)
    (m : Message) :
    Gen.sign H (@encSecretKey p.params p.b (@Seeded.keygenFromSeed p.params Id _ (idHash f)
        (@idShake p.params T) seed).2) (encMessage m) =
      (@Seeded.sign p.params Id _ (idHash f) (@idShake p.params T)
        (@Seeded.keygenFromSeed p.params Id _ (idHash f) (@idShake p.params T) seed).2 m).map
        (@encSignature p.params) := by
  cases p
  · have hA : @Agree (Profile.par .standard) (idHash f) (@idShake (Profile.params .standard) T) H T :=
      @Agree.mk (Profile.par .standard) (idHash f) (@idShake (Profile.params .standard) T) H T
        hH.1 (fun x length hl ↦ hH.2 x length hl) (fun _ ↦ rfl)
    exact @sign_bridge_par (Profile.par .standard) (idHash f)
      (@idShake (Profile.params .standard) T) H T hA
      (@Seeded.keygenFromSeed (Profile.params .standard) Id _ (idHash f)
        (@idShake (Profile.params .standard) T) seed).2 m
  · have hA : @Agree (Profile.par .automated) (idHash f) (@idShake (Profile.params .automated) T) H T :=
      @Agree.mk (Profile.par .automated) (idHash f) (@idShake (Profile.params .automated) T) H T
        hH.1 (fun x length hl ↦ hH.2 x length hl) (fun _ ↦ rfl)
    exact @sign_bridge_par (Profile.par .automated) (idHash f)
      (@idShake (Profile.params .automated) T) H T hA
      (@Seeded.keygenFromSeed (Profile.params .automated) Id _ (idHash f)
        (@idShake (Profile.params .automated) T) seed).2 m

end leanSphincs.Spec
