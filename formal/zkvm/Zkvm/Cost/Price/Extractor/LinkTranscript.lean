module

public import Zkvm.Cost.Price.Extractor.LinkKeys
public import Zkvm.Cost.Price.Extractor.AsmNodes
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices: the transcript's dictionary

The compiled transcript (`fwdIndexDC`, `transcriptIndexDC`, `preimageInDC` and their callees,
`Zkvm/Cost/Extractor/Compiled{Sponge,Transcript}.lean`) priced from the code, on the dictionaries the
transcript's phases leave.

A price reads the dictionary's values, so the bounds take them bounded (`Vals d m`): at most
`2^1600` in the forward table (a packed state plus one), below `2^1600` in a path's state and
input (a packed state), at most `m` elsewhere (a mark, a count of paths, a parent, a length, an
index's code). Every phase keeps the bound, `m` growing by `rate` a query (`vals_replayStepD`). An
operation then costs by its operands' limbs (`op_le_lin`, `op_eq_le`, `op_lt_le`, `op_mul_le`,
`op_or_le`, `op_mod_le`): a count or a length (below `2^192`) at most `num`, a packed state's
(`25` limbs) at most `bigOp`. Each part is bounded by its value at `A = 3`:

* **`fwdIndexD_price_le`**: the forward index, `22537` a query;
* **`transcriptIndexD_price_le`**: the replay and the index of its paths, `69415` a query, from a
  dictionary of bounded values;
* **`preimageInD_price_le`**: a lookup within `preimageInM len`, where the paths extend their
  parents by a block (`PathsOK`) and the preimage table names, at a length `len ≤ L`, a path of
  at most `len + rate` bytes (`PreOK`): its walk is at most `len / rate + 1` blocks
  (`pathBytesD_price_le`, `283103` a block), the message `len` bytes. A length past the table's
  costs its key alone, a few limb operations a limb of `len`.
-/

namespace LeanVM.Ram.Price.Ext.Tr

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext

set_option exponentiation.threshold 2048

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Auto Cost.Ram.Auto.LeanVM.Ram
  Cost.Ram.Auto.Cost.Ram
open Cost.Ram.Auto.LeanVM.Extraction.AgreementSet.Direct LeanVM.Ram.Extractor
open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open Cost.Machine
open Cost.Machine (Op limbs)
open LeanVM.Semantics _root_.LeanVM.Protocol Cost.Ram.Auto.LeanVM.Protocol
  LeanVM.Extraction.AgreementSet.Direct Common
open Common.KeccakHash
open Common.KeccakHash (rate)
open Common.Transcript
open Common.Transcript (Bytes)

@[expose] public section

/-- The constructs' prices at `A = 3`, beyond `kit_atoms`. -/
theorem tr_atoms : fetch = 6 ∧ put = 6 ∧ Cost.Ram.Price.field = 18 ∧ call 0 = 21 ∧ call 5 = 81 ∧ call 6 = 93 ∧
    ctor 4 = 61 ∧ Cost.Ram.Price.closure 1 = 32 ∧ capture 1 = 17 ∧ arrOfList 4 = 134 ∧ arrToList 4 = 157 ∧
    arrToList 25 = 829 ∧ arrReplicate 25 = 312 ∧ bigMod 18 = 1054 ∧ rate = 136 ∧ A = 3 := by
  and_intros <;> rfl

/-! ## Numbers by their limbs -/

/-- `a ||| b` below `2^(64·k)`: two `xor`s and an `and`. -/
theorem op_or_le {a b k : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ (64 * k)) (hb : b < 2 ^ (64 * k)) :
    op .bitwiseOr a b ≤ 2 * fetch + 3 * k + put := by
  have hx := Nat.xor_lt_two_pow ha hb
  have hn : a &&& b < 2 ^ (64 * k) := lt_of_le_of_lt (Nat.and_le_left (m := b)) ha
  have := limbs_le hk ha
  have := limbs_le hk hb
  have := limbs_le hk hx
  have := limbs_le hk hn
  have := limbs_le hk (Nat.xor_lt_two_pow hx hn)
  simp only [op, opBody, Op.price, Op.eval]; omega

/-- `a % b`, `a` of at most `keyLimbs` limbs, `b` of `l`: the quotient, the product, the
difference. -/
theorem op_mod_le {a b l : ℕ} (hl : 1 ≤ l) (ha : a < 2 ^ (64 * keyLimbs)) (hb : b < 2 ^ (64 * l)) :
    op .modulo a b ≤ bigMod l := by
  have hk : 1 ≤ keyLimbs := by decide
  have la := limbs_le hk ha
  have lb := limbs_le hl hb
  have lq := limbs_le hk (lt_of_le_of_lt (Nat.div_le_self a b) ha)
  have lp := limbs_le hk (lt_of_le_of_lt (Nat.mul_div_le a b) ha)
  have ls := limbs_le hk (lt_of_le_of_lt (Nat.sub_le a (b * (a / b))) ha)
  have m1 : limbs a * limbs b ≤ keyLimbs * l := Nat.mul_le_mul la lb
  have m2 : limbs b * limbs (a / b) ≤ l * keyLimbs := Nat.mul_le_mul lb lq
  simp only [op, opBody, Op.price, Op.eval, bigMod, keyLimbs] at *
  omega

/-! ## Keys -/

theorem tagKey_succ_lt {t k K : ℕ} (ht : t < 256) (hk : k < 2 ^ (64 * K)) :
    tagKey t k + 1 < 2 ^ (64 * (K + 1)) := by
  rw [tagKey_eq ht, show 64 * (K + 1) = 64 * K + 64 by ring, Nat.pow_add]
  have := Nat.two_pow_pos (64 * K)
  have : (k + 1) * 256 ≤ 2 ^ (64 * K) * 256 := Nat.mul_le_mul_right _ hk
  omega

/-- `tagKey t k`, `k` below `2^(64·K)`: the shift, the `or`. -/
theorem tagKey_price_le {t k K : ℕ} (hK : 1 ≤ K) (ht : t < 256) (hk : k < 2 ^ (64 * K)) :
    tagKey.c0.price t k ≤ 65 + 4 * K := by
  have h8 : k <<< 8 < 2 ^ (64 * (K + 1)) := shl_lt hk (by omega)
  have h1 := op_le_lin (o := .shiftLeft) (k := K + 1) (by omega) (lt_pow hk (by omega))
    (lt_pow (show 8 < 2 ^ 64 by norm_num) (by omega)) (.inr (.inl ⟨rfl, h8⟩))
  have h2 := op_or_le (k := K + 1) (by omega) h8 (lt_pow (show t < 2 ^ 64 by omega) (by omega))
  rw [tagKey.c0.price_eq]
  kit_omega [tr_atoms]

theorem dictGet_tag_le {t k K : ℕ} (ht : t < 256) (hk : k < 2 ^ (64 * K)) :
    dictGet (tagKey t k) ≤ 22 + 3 * K := by
  have := limbs_le (by omega) (tagKey_succ_lt ht hk)
  unfold dictGet dictCell
  kit_omega [tr_atoms]

theorem dictSet_tag_le {t k K : ℕ} (ht : t < 256) (hk : k < 2 ^ (64 * K)) :
    dictSet (tagKey t k) ≤ 28 + 3 * K := by
  have := limbs_le (by omega) (tagKey_succ_lt ht hk)
  unfold dictSet dictCell
  kit_omega [tr_atoms]

theorem packLanes_state_le (s : KeccakState) : packLanes.c0.price s.toList ≤ 6304 := by
  simpa using packLanes_price_le s.toList (by simp)

theorem packLanes_digest_le (dg : Digest256) : packLanes.c0.price dg.toList ≤ 1054 := by
  simpa using packLanes_price_le dg.toList (by simp)

theorem capKey_lt (s : KeccakState) : capKey s < 2 ^ (64 * 25) :=
  lt_of_le_of_lt (Nat.shiftRight_le _ _) (packState_lt s)

theorem capKey_price_le (s : KeccakState) : capKey.c0.price s ≤ 7256 := by
  have := packLanes_state_le s
  have := op_le_word (o := .multiply) (a := 64) (b := 17) (by norm_num) (by norm_num)
  have := op_le_lin (o := .shiftRight) (k := 25) (by omega) (packState_lt s) (b := 64 * 17)
    (by norm_num) (by simp)
  rw [capKey.c0.price_eq]
  kit_omega [tr_atoms]

theorem digestKey_lt (dg : Digest256) (len : ℕ) :
    digestKey dg len < 2 ^ (64 * (limbs len + 4)) := by
  have h := packLanes_lt dg.toList
  rw [Vector.length_toList] at h
  exact Nat.or_lt_two_pow (shl_lt (lt_limbs len) (by omega)) (lt_pow h (by omega))

/-- `digestKey dg len`: a few limb operations a limb of `len`. -/
theorem digestKey_price_le (dg : Digest256) (len : ℕ) :
    digestKey.c0.price dg len ≤ 1343 + 4 * limbs len := by
  have h := packLanes_lt dg.toList
  rw [Vector.length_toList] at h
  have hs : len <<< (64 * 4) < 2 ^ (64 * (limbs len + 4)) := shl_lt (lt_limbs len) (by omega)
  have := packLanes_digest_le dg
  have := op_le_word (o := .multiply) (a := 64) (b := 4) (by norm_num) (by norm_num)
  have := op_le_lin (o := .shiftLeft) (k := limbs len + 4) (by omega)
    (lt_pow (lt_limbs len) (by omega)) (lt_pow (show 64 * 4 < 2 ^ 64 by norm_num) (by omega))
    (.inr (.inl ⟨rfl, hs⟩))
  have := op_or_le (k := limbs len + 4) (by omega) hs (lt_pow h (by omega))
  rw [digestKey.c0.price_eq]
  kit_omega [tr_atoms]

theorem nodeKey_lt {j f : ℕ} (hj : j < 2 ^ 188) (hf : f < 4) : 4 * j + f < 2 ^ (64 * 3) := by
  omega

/-- `nodeKey j f`: the entry's number, tagged. -/
theorem nodeKey_price_le {j f : ℕ} (hj : j < 2 ^ 188) (hf : f < 4) :
    nodeKey.c0.price j f ≤ 189 := by
  have := op_mul_le (k := 3) (a := 4) (b := j) (by omega) (by norm_num) (by omega) (by omega)
  have := op_le_lin (o := .add) (k := 3) (a := 4 * j) (b := f) (by omega) (by omega) (by omega)
    (.inl ⟨rfl, nodeKey_lt hj hf⟩)
  have := tagKey_price_le (K := 3) (t := tagNode) (by omega) (by decide) (nodeKey_lt hj hf)
  rw [nodeKey.c0.price_eq]
  kit_omega [tr_atoms]

theorem dictGet_node_le {j f : ℕ} (hj : j < 2 ^ 188) (hf : f < 4) : dictGet (nodeKey j f) ≤ 31 :=
  dictGet_tag_le (K := 3) (by decide) (nodeKey_lt hj hf)

theorem dictSet_node_le {j f : ℕ} (hj : j < 2 ^ 188) (hf : f < 4) : dictSet (nodeKey j f) ≤ 37 :=
  dictSet_tag_le (K := 3) (by decide) (nodeKey_lt hj hf)

/-- A packed state's key: `tagKey`, its read, its write. -/
theorem stateKey_le (t : ℕ) (ht : t < 256) (s : KeccakState) :
    tagKey.c0.price t (packState s) ≤ 165 ∧ dictGet (tagKey t (packState s)) ≤ 97 ∧
      dictSet (tagKey t (packState s)) ≤ 103 :=
  ⟨tagKey_price_le (by omega) ht (packState_lt s), dictGet_tag_le ht (packState_lt s),
    dictSet_tag_le ht (packState_lt s)⟩

/-- A capacity's key: `tagKey`, its read, its write. -/
theorem capTag_le (s : KeccakState) :
    tagKey.c0.price tagCap (capKey s) ≤ 165 ∧ dictGet (tagKey tagCap (capKey s)) ≤ 97 ∧
      dictSet (tagKey tagCap (capKey s)) ≤ 103 :=
  ⟨tagKey_price_le (by omega) (by decide) (capKey_lt s), dictGet_tag_le (by decide) (capKey_lt s),
    dictSet_tag_le (by decide) (capKey_lt s)⟩

/-! ## A block off two packed states -/

/-- `laneOf n i`, `n` a packed state. -/
theorem laneOf_price_le {n i : ℕ} (hn : n < 2 ^ (64 * 25)) (hi : i < 25) :
    laneOf.c0.price n i ≤ 133 := by
  have hs : n >>> (64 * i) < 2 ^ (64 * 25) := lt_of_le_of_lt (Nat.shiftRight_le _ _) hn
  have := op_le_word (o := .multiply) (a := 64) (b := i) (by norm_num) (by omega)
  have := op_le_lin (o := .shiftRight) (k := 25) (by omega) hn (b := 64 * i)
    (lt_pow (show 64 * i < 2 ^ 64 by omega) (by omega)) (by simp)
  have := op_le_lin (o := .bitwiseAnd) (k := 25) (by omega) hs (b := 18446744073709551615)
    (by norm_num) (by simp)
  rw [laneOf.c0.price_eq]
  kit_omega [tr_atoms]

/-- `blockBytesP s x`: the `xor`, each rate lane's word and its bytes, flattened. -/
theorem blockBytesP_price_le {s x : ℕ} (hs : s < 2 ^ (64 * 25)) (hx : x < 2 ^ (64 * 25)) :
    blockBytesP.c0.price s x ≤ 222095 := by
  have hsx := Nat.xor_lt_two_pow hs hx
  have := op_le_lin (o := .bitwiseXor) (k := 25) (by omega) hs hx (by simp)
  have hr := rangeLoop_le 17 [] (by norm_num)
  have hm := map_le (fun i ↦ Common.KeccakHash.wordBytes (laneOf (s ^^^ x) i))
    (fun i ↦ blockBytesP.c0.lam0.price (s ^^^ x) i + capture 1) (c := 7914) (List.range 17)
    fun i hi ↦ by
      have := laneOf_price_le (i := i) hsx (by have := List.mem_range.1 hi; omega)
      have := wordBytes_price_le (laneOf (s ^^^ x) i)
      rw [blockBytesP.c0.lam0.price_eq]
      kit_omega [tr_atoms]
  have hf := flatten_le ((List.range 17).map fun i ↦ Common.KeccakHash.wordBytes (laneOf (s ^^^ x) i))
  have hl : ((List.range 17).map fun i ↦ Common.KeccakHash.wordBytes (laneOf (s ^^^ x) i)).flatten.length
      = 136 := length_blockBytesP s x
  rw [hl, List.length_map, List.length_range] at hf
  rw [List.length_range] at hm
  simp only [loop_eq] at hf hm hr
  rw [blockBytesP.c0.price_eq]
  kit_omega [tr_atoms]

/-! ## Unpadding a block -/

theorem topLane_lt {V : ℕ} : ∀ {n i : ℕ}, topLane V n = some i → i < n
  | 0, _, h => by simp [topLane] at h
  | n + 1, i, h => by
    unfold topLane at h
    split_ifs at h
    · exact Nat.lt_succ_of_lt (topLane_lt h)
    · cases h; exact Nat.lt_succ_self _

theorem topByte_lt {u : ℕ} : ∀ {n k : ℕ}, topByte u n = some k → k < n
  | 0, _, h => by simp [topByte] at h
  | n + 1, k, h => by
    unfold topByte at h
    split_ifs at h
    · cases h; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (topByte_lt h)

/-- A block's message is shorter than the block. -/
theorem unpadLenP_lt {s x r : ℕ} (h : unpadLenP s x = some r) : r < 136 := by
  unfold unpadLenP topLen at h
  dsimp only at h
  split_ifs at h
  split at h
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    have := topLane_lt ‹_›
    have := topByte_lt hk
    omega
  · cases h

/-- `topLane V n`, `V` of at most `18` limbs: per round a shift and a test. -/
theorem topLane_price_le {V : ℕ} (hV : V < 2 ^ (64 * 18)) :
    ∀ n, n < 64 → topLane.c0.price V n ≤ 281 * n + 76
  | 0, _ => by
    have := op_le_word (o := .equal) (a := 0) (b := 0) (by norm_num) (by norm_num)
    rw [topLane.c0.price_eq]
    simp only [Nat.rec_zero]
    kit_omega [tr_atoms]
  | n + 1, hn => by
    have ih := topLane_price_le hV n (by omega)
    have hs : V >>> (64 * n) < 2 ^ (64 * 18) := lt_of_le_of_lt (Nat.shiftRight_le _ _) hV
    have := op_le_word (o := .equal) (a := n + 1) (b := 0) (by omega) (by norm_num)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by norm_num)
    have := op_mul_le (k := 1) (a := 64) (b := n) le_rfl (by norm_num) (by omega) (by omega)
    have := op_le_lin (o := .shiftRight) (k := 18) (by omega) hV (b := 64 * n) (by omega)
      (by simp)
    have := op_eq_le (k := 18) (by omega) hs (b := 0) (by positivity)
    rw [topLane.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    split_ifs <;> kit_omega [tr_atoms]

/-- `topByte u n`, `u` of at most `18` limbs: per round a shift and a test. -/
theorem topByte_price_le {u : ℕ} (hu : u < 2 ^ (64 * 18)) :
    ∀ n, n < 64 → topByte.c0.price u n ≤ 281 * n + 76
  | 0, _ => by
    have := op_le_word (o := .equal) (a := 0) (b := 0) (by norm_num) (by norm_num)
    rw [topByte.c0.price_eq]
    simp only [Nat.rec_zero]
    kit_omega [tr_atoms]
  | n + 1, hn => by
    have ih := topByte_price_le hu n (by omega)
    have hs : u >>> (8 * n) < 2 ^ (64 * 18) := lt_of_le_of_lt (Nat.shiftRight_le _ _) hu
    have := op_le_word (o := .equal) (a := n + 1) (b := 0) (by omega) (by norm_num)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by norm_num)
    have := op_mul_le (k := 1) (a := 8) (b := n) le_rfl (by norm_num) (by omega) (by omega)
    have := op_le_lin (o := .shiftRight) (k := 18) (by omega) hu (b := 8 * n) (by omega)
      (by simp)
    have := op_eq_le (k := 18) (by omega) hs (b := 1) (by norm_num)
    rw [topByte.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    split_ifs <;> kit_omega [tr_atoms]

/-- `topLen V`: the lane, then the byte. -/
theorem topLen_price_le {V : ℕ} (hV : V < 2 ^ (64 * 18)) : topLen.c0.price V ≤ 7708 := by
  have := topLane_price_le hV 17 (by norm_num)
  rw [topLen.c0.price_eq]
  cases hl : topLane V 17 with
  | none => dsimp only; kit_omega [tr_atoms]
  | some i =>
    dsimp only
    have hi := topLane_lt hl
    have hs : V >>> (64 * i) < 2 ^ (64 * 18) := lt_of_le_of_lt (Nat.shiftRight_le _ _) hV
    have := topByte_price_le hs 8 (by norm_num)
    have := op_le_word (o := .multiply) (a := 64) (b := i) (by norm_num) (by omega)
    have := op_le_lin (o := .shiftRight) (k := 18) (by omega) hV (b := 64 * i) (by omega)
      (by simp)
    rw [Option.map.c0.price_eq]
    cases hb : topByte (V >>> (64 * i)) 8 with
    | none => dsimp only; kit_omega [tr_atoms]
    | some k =>
      have hk := topByte_lt hb
      have := op_le_word (o := .multiply) (a := 8) (b := i) (by norm_num) (by omega)
      have := op_le_word (o := .add) (a := 8 * i) (b := k) (by omega) (by omega)
      dsimp only
      rw [topLen.c0.lam0.price_eq]
      kit_omega [tr_atoms]

/-- `unpadLenP s x`, two packed states: the block's number, its top bit, the rest scanned. -/
theorem unpadLenP_price_le {s x : ℕ} (hs : s < 2 ^ (64 * 25)) (hx : x < 2 ^ (64 * 25)) :
    unpadLenP.c0.price s x ≤ 10088 := by
  have hsx := Nat.xor_lt_two_pow hs hx
  have hB : (s ^^^ x) % 2 ^ 1088 < 2 ^ (64 * 17) := Nat.mod_lt _ (by positivity)
  have hB' : (s ^^^ x) % 2 ^ 1088 % 2 ^ 1087 < 2 ^ (64 * 18) :=
    lt_pow (lt_of_le_of_lt (Nat.mod_le _ _) hB) (by omega)
  have := op_le_lin (o := .bitwiseXor) (k := 25) (by omega) hs hx (by simp)
  have := op_le_lin (o := .shiftLeft) (k := 18) (a := 1) (b := 1088) (by omega) (by norm_num)
    (by norm_num) (.inr (.inl ⟨rfl, by decide⟩))
  have := op_le_lin (o := .shiftLeft) (k := 18) (a := 1) (b := 1087) (by omega) (by norm_num)
    (by norm_num) (.inr (.inl ⟨rfl, by decide⟩))
  have := op_mod_le (a := s ^^^ x) (b := 2 ^ 1088) (l := 18) (by omega) (lt_pow hsx (by decide))
    (by norm_num)
  have := op_mod_le (a := (s ^^^ x) % 2 ^ 1088) (b := 2 ^ 1087) (l := 18) (by omega)
    (lt_pow hB (by decide)) (by norm_num)
  have := op_le_lin (o := .shiftRight) (k := 18) (by omega) (lt_pow hB (by omega)) (b := 1087)
    (by norm_num) (by simp)
  have := op_eq_le (k := 1) le_rfl
    (lt_pow (shr_lt (a := 1) (s := 1087) (lt_pow hB (by norm_num))) (by norm_num)) (b := 1)
    (by norm_num)
  have := topLen_price_le hB'
  rw [unpadLenP.c0.price_eq]
  split_ifs <;> kit_omega [tr_atoms]

/-! ## The dictionary's values -/

/-- **The transcript's values**: at most `2^1600` in the forward table (a packed state plus one),
below `2^1600` in a path's state and input (a packed state), at most `m` elsewhere (a mark, a
count of paths, a parent, a length, an index's code). -/
structure Vals (d : Dict) (m : ℕ) : Prop where
  fwd : ∀ k, d.get (tagKey tagFwd k) ≤ 2 ^ (64 * 25)
  state : ∀ k, k % 4 < 2 → d.get (tagKey tagNode k) < 2 ^ (64 * 25)
  small : ∀ t k, t < 256 → t ≠ tagFwd → ¬(t = tagNode ∧ k % 4 < 2) → d.get (tagKey t k) ≤ m

variable {d : Dict} {m : ℕ}

theorem vals_empty (m : ℕ) : Vals Dict.empty m :=
  ⟨fun _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.two_pow_pos _, fun _ _ _ _ _ ↦ Nat.zero_le _⟩

theorem Vals.mono (h : Vals d m) {m' : ℕ} (hm : m ≤ m') : Vals d m' :=
  ⟨h.fwd, h.state, fun t k ht h1 h2 ↦ (h.small t k ht h1 h2).trans hm⟩

/-- An entry set within its table's bound. -/
theorem Vals.set (h : Vals d m) {t k v : ℕ} (ht : t < 256)
    (hf : t = tagFwd → v ≤ 2 ^ (64 * 25)) (hs : t = tagNode ∧ k % 4 < 2 → v < 2 ^ (64 * 25))
    (hm : t ≠ tagFwd → ¬(t = tagNode ∧ k % 4 < 2) → v ≤ m) : Vals (d.set (tagKey t k) v) m := by
  refine ⟨fun k' ↦ ?_, fun k' hk' ↦ ?_, fun t' k' ht' h1 h2 ↦ ?_⟩
  · rw [get_set_tagKey d ht (by decide)]
    split_ifs with e
    · exact hf e.1.symm
    · exact h.fwd k'
  · rw [get_set_tagKey d ht (by decide)]
    split_ifs with e
    · exact hs ⟨e.1.symm, e.2 ▸ hk'⟩
    · exact h.state k' hk'
  · rw [get_set_tagKey d ht ht']
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      exact hm h1 h2
    · exact h.small t' k' ht' h1 h2

/-- A count, a parent or a length of path `j`. -/
theorem Vals.node (h : Vals d m) (j : ℕ) {f : ℕ} (hf : 2 ≤ f) (hf4 : f < 4) :
    d.get (nodeKey j f) ≤ m :=
  h.small tagNode (4 * j + f) (by decide) (by decide) fun e ↦ by have := e.2; omega

/-- Path `j`'s state or input. -/
theorem Vals.nodeState (h : Vals d m) (j : ℕ) {f : ℕ} (hf : f < 2) :
    d.get (nodeKey j f) < 2 ^ (64 * 25) :=
  h.state (4 * j + f) (by omega)

/-- A mark, a path's number or an index's code. -/
theorem Vals.tag (h : Vals d m) {t : ℕ} (ht : t < 256) (hf : t ≠ tagFwd) (hn : t ≠ tagNode)
    (k : ℕ) : d.get (tagKey t k) ≤ m :=
  h.small t k ht hf fun e ↦ hn e.1

theorem Vals.setSmall (h : Vals d m) {t : ℕ} (ht : t < 256) (hf : t ≠ tagFwd) (hn : t ≠ tagNode)
    (k : ℕ) {v : ℕ} (hv : v ≤ m) : Vals (d.set (tagKey t k) v) m :=
  h.set ht (fun e ↦ absurd e hf) (fun e ↦ absurd e.1 hn) fun _ _ ↦ hv

theorem Vals.setNode (h : Vals d m) (j : ℕ) {out inp parent len : ℕ}
    (ho : out < 2 ^ (64 * 25)) (hi : inp < 2 ^ (64 * 25)) (hp : parent ≤ m) (hl : len ≤ m) :
    Vals (writeNode d j out inp parent len) m := by
  have key (f : ℕ) : nodeKey j f = tagKey tagNode (4 * j + f) := rfl
  unfold LeanVM.Extraction.AgreementSet.Direct.writeNode
  rw [key 0, key 1, key 2, key 3]
  have nf : tagNode ≠ tagFwd := by decide
  exact (((h.set (by decide) (absurd · nf) (fun _ ↦ ho) fun _ e ↦ absurd ⟨rfl, by omega⟩ e).set
    (by decide) (absurd · nf) (fun _ ↦ hi) fun _ e ↦ absurd ⟨rfl, by omega⟩ e).set (by decide)
    (absurd · nf) (fun e ↦ absurd e.2 (by omega)) fun _ _ ↦ hp).set (by decide) (absurd · nf)
    (fun e ↦ absurd e.2 (by omega)) fun _ _ ↦ hl

/-! ## The first forward answers -/

/-- `fwdStepD d q`: a forward query's input's key, the entry tested, the answer packed and
set. -/
theorem fwdStepD_price_le (hv : Vals d m) (q : PermutationQuery KeccakState × KeccakState) :
    fwdStepD.c0.price d q ≤ 22369 := by
  obtain ⟨q, y⟩ := q
  rw [fwdStepD.c0.price_eq]
  cases q with
  | inverse x => dsimp only; kit_omega [tr_atoms]
  | forward x =>
    dsimp only
    have := packLanes_state_le x
    have := packLanes_state_le y
    have := stateKey_le tagFwd (by decide) x
    have := op_eq_le (k := 26) (by omega) (lt_pow_of_le (hv.fwd (packState x)) (by omega))
      (b := 0) (by positivity)
    have := op_le_lin (o := .add) (k := 26) (a := packState y) (b := 1) (by omega)
      (lt_pow (packState_lt y) (by omega)) (by norm_num)
      (.inl ⟨rfl, lt_pow_of_le (packState_lt y) (by omega)⟩)
    split_ifs <;> kit_omega [tr_atoms]

theorem vals_fwdStepD (hv : Vals d m) (q : PermutationQuery KeccakState × KeccakState) :
    Vals (fwdStepD d q) m := by
  obtain ⟨q, y⟩ := q
  cases q with
  | inverse x => exact hv
  | forward x =>
    simp only [fwdStepD]
    split
    · exact hv.set (by decide) (fun _ ↦ packState_lt y) (fun e ↦ absurd e.1 (by decide))
        fun e ↦ absurd rfl e
    · exact hv

theorem vals_fwdIndexD : ∀ (qs : List (PermutationQuery KeccakState × KeccakState)) {d : Dict},
    Vals d m → Vals (fwdIndexD qs d) m
  | [], _, h => h
  | q :: qs, _, h => vals_fwdIndexD qs (vals_fwdStepD h q)

/-- **The first forward answers' price**: `22537` a query. -/
theorem fwdIndexD_price_le : ∀ (qs : List (PermutationQuery KeccakState × KeccakState))
    {d : Dict}, Vals d m → fwdIndexDC.price qs d ≤ 22537 * qs.length + 54
  | [], d, _ => by
    rw [fwdIndexDC.price_eq]
    dsimp only
    kit_omega [tr_atoms]
  | q :: qs, d, h => by
    have ih := fwdIndexD_price_le qs (vals_fwdStepD h q)
    have := fwdStepD_price_le h q
    rw [fwdIndexDC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    kit_omega [tr_atoms]

/-! ## The replay -/

/-- `markEdge d x y`: two packed states' keys set. -/
theorem markEdge_price_le (d : Dict) (x y : KeccakState) : markEdge.c0.price d x y ≤ 14995 := by
  have := packLanes_state_le x
  have := packLanes_state_le y
  have := stateKey_le tagIn (by decide) x
  have := stateKey_le tagOut (by decide) y
  rw [markEdge.c0.price_eq]
  kit_omega [tr_atoms]

/-- `writeNode d j …`: four entries set. -/
theorem writeNode_price_le (d : Dict) {j : ℕ} (hj : j < 2 ^ 188) (out inp parent len : ℕ) :
    writeNode.c0.price d j out inp parent len ≤ 1145 := by
  have k0 := nodeKey_price_le hj (f := 0) (by omega)
  have k1 := nodeKey_price_le hj (f := 1) (by omega)
  have k2 := nodeKey_price_le hj (f := 2) (by omega)
  have k3 := nodeKey_price_le hj (f := 3) (by omega)
  have s0 := dictSet_node_le hj (f := 0) (by omega)
  have s1 := dictSet_node_le hj (f := 1) (by omega)
  have s2 := dictSet_node_le hj (f := 2) (by omega)
  have s3 := dictSet_node_le hj (f := 3) (by omega)
  rw [writeNode.c0.price_eq]
  kit_omega [tr_atoms]

/-- `extendD d n x y p`: path `n` written, the newest of `y`'s capacity. -/
theorem extendD_price_le (hv : Vals d m) (hm : m < 2 ^ 188) {n : ℕ} (hn : n < 2 ^ 188)
    (x y : KeccakState) {p : ℕ} (hp : p < 2 ^ 188) : extendD.c0.price d n x y p ≤ 23528 := by
  have := packLanes_state_le x
  have := packLanes_state_le y
  have := nodeKey_price_le hp (f := 3) (by omega)
  have := dictGet_node_le hp (f := 3) (by omega)
  have := hv.node p (f := 3) (by omega) (by omega)
  have := op_le_lin (o := .add) (k := 3) (a := d.get (nodeKey p 3)) (b := rate) (by omega)
    (by omega) (by norm_num [rate]) (.inl ⟨rfl, by simp only [rate]; omega⟩)
  have := writeNode_price_le d hn (packState y) (packState x) p (d.get (nodeKey p 3) + rate)
  have := capKey_price_le y
  have := capTag_le y
  have := op_le_lin (o := .add) (k := 3) (a := n) (b := 1) (by omega) (by omega) (by norm_num)
    (.inl ⟨rfl, by omega⟩)
  rw [extendD.c0.price_eq]
  kit_omega [tr_atoms]

theorem vals_markEdge (hv : Vals d m) (hm : 1 ≤ m) (x y : KeccakState) :
    Vals (markEdge d x y) m :=
  (hv.setSmall (by decide) (by decide) (by decide) _ hm).setSmall (by decide) (by decide)
    (by decide) _ hm

theorem vals_extendD (hv : Vals d m) {n p : ℕ} (hp : p ≤ m) (hn : n + 1 ≤ m + rate)
    (x y : KeccakState) : Vals (extendD d n x y p) (m + rate) := by
  have hv' := hv.mono (m' := m + rate) (by omega)
  exact (hv'.setNode n (packState_lt y) (packState_lt x) (by omega)
    (by have := hv.node p (f := 3) (by omega) (by omega); omega)).setSmall (by decide)
    (by decide) (by decide) _ hn

/-- `replayStepD d n q`: the query's edge looked up, marked, and a forward one's path written
(its dearest branch). -/
theorem replayStepD_price_le (hv : Vals d m) (h1 : 1 ≤ m) (hm : m < 2 ^ 188) {n : ℕ}
    (hn : n < 2 ^ 188)
    (q : PermutationQuery KeccakState × KeccakState) : replayStepD.c0.price d n q ≤ 54082 := by
  obtain ⟨q, z⟩ := q
  have := packLanes_state_le z
  rw [replayStepD.c0.price_eq]
  cases q with
  | inverse y =>
    dsimp only
    have := packLanes_state_le y
    have := stateKey_le tagOut (by decide) y
    have := hv.tag (t := tagOut) (by decide) (by decide) (by decide) (packState y)
    have := op_eq_le (k := 3) (a := d.get (tagKey tagOut (packState y))) (b := 0) (by omega)
      (by omega) (by positivity)
    have := markEdge_price_le d z y
    split_ifs <;> kit_omega [tr_atoms]
  | forward x =>
    dsimp only
    have := packLanes_state_le x
    have := stateKey_le tagIn (by decide) x
    have := capKey_price_le x
    have := capTag_le x
    have hc := hv.tag (t := tagCap) (by decide) (by decide) (by decide) (capKey x)
    have := hv.tag (t := tagIn) (by decide) (by decide) (by decide) (packState x)
    have := op_eq_le (k := 3) (a := d.get (tagKey tagIn (packState x))) (b := 0) (by omega)
      (by omega) (by positivity)
    have := op_eq_le (k := 3) (a := d.get (tagKey tagCap (capKey x))) (b := 0) (by omega)
      (by omega) (by positivity)
    have := op_le_lin (o := .truncatedSubtract) (k := 3) (a := d.get (tagKey tagCap (capKey x)))
      (b := 1) (by omega) (by omega) (by norm_num) (by simp)
    have := op_le_lin (o := .add) (k := 3) (a := n) (b := 1) (by omega) (by omega) (by norm_num)
      (.inl ⟨rfl, by omega⟩)
    have := markEdge_price_le d x z
    have := extendD_price_le (vals_markEdge hv (by omega) x z) hm hn x z
      (p := d.get (tagKey tagCap (capKey x)) - 1) (by omega)
    split_ifs <;> kit_omega [tr_atoms]

theorem vals_replayStepD (hv : Vals d m) {n : ℕ} (hnm : n + 1 ≤ m)
    (q : PermutationQuery KeccakState × KeccakState) :
    Vals (replayStepD d n q).1 (m + rate) ∧ (replayStepD d n q).2 ≤ n + 1 := by
  have hr : rate = 136 := rfl
  have hv' := hv.mono (m' := m + rate) (by omega)
  obtain ⟨q, z⟩ := q
  cases q with
  | inverse y =>
    simp only [replayStepD]
    split
    · exact ⟨vals_markEdge hv' (by omega) z y, by omega⟩
    · exact ⟨hv', by omega⟩
  | forward x =>
    simp only [replayStepD]
    split
    · split
      · exact ⟨vals_markEdge hv' (by omega) x z, by omega⟩
      · have hc := hv.tag (t := tagCap) (by decide) (by decide) (by decide) (capKey x)
        refine ⟨?_, by omega⟩
        have := vals_extendD (vals_markEdge hv (by omega) x z) (n := n)
          (p := d.get (tagKey tagCap (capKey x)) - 1) (by omega) (by omega) x z
        exact this
    · exact ⟨hv', by omega⟩

/-- **The replay's price**: `54327` a query. -/
theorem replayD_price_le : ∀ (T : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    {m n : ℕ}, Vals d m → n + 1 ≤ m → m + rate * T.length < 2 ^ 188 →
      replayD.c0.price T d n ≤ 54327 * T.length + 91
  | [], d, m, n, _, _, _ => by
    rw [replayD.c0.price_eq]
    dsimp only
    kit_omega [tr_atoms]
  | q :: T, d, m, n, h, hn, hb => by
    have hr : rate = 136 := rfl
    simp only [List.length_cons, hr] at hb
    obtain ⟨h1, h2⟩ := vals_replayStepD h hn q
    have := replayStepD_price_le h (by omega) (by omega) (n := n) (by omega) q
    rw [replayD.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    revert h1 h2
    rcases replayStepD d n q with ⟨d', n'⟩
    intro h1 h2
    have ih := replayD_price_le T h1 (n := n') (by simp only [hr] at h2 ⊢; omega)
      (by simp only [hr]; omega)
    dsimp only at ih ⊢
    kit_omega [tr_atoms]

theorem vals_replayD : ∀ (T : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    {m n : ℕ}, Vals d m → n + 1 ≤ m →
      Vals (replayD T d n).1 (m + rate * T.length) ∧ (replayD T d n).2 + 1 ≤ m + rate * T.length
  | [], _, _, _, h, hn => ⟨by simpa [replayD] using h, by simpa [replayD] using hn⟩
  | q :: T, d, m, n, h, hn => by
    have hr : rate = 136 := rfl
    obtain ⟨h1, h2⟩ := vals_replayStepD h hn q
    obtain ⟨h3, h4⟩ := vals_replayD T h1 (n := (replayStepD d n q).2)
      (by simp only [hr] at *; omega)
    rw [replayD_cons]
    refine ⟨h3.mono (by simp only [List.length_cons, hr]; omega), ?_⟩
    simp only [List.length_cons, hr] at h4 ⊢
    omega

/-- `replayInitD d`: the root's capacity marked. -/
theorem replayInitD_price_le (d : Dict) : replayInitD.c0.price d ≤ 8425 := by
  have := capKey_price_le Node.root.out
  have := capTag_le Node.root.out
  rw [replayInitD.c0.price_eq, Node.root.c0.price_eq]
  kit_omega [tr_atoms]

theorem vals_replayInitD (hv : Vals d m) (hm : 1 ≤ m) : Vals (replayInitD d).1 m :=
  hv.setSmall (by decide) (by decide) (by decide) _ hm

/-! ## The preimage index -/

/-- `evalAtD d L i`: the path's parent and length, its block unpadded off the packed states, the
digest's four lanes (the dearest branch). -/
theorem evalAtD_price_le (hv : Vals d m) (hm : m < 2 ^ 188) {L i : ℕ} (hL : L < 2 ^ 64)
    (hi : i < 2 ^ 188) : evalAtD.c0.price d L i ≤ 12959 := by
  have hr : rate = 136 := rfl
  have hp := hv.node i (f := 2) (by omega) (by omega)
  have hl := hv.node i (f := 3) (by omega) (by omega)
  have := nodeKey_price_le hi (f := 2) (by omega)
  have := nodeKey_price_le hi (f := 3) (by omega)
  have := nodeKey_price_le hi (f := 1) (by omega)
  have := nodeKey_price_le hi (f := 0) (by omega)
  have := nodeKey_price_le (j := d.get (nodeKey i 2)) (f := 0) (by omega) (by omega)
  have := dictGet_node_le hi (f := 2) (by omega)
  have := dictGet_node_le hi (f := 3) (by omega)
  have := dictGet_node_le hi (f := 1) (by omega)
  have := dictGet_node_le hi (f := 0) (by omega)
  have := dictGet_node_le (j := d.get (nodeKey i 2)) (f := 0) (by omega) (by omega)
  have := op_lt_le (k := 3) (a := d.get (nodeKey i 2)) (b := i) (by omega) (.inl (by omega))
  have := op_le_lin (o := .add) (k := 3) (a := L) (b := rate) (by omega) (by omega)
    (by simp only [hr]; omega) (.inl ⟨rfl, by omega⟩)
  have := op_lt_le (k := 3) (a := L + rate) (b := d.get (nodeKey i 3)) (by omega) (.inr (by omega))
  have hs := hv.nodeState (d.get (nodeKey i 2)) (f := 0) (by omega)
  have hx := hv.nodeState i (f := 1) (by omega)
  have ho := hv.nodeState i (f := 0) (by omega)
  have := unpadLenP_price_le hs hx
  have := laneOf_price_le ho (i := 0) (by omega)
  have := laneOf_price_le ho (i := 1) (by omega)
  have := laneOf_price_le ho (i := 2) (by omega)
  have := laneOf_price_le ho (i := 3) (by omega)
  rw [evalAtD.c0.price_eq]
  split_ifs
  · cases hu : unpadLenP (d.get (nodeKey (d.get (nodeKey i 2)) 0)) (d.get (nodeKey i 1)) with
    | none => dsimp only; kit_omega [tr_atoms]
    | some r =>
      have hr' := unpadLenP_lt hu
      have := op_le_lin (o := .truncatedSubtract) (k := 3) (a := d.get (nodeKey i 3)) (b := rate)
        (by omega) (by omega) (by simp only [hr]; omega) (by simp)
      have := op_le_lin (o := .add) (k := 3) (a := d.get (nodeKey i 3) - rate) (b := r)
        (by omega) (by omega) (by omega) (.inl ⟨rfl, by omega⟩)
      have := op_lt_le (k := 3) (a := L) (b := d.get (nodeKey i 3) - rate + r) (by omega)
        (.inl (by omega))
      dsimp only
      split_ifs <;> kit_omega [tr_atoms]
  all_goals kit_omega [tr_atoms]

/-- What `evalAtD` finds: a length at most `L`, of a path's at most `rate` bytes less. -/
theorem evalAtD_some {L i len : ℕ} {dg : Digest256} (h : evalAtD d L i = some (len, dg)) :
    len ≤ L ∧ d.get (nodeKey i 3) ≤ len + rate := by
  unfold evalAtD at h
  dsimp only at h
  split_ifs at h
  split at h
  · split_ifs at h
    cases h
    omega
  · cases h

/-- `preStepD L i d`: path `i`'s evaluation, its key, the code set. -/
theorem preStepD_price_le (hv : Vals d m) (hm : m < 2 ^ 188) {L i : ℕ} (hL : L < 2 ^ 64)
    (hi : i < 2 ^ 188) : preStepD.c0.price L i d ≤ 14863 := by
  have := evalAtD_price_le hv hm hL hi
  rw [preStepD.c0.price_eq]
  cases he : evalAtD d L i with
  | none => dsimp only; kit_omega [tr_atoms]
  | some e =>
    obtain ⟨len, dg⟩ := e
    obtain ⟨hlL, -⟩ := evalAtD_some he
    have hK : limbs len = 1 := Cost.Ram.Lang.limbs_of_lt (by omega)
    have hdk := digestKey_lt dg len
    rw [hK] at hdk
    have := digestKey_price_le dg len
    have := tagKey_price_le (K := 5) (t := tagPre) (by omega) (by decide) hdk
    have := dictGet_tag_le (K := 5) (t := tagPre) (by decide) hdk
    have := dictSet_tag_le (K := 5) (t := tagPre) (by decide) hdk
    have := hv.tag (t := tagPre) (by decide) (by decide) (by decide) (digestKey dg len)
    have := op_eq_le (k := 3) (a := d.get (tagKey tagPre (digestKey dg len))) (b := 0) (by omega)
      (by omega) (by positivity)
    have := op_le_lin (o := .add) (k := 3) (a := i) (b := 2) (by omega) (by omega) (by norm_num)
      (.inl ⟨rfl, by omega⟩)
    dsimp only
    split_ifs <;> kit_omega [tr_atoms]

theorem vals_preStepD (hv : Vals d m) {L i : ℕ} (hi : i + 2 ≤ m) : Vals (preStepD L i d) m := by
  unfold preStepD
  split
  · exact hv.setSmall (by decide) (by decide) (by decide) _ (by split_ifs <;> omega)
  · exact hv

/-- **The index's price**: `15088` a path. -/
theorem preIndexD_price_le {L : ℕ} (hL : L < 2 ^ 64) (hm : m < 2 ^ 188) :
    ∀ n {d : Dict}, Vals d m → n + 1 ≤ m → preIndexD.c0.price L n d ≤ 15088 * n + 78
  | 0, d, _, _ => by
    have := op_le_word (o := .equal) (a := 0) (b := 0) (by norm_num) (by norm_num)
    rw [preIndexD.c0.price_eq]
    simp only [Nat.rec_zero]
    kit_omega [tr_atoms]
  | n + 1, d, h, hn => by
    have ih := preIndexD_price_le hL hm n (vals_preStepD (L := L) h (i := n) (by omega))
      (by omega)
    have := preStepD_price_le h hm hL (i := n) (by omega)
    have := op_eq_le (k := 3) (a := n + 1) (b := 0) (by omega) (by omega) (by positivity)
    have := op_le_lin (o := .truncatedSubtract) (k := 3) (a := n + 1) (b := 1) (by omega)
      (by omega) (by norm_num) (by simp)
    rw [preIndexD.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    kit_omega [tr_atoms]

theorem vals_preIndexD {L : ℕ} : ∀ n {d : Dict}, Vals d m → n + 1 ≤ m →
    Vals (preIndexD L n d) m
  | 0, _, h, _ => h
  | n + 1, _, h, hn => vals_preIndexD n (vals_preStepD h (by omega)) (by omega)

/-- **The transcript's index**: the replay from the root, then the index of its at most `N + 1`
paths, `69415` a query. -/
theorem transcriptIndexD_price_le {T : List (PermutationQuery KeccakState × KeccakState)}
    {L : ℕ} (hv : Vals d m) (h2 : 2 ≤ m) (hL : L < 2 ^ 64) (hb : m + rate * T.length < 2 ^ 188) :
    transcriptIndexDC.price T L d ≤ 69415 * T.length + 23960 := by
  have hr : rate = 136 := rfl
  have hv1 := vals_replayInitD hv (by omega)
  have := replayInitD_price_le d
  have hR := replayD_price_le T hv1 (n := 1) (by omega) hb
  obtain ⟨hv2, hn2⟩ := vals_replayD T hv1 (n := 1) (by omega)
  have hP := replayD_paths_le T (replayInitD d).1 1
  rw [transcriptIndexDC.price_eq, show replayInitD d = ((replayInitD d).1, 1) from rfl]
  dsimp only
  revert hR hv2 hn2 hP
  rcases replayD T (replayInitD d).1 1 with ⟨d2, n2⟩
  intro hR hv2 hn2 hP
  dsimp only at hv2 hn2 hP ⊢
  have := preIndexD_price_le (m := m + rate * T.length) hL hb n2 hv2 hn2
  kit_omega [tr_atoms]

theorem transcriptIndexD_vals {T : List (PermutationQuery KeccakState × KeccakState)} {L : ℕ}
    (hv : Vals d m) (h2 : 2 ≤ m) :
    Vals (transcriptIndexD T L d) (m + rate * T.length) := by
  have hv1 := vals_replayInitD hv (by omega)
  obtain ⟨hv2, hn2⟩ := vals_replayD T hv1 (n := 1) (by omega)
  rw [transcriptIndexD_eq]
  exact vals_preIndexD _ hv2 hn2

/-! ## The preimage lookup -/

/-- The paths below `n` extend their parents by a block. -/
def PathsOK (d : Dict) (n : ℕ) : Prop :=
  ∀ j < n, d.get (nodeKey j 2) < j →
    d.get (nodeKey j 3) = d.get (nodeKey (d.get (nodeKey j 2)) 3) + rate

/-- The preimage table names, at a digest and a length `len`, a path below `n` of at most
`len + rate` bytes, `len ≤ L`. -/
def PreOK (d : Dict) (n L : ℕ) : Prop :=
  ∀ (dg : Digest256) (len : ℕ), 2 ≤ d.get (tagKey tagPre (digestKey dg len)) → len ≤ L ∧
    d.get (tagKey tagPre (digestKey dg len)) - 2 < n ∧
      d.get (nodeKey (d.get (tagKey tagPre (digestKey dg len)) - 2) 3) ≤ len + rate

theorem pathsOK_of_wf {n : ℕ} (hw : WF d n) : PathsOK d n := fun j hj hp ↦ by
  have h1 := hw.len j hj
  have h2 := hw.len _ (show (nodeD d j).parent < n by exact lt_trans hp hj)
  change (nodeD d j).len = (nodeD d (nodeD d j).parent).len + rate
  rw [h1, h2, pathBytesD_of_lt hp, List.length_append, length_blockBytes]

theorem get_preStepD_node (L i : ℕ) (d : Dict) (j f : ℕ) :
    (preStepD L i d).get (nodeKey j f) = d.get (nodeKey j f) := by
  unfold preStepD
  split
  · exact get_set_ne_tag _ (by decide) (by decide) (by decide) _ _ _
  · rfl

theorem preOK_preStepD {n L i : ℕ} (h : PreOK d n L) (hi : i < n) : PreOK (preStepD L i d) n L := by
  unfold preStepD
  split
  · rename_i len dg he
    have ⟨hlL, hl⟩ := evalAtD_some he
    intro dg' len' hk
    have hn : ∀ j f, (d.set (tagKey tagPre (digestKey dg len)) (if d.get (tagKey tagPre
        (digestKey dg len)) = 0 then i + 2 else 1)).get (nodeKey j f) = d.get (nodeKey j f) :=
      fun _ _ ↦ get_set_ne_tag _ (by decide) (by decide) (by decide) _ _ _
    simp only [hn]
    rw [get_set_tagKey d (by decide) (by decide)] at hk ⊢
    by_cases hkk : digestKey dg' len' = digestKey dg len
    · obtain ⟨rfl, rfl⟩ := digestKey_inj.mp hkk
      simp only [and_self, ↓reduceIte] at hk ⊢
      split_ifs at hk ⊢
      · exact ⟨hlL, by omega, by simpa using hl⟩
      · omega
    · simp only [hkk, and_false, ↓reduceIte] at hk ⊢
      exact h dg' len' hk
  · exact h

theorem preOK_preIndexD {n L : ℕ} : ∀ k ≤ n, ∀ {d : Dict}, PreOK d n L →
    PreOK (preIndexD L k d) n L
  | 0, _, _, h => h
  | k + 1, hk, _, h => preOK_preIndexD k (by omega) (preOK_preStepD h (by omega))

theorem get_preIndexD_node (L : ℕ) : ∀ (k : ℕ) (d : Dict) (j f : ℕ),
    (preIndexD L k d).get (nodeKey j f) = d.get (nodeKey j f)
  | 0, _, _, _ => rfl
  | k + 1, d, j, f => (get_preIndexD_node L k _ j f).trans (get_preStepD_node L k d j f)

theorem wf_replayD : ∀ (T : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    {n : ℕ}, WF d n → WF (replayD T d n).1 (replayD T d n).2
  | [], _, _, h => h
  | q :: T, _, _, h => by
    rw [replayD_cons]
    exact wf_replayD T (h.step q)

/-- The paths' count after the replay of `T`. -/
abbrev pathCount (T : List (PermutationQuery KeccakState × KeccakState)) (d : Dict) : ℕ :=
  (replayD T (replayInitD d).1 (replayInitD d).2).2

/-- **After `transcriptIndexD` from fresh tables, the paths extend their parents by a block.** -/
theorem pathsOK_transcriptIndexD (T : List (PermutationQuery KeccakState × KeccakState))
    (L : ℕ) (hf : ∀ t ∈ replayTags, Fresh d t) :
    PathsOK (transcriptIndexD T L d) (pathCount T d) := by
  have hw := pathsOK_of_wf (wf_replayD T (WF.init hf))
  rw [transcriptIndexD_eq]
  intro j hj hp
  simp only [get_preIndexD_node] at hp ⊢
  exact hw j hj hp

/-- **After `transcriptIndexD` from a fresh preimage table, it names at a length `len ≤ L` paths
of at most `len + rate` bytes.** -/
theorem preOK_transcriptIndexD (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (hf : Fresh d tagPre) : PreOK (transcriptIndexD T L d) (pathCount T d) L := by
  rw [transcriptIndexD_eq]
  refine preOK_preIndexD _ le_rfl fun dg len hk ↦ ?_
  have hi : (replayInitD d).1.get (tagKey tagPre (digestKey dg len)) = 0 := by
    rw [replayInitD, get_set_ne_tag _ (by decide) (by decide) (by decide), hf]
  rw [keeps_replayD T _ _ tagPre (by decide) (by decide), hi] at hk
  omega

/-- `pathBytesD d i acc`: per ancestor its entries read and its block prepended, at most
`len / rate` of them for a path of `len` bytes. -/
theorem pathBytesD_price_le {n : ℕ} (hv : Vals d m) (hm : m < 2 ^ 188) (hn : n < 2 ^ 188)
    (hP : PathsOK d n) : ∀ i < n, ∀ acc : Bytes,
      pathBytesD.c0.price d i acc ≤ 283103 * (d.get (nodeKey i 3) / rate) + 354 := by
  have hr : rate = 136 := rfl
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi acc
    have hp := hv.node i (f := 2) (by omega) (by omega)
    have := nodeKey_price_le (j := i) (f := 2) (by omega) (by omega)
    have := dictGet_node_le (j := i) (f := 2) (by omega) (by omega)
    have := op_lt_le (k := 3) (a := d.get (nodeKey i 2)) (b := i) (by omega) (.inl (by omega))
    rw [pathBytesD.c0.price_eq]
    by_cases hpi : d.get (nodeKey i 2) < i
    · have hl := hP i hi hpi
      have ih' := ih _ hpi (by omega) (blockBytesP (d.get (nodeKey (d.get (nodeKey i 2)) 0))
        (d.get (nodeKey i 1)) ++ acc)
      have := nodeKey_price_le (j := d.get (nodeKey i 2)) (f := 0) (by omega) (by omega)
      have := dictGet_node_le (j := d.get (nodeKey i 2)) (f := 0) (by omega) (by omega)
      have := nodeKey_price_le (j := i) (f := 1) (by omega) (by omega)
      have := dictGet_node_le (j := i) (f := 1) (by omega) (by omega)
      have := blockBytesP_price_le (hv.nodeState (d.get (nodeKey i 2)) (f := 0) (by omega))
        (hv.nodeState i (f := 1) (by omega))
      have := append_le acc (blockBytesP (d.get (nodeKey (d.get (nodeKey i 2)) 0))
        (d.get (nodeKey i 1)))
      rw [length_blockBytesP, loop_eq] at this
      simp only [hpi, ↓reduceIte]
      rw [hr] at hl ih' ⊢
      kit_omega [tr_atoms]
    · simp only [hpi, ↓reduceIte]
      kit_omega [tr_atoms]

/-- A lookup's key: the digest's key, tagged, read; a few limb operations a limb of `len`. -/
theorem preKey_le (dg : Digest256) (len : ℕ) :
    digestKey.c0.price dg len + tagKey.c0.price tagPre (digestKey dg len) +
      dictGet (tagKey tagPre (digestKey dg len)) ≤ 1458 + 11 * limbs len := by
  have hdk := digestKey_lt dg len
  have := digestKey_price_le dg len
  have := tagKey_price_le (K := limbs len + 4) (t := tagPre) (by omega) (by decide) hdk
  have := dictGet_tag_le (K := limbs len + 4) (t := tagPre) (by decide) hdk
  omega

/-- `preimageInM` in closed form: `301610` a block of the walk, `439` a byte of the message. -/
theorem preimageInM_eq (len : ℕ) :
    preimageInM len = 301610 * (len / 136 + 1) + 439 * len + 6020 := by
  have hS : entryM + letIn + num + case + 2 * entryM + call 2 + blockBytesPM + nth 136 + call 3 +
      body = 301610 := rfl
  have hB : call 3 + entryM + letIn + num + case + body = 624 := rfl
  have hC : call 3 + gDigestKey + gTagKey + dget + letIn + 2 * num + case + call 3 = 4658 := rfl
  have hE : ctor 1 + body = 50 := rfl
  rw [preimageInM, pathBytesM_eq, hS, hB, hC, nth_eq, show Ext.step = 439 from rfl]
  kit_omega [tr_atoms]

/-- **A preimage lookup's price** where the paths extend their parents by a block and the table
names, at a length `len ≤ L`, paths of at most `len + rate` bytes: the walk up the path, at most
`len / rate + 1` blocks, and the message's `len` bytes. -/
theorem preimageInD_price_le {n L : ℕ} (hv : Vals d m) (hm : m < 2 ^ 188) (hn : n < 2 ^ 188)
    (hP : PathsOK d n) (hQ : PreOK d n L) (hL : L < 2 ^ 64) (dg : Digest256) (len : ℕ) :
    preimageInDC.price d dg len ≤ preimageInM len := by
  have hr : rate = 136 := rfl
  have hk := preKey_le dg len
  have hK := limbs_le_succ len
  have hc := hv.tag (t := tagPre) (by decide) (by decide) (by decide) (digestKey dg len)
  have := op_lt_le (k := 3) (a := d.get (tagKey tagPre (digestKey dg len))) (b := 2) (by omega)
    (.inr (by norm_num))
  have hM := preimageInM_eq len
  rw [preimageInDC.price_eq, hM]
  split_ifs with h2
  · kit_omega [tr_atoms]
  · obtain ⟨hlL, hi, hl⟩ := hQ dg len (by omega)
    have hK1 : limbs len = 1 := Cost.Ram.Lang.limbs_of_lt (by omega)
    have := op_le_lin (o := .truncatedSubtract) (k := 3)
      (a := d.get (tagKey tagPre (digestKey dg len))) (b := 2) (by omega) (by omega) (by norm_num)
      (by simp)
    have hw := pathBytesD_price_le hv hm hn hP _ hi []
    have := take_le len (pathBytesD d (d.get (tagKey tagPre (digestKey dg len)) - 2) [])
      (by omega)
    rw [loop_eq] at this
    rw [hr] at hl hw
    kit_omega [tr_atoms]

end

end LeanVM.Ram.Price.Ext.Tr
