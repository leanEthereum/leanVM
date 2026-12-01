module

public import LeanVM.Ram.Price.Extractor.LinkGraph
public import LeanVM.Ram.Extractor.CompiledWords
import Common.ByteArray
import EthLib.Cryptography.Proofs.Sponge.MapGraphReplay
import EthLib.Cryptography.Proofs.Hash.Keccak.Unpad
import EthLib.Cryptography.Proofs.Hash.Keccak.Basic

open EthLib.Cryptography.Hash.Keccak (State)

/-!
# Compiled prices: the preimage of a digest on the transcript's store

`graphPreimageC` (EthLib's `preimage256` on the store, its bytes listed) priced from the code, for
a message of fewer than `2^50` bytes and a transcript of at most `2^128` entries.

The result is `graphPreimageC_price_le`: at most `preimageM len`, that is `260000` a block of the
message (`len / 136 + 1`) and `445000`. The blocks of the path found are those of the message:
`length_of_resolve`, from the key of the node, which is its digest and the length it unpads to.

The pieces, each linear in the path or the bytes it reads:

* the walk of a path in the store (`pathFrom_le`) and the lookup (`resolve_price_le`);
* the bytes of the blocks (`spongeBlocksBytes_le`) and their unpadding (`unpad_le`).
-/

namespace LeanVM.Ram.Price.Ext.Gr

set_option exponentiation.threshold 2048

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Ram
open LeanVM.Ram.SpongeStore LeanVM.Ram.Extractor
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-! ## Lists -/

/-- `l.takeWhile p`, each test within `c` and a closure: a round per element kept, one more. -/
theorem takeWhile_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pp x ≤ c) →
      List.takeWhile.c0.price p pp l ≤ loop ((l.takeWhile p).length + 1) c
  | [], _ => by rw [List.takeWhile.c0.price_eq]; simp only [loop]; tag_omega
  | x :: l, h => by
    have ih := takeWhile_le p pp l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.takeWhile.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    cases hp : p x
    · simp only [List.takeWhile_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_nil, loop]
      tag_omega
    · simp only [List.takeWhile_cons, hp, ↓reduceIte, List.length_cons, loop_succ] at ih ⊢
      tag_omega

/-- `a == b`: `230` a pair compared. -/
theorem beq_le : ∀ (a b : List UInt8), List.beq.c0.price a b ≤ 230 * b.length + 140
  | [], b => by
    rw [List.beq.c0.price_eq]; cases b <;> simp only [] <;> tag_omega
  | x :: a, [] => by
    rw [List.beq.c0.price_eq]; simp only []; tag_omega
  | x :: a, y :: b => by
    have ih := beq_le a b
    rw [List.beq.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    split_ifs <;> tag_omega

/-- `l.reverseAux acc`: `160` a cell. -/
theorem reverseAux_closed {α : Type} : ∀ (l acc : List α),
    List.reverseAux.c0.price l acc ≤ 160 * l.length + 54
  | [], _ => by rw [List.reverseAux.c0.price_eq]; simp only []; tag_omega
  | x :: l, acc => by
    have ih := reverseAux_closed l (x :: acc)
    rw [List.reverseAux.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    tag_omega

/-- `l.flatten`: `160` an element, `210` a list. -/
theorem flatten_closed {α : Type} : ∀ l : List (List α),
    List.flatten.c0.price l ≤ 160 * l.flatten.length + 210 * l.length + 54
  | [] => by rw [List.flatten.c0.price_eq]; simp only []; tag_omega
  | x :: l => by
    have ih := flatten_closed l
    have := Closed.append_le x l.flatten
    rw [List.flatten.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, List.flatten_cons,
      List.length_append] at ih this ⊢
    tag_omega

/-! ## Unpadding -/

open EthLib.Cryptography.Hash.Keccak in
/-- `trailingPaddingSize`: the reversal, the scan of zeros, their count.

The padding is at most a block: the scan stops within it. -/
theorem trailingPaddingSize_le (padded : ByteArray)
    (hZ : trailingPaddingSize padded ≤ 136) :
    trailingPaddingSize.c0.price padded ≤ 200 * padded.data.size + 130000 := by
  have hl : padded.toList.length = padded.data.size := ByteArray.length_toList padded
  have hr := reverseAux_closed padded.toList []
  rw [hl] at hr
  have e := gr_atoms
  rw [trailingPaddingSize.c0.price_eq]
  have hZ' := hZ
  unfold trailingPaddingSize at hZ'
  cases hc : padded.toList.reverse with
  | nil => simp only [arrToList, A]; tag_omega [gr_atoms]
  | cons head tail =>
    have ht : tail.length < padded.data.size := by
      have := congrArg List.length hc
      simp only [List.length_reverse, List.length_cons] at this
      omega
    by_cases h : head = 129
    · simp only [h, arrToList, A, dite_true]; tag_omega [gr_atoms]
    · have h1 := takeWhile_le (fun x : UInt8 ↦ decide (x = 0))
        (fun x ↦ trailingPaddingSize.c0.lam0.price x + capture 0) (c := 47) tail fun x _ ↦ by
        rw [trailingPaddingSize.c0.lam0.price_eq]; tag_omega [gr_atoms]
      have hlen : (List.takeWhile (fun x : UInt8 ↦ decide (x = 0)) tail).length ≤ 134 := by
        rw [hc] at hZ'
        split at hZ'
        · rename_i x heq
          simp only [List.cons.injEq] at heq
          exact absurd heq.1 h
        · rename_i rest heq
          simp only [List.cons.injEq] at heq
          obtain ⟨-, rfl⟩ := heq
          omega
        · rename_i heq
          simp at heq
      have h2 := length_le (List.takeWhile (fun x : UInt8 ↦ decide (x = 0)) tail)
        (by omega)
      have := op_le_word (o := .add)
        (a := (List.takeWhile (fun x : UInt8 ↦ decide (x = 0)) tail).length) (b := 2)
        (by omega) (by decide)
      simp only [h, dite_false, arrToList, A]
      rw [loop_eq] at h1 h2
      have := loop_mono (c := 0)
        (n := (List.takeWhile (fun x : UInt8 ↦ decide (x = 0)) tail).length) hlen le_rfl
      rw [loop_eq] at this
      tag_omega [gr_atoms]

open EthLib.Cryptography.Hash.Keccak in
/-- `paddingByte` at the rate `136`: a few operations on words. -/
theorem paddingByte_le {len i : ℕ} (hl : len < 2 ^ 60) (hi : i < 2 ^ 60) :
    paddingByte.c0.price 136 len i ≤ 400 := by
  rw [paddingByte.c0.price_eq]
  have h1 : len % 136 < 136 := Nat.mod_lt _ (by omega)
  bound_ops
  split_ifs <;> tag_omega [gr_atoms]

open EthLib.Cryptography.Hash.Keccak in
/-- `padding` at the rate `136`: a block of at most `136` bytes, two entries set. -/
theorem padding_le {len : ℕ} (hl : len < 2 ^ 60) :
    padding.c0.price 136 len ≤ 140000 := by
  have h1 : len % 136 < 136 := Nat.mod_lt _ (by omega)
  have hk : 136 - len % 136 ≤ 136 := by omega
  have p1 := paddingByte_le (len := len) (i := 0) hl (by norm_num)
  have p2 := paddingByte_le (len := len) (i := 136 - len % 136 - 1) hl (by omega)
  have s1 := set_le (paddingByte 136 len 0) (Array.replicate (136 - len % 136) (0 : UInt8)).toList
    0 (by norm_num)
  have s2 := set_le (paddingByte 136 len (136 - len % 136 - 1))
    ((Array.replicate (136 - len % 136) (0 : UInt8)).setIfInBounds 0 (paddingByte 136 len 0)).toList
    (136 - len % 136 - 1) (by omega)
  simp only [Array.length_toList, Array.size_replicate, Array.toList_setIfInBounds] at s1 s2
  rw [padding.c0.price_eq]
  simp only [Array.size_setIfInBounds, Array.size_replicate, Array.length_toList,
    List.length_set, Array.toList_setIfInBounds] at *
  bound_ops
  rw [loop_eq] at s1 s2
  simp only [Price.arrReplicate, arrToList, arrOfList, A] at *
  tag_omega [gr_atoms]

open EthLib.Cryptography.Hash.Keccak in
/-- `unpad` at the rate `136`: a few passes over the bytes, one padding. -/
theorem unpad_le (padded : ByteArray) (hS : padded.size < 2 ^ 60)
    (hZ : trailingPaddingSize padded ≤ 136) :
    unpad.c0.price 136 padded ≤ 1100 * padded.size + 400000 := by
  have hsz : padded.size = padded.data.size := rfl
  have t := trailingPaddingSize_le padded hZ
  have hts : trailingPaddingSize padded ≤ padded.size + 2 := by
    have := hZ
    unfold trailingPaddingSize
    have hl : padded.toList.length = padded.size := ByteArray.length_toList padded
    generalize hL : padded.toList.reverse = L
    have hlen : L.length = padded.size := by rw [← hL, List.length_reverse, hl]
    cases L with
    | nil => simp only []; omega
    | cons head tail =>
      simp only [List.length_cons] at hlen
      have h3 : (List.takeWhile (fun x : UInt8 ↦ decide (x = 0)) tail).length ≤ tail.length :=
        (List.takeWhile_prefix _).length_le
      split
      · omega
      · rename_i rest heq
        simp only [List.cons.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        omega
      · rename_i heq
        simp at heq
  have hx : (padded.extract 0 (padded.size - trailingPaddingSize padded)).size ≤ padded.size := by
    simp [ByteArray.size_extract]
  have hp := padding_le (len := (padded.extract 0 (padded.size - trailingPaddingSize padded)).size)
    (by omega)
  rw [unpad.c0.price_eq]
  have hd : (padded.extract 0 (padded.size - trailingPaddingSize padded)).data.size ≤ padded.size :=
    hx
  have hpd : (padding 136
      (padded.extract 0 (padded.size - trailingPaddingSize padded)).size).data.size ≤ 136 := by
    simp only [padding, Array.size_setIfInBounds, Array.size_replicate]; omega
  have hpp : (pad 136 (padded.extract 0 (padded.size - trailingPaddingSize padded))).data.size
      ≤ padded.size + 136 := by
    simp only [pad, ByteArray.data_append, Array.size_append]
    omega
  have tk := Closed.take_le (padded.size - trailingPaddingSize padded - 0)
    (List.drop 0 padded.data.toList) (by omega)
  have ap := Closed.append_le
    (padded.extract 0 (padded.size - trailingPaddingSize padded)).data.toList
    (padding 136 (padded.extract 0 (padded.size - trailingPaddingSize padded)).size).data.toList
  have dr := drop_le 0 padded.data.toList (by norm_num)
  have bq := beq_le
    (pad 136 (padded.extract 0 (padded.size - trailingPaddingSize padded))).data.toList
    padded.data.toList
  have hl1 : (List.take (padded.size - trailingPaddingSize padded - 0)
      (List.drop 0 padded.data.toList)).length ≤ padded.size := by
    simp only [List.length_take, List.length_drop, Array.length_toList]; omega
  simp only [Array.length_toList, List.length_append, Nat.sub_zero] at tk ap bq hl1 ⊢
  rw [loop_eq] at dr
  bound_ops
  link_norm
  split_ifs <;> tag_omega [gr_atoms]

/-! ## The bytes of the blocks -/

theorem flatten_map_length_eq {α β : Type} (f : α → List β) {k : ℕ} (h : ∀ x, (f x).length = k) :
    ∀ l : List α, (l.map f).flatten.length = k * l.length
  | [] => by simp
  | x :: l => by
    have := flatten_map_length_eq f h l
    have := h x
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [Nat.mul_succ]
    omega

open EthLib.Cryptography.Hash.Keccak in
/-- `bytesOfLane`: eight shifts. -/
theorem bytesOfLane_le (v : UInt64) : Internal.bytesOfLane.c0.price v ≤ 810 := by
  rw [Internal.bytesOfLane.c0.price_eq]
  tag_omega [gr_atoms]

open EthLib.Cryptography.Hash.Keccak in
/-- `blockLanes`: the lanes of a state, read. -/
theorem blockLanes_le (b : BitVec 256 × BitVec 832) : blockLanes.c0.price b ≤ 12000 := by
  have := ofSpongeState_price_le (b, 0)
  have := op_le_lin (o := .bitwiseAnd) (k := 8) (a := 0) (b := 2 ^ 512 - 1) (by norm_num)
    (by norm_num) (by norm_num) (by simp)
  have h2 : arrGet = 41 := rfl
  rw [blockLanes.c0.price_eq]
  simp only [Nat.reducePow, Nat.reduceSub] at this ⊢
  tag_omega [gr_atoms]

open EthLib.Cryptography.Hash.Keccak in
/-- The bytes of one block: its lanes, each cut in eight bytes. -/
theorem blockBytes_le (b : BitVec 256 × BitVec 832) :
    spongeBlocksBytes.c0.lam0.price b ≤ 65000 := by
  have hb := blockLanes_le b
  have h17 : (blockLanes b).length = 17 := rfl
  have hm := map_le Internal.bytesOfLane
    (fun v ↦ spongeBlocksBytes.c0.lam0.lam0.price v + capture 0) (c := 760) (blockLanes b)
    fun v _ ↦ by
      have := bytesOfLane_le v
      rw [spongeBlocksBytes.c0.lam0.lam0.price_eq]
      tag_omega [gr_atoms]
  have hf := flatten_closed (List.map Internal.bytesOfLane (blockLanes b))
  have h8 := flatten_map_length_eq Internal.bytesOfLane (k := 8) (fun v ↦ rfl) (blockLanes b)
  rw [List.length_map] at hf
  rw [spongeBlocksBytes.c0.lam0.price_eq]
  simp only [List.size_toArray, h17, h8] at hm hf ⊢
  simp only [loop_eq] at hm
  link_norm
  tag_omega [gr_atoms]

open EthLib.Cryptography.Hash.Keccak in
/-- `spongeBlocksBytes` of `n` blocks: a block's lanes cut, then their bytes joined. -/
theorem spongeBlocksBytes_le (β : List (BitVec 256 × BitVec 832)) :
    spongeBlocksBytes.c0.price β ≤ 95000 * β.length + 10000 := by
  have hm := map_le blockBytes (fun b ↦ spongeBlocksBytes.c0.lam0.price b + capture 0)
    (c := 65100) β fun b _ ↦ by
      have := blockBytes_le b
      tag_omega [gr_atoms]
  have hf := flatten_closed (List.map blockBytes β)
  have h136 := flatten_map_length_eq blockBytes (k := 136) length_blockBytes β
  have hfm : (β.flatMap blockBytes).length = 136 * β.length := by
    rw [List.flatMap_def, h136]
  rw [List.length_map] at hf
  rw [spongeBlocksBytes.c0.price_eq]
  simp only [h136, hfm] at hf ⊢
  simp only [loop_eq] at hm
  link_norm
  tag_omega [gr_atoms]

/-! ## The walk of a path -/

open EthLib.Base EthLib.Cryptography.Sponge
open EthLib.Cryptography.Sponge.MapGraph (Key Val NodeData Hits)

variable {d : Dict} {m : ℕ}

/-- The store's node `w`, read from its tables. -/
theorem get_node_eq {w : ℕ} (h3 : d.get (tagKey 3 w) ≠ 0) :
    DMap.get? d (Key.node w : GKey) = some ⟨unpackState (d.get (tagKey 3 w) - 1),
      d.get (tagKey 4 w), decParent (d.get (tagKey 5 w)) (d.get (tagKey 6 w))⟩ := by
  change dictGet? d (.node w) = _
  simp only [dictGet?, h3, ↓reduceIte]

theorem get_node_none {w : ℕ} (h3 : d.get (tagKey 3 w) = 0) :
    DMap.get? d (Key.node w : GKey) = none := by
  change dictGet? d (.node w) = _
  simp only [dictGet?, h3, ↓reduceIte]

/-- Walking a path only lengthens it. -/
theorem le_length_pathFrom : ∀ (fuel w : ℕ) (acc : List (BitVec 256 × BitVec 832)),
    acc.length ≤ (MapGraph.pathFrom d fuel w acc).length
  | 0, _, _ => by simp [MapGraph.pathFrom]
  | fuel + 1, w, acc => by
    unfold MapGraph.pathFrom
    split
    · next p B hg =>
      have := le_length_pathFrom fuel p (B :: acc)
      simp only [List.length_cons] at this
      omega
    · exact le_refl _

theorem pathFrom_le (h : Vals d m) (hm : m < 2 ^ 129) :
    ∀ (fuel w : ℕ) (acc : List (BitVec 256 × BitVec 832)), fuel < 2 ^ (64 * 26) →
      w < 2 ^ (64 * 26) →
      MapGraph.pathFrom.c0.price d fuel w acc ≤
        3000 * ((MapGraph.pathFrom d fuel w acc).length - acc.length + 1) + 3000
  | 0, w, acc, hf, hw => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [MapGraph.pathFrom.c0.price_eq]
    simp only [MapGraph.pathFrom, Nat.rec_zero]
    tag_omega
  | fuel + 1, w, acc, hf, hw => by
    rw [MapGraph.pathFrom.c0.price_eq]
    have t3 := tagKey_price_le (K := 26) (t := 3) (by omega) (by omega) hw
    have t4 := tagKey_price_le (K := 26) (t := 4) (by omega) (by omega) hw
    have t5 := tagKey_price_le (K := 26) (t := 5) (by omega) (by omega) hw
    have t6 := tagKey_price_le (K := 26) (t := 6) (by omega) (by omega) hw
    have g3 := dictGet_tag_le (K := 26) (t := 3) (by omega) hw
    have g4 := dictGet_tag_le (K := 26) (t := 4) (by omega) hw
    have g5 := dictGet_tag_le (K := 26) (t := 5) (by omega) hw
    have g6 := dictGet_tag_le (K := 26) (t := 6) (by omega) hw
    have v3 := h.lt hm (t := 3) (by omega) w
    have v5 := h.lt hm (t := 5) (by omega) w
    have v6 := h.lt hm (t := 6) (by omega) w
    have e := op_eq_le (k := 26) (a := d.get (tagKey 3 w)) (b := 0) (by omega) v3
      (by positivity)
    have sb := op_le_lin (o := .truncatedSubtract) (k := 26) (a := d.get (tagKey 3 w)) (b := 1)
      (by omega) v3 (by norm_num) (by simp)
    have u := unpackState_price_le (n := d.get (tagKey 3 w) - 1) (by omega)
    have dp := decParent_price_le v5 v6
    have ef := op_eq_le (k := 26) (a := fuel + 1) (b := 0) (by omega) hf (by positivity)
    have sf := op_le_lin (o := .truncatedSubtract) (k := 26) (a := fuel + 1) (b := 1)
      (by omega) hf (by norm_num) (by simp)
    have z := op_eq0_le_word (a := 0) (by decide)
    by_cases h3 : d.get (tagKey 3 w) = 0
    · rw [get_node_none h3]
      have : MapGraph.pathFrom d (fuel + 1) w acc = acc := by
        unfold MapGraph.pathFrom
        rw [get_node_none h3]
      rw [this]
      simp only [h3, ↓reduceIte, Nat.sub_self]
      tag_omega [gr_atoms]
    · rw [get_node_eq h3]
      simp only [h3, ↓reduceIte]
      have z5 := op_eq0_le_word (a := 0) (by decide)
      by_cases h5 : d.get (tagKey 5 w) = 0
      · have hpf : MapGraph.pathFrom d (fuel + 1) w acc = acc := by
          unfold MapGraph.pathFrom
          rw [get_node_eq h3]
          simp only [decParent, h5, ↓reduceIte]
        rw [hpf]
        simp only [decParent, h5, ↓reduceIte, Nat.sub_self]
        simp only [h5] at dp
        link_norm
        tag_omega [gr_atoms]
      · have hpf : MapGraph.pathFrom d (fuel + 1) w acc = MapGraph.pathFrom d fuel
            (d.get (tagKey 5 w) - 1) (unpackBlock (d.get (tagKey 6 w)) :: acc) := by
          rw [MapGraph.pathFrom, get_node_eq h3]
          simp only [decParent, h5, ↓reduceIte]
        have ih := pathFrom_le h hm fuel (d.get (tagKey 5 w) - 1)
          (unpackBlock (d.get (tagKey 6 w)) :: acc) (by omega) (by omega)
        have hl := le_length_pathFrom (d := d) fuel (d.get (tagKey 5 w) - 1)
          (unpackBlock (d.get (tagKey 6 w)) :: acc)
        rw [hpf]
        simp only [decParent, h5, ↓reduceIte, Nat.lt_succ_self] at ih hl ⊢
        simp only [List.length_cons] at ih hl
        link_norm
        tag_omega [gr_atoms]

/-- The index's entry at a key, read from its table. -/
theorem get_index_eq {k : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ}
    (hi : d.get (tagKey 9 (SpongeStore.indexKey k)) ≠ 0) :
    DMap.get? d (Key.index k : GKey) =
      some (decHits (d.get (tagKey 9 (SpongeStore.indexKey k)) - 1)) := by
  change dictGet? d (.index k) = _
  simp only [dictGet?, hi, ↓reduceIte]

theorem get_index_none {k : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ}
    (hi : d.get (tagKey 9 (SpongeStore.indexKey k)) = 0) :
    DMap.get? d (Key.index k : GKey) = none := by
  change dictGet? d (.index k) = _
  simp only [dictGet?, hi, ↓reduceIte]

/-- **A lookup of a message**: a walk of its path, the rest constant. -/
theorem resolve_price_le (h : Vals d m) (hm : m < 2 ^ 129)
    (k : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ)
    (hk : k.2 < 2 ^ (64 * 26)) :
    MapGraph.resolve.c0.price d k ≤
      3000 * (match MapGraph.resolve d k with | some p => p.2.length | none => 0) + 12000 := by
  have hl := indexKey_lt k hk
  have ik := indexKey_price_le k hk
  have t9 := tagKey_price_le (K := 30) (t := 9) (by omega) (by omega) hl
  have g9 := dictGet_tag_le (K := 30) (t := 9) (by omega) hl
  have v9 := h.lt hm (t := 9) (by omega) (SpongeStore.indexKey k)
  have e := op_eq_le (k := 26) (a := d.get (tagKey 9 (SpongeStore.indexKey k))) (b := 0)
    (by omega) v9 (by positivity)
  have sb := op_le_lin (o := .truncatedSubtract) (k := 26)
    (a := d.get (tagKey 9 (SpongeStore.indexKey k))) (b := 1) (by omega) v9 (by norm_num)
    (by simp)
  have dh := decHits_price_le (n := d.get (tagKey 9 (SpongeStore.indexKey k)) - 1) (by omega)
  have z := op_eq0_le_word (a := 0) (by decide)
  rw [MapGraph.resolve.c0.price_eq]
  by_cases hi : d.get (tagKey 9 (SpongeStore.indexKey k)) = 0
  · have hn := get_index_none (d := d) (k := k) hi
    have hr : MapGraph.resolve d k = none := by
      unfold MapGraph.resolve; rw [hn]
    rw [hr, hn]
    simp only [hi, ↓reduceIte]
    link_norm
    tag_omega [gr_atoms]
  · have hg := get_index_eq (d := d) (k := k) hi
    rw [hg]
    simp only [hi, ↓reduceIte]
    by_cases hn : d.get (tagKey 9 (SpongeStore.indexKey k)) - 1 = 0
    · have hr : MapGraph.resolve d k = none := by
        unfold MapGraph.resolve; rw [hg]; simp only [decHits, hn, ↓reduceIte]
      rw [hr]
      simp only [decHits, hn, ↓reduceIte]
      simp only [hn] at dh
      link_norm
      tag_omega [gr_atoms]
    · obtain ⟨w, hwdef⟩ : ∃ w, w = d.get (tagKey 9 (SpongeStore.indexKey k)) - 1 - 1 := ⟨_, rfl⟩
      have hw : w < 2 ^ (64 * 26) := by omega
      have hdh : decHits (d.get (tagKey 9 (SpongeStore.indexKey k)) - 1) = Hits.one w := by
        simp only [decHits, hn, ↓reduceIte, hwdef]
      have na := nodeAt_price_le h hm hw
      rw [hdh]
      simp only []
      by_cases h3 : d.get (tagKey 3 w) = 0
      · have hna : MapGraph.nodeAt d w = none := by
          unfold MapGraph.nodeAt; rw [get_node_none h3]
        have hr : MapGraph.resolve d k = none := by
          unfold MapGraph.resolve; rw [hg, hdh]; simp only [hna]
        rw [hr, hna]
        link_norm
        tag_omega [gr_atoms]
      · have v4 := h.lt hm (t := 4) (by omega) w
        have hna : MapGraph.nodeAt d w = some (w, ⟨unpackState (d.get (tagKey 3 w) - 1),
            d.get (tagKey 4 w), decParent (d.get (tagKey 5 w)) (d.get (tagKey 6 w))⟩) := by
          unfold MapGraph.nodeAt; rw [get_node_eq h3]
        have hr : MapGraph.resolve d k = some (MapGraph.nodeOf d (w, ⟨unpackState
            (d.get (tagKey 3 w) - 1), d.get (tagKey 4 w),
            decParent (d.get (tagKey 5 w)) (d.get (tagKey 6 w))⟩)) := by
          unfold MapGraph.resolve; rw [hg, hdh]; simp only [hna]
        have pf := pathFrom_le h hm (d.get (tagKey 4 w)) w [] v4 hw
        rw [hr, hna]
        simp only [MapGraph.nodeOf, MapGraph.nodeOf.c0.price_eq, MapGraph.pathOf.c0.price_eq,
          MapGraph.pathOf] at *
        link_norm
        tag_omega [gr_atoms]

/-! ## The length of a found path -/

open EthLib.Cryptography.Hash.Keccak in
/-- **A path found by the digest and the length has `len / 136 + 1` blocks**: its blocks unpad to
a message of `len` bytes, and padding brings a message to a whole number of blocks.

The padding is at most a block. -/
theorem length_of_resolve (T : List (EthLib.Cryptography.Sponge.PermEntry State))
    (dg : Vector UInt8 DIGEST_LEN_256) (len : ℕ) {p}
    (hp : MapGraph.resolve (transcriptGraphOn256 (Dict.empty : Dict) T) (dg, len) = some p) :
    p.2.length = len / 136 + 1 ∧ trailingPaddingSize (spongeBlocksBytes p.2) ≤ 136 := by
  unfold transcriptGraphOn256 at hp
  obtain ⟨-, hk, -⟩ := (MapGraph.resolve_run_initOn_eq_some_iff key256 get?_empty_dict _ _ _ _).1 hp
  rw [keyOf_key256] at hk
  obtain ⟨msg, hu, he⟩ := Option.map_eq_some_iff.1 hk
  obtain ⟨-, hlen⟩ := Prod.mk.inj he
  have hpad := pad_eq_of_unpad_eq_some hu
  have h1 := size_pad (rate := RATE_256) (by decide) msg
  rw [hpad, size_spongeBlocksBytes] at h1
  simp only [blockCount, hlen, RATE_256] at h1
  refine ⟨by omega, ?_⟩
  rw [← hpad, trailingPaddingSize_pad (by decide : 0 < RATE_256)]
  simp only [RATE_256]
  omega

/-! ## The lookup of a message -/

open EthLib.Cryptography.Hash.Keccak in
/-- **A lookup of the message of `len` bytes with the digest `dg`**: linear in its blocks. -/
theorem preimage256C_price_le (T : List (EthLib.Cryptography.Sponge.PermEntry State))
    (hT : T.length ≤ 2 ^ 128) (dg : Vector UInt8 DIGEST_LEN_256) {len : ℕ} (hlen : len < 2 ^ 50) :
    preimage256C.price (transcriptGraphOn256 (Dict.empty : Dict) T) dg len ≤
      255000 * (len / 136 + 1) + 440000 := by
  have hv := vals_transcriptGraphOn256 T
  have hm : T.length < 2 ^ 129 := by omega
  have hr := resolve_price_le hv hm (dg, len) (by simp only []; omega)
  rw [preimage256C.price_eq]
  cases hres : MapGraph.resolve (transcriptGraphOn256 (Dict.empty : Dict) T) (dg, len) with
  | none =>
    rw [hres] at hr
    simp only [] at hr ⊢
    link_norm
    tag_omega [gr_atoms]
  | some p =>
    obtain ⟨hn, hZ⟩ := length_of_resolve T dg len hres
    rw [hres] at hr
    simp only [] at hr ⊢
    have hsb := spongeBlocksBytes_le p.2
    have hsz : (spongeBlocksBytes p.2).size = 136 * p.2.length := by
      rw [size_spongeBlocksBytes]; rfl
    have hu := unpad_le (spongeBlocksBytes p.2) (by omega) hZ
    have hR : RATE_256 = 136 := rfl
    rw [hR]
    rw [hsz] at hu
    link_norm
    tag_omega [gr_atoms]

/-! ## The preimage of the words -/

/-- A block of the message in `preimageM`: what `preimage256C_price_le` proves, and the bytes
listed. -/
def preimageBlockM : ℕ := 260000

/-- What a lookup costs besides its blocks. -/
def preimageBaseM : ℕ := 445000

/-- **The price of a preimage lookup**: linear in the blocks `len / 136 + 1` of the message. -/
def preimageM (len : ℕ) : ℕ := preimageBlockM * (len / 136 + 1) + preimageBaseM

open EthLib.Cryptography.Hash.Keccak LeanVM.Protocol in
/-- **`graphPreimage` on the store of a transcript**: at most `preimageM len`, for a message of
fewer than `2^50` bytes and a transcript of at most `2^128` entries. -/
theorem graphPreimageC_price_le (T : List (EthLib.Cryptography.Sponge.PermEntry State))
    (hT : T.length ≤ 2 ^ 128) (dg : Lanes4) {len : ℕ} (hlen : len < 2 ^ 50) :
    graphPreimageC.price (transcriptGraphOn256 (Dict.empty : Dict) T) dg len ≤ preimageM len := by
  have h1 := preimage256C_price_le T hT (lanes4BytesEquiv dg) hlen
  have h2 := lanesBits4_price_le dg.w0 dg.w1 dg.w2 dg.w3
  rw [graphPreimageC.price_eq, Option.map.c0.price_eq]
  unfold preimageM preimageBlockM preimageBaseM
  cases hp : preimage256 (transcriptGraphOn256 (Dict.empty : Dict) T) (lanes4BytesEquiv dg) len
    with
  | none =>
    simp only []
    link_norm
    tag_omega [gr_atoms]
  | some msg =>
    have hs := ((preimage256_transcriptGraphOn256_eq_some_iff get?_empty_dict T
      (lanes4BytesEquiv dg) len msg).1 hp).2.1
    have hmul : len < 136 * (len / 136 + 1) := by omega
    simp only [graphPreimageC.lam0.price_eq]
    have : msg.data.size = len := hs
    rw [this]
    link_norm
    tag_omega [gr_atoms]

end

end LeanVM.Ram.Price.Ext.Gr
