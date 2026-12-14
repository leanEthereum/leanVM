module

public import NativeVm.Model.Program
public import NativeVm.Equiv.Multilinear
public import NativeVm.Math.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The prepared program's evaluation is the statement's

`Program.evaluate` (`NativeVm/Model/Program.lean`) on the words `prepare` writes is the statement's
`multilinearEval` of the bytecode (`evaluate_prepare`), for a bytecode of `2^n` words and a point of
`n < 64` coordinates:

* a word of positions reads back its four (`unpack`), so `positionsSum` adds the weights of a
  value's positions (`positionsSum_eq`), `valuesSum` each value times them (`valuesSum_eq`) and
  `blockValue` a block's words (`blockValue_eq`), each ending where the next words begin;
* a block's distinct nonzero values with their positions give back its entries
  (`blockMembers_sum`): zeros add nothing, and the order of the members does not matter;
* the bytecode splits into `2^H` blocks of `2^L` words (`chunksOf_eq`, `chunksOf_single`), the
  low coordinates' equality weights weigh a block, the high ones the blocks (`blocks_fold`), and
  the equality weight of a split point is the product of the two (`eqAt_append`).
-/

@[expose] public section

namespace NativeVm.Equiv.Prepared

open NativeVm.Model NativeVm.Equiv LeanVM.Parameters LeanVM.Protocol Finset

/-- A packed word's value. -/
def packNat (l : List ℕ) : ℕ := l.foldr (fun q acc ↦ acc * 2 ^ 16 + q) 0

theorem packNat_lt : ∀ (l : List ℕ), (∀ q ∈ l, q < 2 ^ 16) → packNat l < 2 ^ (16 * l.length)
  | [], _ => by simp [packNat]
  | q :: l, hq => by
    have ih := packNat_lt l fun x hx ↦ hq x (List.mem_cons_of_mem _ hx)
    have hq0 := hq q List.mem_cons_self
    show packNat l * 2 ^ 16 + q < 2 ^ (16 * (l.length + 1))
    rw [Nat.mul_succ, Nat.pow_add]
    have : (packNat l + 1) * 2 ^ 16 ≤ 2 ^ (16 * l.length) * 2 ^ 16 :=
      Nat.mul_le_mul_right _ ih
    rw [Nat.add_mul, one_mul] at this
    omega

theorem packPositions_toNat : ∀ (l : List ℕ), l.length ≤ 4 → (∀ q ∈ l, q < 2 ^ 16) →
    (packPositions l).toNat = packNat l
  | [], _, _ => rfl
  | q :: l, hl, hq => by
    have hl' : l.length ≤ 3 := by simp at hl; omega
    have hql : ∀ x ∈ l, x < 2 ^ 16 := fun x hx ↦ hq x (List.mem_cons_of_mem _ hx)
    have ih := packPositions_toNat l (by omega) hql
    have hlt := packNat_lt l hql
    have hq0 := hq q List.mem_cons_self
    have hb : packNat l < 2 ^ 48 :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
    show ((packPositions l <<< 16) ||| q.toUInt64).toNat = packNat l * 2 ^ 16 + q
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, ih]
    have hq64 : q.toUInt64.toNat = q := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [hq64]
    have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
    rw [h16, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt hq0, Nat.shiftLeft_eq]

theorem packNat_getD : ∀ (l : List ℕ) (k : ℕ), (∀ q ∈ l, q < 2 ^ 16) → k < l.length →
    packNat l / 2 ^ (16 * k) % 2 ^ 16 = l.getD k 0
  | q :: l, 0, hq, _ => by
    have hq0 := hq q List.mem_cons_self
    show (packNat l * 2 ^ 16 + q) / 1 % 2 ^ 16 = q
    omega
  | q :: l, k + 1, hq, hk => by
    have hq0 := hq q List.mem_cons_self
    have ih := packNat_getD l k (fun x hx ↦ hq x (List.mem_cons_of_mem _ hx))
      (by simp at hk; omega)
    show (packNat l * 2 ^ 16 + q) / 2 ^ (16 * (k + 1)) % 2 ^ 16 = l.getD k 0
    rw [Nat.mul_succ, Nat.pow_add, mul_comm (2 ^ (16 * k)), ← Nat.div_div_eq_div_mul,
      show (packNat l * 2 ^ 16 + q) / 2 ^ 16 = packNat l by omega, ih]

/-- **A packed position** reads back. -/
theorem unpack (l : List ℕ) (hl : l.length ≤ 4) (hq : ∀ q ∈ l, q < 2 ^ 16) {k : ℕ}
    (hk : k < l.length) :
    ((packPositions l >>> (16 * k).toUInt64) &&& 0xffff).toNat = l.getD k 0 := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, packPositions_toNat l hl hq]
  have hk64 : (16 * k).toUInt64.toNat % 64 = 16 * k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  rw [hk64, Nat.shiftRight_eq_div_pow, show (0xffff : UInt64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, packNat_getD l k hq hk]

theorem word_at {p : Program} {start : ℕ} {x : UInt64} {tail : List UInt64}
    (h : p.words.toList.drop start = x :: tail) :
    p.words[start]? = some x ∧ p.words.toList.drop (start + 1) = tail := by
  constructor
  · have := congrArg (·[0]?) h
    simpa [List.getElem?_drop] using this
  · rw [← List.drop_drop, h]
    rfl

theorem chunksOf_nil (n : ℕ) : chunksOf n ([] : List ℕ) = [] := by
  unfold chunksOf; simp

theorem chunksOf_cons_eq {α : Type} {n : ℕ} {l : List α} (hn : n ≠ 0) (hl : l ≠ []) :
    chunksOf n l = l.take n :: chunksOf n (l.drop n) := by
  rw [chunksOf]
  split
  · rename_i h
    simp_all
  · rfl

/-- The positions' weights, added up one by one. -/
theorem weights_fold (low : Array EW) (f : ℕ → ℕ) :
    ∀ (ks : List ℕ) (sum : EW), (∀ k ∈ ks, f k < low.size) → ∃ s', ks.foldlM (fun sum k ↦ do
        let weight ← low[f k]?
        pure (sum + weight)) sum = some s' ∧
      s'.toE = sum.toE + (ks.map fun k ↦ (low.getD (f k) 0).toE).sum
  | [], sum, _ => ⟨sum, rfl, by simp⟩
  | k :: ks, sum, hf => by
    have hk := hf k List.mem_cons_self
    obtain ⟨s', hs, hv⟩ := weights_fold low f ks (sum + low.getD (f k) 0)
      fun k hk ↦ hf k (List.mem_cons_of_mem _ hk)
    refine ⟨s', ?_, ?_⟩
    · rw [List.foldlM_cons, Array.getElem?_eq_getElem hk]
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk] using hs
    · rw [hv, List.map_cons, List.sum_cons, EW.toE_add, add_assoc]

/-- The weights of `ps` at `low`, in `E`. -/
abbrev weightsE (low : Array EW) (ps : List ℕ) : E := (ps.map fun q ↦ (low.getD q 0).toE).sum

/-- **`positionsSum`** reads the positions packed four a word and adds their weights. -/
theorem positionsSum_eq (p : Program) (low : Array EW) (ps : List ℕ) (start : ℕ) (sum : EW)
    (rest : List UInt64) (hlow : ∀ q ∈ ps, q < low.size) (h16 : ∀ q ∈ ps, q < 2 ^ 16)
    (hw : p.words.toList.drop start = (chunksOf 4 ps).map packPositions ++ rest) :
    ∃ s', p.positionsSum low ps.length start sum =
        some (s', start + (chunksOf 4 ps).length) ∧
      s'.toE = sum.toE + weightsE low ps := by
  by_cases hps : ps = []
  · subst hps
    refine ⟨sum, ?_, by simp [weightsE]⟩
    rw [Program.positionsSum, chunksOf_nil]
    simp
  have hc := chunksOf_cons_eq (by decide : 4 ≠ 0) hps
  rw [hc, List.map_cons, List.cons_append] at hw
  obtain ⟨hat, hw'⟩ := word_at hw
  have h16' : ∀ q ∈ ps.take 4, q < 2 ^ 16 := fun q hq ↦ h16 q (List.mem_of_mem_take hq)
  have hun : ∀ k ∈ List.range (min ps.length 4),
      ((packPositions (ps.take 4) >>> (16 * k).toUInt64) &&& 0xffff).toNat =
        (ps.take 4).getD k 0 := fun k hk ↦
    unpack _ (by simp) h16' (by simp only [List.mem_range] at hk; simp; omega)
  have hmem : ∀ k ∈ List.range (min ps.length 4), (ps.take 4).getD k 0 ∈ ps := fun k hk ↦ by
    have hk' : k < (ps.take 4).length := by simp only [List.mem_range] at hk; simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    exact List.mem_of_mem_take (List.getElem_mem hk')
  obtain ⟨s1, hs1, hv1⟩ := weights_fold low
    (fun k ↦ ((packPositions (ps.take 4) >>> (16 * k).toUInt64) &&& 0xffff).toNat)
    (List.range (min ps.length 4)) sum fun k hk ↦ by
      rw [hun k hk]
      exact hlow _ (hmem k hk)
  have hlen : ps.length - min ps.length 4 = (ps.drop 4).length := by
    simp only [List.length_drop]; omega
  obtain ⟨s2, hs2, hv2⟩ := positionsSum_eq p low (ps.drop 4) (start + 1) s1 rest
    (fun q hq ↦ hlow q (List.mem_of_mem_drop hq)) (fun q hq ↦ h16 q (List.mem_of_mem_drop hq)) hw'
  refine ⟨s2, ?_, ?_⟩
  · rw [Program.positionsSum]
    have hne : ps.length ≠ 0 := by simpa using hps
    simp only [hne, ↓reduceDIte, hat, Option.bind_eq_bind, Option.bind_some, packedPositions,
      Option.pure_def]
    simp only [Option.bind_eq_bind, Option.pure_def] at hs1
    rw [hs1, Option.bind_some, hlen, hs2, hc, List.length_cons]
    congr 2
    omega
  · rw [hv2, hv1, add_assoc]
    congr 1
    rw [List.map_congr_left fun k hk ↦ by rw [hun k hk]]
    conv_rhs => rw [← List.take_append_drop 4 ps]
    simp only [weightsE, List.map_append, List.sum_append]
    congr 1
    conv_rhs => rw [NativeVm.Math.Layout.list_eq_map_range (ps.take 4)]
    simp [List.map_map, Function.comp_def, Nat.min_comm]
termination_by ps.length
decreasing_by simp [List.length_pos_iff.mpr hps]

/-- A value's words in a block: the value, its count of positions, the positions packed. -/
def memberWords (m : UInt64 × List ℕ) : List UInt64 :=
  m.1 :: m.2.length.toUInt64 :: (chunksOf 4 m.2).map packPositions

theorem toNat_toUInt64 {n : ℕ} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- **`valuesSum`** reads the values with their positions and adds each value times its
positions' weights. -/
theorem valuesSum_eq (p : Program) (low : Array EW) : ∀ (ms : List (UInt64 × List ℕ))
    (start : ℕ) (block : EW) (rest : List UInt64),
    (∀ m ∈ ms, ∀ q ∈ m.2, q < low.size ∧ q < 2 ^ 16) → (∀ m ∈ ms, m.2.length < 2 ^ 64) →
    p.words.toList.drop start = ms.flatMap memberWords ++ rest →
    ∃ b', p.valuesSum low ms.length start block =
        some (b', start + (ms.flatMap memberWords).length) ∧
      b'.toE = block.toE + (ms.map fun m ↦ ofK (K.ofLane m.1) * weightsE low m.2).sum
  | [], start, block, rest, _, _, _ => ⟨block, rfl, by simp⟩
  | (v, ps) :: ms, start, block, rest, hq, hl, hw => by
    have hq0 := hq (v, ps) List.mem_cons_self
    have hl0 := hl (v, ps) List.mem_cons_self
    rw [List.flatMap_cons, memberWords, List.cons_append, List.cons_append, List.append_assoc]
      at hw
    obtain ⟨h0, hw1⟩ := word_at hw
    obtain ⟨h1, hw2⟩ := word_at hw1
    dsimp only at h0 h1 hw2
    simp only [List.append_eq] at hw2
    obtain ⟨s, hs, hsv⟩ := positionsSum_eq p low ps (start + 1 + 1) 0 _
      (fun q h ↦ (hq0 q h).1) (fun q h ↦ (hq0 q h).2) hw2
    obtain ⟨b', hb, hbv⟩ := valuesSum_eq p low ms (start + 1 + 1 + (chunksOf 4 ps).length)
      (block + EW.scale v s) rest
      (fun m h ↦ hq m (List.mem_cons_of_mem _ h)) (fun m h ↦ hl m (List.mem_cons_of_mem _ h))
      (by
        rw [← List.drop_drop, hw2]
        exact List.drop_left' (by simp))
    refine ⟨b', ?_, ?_⟩
    · simp only [List.length_cons, Program.valuesSum, h0, Option.bind_eq_bind, Option.bind_some]
      rw [show start + 1 = start + 1 by rfl, h1, Option.bind_some, toNat_toUInt64 hl0, hs,
        Option.bind_some]
      dsimp only
      rw [hb, List.flatMap_cons]
      simp [memberWords]
      omega
    · rw [hbv, EW.toE_add, EW.toE_scale, hsv, EW.toE_zero, zero_add, List.map_cons, List.sum_cons,
        add_assoc]

theorem nodup_eraseDups' : ∀ l : List UInt64, l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups' _⟩
    rw [List.mem_eraseDups, List.mem_filter]
    simp
termination_by l => l.length
decreasing_by
  have := List.length_filter_le (fun b ↦ !b == a) as
  simp only [List.length_cons]
  omega

/-- The weights of the positions holding `v`, from `k`. -/
theorem positions_sum (v : UInt64) (g : ℕ → E) : ∀ (l : List UInt64) (k : ℕ),
    (((l.zipIdx k).filter (·.1 == v)).map fun x ↦ g x.2).sum =
      ∑ j ∈ range l.length, if l.getD j 0 = v then g (k + j) else 0
  | [], _ => by simp
  | a :: l, k => by
    have ih := positions_sum v g l (k + 1)
    rw [List.length_cons, Finset.sum_range_succ']
    have hs : ∀ j ∈ range l.length, (if (a :: l).getD (j + 1) 0 = v then g (k + (j + 1)) else 0) =
        if l.getD j 0 = v then g (k + 1 + j) else 0 := fun j _ ↦ by
      rw [List.getD_cons_succ, show k + (j + 1) = k + 1 + j by omega]
    rw [Finset.sum_congr rfl hs, ← ih, List.zipIdx_cons, List.filter_cons]
    by_cases ha : a = v
    · simp [ha, add_comm]
    · simp [ha]

/-- A list sum of cube sums is the cube sum of list sums. -/
theorem list_sum_finset_sum {α : Type} (n : ℕ) (G : α → ℕ → E) : ∀ D : List α,
    (D.map fun v ↦ ∑ j ∈ range n, G v j).sum = ∑ j ∈ range n, (D.map fun v ↦ G v j).sum
  | [] => by simp
  | v :: D => by
    rw [List.map_cons, List.sum_cons, list_sum_finset_sum n G D, ← Finset.sum_add_distrib]
    simp

/-- Over distinct values, the one equal to `b`. -/
theorem sum_ite_eq_nodup {α : Type} [DecidableEq α] (b : α) (X : α → E) : ∀ D : List α,
    D.Nodup → (D.map fun v ↦ if b = v then X v else 0).sum = if b ∈ D then X b else 0
  | [], _ => by simp
  | v :: D, hD => by
    obtain ⟨hv, hD⟩ := List.nodup_cons.mp hD
    rw [List.map_cons, List.sum_cons, sum_ite_eq_nodup b X D hD]
    by_cases hb : b = v
    · subst hb
      simp [hv]
    · simp [hb]

/-- **A block's members** give its weighted sum: each value times its positions' weights. -/
theorem blockMembers_sum (block : List UInt64) (w : ℕ → E) :
    ((blockMembers block).map fun m ↦ ofK (K.ofLane m.1) * (m.2.map w).sum).sum =
      ∑ j ∈ range block.length, ofK (K.ofLane (block.getD j 0)) * w j := by
  unfold blockMembers
  dsimp only
  rw [((List.mergeSort_perm _ _).map _).sum_eq, List.map_map,
    ((List.mergeSort_perm _ _).map _).sum_eq]
  simp only [Function.comp_def, List.map_map]
  have hpos : ∀ v : UInt64, ((block.zipIdx.filter (·.1 == v)).map fun x ↦ w x.2).sum =
      ∑ j ∈ range block.length, if block.getD j 0 = v then w j else 0 := fun v ↦ by
    simpa using positions_sum v w block 0
  simp only [hpos, Finset.mul_sum, mul_ite, mul_zero]
  rw [list_sum_finset_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [sum_ite_eq_nodup (block.getD j 0) (fun v ↦ ofK (K.ofLane v) * w j) _
    (nodup_eraseDups' _)]
  by_cases h0 : block.getD j 0 = 0
  · rw [h0]
    simp [K_ofLane_zero]
  · have hj' : j < block.length := Finset.mem_range.mp hj
    have hm : block.getD j 0 ∈ (block.filter (· != 0)).eraseDups := by
      rw [List.mem_eraseDups, List.mem_filter]
      refine ⟨?_, by simpa using h0⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
      exact List.getElem_mem hj'
    exact ite_eq_left_of_eq_true _ _ (eq_true hm)

theorem length_eraseDups_le : ∀ l : List UInt64, l.eraseDups.length ≤ l.length
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have := length_eraseDups_le (as.filter fun b ↦ !b == a)
    have := List.length_filter_le (fun b ↦ !b == a) as
    omega
termination_by l => l.length
decreasing_by
  have := List.length_filter_le (fun b ↦ !b == a) as
  simp only [List.length_cons]
  omega

theorem blockWords_eq (block : List UInt64) :
    blockWords block =
      (blockMembers block).length.toUInt64 :: (blockMembers block).flatMap memberWords := rfl

theorem blockMembers_length (block : List UInt64) :
    (blockMembers block).length ≤ block.length := by
  unfold blockMembers
  simp only [List.length_mergeSort, List.length_map]
  exact (length_eraseDups_le _).trans (List.length_filter_le _ _)

theorem blockMembers_positions {block : List UInt64} {m : UInt64 × List ℕ}
    (hm : m ∈ blockMembers block) :
    (∀ q ∈ m.2, q < block.length) ∧ m.2.length ≤ block.length := by
  unfold blockMembers at hm
  simp only [List.mem_mergeSort, List.mem_map] at hm
  obtain ⟨v, -, rfl⟩ := hm
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · simp only [List.mem_map, List.mem_filter] at hq
    obtain ⟨⟨x, i⟩, ⟨hx, -⟩, rfl⟩ := hq
    exact (List.mem_zipIdx' hx).1
  · simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)

/-- **`blockValue`** reads a block's words: the block's weighted sum. -/
theorem blockValue_eq (p : Program) (low : Array EW) (block : List UInt64) (start : ℕ)
    (rest : List UInt64) (hlow : block.length ≤ low.size) (h16 : block.length ≤ 2 ^ 16)
    (hw : p.words.toList.drop start = blockWords block ++ rest) :
    ∃ v, p.blockValue start low = some (v, start + (blockWords block).length) ∧
      v.toE = ∑ j ∈ range block.length, ofK (K.ofLane (block.getD j 0)) * (low.getD j 0).toE := by
  rw [blockWords_eq, List.cons_append] at hw
  obtain ⟨h0, hw1⟩ := word_at hw
  obtain ⟨v, hv, hvv⟩ := valuesSum_eq p low (blockMembers block) (start + 1) 0 rest
    (fun m hm q hq ↦ by
      have := (blockMembers_positions hm).1 q hq
      exact ⟨by omega, by omega⟩)
    (fun m hm ↦ by have := (blockMembers_positions hm).2; omega) hw1
  refine ⟨v, ?_, ?_⟩
  · have hc : (blockMembers block).length < 2 ^ 64 := by
      have := blockMembers_length block; omega
    simp only [Program.blockValue, h0, Option.bind_eq_bind, Option.bind_some,
      toNat_toUInt64 hc, hv, blockWords_eq, List.length_cons]
    congr 2
    omega
  · rw [hvv, EW.toE_zero, zero_add]
    exact blockMembers_sum block fun q ↦ (low.getD q 0).toE

/-- A block's sum weighted by `low`. -/
abbrev blockE (low : Array EW) (c : List UInt64) : E :=
  ∑ j ∈ range c.length, ofK (K.ofLane (c.getD j 0)) * (low.getD j 0).toE

theorem blocks_fold (p : Program) (low : Array EW) (W : ℕ → EW) :
    ∀ (cs : List (List UInt64)) (b0 : ℕ) (acc : EW × ℕ) (rest : List UInt64),
    (∀ c ∈ cs, c.length ≤ low.size ∧ c.length ≤ 2 ^ 16) →
    p.words.toList.drop acc.2 = cs.flatMap blockWords ++ rest →
    ∃ total, (List.range' b0 cs.length).foldlM (fun (acc : EW × ℕ) block ↦ do
        let (value, next) ← p.blockValue acc.2 low
        pure (acc.1 + W block * value, next)) acc =
        some (total, acc.2 + (cs.flatMap blockWords).length) ∧
      total.toE = acc.1.toE + ((cs.zipIdx b0).map fun x ↦ (W x.2).toE * blockE low x.1).sum
  | [], _, acc, _, _, _ => ⟨acc.1, by simp, by simp⟩
  | c :: cs, b0, acc, rest, hc, hw => by
    have hc0 := hc c List.mem_cons_self
    rw [List.flatMap_cons, List.append_assoc] at hw
    obtain ⟨v, hv, hvv⟩ := blockValue_eq p low c acc.2 _ hc0.1 hc0.2 hw
    obtain ⟨t, ht, htv⟩ := blocks_fold p low W cs (b0 + 1)
      (acc.1 + W b0 * v, acc.2 + (blockWords c).length) rest
      (fun c h ↦ hc c (List.mem_cons_of_mem _ h)) (by
        dsimp only
        rw [← List.drop_drop, hw]
        exact List.drop_left' rfl)
    refine ⟨t, ?_, ?_⟩
    · rw [List.length_cons, List.range'_succ, List.foldlM_cons]
      simp only [hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      simp only [Option.bind_eq_bind, Option.pure_def] at ht
      rw [ht, List.flatMap_cons, List.length_append, Nat.add_assoc]
    · rw [htv, List.zipIdx_cons, List.map_cons, List.sum_cons, EW.toE_add, EW.toE_mul, hvv,
        add_assoc]

theorem chunksOf_eq {α : Type} (c : ℕ) (hc : 0 < c) : ∀ (m : ℕ) (l : List α),
    l.length = m * c → chunksOf c l = (List.range m).map fun b ↦ (l.drop (b * c)).take c
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    unfold chunksOf; simp
  | m + 1, l, h => by
    have hl : l ≠ [] := by
      intro h'; subst h'; simp at h; nlinarith
    rw [chunksOf_cons_eq (by omega) hl, chunksOf_eq c hc m (l.drop c) (by simp [h]; ring_nf; omega),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [zero_mul, List.drop_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun b _ ↦ ?_
    simp only [Function.comp_apply, List.drop_drop]
    congr 2
    simp only [Nat.succ_eq_add_one]
    ring

theorem chunksOf_single {α : Type} {c : ℕ} {l : List α} (hl : l ≠ []) (h : l.length ≤ c) :
    chunksOf c l = [l] := by
  have hc : c ≠ 0 := by intro h0; subst h0; exact hl (List.eq_nil_of_length_eq_zero (by omega))
  rw [chunksOf_cons_eq hc hl, List.take_of_length_le h, List.drop_eq_nil_of_le h]
  unfold chunksOf; simp

theorem zipIdx_map_range {α : Type} (f : ℕ → α) (M : ℕ) :
    ((List.range M).map f).zipIdx = (List.range M).map fun b ↦ (f b, b) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp [List.getElem_zipIdx]

theorem list_sum_map_range (g : ℕ → E) : ∀ M : ℕ, ((List.range M).map g).sum = ∑ b ∈ range M, g b
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_map_range g M,
      Finset.sum_range_succ]
    simp

theorem sum_range_mul (M d : ℕ) (F : ℕ → E) :
    ∑ i ∈ range (M * d), F i = ∑ b ∈ range M, ∑ j ∈ range d, F (b * d + j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem getD_toE (xs : Array EW) (i : ℕ) :
    (xs.toList.map EW.toE).getD i 0 = (xs.getD i 0).toE := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList]
  rcases xs[i]? <;> simp

theorem prepare_words (bc : List UInt64) :
    (prepare bc).toArray.toList =
      ((fiatShamirIv bc.toArray).toList ++ [bc.length.toUInt64]) ++
        (chunksOf (2 ^ blockLog) bc).flatMap blockWords := by
  simp [prepare]

/-- The prepared program's word count is the bytecode's. -/
theorem len_prepare (bc : List UInt64) (hbc : bc.length < 2 ^ 64) :
    (Program.mk (prepare bc).toArray).len.toNat = bc.length := by
  have hiv : (fiatShamirIv bc.toArray).toList.length = 4 := by simp
  show ((prepare bc).toArray.getD 4 0).toNat = _
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, prepare_words,
    List.getElem?_append_left (by simp [hiv]), List.getElem?_append_right (by simp [hiv])]
  simp [hiv, toNat_toUInt64 hbc]

/-- **The prepared program's evaluation** is the statement's multilinear extension of the
bytecode, for `2^|point|` words and a point of fewer than `64` coordinates. -/
theorem evaluate_prepare (bc : List UInt64) (point : Array EW) (hlen : bc.length = 2 ^ point.size)
    (hpt : point.size < 64) :
    ∃ v, (Program.mk (prepare bc).toArray).evaluate point = some v ∧
      v.toE = Verifier.multilinearEval (bc.map fun w ↦ ofK (K.ofLane w))
        (point.toList.map EW.toE) := by
  set p : Program := ⟨(prepare bc).toArray⟩ with hp
  have hiv : (fiatShamirIv bc.toArray).toList.length = 4 := by simp
  have hbc64 : bc.length < 2 ^ 64 := by
    rw [hlen]; exact Nat.pow_lt_pow_right (by norm_num) hpt
  have hplen : p.len.toNat = bc.length := by
    show ((prepare bc).toArray.getD 4 0).toNat = _
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, prepare_words,
      List.getElem?_append_left (by simp [hiv]), List.getElem?_append_right (by simp [hiv])]
    simp [hiv, toNat_toUInt64 hbc64]
  simp only [Program.evaluate]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hpt, hplen.trans hlen⟩)]
  set n := point.size with hn
  set L := min n blockLog with hL
  set H := n - L with hH
  set lowP := point.extract 0 L
  set highP := point.extract L n
  have hlowS : lowP.size = L := by simp only [lowP, Array.size_extract]; omega
  have hhighS : highP.size = H := by simp only [highP, Array.size_extract]; omega
  set low := eqKernelScaled lowP with hlow
  have hlowL : low.toList.map EW.toE = Verifier.eqKernel (lowP.toList.map EW.toE) :=
    toList_map_eqKernelScaled lowP
  have hlowsize : low.size = 2 ^ L := by
    have := congrArg List.length hlowL
    simpa [eqKernel_length, hlowS] using this
  set f : ℕ → List UInt64 := fun b ↦ (bc.drop (b * 2 ^ L)).take (2 ^ L) with hf
  have hcs : chunksOf (2 ^ blockLog) bc = (List.range (2 ^ H)).map f := by
    by_cases hnL : n ≤ blockLog
    · have hLn : L = n := by omega
      have hH0 : H = 0 := by omega
      have h2 := Nat.two_pow_pos n
      rw [hH0, chunksOf_single (by intro h; rw [h, List.length_nil] at hlen; omega)
        (by rw [hlen]; exact Nat.pow_le_pow_right (by norm_num) hnL)]
      simp [hf, hLn, ← hlen]
    · have hLb : L = blockLog := by omega
      rw [hf]
      simp only [hLb]
      exact chunksOf_eq _ (by positivity) _ _ (by
        rw [hlen, ← pow_add]; congr 1; omega)
  have hfl : ∀ b < 2 ^ H, (f b).length = 2 ^ L := fun b hb ↦ by
    simp only [hf, List.length_take, List.length_drop, hlen]
    have : (b + 1) * 2 ^ L ≤ 2 ^ n := by
      rw [show n = H + L by omega, pow_add]
      exact Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, one_mul] at this
    omega
  have hwords : p.words.toList.drop 5 = (chunksOf (2 ^ blockLog) bc).flatMap blockWords ++ [] := by
    rw [List.append_nil, hp, prepare_words]
    exact List.drop_left' (by simp [hiv])
  have hsize : p.words.size = 5 + ((chunksOf (2 ^ blockLog) bc).flatMap blockWords).length := by
    rw [← Array.length_toList, hp, prepare_words]
    simp [hiv]
    omega
  obtain ⟨total, ht, htv⟩ := blocks_fold p low
    (fun b ↦ eqEval (selectorPoint b highP.size) highP) ((List.range (2 ^ H)).map f) 0
    (0, programHeader) [] (fun c hc ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      rw [hfl b (List.mem_range.mp hb), hlowsize]
      have hLb : L ≤ blockLog := by rw [hL]; exact Nat.min_le_right _ _
      refine ⟨le_rfl, Nat.pow_le_pow_right (by norm_num) (by unfold blockLog at hLb; omega)⟩)
    (by rw [← hcs]; exact hwords)
  rw [List.length_map, List.length_range, ← List.range_eq_range'] at ht
  refine ⟨total, ?_, ?_⟩
  · simp only [Option.bind_eq_bind, Option.pure_def, hhighS] at ht ⊢
    rw [ht, Option.bind_some, ← hcs]
    exact ite_eq_left_of_eq_true _ _ (eq_true (by rw [hsize]; rfl))
  · rw [htv, zipIdx_map_range, List.map_map, EW.toE_zero, zero_add]
    simp only [Function.comp_def]
    rw [list_sum_map_range (fun b ↦ (eqEval (selectorPoint b highP.size) highP).toE *
      blockE low (f b))]
    set lowL := lowP.toList.map EW.toE with hlowLdef
    set highL := highP.toList.map EW.toE with hhighLdef
    have hlowLlen : lowL.length = L := by simp [lowL, hlowS]
    have hhighLlen : highL.length = H := by simp [highL, hhighS]
    have hsplit : point.toList.map EW.toE = lowL ++ highL := by
      simp only [lowL, highL, lowP, highP, Array.toList_extract, List.extract_eq_take_drop,
        List.drop_zero, ← List.map_append, hn]
      rw [List.take_of_length_le (l := List.drop L point.toList) (by simp), Nat.sub_zero,
        List.take_append_drop]
    have hmle : (bc.map fun w ↦ ofK (K.ofLane w)).length = 2 ^ (lowL ++ highL).length := by
      rw [List.length_map, hlen, List.length_append, hlowLlen, hhighLlen]
      congr 1; omega
    rw [hsplit, multilinearEval_eq _ _ hmle, List.length_append, hlowLlen, hhighLlen,
      show L + H = H + L by omega, pow_add, sum_range_mul]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' := Finset.mem_range.mp hb
    rw [toE_eqEval, toList_map_selectorPoint, hhighS, ← hhighLlen, ← hhighLdef,
      eqEval_selectorPoint, blockE, hfl b hb', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hlowj : (low.getD j 0).toE = eqAt lowL j := by
      rw [← getD_toE, hlowL, eqKernel_getD, hlowLlen, ite_eq_left_of_eq_true _ _ (eq_true hj')]
    have hfj : (f b).getD j 0 = bc.getD (b * 2 ^ L + j) 0 := by
      simp only [hf, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
        hj', ↓reduceIte]
    have hi : b * 2 ^ L + j < bc.length := by
      rw [hlen, show n = H + L by omega, pow_add]
      nlinarith
    have hmj : (bc.map fun w ↦ ofK (K.ofLane w)).getD (b * 2 ^ L + j) 0 =
        ofK (K.ofLane (bc.getD (b * 2 ^ L + j) 0)) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hlowi : eqAt lowL (b * 2 ^ L + j) = eqAt lowL j := by
      rw [eqAt_mod lowL, hlowLlen, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hj']
    rw [hlowj, hfj, hmj, eqAt_append, hlowLlen, hlowi,
      show (b * 2 ^ L + j) / 2 ^ L = b by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos L),
          Nat.div_eq_of_lt hj', zero_add]]
    ring

end NativeVm.Equiv.Prepared
