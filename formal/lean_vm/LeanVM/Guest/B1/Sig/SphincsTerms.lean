/-
  LeanVM.Guest.B1.Sig.SphincsTerms

  `verify_sig_lean_sphincs`'s terms over the digest's bits: on a valuation whose bit names hold
  the bits of a number `N`, the words of the digest's cells, the FORS leaves' and the layers'
  shifts, the windows' spelled values, the sides and the address cells, as the statement's
  numbers of the digest `N`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsTermsDefs
import LeanVM.Guest.B1.Sig.SphincsTermsCheck

/-!
# The digest's terms

Each term is equated with a bit sum by the kernel (`SphincsTermsCheck`), whose word is its number
(`eval_bitsTmE`), and the numbers are the statement's (`spLeafF_bits`, `spLeafL_bits`,
`spTree_bits`: the digest's bytes as `N`'s, `msgBit_eq`, `spIdx_val`). All under `SpBits ρ N`:

* the digest's cells (`sp_cell0`, `sp_cell1`), and `highT` with the second call's low word
  (`sp_highT`);
* the shifts: `sp_vals` (FORS tree `c`'s leaf shifted right by `z`, with the tree's place),
  `sp_lval` (layer `l`'s leaf shifted right by `z`);
* the windows' spelled values (`sp_spelled_fors`, `sp_spelled_layer`) and the sides (`sp_sideT`);
* the address cells (`sp_c1b`, `sp_forsC2`, `sp_rootsAdr`, `sp_layerC1`, `sp_layerC2`,
  `sp_encAdr`, `sp_layerC2s`) and the payloads' first two bytes (`sp_forsIdx`, `sp_layerIdx`), as
  `spC1`, `spC2` and `spAdrsHiBytes` of the statement's addresses.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref LeanVM.Guest.Value
open LeanVM.Protocol.Verifier

@[expose] public section

variable {ρ : SphName → E} {N : ℕ}

/-! ## Words of patterns -/

private theorem lit_eq128 (c : ℕ) : lit c = eOfNat128 c := by
  simp only [lit, word, eOfNat128, K.ofBits_mod]

theorem evA (a b : T) : (Tm.add a b).eval ρ = a.eval ρ + b.eval ρ := rfl

theorem evM (a b : T) : (Tm.mul a b).eval ρ = a.eval ρ * b.eval ρ := rfl

theorem evV (x : SphName) : (vT x).eval ρ = ρ x := rfl

theorem evC (n : ℕ) : (cT n).eval ρ = eOfNat128 n := lit_eq128 n

/-- Disjoint bits: a multiple of `2^s` and a word below `2^s` add to their sum. -/
theorem eOfNat128_add_disj {s q r : ℕ} (hr : r < 2 ^ s) :
    eOfNat128 (2 ^ s * q) + eOfNat128 r = eOfNat128 (2 ^ s * q + r) := by
  rw [← eOfNat128_xor, two_pow_mul_xor hr]

/-! ## Bit sums' numbers -/

theorem BitE.val_lt (x : BitE) : x.val N < 2 := by
  cases x with
  | zero => simp [BitE.val]
  | one => simp [BitE.val]
  | pos p => exact Nat.mod_lt _ (by norm_num)

/-- `x mod 2M` from `x`'s low bit and `x / 2 mod M`. -/
theorem mod_two_mul (x M : ℕ) : x % (2 * M) = x % 2 + 2 * (x / 2 % M) := Nat.mod_mul

theorem bsE_lt : ∀ l : List BitE, bsE N l < 2 ^ l.length
  | [] => by simp [bsE]
  | x :: l => by
    have := bsE_lt l
    have := x.val_lt (N := N)
    simp only [bsE, List.length_cons, pow_succ]
    omega

theorem bsE_append : ∀ l₁ l₂ : List BitE, bsE N (l₁ ++ l₂) = bsE N l₁ + 2 ^ l₁.length * bsE N l₂
  | [], l₂ => by simp [bsE]
  | x :: l₁, l₂ => by
    simp only [List.cons_append, bsE, bsE_append l₁ l₂, List.length_cons, pow_succ]
    ring

theorem bsE_drop : ∀ (z : ℕ) (l : List BitE), bsE N (l.drop z) = bsE N l / 2 ^ z
  | 0, l => by simp
  | z + 1, [] => by simp [bsE]
  | z + 1, x :: l => by
    have := x.val_lt (N := N)
    rw [List.drop_succ_cons, bsE_drop z l, bsE, pow_succ', ← Nat.div_div_eq_div_mul]
    congr 1
    omega

theorem bsE_take : ∀ (m : ℕ) (l : List BitE), bsE N (l.take m) = bsE N l % 2 ^ m
  | 0, l => by simp [bsE, Nat.mod_one]
  | m + 1, [] => by simp [bsE]
  | m + 1, x :: l => by
    have := x.val_lt (N := N)
    rw [List.take_succ_cons, bsE, bsE, bsE_take m l, show 2 ^ (m + 1) = 2 * 2 ^ m from pow_succ' 2 m,
      mod_two_mul]
    congr 1
    · omega
    · congr 2
      omega

theorem bsE_segBits : ∀ (a m : ℕ), bsE N (segBits a m) = N / 2 ^ a % 2 ^ m
  | a, 0 => by simp [segBits, bsE, Nat.mod_one]
  | a, m + 1 => by
    have ih := bsE_segBits (a + 1) m
    simp only [segBits] at ih ⊢
    rw [List.range'_succ, List.map_cons, bsE, ih, BitE.val,
      show 2 ^ (m + 1) = 2 * 2 ^ m from pow_succ' 2 m, mod_two_mul, Nat.div_div_eq_div_mul,
      ← pow_succ]

theorem bsE_segZero : ∀ m : ℕ, bsE N (segZero m) = 0
  | 0 => rfl
  | m + 1 => by simp [segZero, List.replicate_succ, bsE, BitE.val] at *; exact bsE_segZero m

theorem bsE_segConst (K : ℕ) : ∀ m : ℕ, bsE N (segConst K m) = K % 2 ^ m
  | 0 => by simp [segConst, bsE, Nat.mod_one]
  | m + 1 => by
    have ih := bsE_segConst K m
    simp only [segConst] at ih ⊢
    rw [List.range_succ, List.map_append, bsE_append, ih, List.length_map, List.length_range,
      List.map_singleton, bsE, bsE, Nat.mul_zero, Nat.add_zero, pow_succ,
      Nat.mod_mul (a := 2 ^ m) (b := 2)]
    congr 2
    split <;> rename_i h <;> simp only [BitE.val, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_true_eq] at h ⊢ <;> omega

theorem segZero_length (m : ℕ) : (segZero m).length = m := by simp [segZero]

theorem bsE_pad8 (l : List BitE) : bsE N (pad8 l) = bsE N l := by
  rw [pad8, bsE_append, bsE_segZero, Nat.mul_zero, Nat.add_zero]

theorem pad8_length {l : List BitE} (h : l.length ≤ 8) : (pad8 l).length = 8 := by
  simp [pad8, segZero_length]; omega

theorem bsE_map_drop (l : List ℕ) (z : ℕ) :
    bsE N ((l.drop z).map .pos) = bsE N (l.map .pos) / 2 ^ z := by
  rw [List.map_drop, bsE_drop]

theorem bsE_map_take (l : List ℕ) (m : ℕ) :
    bsE N ((l.take m).map .pos) = bsE N (l.map .pos) % 2 ^ m := by
  rw [List.map_take, bsE_take]

/-- The payload's first two bytes of a value of at most 16 bits. -/
theorem bsE_hiSeg (v : List BitE) :
    bsE N (hiSeg v) = bsE N v / 256 % 256 + 2 ^ 8 * (bsE N v % 256) := by
  have h1 : ((v.drop 8).take 8).length ≤ 8 := by simp
  have h2 : (v.take 8).length ≤ 8 := by simp
  rw [hiSeg, bsE_append, bsE_pad8, bsE_pad8, pad8_length h1, bsE_take, bsE_drop, bsE_take]
  norm_num

/-- An address word's cell (`spAdrsMidBytes`), as a number. -/
theorem bsE_c2Seg (tree leaf : List BitE) (type h : ℕ) :
    bsE N (c2Seg tree type leaf h) = bsE N tree / 256 % 256 + 2 ^ 8 * (bsE N tree % 256) +
      2 ^ 40 * (type % 256) + 2 ^ 64 * (bsE N leaf / 256 % 256) + 2 ^ 72 * (bsE N leaf % 256) +
        2 ^ 104 * (h % 256) := by
  have h1 : ((tree.drop 8).take 8).length ≤ 8 := by simp
  have h2 : (tree.take 8).length ≤ 8 := by simp
  have h3 : ((leaf.drop 8).take 8).length ≤ 8 := by simp
  have h4 : (leaf.take 8).length ≤ 8 := by simp
  simp only [c2Seg, bsE_append, List.length_append, pad8_length h1, pad8_length h2, pad8_length h3,
    pad8_length h4, segZero_length, bsE_pad8, bsE_segZero, bsE_segConst, bsE_take, bsE_drop,
    show (segConst type 8).length = 8 by simp [segConst]]
  norm_num

/-! ## Bit sums' words -/

/-- A bit's positions below `n`. -/
def BitE.lt (n : ℕ) : BitE → Prop
  | .pos p => p < n
  | _ => True

theorem spBits_bitN (h : SpBits ρ N) {p : ℕ} (hp : p < 312) :
    ρ (bitN p) = eOfNat (N / 2 ^ p % 2) := by
  rw [bitN, h _ _ (by omega), Nat.div_add_mod]

private theorem eOfNat_bit_mul {v : ℕ} (hv : v < 2) (e : ℕ) :
    eOfNat v * eOfNat128 (2 ^ e) = eOfNat128 (2 ^ e * v) := by
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
  · rw [eOfNat_zero, zero_mul, mul_zero, eOfNat128_zero]
  · rw [eOfNat_one, one_mul, mul_one]

/-- **A bit sum's term is its number.** -/
theorem eval_bitsTmE (h : SpBits ρ N) :
    ∀ (l : List BitE) (e : ℕ), (∀ x ∈ l, x.lt 312) →
      (bitsTmE l e).eval ρ = eOfNat128 (2 ^ e * bsE N l)
  | [], e, _ => by simp [bitsTmE, bsE, Tm.eval, cT, lit_eq128]
  | x :: l, e, hl => by
    have ih := eval_bitsTmE h l (e + 1) fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x List.mem_cons_self
    have hb := x.val_lt (N := N)
    have hlt : 2 ^ e * x.val N < 2 ^ (e + 1) := by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hb (by positivity)
    have key : eOfNat128 (2 ^ e * x.val N) + (bitsTmE l (e + 1)).eval ρ =
        eOfNat128 (2 ^ e * bsE N (x :: l)) := by
      rw [ih, add_comm, eOfNat128_add_disj hlt, bsE]
      congr 1
      ring
    cases x with
    | zero =>
      rw [← key]
      simp [bitsTmE, BitE.val, eOfNat128_zero]
    | one =>
      rw [← key]
      simp [bitsTmE, BitE.val, Tm.eval, cT, lit_eq128]
    | pos p =>
      rw [← key]
      simp only [bitsTmE, Tm.eval, vT, cT, lit_eq128, spBits_bitN h (show p < 312 from hx),
        BitE.val, eOfNat_bit_mul (Nat.mod_lt _ (by norm_num))]

theorem segBits_lt {a m : ℕ} (h : a + m ≤ 312) : ∀ x ∈ segBits a m, x.lt 312 := by
  intro x hx
  simp only [segBits, List.mem_map, List.mem_range'] at hx
  obtain ⟨p, ⟨i, hi, rfl⟩, rfl⟩ := hx
  show a + 1 * i < 312
  omega

theorem segZero_lt (m : ℕ) : ∀ x ∈ segZero m, x.lt 312 := by
  intro x hx
  simp only [segZero, List.mem_replicate] at hx
  rw [hx.2]
  trivial

theorem segConst_lt (K m : ℕ) : ∀ x ∈ segConst K m, x.lt 312 := by
  intro x hx
  simp only [segConst, List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  split <;> trivial

theorem map_at_lt {l : List ℕ} (h : ∀ p ∈ l, p < 312) : ∀ x ∈ l.map BitE.pos, x.lt 312 := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact h p hp

theorem append_lt {l₁ l₂ : List BitE} (h₁ : ∀ x ∈ l₁, x.lt 312) (h₂ : ∀ x ∈ l₂, x.lt 312) :
    ∀ x ∈ l₁ ++ l₂, x.lt 312 := fun x hx => (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

theorem drop_lt {l : List BitE} (h : ∀ x ∈ l, x.lt 312) (z : ℕ) : ∀ x ∈ l.drop z, x.lt 312 :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem take_lt {l : List BitE} (h : ∀ x ∈ l, x.lt 312) (z : ℕ) : ∀ x ∈ l.take z, x.lt 312 :=
  fun x hx => h x (List.mem_of_mem_take hx)

theorem pad8_lt {l : List BitE} (h : ∀ x ∈ l, x.lt 312) : ∀ x ∈ pad8 l, x.lt 312 :=
  append_lt h (segZero_lt _)

theorem hiSeg_lt {l : List BitE} (h : ∀ x ∈ l, x.lt 312) : ∀ x ∈ hiSeg l, x.lt 312 :=
  append_lt (pad8_lt (take_lt (drop_lt h 8) 8)) (pad8_lt (take_lt h 8))

theorem c2Seg_lt {tree leaf : List BitE} (ht : ∀ x ∈ tree, x.lt 312) (hl : ∀ x ∈ leaf, x.lt 312)
    (type h : ℕ) : ∀ x ∈ c2Seg tree type leaf h, x.lt 312 := by
  unfold c2Seg
  repeat' apply append_lt
  all_goals first
    | exact take_lt (drop_lt ht 8) 8 | exact take_lt ht 8
    | exact take_lt (drop_lt hl 8) 8 | exact take_lt hl 8
    | exact segZero_lt _ | exact segConst_lt _ _

theorem fbits_lt {c : ℕ} (hc : c < 28) : ∀ p ∈ fbits c, p < 312 := by
  intro p hp
  simp only [fbits, List.mem_map, List.mem_reverse, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  unfold qpos
  omega

theorem leafBitsL_lt (l : ℕ) : ∀ p ∈ leafBitsL l, p < 312 := by
  intro p hp
  unfold leafBitsL at hp
  split at hp <;> simp only [List.mem_range', List.mem_append] at hp <;> omega

theorem treeBitsL_lt (l : ℕ) : ∀ p ∈ treeBitsL l, p < 312 := by
  intro p hp
  unfold treeBitsL at hp
  split at hp <;> simp only [List.mem_range', List.mem_append, List.not_mem_nil] at hp <;> omega

/-! ## The digest's bytes and bits -/

private theorem bit_eq {x y i j : ℕ} (h : x.testBit i = y.testBit j) :
    x / 2 ^ i % 2 = y / 2 ^ j % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h
  have h1 := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
  have h2 := Nat.mod_two_eq_zero_or_one (y / 2 ^ j)
  by_cases hx : x / 2 ^ i % 2 = 1 <;> simp [hx] at h <;> omega

/-- Byte `k` of the digest is `N`'s. -/
theorem msgByte_eq {k : ℕ} (hk : k < 39) :
    Sphincs.messageDigestByte (spDigestOf N) k = N / 2 ^ (8 * k) % 256 := by
  simp only [Sphincs.messageDigestByte, spDigestOf, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Sphincs.digestByteCount]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_div_two_pow,
    show (256 : ℕ) = 2 ^ 8 by norm_num]
  by_cases hj : j < 8
  · simp [hj, show 8 * k + j < 8 * 39 by omega, Nat.add_comm j]
  · simp [hj]

/-- **Bit `p` of the digest read most significant first is `N`'s bit `qpos p`.** -/
theorem msgBit_eq {p : ℕ} (hp : p < 312) :
    Sphincs.messageDigestBit (spDigestOf N) p = N / 2 ^ qpos p % 2 := by
  rw [Sphincs.messageDigestBit, msgByte_eq (by omega)]
  apply bit_eq
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show (256 : ℕ) = 2 ^ 8 by norm_num]
  simp only [show 7 - p % 8 < 8 by omega, decide_true, Bool.true_and, qpos]
  congr 1
  omega

/-- The fold of bits, most significant first, as a bit sum. -/
private theorem foldl_bsE (c : ℕ) : ∀ n,
    (List.range n).foldl (fun v j => 2 * v + N / 2 ^ qpos (10 * c + j) % 2) 0 =
      bsE N (((List.range n).reverse.map fun j => qpos (10 * c + j)).map .pos)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_bsE c n, List.reverse_append, List.map_append,
      List.map_append]
    simp only [List.foldl_cons, List.foldl_nil, List.reverse_singleton, List.map_cons, List.map_nil,
      List.singleton_append, bsE, BitE.val]
    ring

/-- **FORS tree `c`'s leaf is the bit sum of its positions.** -/
theorem spLeafF_bits (c : Sphincs.ForsTreeIndex) : spLeafF N c = bsE N ((fbits c.val).map .pos) := by
  have hc : c.val < 28 := c.isLt
  have e : (List.range 10).foldl (fun v j => 2 * v + Sphincs.messageDigestBit (spDigestOf N)
      (10 * c.val + j)) 0 =
      (List.range 10).foldl (fun v j => 2 * v + N / 2 ^ qpos (10 * c.val + j) % 2) 0 := by
    refine List.foldl_ext _ _ _ fun v j hj => ?_
    rw [msgBit_eq (by simp at hj; omega)]
  have hlt := bsE_lt (N := N) ((fbits c.val).map .pos)
  simp only [List.length_map, fbits, List.length_reverse, List.length_range] at hlt
  rw [spLeafF, Sphincs.digestForsLeaves, Sphincs.forsLeafOfNat]
  simp only [Sphincs.forsTreeHeight]
  rw [e, foldl_bsE, Nat.mod_eq_of_lt (by simpa [fbits] using hlt)]
  rfl

theorem spLeafF_lt (c : Sphincs.ForsTreeIndex) : spLeafF N c < 2 ^ 10 := by
  rw [spLeafF_bits]
  simpa [fbits] using bsE_lt (N := N) ((fbits c.val).map .pos)

/-- Byte `k` of `N`. -/
def spB (N k : ℕ) : ℕ := N / 2 ^ (8 * k) % 256

theorem spB_lt (N k : ℕ) : spB N k < 256 := Nat.mod_lt _ (by norm_num)

/-- **The index the digest picks**: byte `35`'s low two bits, bytes `36` and `37` (the tree), then
byte `38` (the bottom leaf). -/
theorem spIdx_val : (spIdx N).val =
    2 ^ 24 * (spB N 35 % 4) + 2 ^ 16 * spB N 36 + 2 ^ 8 * spB N 37 + spB N 38 := by
  have e : ∀ k, k < 39 → Sphincs.messageDigestByte (spDigestOf N) k = spB N k :=
    fun k hk => msgByte_eq hk
  simp only [spIdx, Sphincs.digestIndex, Sphincs.messageDigestBigEndian, Sphincs.forsMessageByteCount,
    Sphincs.treeIndexByteCount, Sphincs.leafIndexByteCount, show List.range 3 = [0, 1, 2] from rfl,
    show List.range 1 = [0] from rfl, List.foldl_cons, List.foldl_nil, Nat.reduceAdd]
  rw [e 35 (by norm_num), e 36 (by norm_num), e 37 (by norm_num), e 38 (by norm_num)]
  have := spB_lt N 35
  have := spB_lt N 36
  have := spB_lt N 37
  have := spB_lt N 38
  norm_num
  omega

theorem map_range'_pos (a m : ℕ) : (List.range' a m).map BitE.pos = segBits a m := rfl

theorem segBits_length (a m : ℕ) : (segBits a m).length = m := by simp [segBits]

theorem bsE_seg280 : bsE N (segBits 280 2) = spB N 35 % 4 := by
  rw [bsE_segBits, spB, Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 256),
    show 8 * 35 = 280 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl]

theorem bsE_seg288 : bsE N (segBits 288 8) = spB N 36 := by
  rw [bsE_segBits, spB, show 8 * 36 = 288 from rfl, show (2 : ℕ) ^ 8 = 256 from rfl]

theorem bsE_seg296 : bsE N (segBits 296 8) = spB N 37 := by
  rw [bsE_segBits, spB, show 8 * 37 = 296 from rfl, show (2 : ℕ) ^ 8 = 256 from rfl]

theorem bsE_seg304 : bsE N (segBits 304 8) = spB N 38 := by
  rw [bsE_segBits, spB, show 8 * 38 = 304 from rfl, show (2 : ℕ) ^ 8 = 256 from rfl]

theorem spLeafL_val0 : spLeafL N 0 = spB N 38 := by
  have hi := spIdx_val (N := N)
  have := spB_lt N 38
  rw [show spLeafL N 0 = (spIdx N).val / 2 ^ 0 % 2 ^ 8 from rfl, hi]
  norm_num
  omega

theorem spLeafL_val1 : spLeafL N 1 = spB N 37 := by
  have hi := spIdx_val (N := N)
  have := spB_lt N 37
  have := spB_lt N 38
  rw [show spLeafL N 1 = (spIdx N).val / 2 ^ 8 % 2 ^ 8 from rfl, hi]
  norm_num
  omega

theorem spLeafL_val2 : spLeafL N 2 = 2 ^ 8 * (spB N 35 % 4) + spB N 36 := by
  have hi := spIdx_val (N := N)
  have := spB_lt N 36
  have := spB_lt N 37
  have := spB_lt N 38
  rw [show spLeafL N 2 = (spIdx N).val / 2 ^ 16 % 2 ^ 10 from rfl, hi]
  norm_num
  omega

/-- **Layer `l`'s leaf is the bit sum of its positions.** -/
theorem spLeafL_bits (l : Sphincs.Layer) : spLeafL N l = bsE N ((leafBitsL l.val).map .pos) := by
  obtain ⟨l, hl⟩ := l
  change l < 3 at hl
  interval_cases l
  · rw [show (⟨0, hl⟩ : Sphincs.Layer) = 0 from rfl, spLeafL_val0]
    show _ = bsE N (segBits 304 8)
    rw [bsE_seg304]
  · rw [show (⟨1, hl⟩ : Sphincs.Layer) = 1 from rfl, spLeafL_val1]
    show _ = bsE N (segBits 296 8)
    rw [bsE_seg296]
  · rw [show (⟨2, hl⟩ : Sphincs.Layer) = 2 from rfl, spLeafL_val2]
    show _ = bsE N (segBits 288 8 ++ segBits 280 2)
    rw [bsE_append, bsE_seg288, bsE_seg280, segBits_length]
    ring

/-- The bottom tree: byte `35`'s low two bits, bytes `36` and `37`. -/
theorem spTree_val0 : spTree N 0 = 2 ^ 16 * (spB N 35 % 4) + 2 ^ 8 * spB N 36 + spB N 37 := by
  have hi := spIdx_val (N := N)
  have := spB_lt N 38
  rw [show spTree N 0 = (spIdx N).val / 2 ^ 8 from rfl, hi]
  norm_num
  omega

/-- The middle tree: the top leaf. -/
theorem spTree_val1 : spTree N 1 = 2 ^ 8 * (spB N 35 % 4) + spB N 36 := by
  have hi := spIdx_val (N := N)
  have := spB_lt N 37
  have := spB_lt N 38
  rw [show spTree N 1 = (spIdx N).val / 2 ^ 16 from rfl, hi]
  norm_num
  omega

/-- The top tree: zero. -/
theorem spTree_val2 : spTree N 2 = 0 := by
  have hi := spIdx_val (N := N)
  have := spB_lt N 36
  have := spB_lt N 37
  have := spB_lt N 38
  rw [show spTree N 2 = (spIdx N).val / 2 ^ 26 from rfl, hi]
  norm_num
  omega

/-- **Layer `l`'s tree is the bit sum of its positions.** -/
theorem spTree_bits (l : Sphincs.Layer) : spTree N l = bsE N ((treeBitsL l.val).map .pos) := by
  obtain ⟨l, hl⟩ := l
  change l < 3 at hl
  interval_cases l
  · rw [show (⟨0, hl⟩ : Sphincs.Layer) = 0 from rfl, spTree_val0]
    show _ = bsE N (segBits 296 8 ++ segBits 288 8 ++ segBits 280 2)
    rw [bsE_append, bsE_append, bsE_seg280, bsE_seg288, bsE_seg296, List.length_append,
      segBits_length, segBits_length]
    ring
  · rw [show (⟨1, hl⟩ : Sphincs.Layer) = 1 from rfl, spTree_val1]
    show _ = bsE N (segBits 288 8 ++ segBits 280 2)
    rw [bsE_append, bsE_seg280, bsE_seg288, segBits_length]
    ring
  · rw [show (⟨2, hl⟩ : Sphincs.Layer) = 2 from rfl, spTree_val2]
    rfl

theorem layerHeightN_eq (l : Sphincs.Layer) : layerHeightN l.val = Sphincs.layerHeight l := by
  fin_cases l <;> rfl

theorem spLeafL_lt (l : Sphincs.Layer) : spLeafL N l < 2 ^ Sphincs.layerHeight l := by
  rw [spLeafL_bits]
  have := bsE_lt (N := N) ((leafBitsL l.val).map .pos)
  obtain ⟨l, hl⟩ := l
  change l < 3 at hl
  interval_cases l <;> simpa [leafBitsL, Sphincs.layerHeight] using this

/-! ## The terms -/

variable (h : SpBits ρ N)
include h

/-- **FORS tree `c`'s leaf shifted right by `z`, with the tree's place.** -/
theorem sp_vals (c : Sphincs.ForsTreeIndex) {z : ℕ} (hz : z < 10) :
    (vals (10 * c.val + z)).eval ρ = lit (c.val * 2 ^ (10 - z) + spLeafF N c / 2 ^ z) := by
  have hc : c.val < 28 := c.isLt
  have hlt : ∀ x ∈ fidxBits c.val z, x.lt 312 :=
    append_lt (map_at_lt fun p hp => fbits_lt hc p (List.mem_of_mem_drop hp)) (segConst_lt _ _)
  rw [Tm.eval_eq_of_affEq (chk_vals c.val hc z hz) ρ, eval_bitsTmE h _ _ hlt, fidxBits, bsE_append,
    bsE_map_drop, ← spLeafF_bits, bsE_segConst, List.length_map, List.length_drop,
    show (fbits c.val).length = 10 by simp [fbits], Nat.mod_eq_of_lt (show c.val < 2 ^ 5 by omega),
    lit_eq128]
  congr 1
  ring

/-- **Layer `l`'s leaf shifted right by `z`.** -/
theorem sp_lval (l : Sphincs.Layer) {z : ℕ} (hz : z < Sphincs.layerHeight l) :
    (lval (layerOff l.val + z)).eval ρ = lit (spLeafL N l / 2 ^ z) := by
  rw [Tm.eval_eq_of_affEq (chk_lval l.val l.isLt z (by rw [layerHeightN_eq]; exact hz)) ρ,
    eval_bitsTmE h _ _ (map_at_lt fun p hp => leafBitsL_lt _ p (List.mem_of_mem_drop hp)),
    bsE_map_drop, ← spLeafL_bits, lit_eq128, pow_zero, one_mul]

/-- **A FORS window's spelled value**: the leaf's bits of the window. -/
theorem sp_spelled_fors (c : Sphincs.ForsTreeIndex) {w : ℕ} (hw : w < 3) :
    (spelledT vals (10 * c.val) c.val 10 w).eval ρ = lit (spLeafF N c / 2 ^ (3 * w) % 2 ^ winBits 10 w) := by
  have hc : c.val < 28 := c.isLt
  rw [Tm.eval_eq_of_affEq (chk_spelled_fors c.val hc w hw) ρ,
    eval_bitsTmE h _ _ (map_at_lt fun p hp =>
      fbits_lt hc p (List.mem_of_mem_drop (List.mem_of_mem_take hp))),
    bsE_map_take, bsE_map_drop, ← spLeafF_bits, lit_eq128, pow_zero, one_mul]

/-- **A layer window's spelled value**: the leaf's bits of the window. -/
theorem sp_spelled_layer (l : Sphincs.Layer) {w : ℕ} (hw : w < 3) :
    (spelledT lval (layerOff l.val) 0 (layerHeightN l.val) w).eval ρ =
      lit (spLeafL N l / 2 ^ (3 * w) % 2 ^ winBits (layerHeightN l.val) w) := by
  rw [Tm.eval_eq_of_affEq (chk_spelled_layer l.val l.isLt w hw) ρ,
    eval_bitsTmE h _ _ (map_at_lt fun p hp =>
      leafBitsL_lt _ p (List.mem_of_mem_drop (List.mem_of_mem_take hp))),
    bsE_map_take, bsE_map_drop, ← spLeafL_bits, lit_eq128, pow_zero, one_mul]

/-- **A layer's side**: its leaf's low bit. -/
theorem sp_sideT (l : Sphincs.Layer) : (sideT l.val).eval ρ = lit (spLeafL N l % 2) := by
  rw [Tm.eval_eq_of_affEq (chk_side l.val l.isLt) ρ,
    eval_bitsTmE h _ _ (map_at_lt fun p hp => leafBitsL_lt _ p (List.mem_of_mem_take hp)),
    bsE_map_take, ← spLeafL_bits, lit_eq128, pow_zero, one_mul, pow_one]

omit h in
theorem eval_addE (a : T) (w : E) : (addE a w).eval ρ = a.eval ρ + w := by
  unfold addE
  cases hw : eEqb w 0
  · rfl
  · rw [eEqb_sound hw]
    simp

omit h in
theorem mdByte_snd (i : ℕ) : (mdByte i).2 = eOfNat128 (placeN i) := by
  simp only [mdByte, placeN]
  split_ifs <;> simp [lit_eq128, eOfNat128_emulN, eOfNat128_zero]

omit h in
theorem mdCell_snd (f : ℕ) : ∀ n, (mdCell f n).2 = eOfNat128 (placeSum f n)
  | 0 => by simp [mdCell, placeSum, eOfNat128_zero]
  | n + 1 => by
    simp only [mdCell, placeSum, eOfNat128_xor, mdCell_snd f n, mdByte_snd]

omit h in
private theorem eval_cell (f n : ℕ) :
    (addE (mdCell f n).1 (mdCell f n).2).eval ρ =
      (Tm.add (mdCell f n).1 (cT (placeSum f n))).eval ρ := by
  rw [eval_addE, mdCell_snd, evA, evC]

/-- **The first call's first cell**: `N`'s low 128 bits. -/
theorem sp_cell0 : (addE (mdCell 0 16).1 (mdCell 0 16).2).eval ρ = eOfNat128 (N % 2 ^ 128) := by
  rw [eval_cell, Tm.eval_eq_of_affEq chk_cell0 ρ,
    eval_bitsTmE h _ _ (segBits_lt (a := 0) (m := 128) (by norm_num)),
    bsE_segBits]
  simp

/-- **The first call's second cell**: `N`'s bits from `128`. -/
theorem sp_cell1 :
    (addE (mdCell 16 16).1 (mdCell 16 16).2).eval ρ = eOfNat128 (N / 2 ^ 128 % 2 ^ 128) := by
  rw [eval_cell, Tm.eval_eq_of_affEq chk_cell1 ρ,
    eval_bitsTmE h _ _ (segBits_lt (a := 128) (m := 128) (by norm_num)),
    bsE_segBits]
  simp

/-- **`high`**: the second call's cell plus its low word rebuilt from the digest's bits and the
unused byte `u`, times `Y_INV`. -/
theorem sp_highT {u : ℕ} (hu : ρ .unByte = eOfNat u) (hu' : u < 256) :
    highT.eval ρ = (ρ .d1 + eOfNat (N / 2 ^ 256 % 2 ^ 56 + 2 ^ 56 * u)) * lit (2 ^ 64 + 2) := by
  have hY := Tm.eval_eq_of_affEq chk_high ρ
  have hb : (bitsTmE (segBits 256 56) 0).eval ρ = eOfNat128 (N / 2 ^ 256 % 2 ^ 56) := by
    rw [eval_bitsTmE h _ _ (segBits_lt (a := 256) (m := 56) (by norm_num)), bsE_segBits, pow_zero,
      one_mul]
  have hu2 : ρ .unByte * eOfNat128 (2 ^ 56) = eOfNat128 (2 ^ 56 * u) := by
    rw [hu, eOfNat128_of_lt (show (2 : ℕ) ^ 56 < 2 ^ 64 by norm_num), mul_comm,
      eOfNat_two_pow_mul (by omega), eOfNat128_of_lt (by omega)]
  have hlo : N / 2 ^ 256 % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by positivity)
  have hr : highRestT.eval ρ = treeT.eval ρ + (lval 0).eval ρ * eOfNat128 (2 ^ 48) +
      ρ .unByte * eOfNat128 (2 ^ 56) := by
    rw [highRestT, evA, evA, evM, evM, evV, evC, evC]
  rw [evA, evA, evC, hr, evA, evM, evV, evC, hb, hu2] at hY
  have hin : (mdCell 32 3).1.eval ρ + eOfNat128 (placeSum 32 3) + treeT.eval ρ +
      (lval 0).eval ρ * eOfNat128 (2 ^ 48) + eOfNat128 (2 ^ 56 * u) =
      eOfNat (N / 2 ^ 256 % 2 ^ 56 + 2 ^ 56 * u) := by
    have e1 : (mdCell 32 3).1.eval ρ + eOfNat128 (placeSum 32 3) + treeT.eval ρ +
        (lval 0).eval ρ * eOfNat128 (2 ^ 48) + eOfNat128 (2 ^ 56 * u) =
        (mdCell 32 3).1.eval ρ + eOfNat128 (placeSum 32 3) +
          (treeT.eval ρ + (lval 0).eval ρ * eOfNat128 (2 ^ 48) + eOfNat128 (2 ^ 56 * u)) := by
      ring
    have e2 : N / 2 ^ 256 % 2 ^ 56 + 2 ^ 56 * u = 2 ^ 56 * u + N / 2 ^ 256 % 2 ^ 56 := by ring
    rw [e1, hY, add_comm, eOfNat128_add_disj hlo, ← e2, eOfNat128_of_lt (by omega)]
  have hT : highT.eval ρ = (ρ .d1 + ((((mdCell 32 3).1.eval ρ + (mdCell 32 3).2) + treeT.eval ρ) +
      (lval 0).eval ρ * eOfNat128 (2 ^ 48) + ρ .unByte * eOfNat128 (2 ^ 56))) *
        eOfNat128 (2 ^ 64 + 2) := by
    rw [show highT = .mul (.add (vT .d1) (.add (.add (.add (addE (mdCell 32 3).1 (mdCell 32 3).2)
        treeT) (.mul (lval 0) (cT (2 ^ 48)))) (.mul (vT .unByte) (cT (2 ^ 56))))) (cT (2 ^ 64 + 2))
        from rfl, evM, evA, evV, evA, evA, evA, eval_addE, evM, evM, evV, evC, evC, evC]
  rw [hT, mdCell_snd, hu2, hin, ← lit_eq128 (2 ^ 64 + 2)]

/-- **The bottom layer's `c1`**: `PK.seed`'s tail with the bottom tree's high byte. -/
theorem sp_c1b {seed : BitVec 144} (ht : ρ .seedTail = eOfNat128 (seed.toNat / 2 ^ 128)) :
    c1b.eval ρ = spC1 seed 0 (spTree N 0) := by
  have hs : seed.toNat / 2 ^ 128 < 2 ^ 120 := by have := seed.isLt; omega
  have e : bsE N (segZero 120 ++ segBits 280 2) = 2 ^ 120 * (spB N 35 % 4) := by
    rw [bsE_append, bsE_segZero, segZero_length, bsE_seg280]
    norm_num
  have hl : ∀ x ∈ segZero 120 ++ segBits 280 2, x.lt 312 :=
    append_lt (segZero_lt 120) (segBits_lt (a := 280) (m := 2) (by norm_num))
  have hb := eval_bitsTmE h _ 0 hl
  rw [e, pow_zero, one_mul] at hb
  have hc : c1b.eval ρ = ρ .seedTail + eOfNat128 (2 ^ 120 * (spB N 35 % 4)) := by
    rw [Tm.eval_eq_of_affEq chk_c1b ρ, evA, evV, hb]
  rw [hc, ht, add_comm, eOfNat128_add_disj hs, spC1, ofLE_spAdrsLoBytes, spTree_val0]
  refine congrArg eOfNat128 ?_
  have := spB_lt N 36
  have := spB_lt N 37
  norm_num
  omega

/-- An address word's cell of the statement's tree and leaf. -/
private theorem eval_c2 {tree leaf : List BitE} (ht : ∀ x ∈ tree, x.lt 312)
    (hl : ∀ x ∈ leaf, x.lt 312) (hlen : leaf.length ≤ 16) {type hh : ℕ} (htype : type < 256)
    (hh' : hh < 256) :
    (bitsTmE (c2Seg tree type leaf hh) 0).eval ρ = spC2 (bsE N tree % 2 ^ 16) type (bsE N leaf) hh := by
  have hL : bsE N leaf < 2 ^ 16 :=
    lt_of_lt_of_le (bsE_lt leaf) (Nat.pow_le_pow_right (by norm_num) hlen)
  rw [eval_bitsTmE h _ _ (c2Seg_lt ht hl _ _), bsE_c2Seg, spC2, ofLE_spAdrsMidBytes, pow_zero, one_mul]
  congr 1
  rw [Nat.mod_eq_of_lt htype, Nat.mod_eq_of_lt hh']
  have hA : ∀ x : ℕ, x % 2 ^ 16 / 256 % 256 = x / 256 % 256 := fun x => by
    rw [show (2 : ℕ) ^ 16 = 65536 by norm_num]; omega
  have hB : ∀ x : ℕ, x % 2 ^ 16 % 256 = x % 256 := fun x => by
    rw [show (2 : ℕ) ^ 16 = 65536 by norm_num]; omega
  rw [hA, hB]
  ring

omit h in
private theorem spC2_mod (tree type leaf hh : ℕ) :
    spC2 (tree % 2 ^ 16) type leaf hh = spC2 tree type leaf hh := by
  simp only [spC2, ofLE_spAdrsMidBytes]
  congr 1
  rw [show (2 : ℕ) ^ 16 = 65536 by norm_num]
  omega

omit h in
private theorem leafBitsL_len (l : ℕ) : ((leafBitsL l).map BitE.pos).length ≤ 16 := by
  unfold leafBitsL; split <;> simp

/-- **FORS's address cells**: the bottom tree, type `FORS_TREE`, the bottom leaf, height `h'`. -/
theorem sp_forsC2 {h' : ℕ} (hh : h' ≤ 10) :
    (forsC2 h').eval ρ = spC2 (spTree N 0) 3 (spLeafL N 0) h' := by
  rw [Tm.eval_eq_of_affEq (chk_forsC2 h' (by omega)) ρ,
    eval_c2 h (map_at_lt (treeBitsL_lt 0)) (map_at_lt (leafBitsL_lt 0)) (leafBitsL_len 0)
      (by norm_num) (by omega), spC2_mod, spTree_bits 0, spLeafL_bits 0]
  rfl

/-- **The roots' address cell**: the bottom tree, type `FORS_ROOTS`, the bottom leaf. -/
theorem sp_rootsAdr : (Tm.add (.add t2b keyb) (cT (2 ^ 42))).eval ρ = spC2 (spTree N 0) 4 (spLeafL N 0) 0 := by
  rw [Tm.eval_eq_of_affEq chk_roots ρ,
    eval_c2 h (map_at_lt (treeBitsL_lt 0)) (map_at_lt (leafBitsL_lt 0)) (leafBitsL_len 0)
      (by norm_num) (by norm_num), spC2_mod, spTree_bits 0, spLeafL_bits 0]
  rfl

/-- **Layer `l`'s key's address cell**: its tree, type `WOTS_HASH`, its leaf. -/
theorem sp_layerC2 (l : Sphincs.Layer) :
    (layerC2 l.val).eval ρ = spC2 (spTree N l) 0 (spLeafL N l) 0 := by
  rw [Tm.eval_eq_of_affEq (chk_layerC2 l.val l.isLt) ρ,
    eval_c2 h (map_at_lt (treeBitsL_lt _)) (map_at_lt (leafBitsL_lt _)) (leafBitsL_len _)
      (by norm_num) (by norm_num), spC2_mod, spTree_bits, spLeafL_bits]

/-- **Layer `l`'s encoding's address cell**: type `7`. -/
theorem sp_encAdr (l : Sphincs.Layer) :
    (Tm.add (layerC2 l.val) (cT 7696581394432)).eval ρ = spC2 (spTree N l) 7 (spLeafL N l) 0 := by
  rw [Tm.eval_eq_of_affEq (chk_enc l.val l.isLt) ρ,
    eval_c2 h (map_at_lt (treeBitsL_lt _)) (map_at_lt (leafBitsL_lt _)) (leafBitsL_len _)
      (by norm_num) (by norm_num), spC2_mod, spTree_bits, spLeafL_bits]

/-- **Layer `l`'s nodes' address cells**: its tree, type `TREE`, height `z`. -/
theorem sp_layerC2s (l : Sphincs.Layer) {z : ℕ} (h1 : 1 ≤ z) (h2 : z ≤ layerHeightN l.val) :
    (layerC2s l.val z).eval ρ = spC2 (spTree N l) 2 0 z := by
  have hz : z < 11 := by fin_cases l <;> simp [layerHeightN] at h2 <;> omega
  rw [Tm.eval_eq_of_affEq (chk_layerC2s l.val l.isLt z hz) ρ,
    eval_c2 h (map_at_lt (treeBitsL_lt _)) (by simp) (by simp) (by norm_num) (by omega), spC2_mod,
    spTree_bits]
  rfl

/-- **Layer `l`'s `c1`**: `PK.seed`'s tail, the layer and its tree's high byte. -/
theorem sp_layerC1 {seed : BitVec 144} (ht : ρ .seedTail = eOfNat128 (seed.toNat / 2 ^ 128))
    (l : Sphincs.Layer) : (layerC1 l.val).eval ρ = spC1 seed l (spTree N l) := by
  have hs : seed.toNat / 2 ^ 128 < 2 ^ 40 := by have := seed.isLt; omega
  have := spB_lt N 36
  obtain ⟨l, hl⟩ := l
  change l < 3 at hl
  interval_cases l
  · exact sp_c1b h ht
  · show (layerC1 1).eval ρ = spC1 seed 1 (spTree N 1)
    rw [show layerC1 1 = .add tailT (cT (1 * 2 ^ 40)) from rfl, evA, tailT, evV, evC, ht,
      show (1 : ℕ) * 2 ^ 40 = 2 ^ 40 * 1 by norm_num, add_comm, eOfNat128_add_disj hs, spC1,
      ofLE_spAdrsLoBytes, spTree_val1]
    congr 1
    norm_num
    omega
  · show (layerC1 2).eval ρ = spC1 seed 2 (spTree N 2)
    rw [show layerC1 2 = .add tailT (cT (2 * 2 ^ 40)) from rfl, evA, tailT, evV, evC, ht,
      show (2 : ℕ) * 2 ^ 40 = 2 ^ 40 * 2 by norm_num, add_comm, eOfNat128_add_disj hs, spC1,
      ofLE_spAdrsLoBytes, spTree_val2]
    congr 1
    norm_num
    omega

/-- **FORS tree `c`'s node index at height `z`**, the payload's first two bytes. -/
theorem sp_forsIdx (c : Sphincs.ForsTreeIndex) {z : ℕ} (hz : z ≤ 10) :
    (forsIdx c.val z).eval ρ =
      eOfNat128 (ofLE (spAdrsHiBytes (Sphincs.forsTreeIndex c z (spLeafF N c / 2 ^ z)))) := by
  have hc : c.val < 28 := c.isLt
  have hlt : ∀ x ∈ fidxBits c.val z, x.lt 312 :=
    append_lt (map_at_lt fun p hp => fbits_lt hc p (List.mem_of_mem_drop hp)) (segConst_lt _ _)
  rw [Tm.eval_eq_of_affEq (chk_forsIdx c.val hc z (by omega)) ρ, eval_bitsTmE h _ _ (hiSeg_lt hlt),
    bsE_hiSeg, fidxBits, bsE_append, bsE_map_drop, ← spLeafF_bits, bsE_segConst, List.length_map,
    List.length_drop, show (fbits c.val).length = 10 by simp [fbits],
    Nat.mod_eq_of_lt (show c.val < 2 ^ 5 by omega), ofLE_spAdrsHiBytes, Sphincs.forsTreeIndex,
    Sphincs.forsTreeHeight, pow_zero, one_mul]
  congr 1
  rw [show spLeafF N c / 2 ^ z + 2 ^ (10 - z) * c.val = c.val * 2 ^ (10 - z) + spLeafF N c / 2 ^ z by
    ring]
  ring

/-- **Layer `l`'s node index at height `z`**, the payload's first two bytes. -/
theorem sp_layerIdx (l : Sphincs.Layer) {z : ℕ} (hz : z ≤ layerHeightN l.val) :
    (layerIdx l.val z).eval ρ = eOfNat128 (ofLE (spAdrsHiBytes (spLeafL N l / 2 ^ z))) := by
  have hz' : z < 11 := by fin_cases l <;> simp [layerHeightN] at hz <;> omega
  rw [Tm.eval_eq_of_affEq (chk_layerIdx l.val l.isLt z hz' hz) ρ,
    eval_bitsTmE h _ _ (hiSeg_lt (map_at_lt fun p hp => leafBitsL_lt _ p (List.mem_of_mem_drop hp))),
    bsE_hiSeg, bsE_map_drop, ← spLeafL_bits, ofLE_spAdrsHiBytes, pow_zero, one_mul]
  congr 1
  ring

end
end LeanVM.Guest.B1.Sig
