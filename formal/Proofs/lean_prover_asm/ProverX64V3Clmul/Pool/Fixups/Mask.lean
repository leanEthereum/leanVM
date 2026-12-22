module

public import Elf.X64.Sym

/-!
# A byte mask's value (x86-64)

The probe of a hashbrown group compares its 16 control bytes with a byte (`VPCMPEQB`) and gathers
the comparisons' top bits (`VPMOVMSKB`): the executor's `movmskB 16 (cmpeqBLanes 2 a b)`.
`movmsk_cmpeq_testBit`: bit `q` of its value is set exactly when `q < 16` and byte `q` of the
lanes `a` and `b` are equal (`byteV`).
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- Byte `q` of the lanes `ls` in `env`. -/
def byteV [Kraken.Labels] (env : Env) (ls : List Sym) (q : Nat) : Nat :=
  ((vlaneAt ls (q / 8)).eval env).toNat / 2 ^ (8 * (q % 8)) % 256

end

public section

variable [Kraken.Labels] {env : Env}

theorem eval_laneByte (ls : List Sym) (q : Nat) :
    (laneByte ls q).eval env = BitVec.ofNat 64 (byteV env ls q) := by
  simp only [laneByte, eval_mkBytes, Sym.bytesOf, byteV]

theorem byteV_lt (ls : List Sym) (q : Nat) : byteV env ls q < 256 := Nat.mod_lt _ (by decide)

/-- An or-fold of a list's values. -/
theorem eval_foldl_or (F : Nat → Sym) :
    ∀ (l : List Nat) (a : Sym), (l.foldl (fun acc p ↦ mkBin .or .W64 acc (F p)) a).eval env =
      l.foldl (fun v p ↦ v ||| (F p).eval env) (a.eval env)
  | [], _ => rfl
  | p :: l, a => by
    simp only [List.foldl_cons]
    rw [eval_foldl_or F l]
    simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64]

omit [Kraken.Labels] in
theorem getLsbD_foldl_or (G : Nat → BitVec 64) (q : Nat) :
    ∀ (l : List Nat) (v : BitVec 64), (l.foldl (fun v p ↦ v ||| G p) v).getLsbD q =
      (v.getLsbD q || l.any fun p ↦ (G p).getLsbD q)
  | [], v => by simp
  | p :: l, v => by
    simp only [List.foldl_cons, List.any_cons]
    rw [getLsbD_foldl_or G q l, BitVec.getLsbD_or, Bool.or_assoc]

omit [Kraken.Labels] in
/-- A bit `c < 2`, shifted left by `s`. -/
theorem getLsbD_bit_shl {c s q : Nat} (hc : c < 2) (hs : s < 64) :
    ((BitVec.ofNat 64 c) <<< s).getLsbD q = (decide (q = s) && c.testBit 0) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases h : q = s
  · subst h
    simp [hs]
  · have : c.testBit (q - s) = false ∨ q < s := by
      rcases Nat.lt_or_ge q s with h' | h'
      · exact .inr h'
      · have h2 : (2 : Nat) ^ 1 ≤ 2 ^ (q - s) := Nat.pow_le_pow_right (by decide) (by omega)
        exact .inl (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc h2))
    rcases this with h1 | h1 <;> simp [h, h1]

omit [Kraken.Labels] in
theorem shiftCount_lit {p : Nat} (hp : p < 64) : shiftCount .W64 (BitVec.ofNat 64 p) = p := by
  simp only [shiftCount, shiftMask, toNat_low, BitVec.toNat_ofNat, Width.bits]
  rw [show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **`VPMOVMSKB`'s bits**: bit `q` of `movmskB n ls` is the top bit of byte `q`, for `q < n`. -/
theorem movmskB_getLsbD {n : Nat} (hn : n ≤ 64) (ls : List Sym) (q : Nat) :
    ((movmskB n ls).eval env).getLsbD q = (decide (q < n) && (byteV env ls q).testBit 7) := by
  unfold movmskB
  rw [eval_foldl_or, getLsbD_foldl_or]
  simp only [Sym.eval, BitVec.getLsbD_ofNat, Nat.zero_testBit, Bool.and_false, Bool.false_or]
  have hG : ∀ p ∈ List.range n, ((mkBin .shl .W64 (mkBin .shr .W64 (laneByte ls p) (.lit 7))
      (.lit p)).eval env).getLsbD q = (decide (q = p) && (byteV env ls p).testBit 7) := by
    intro p hp
    have hp : p < n := List.mem_range.mp hp
    simp only [eval_mkBin, eval_laneByte, BinOp.apply, low_W64, ext_W64, Sym.eval]
    rw [shiftCount_lit (by decide), shiftCount_lit (by omega)]
    have hb := byteV_lt (env := env) ls p
    have hsh : (BitVec.ofNat 64 (byteV env ls p)).ushiftRight 7 =
        BitVec.ofNat 64 (byteV env ls p / 2 ^ 7) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (BitVec.ofNat 64 (byteV env ls p)).ushiftRight 7 =
        BitVec.ofNat 64 (byteV env ls p) >>> 7 from rfl, BitVec.toNat_ushiftRight,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsh, getLsbD_bit_shl (by omega) (by omega), Nat.testBit_div_two_pow, Nat.zero_add]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, h⟩
    rw [hG p hp] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h7⟩ := h
    exact ⟨List.mem_range.mp hp, h7⟩
  · rintro ⟨hq, h7⟩
    exact ⟨q, List.mem_range.mpr hq, by rw [hG q (List.mem_range.mpr hq)]; simp [h7]⟩

omit [Kraken.Labels] in
/-- `0xff` shifted left by `s`: bits `s` to `s + 7`. -/
theorem getLsbD_ff_shl {s i : Nat} (hi : i < 64) :
    ((BitVec.ofNat 64 255) <<< s).getLsbD i = decide (s ≤ i ∧ i < s + 8) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
    Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor <;> intro <;> omega

omit [Kraken.Labels] in
theorem testBit7_of_getLsbD {L : BitVec 64} {t : Nat} :
    (L.toNat / 2 ^ (8 * t) % 256).testBit 7 = L.getLsbD (8 * t + 7) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    BitVec.getLsbD, show 7 + 8 * t = 8 * t + 7 by omega]
  simp

/-- **`VPCMPEQB`'s bytes**: the top bit of byte `q < 16` of `cmpeqBLanes 2 a b` is set exactly when
byte `q` of `a` and `b` are equal. -/
theorem cmpeq_testBit7 (a b : List Sym) {q : Nat} (hq : q < 16) :
    (byteV env (cmpeqBLanes 2 a b) q).testBit 7 = decide (byteV env a q = byteV env b q) := by
  have hj : q / 8 < 2 := by omega
  have ht : q % 8 < 8 := Nat.mod_lt _ (by decide)
  have hlane : vlaneAt (cmpeqBLanes 2 a b) (q / 8) = assembleLane (cmpeqByteSym a b) (q / 8) := by
    simp [vlaneAt, cmpeqBLanes, mkLanes, hj]
  simp only [byteV, hlane]
  rw [testBit7_of_getLsbD, assembleLane, eval_foldl_or, getLsbD_foldl_or]
  simp only [Sym.eval, BitVec.getLsbD_ofNat, Nat.zero_testBit, Bool.and_false, Bool.false_or]
  -- Byte `t'` of the lane: `0xff` or `0`, by the comparison of byte `8 j + t'`.
  have hc : ∀ p, (cmpeqByteSym a b p).eval env = BitVec.ofNat 64
      (if byteV env a p = byteV env b p then 255 else 0) := by
    intro p
    simp only [cmpeqByteSym, eval_mkIte, eval_mkCmp, eval_laneByte, CmpOp.apply, low_W64]
    by_cases h : byteV env a p = byteV env b p
    · simp [h]; rfl
    · have : BitVec.ofNat 64 (byteV env a p) ≠ BitVec.ofNat 64 (byteV env b p) := by
        intro he
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (Nat.lt_trans (byteV_lt a p) (by decide)),
          Nat.mod_eq_of_lt (Nat.lt_trans (byteV_lt b p) (by decide))] at this
        exact h this
      simp [h, this]; rfl
  have hG : ∀ t' ∈ List.range 8, ((mkBin .shl .W64 (cmpeqByteSym a b (8 * (q / 8) + t'))
      (.lit (8 * t'))).eval env).getLsbD (8 * (q % 8) + 7) =
      (decide (t' = q % 8) && decide (byteV env a q = byteV env b q)) := by
    intro t' ht'
    have ht' : t' < 8 := List.mem_range.mp ht'
    simp only [eval_mkBin, BinOp.apply, low_W64, ext_W64, Sym.eval, hc]
    rw [shiftCount_lit (by omega)]
    by_cases he : byteV env a (8 * (q / 8) + t') = byteV env b (8 * (q / 8) + t')
    · simp only [he, ↓reduceIte]
      rw [getLsbD_ff_shl (by omega)]
      by_cases htt : t' = q % 8
      · subst htt
        rw [show 8 * (q / 8) + q % 8 = q by omega] at he
        simp [he]
      · simp only [htt, decide_false, Bool.false_and, decide_eq_false_iff_not, not_and]
        omega
    · simp only [he, ↓reduceIte, BitVec.zero_shiftLeft, BitVec.getLsbD_zero]
      by_cases htt : t' = q % 8
      · subst htt
        rw [show 8 * (q / 8) + q % 8 = q by omega] at he
        simp [he]
      · simp [htt]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨t', ht', h⟩
    rw [hG t' ht'] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  · intro h
    have h' : byteV env a q = byteV env b q := of_decide_eq_true h
    exact ⟨q % 8, List.mem_range.mpr ht, by rw [hG _ (List.mem_range.mpr ht)]; simp [h']⟩

/-- **The probe's byte mask**: bit `q` of `movmskB 16 (cmpeqBLanes 2 a b)` is set exactly when
`q < 16` and bytes `q` of `a` and `b` are equal. -/
theorem movmsk_cmpeq_getLsbD (a b : List Sym) (q : Nat) :
    ((movmskB 16 (cmpeqBLanes 2 a b)).eval env).getLsbD q =
      (decide (q < 16) && decide (byteV env a q = byteV env b q)) := by
  rw [movmskB_getLsbD (by decide)]
  by_cases hq : q < 16
  · rw [cmpeq_testBit7 a b hq]
  · simp [hq]

/-- The mask is below `2 ^ 16`. -/
theorem movmsk_cmpeq_lt (a b : List Sym) :
    ((movmskB 16 (cmpeqBLanes 2 a b)).eval env).toNat < 2 ^ 16 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
  have := movmsk_cmpeq_getLsbD (env := env) a b i
  rw [BitVec.getLsbD] at this
  rw [this]
  simp only [Bool.and_eq_false_iff]
  exact .inl (by simp; omega)

end

end ProverX64V3Clmul.Pool.Fixups
