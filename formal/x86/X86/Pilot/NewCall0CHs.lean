module

public import X86.Pilot.NewCall0CRpl
public import X86.Pilot.LayoutOfTau
public import X86.Pilot.ImageFacts

/-!
# `New_call`: the heights and the stack's words

`layout::sizes`' heights (`hsM`: `max(log2_ceil(rows[k]), floors[k])`) and the stack's words after `c` tables
(`wsum`), as the code computes them: `log2_ceil` as `64 - clz(v - 1, saturated)` (`lc_clz`), `sizes`' value once
every check passes (`sizes_some`), the replay's failure on `stack_log` above 30 (`rpl_sl`). The floors' and the
stacked widths' tables from the image (`fl_word`, `sw_word`).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Model.Sponge X86.Pilot.NewCall0CModel

@[expose] public section

/-- Height `k`: `max(log2_ceil(rows[k]), floors[k])`. -/
def hsM (z : RVKc.Strm) (k : Nat) : Nat := max (lc (annLo z (k + 1))) (floors.getD k 0)

/-- The stack's words: `3 << log_memory`, the bytecode's, the Keccak slots', then the first `c` tables'. -/
def wsum (P : CP) (c : Nat) : Nat :=
  3 * 2 ^ annLo P.z 0 + 2 ^ (Nat.log2 P.bl - 4) + 2 ^ (hsM P.z 5 + 6) +
    ((List.range c).map fun k => stackedW.getD k 0 * 2 ^ hsM P.z k).sum

/-! ## `log2_ceil` -/

theorem bitLenF_eq : ∀ k n, n < 2 ^ k → RVKc.bitLenF k n = if n = 0 then 0 else n.log2 + 1
  | 0, n, h => by
    rw [Nat.pow_zero] at h
    rw [show n = 0 by omega]
    rfl
  | k + 1, n, h => by
    simp only [RVKc.bitLenF]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, Nat.add_right_cancel_iff]
      rw [bitLenF_eq k (n / 2) (by rw [Nat.pow_succ] at h; omega)]
      by_cases h1 : n / 2 = 0
      · simp only [h1, ↓reduceIte]
        rw [show n = 1 by omega]
        rfl
      · simp only [h1, ↓reduceIte]
        rw [Nat.log2_def n]
        simp only [show 2 ≤ n by omega, ↓reduceIte]

/-- `log2_ceil` of a `u64`. -/
theorem lc_eq {v : Nat} (h : v < 2 ^ 64) : lc v = if v - 1 = 0 then 0 else (v - 1).log2 + 1 :=
  bitLenF_eq 128 (v - 1) (by omega)

theorem lc_le {v : Nat} (h : v ≤ 2 ^ 30) : lc v ≤ 30 := by
  rw [lc_eq (by omega)]
  split
  · omega
  · have := (Nat.log2_lt (n := v - 1) (by omega)).mpr (show v - 1 < 2 ^ 30 by omega)
    omega

/-- **`log2_ceil` by `lzcnt`**: `64 - clz(v - 1, saturated)`. -/
theorem lc_clz (x : BitVec 64) :
    (BitVec.ofNat 64 64 - (if x.ult (BitVec.ofNat 64 1) then 0#64 else x - BitVec.ofNat 64 1).clz).toNat =
      lc x.toNat := by
  rw [lc_eq x.isLt]
  by_cases h1 : x.toNat ≤ 1
  · have e : (if x.ult (BitVec.ofNat 64 1) then 0#64 else x - BitVec.ofNat 64 1) = 0#64 := by
      by_cases hx : x.toNat = 0
      · have : x = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hx)
        subst this
        decide
      · have : x = 1#64 := BitVec.eq_of_toNat_eq (by simp; omega)
        subst this
        decide
    rw [e]
    simp only [show x.toNat - 1 = 0 by omega, ↓reduceIte]
    decide
  · have hu : x.ult (BitVec.ofNat 64 1) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      omega
    have hs : (x - BitVec.ofNat 64 1).toNat = x.toNat - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hne : x - BitVec.ofNat 64 1 ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [hs] at this
      simp at this
      omega
    simp only [hu, Bool.false_eq_true, ↓reduceIte, show ¬(x.toNat - 1 = 0) by omega]
    have hc := LayoutOf.clz_log2 hne
    have hl := LayoutOf.clz_lt hne
    rw [hs] at hc
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-! ## The heights and the words -/

theorem floors_le : ∀ k < 6, floors.getD k 0 ≤ 9 := by decide

theorem hsM_le {z : RVKc.Strm} (hck : ∀ k < 6, annLo z (k + 1) ≤ 2 ^ 30) {k : Nat} (hk : k < 6) : hsM z k ≤ 30 := by
  have := lc_le (hck k hk)
  have := floors_le k hk
  unfold hsM
  omega

theorem wsum_succ (P : CP) (c : Nat) : wsum P (c + 1) = wsum P c + stackedW.getD c 0 * 2 ^ hsM P.z c := by
  simp only [wsum, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem stackedW_le : ∀ k < 6, stackedW.getD k 0 ≤ 28 := by decide

/-- The words stay below `2 ^ 40`. -/
theorem wsum_le {P : CP} (hlm : annLo P.z 0 ≤ 30) (hlb : Nat.log2 P.bl ≤ 34) (hck : ∀ k < 6, annLo P.z (k + 1) ≤ 2 ^ 30)
    {c : Nat} (hc : c ≤ 6) : wsum P c ≤ 3 * 2 ^ 30 + 2 ^ 30 + 2 ^ 36 + c * (28 * 2 ^ 30) := by
  induction c with
  | zero =>
    have e1 := Nat.pow_le_pow_right (n := 2) (by decide) hlm
    have e2 := Nat.pow_le_pow_right (n := 2) (by decide) (show Nat.log2 P.bl - 4 ≤ 30 by omega)
    have e3 := Nat.pow_le_pow_right (n := 2) (by decide) (show hsM P.z 5 + 6 ≤ 36 by
      have := hsM_le hck (k := 5) (by decide); omega)
    simp only [wsum, List.range_zero, List.map_nil, List.sum_nil]
    omega
  | succ c ih =>
    rw [wsum_succ]
    have e := Nat.pow_le_pow_right (n := 2) (by decide) (hsM_le hck (k := c) (by omega))
    have := stackedW_le c (by omega)
    have := Nat.mul_le_mul this e
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

/-! ## `sizes` and the replay -/

theorem rows_all {z : RVKc.Strm} (hck : ∀ k < 6, annLo z (k + 1) ≤ 2 ^ 30) :
    ((List.range 6).map fun k => annLo z (k + 1)).all (· ≤ 2 ^ 30) = true := by
  simp only [List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
  rintro _ ⟨k, hk, rfl⟩
  exact hck k hk

/-- **`sizes` once every check passes**: `stack_log = max(16, log2_ceil(words))`, the heights. -/
theorem sizes_some {P : CP} (hp : P.bl ≠ 0 ∧ 2 ^ Nat.log2 P.bl = P.bl) (hlm : 1 ≤ annLo P.z 0 ∧ annLo P.z 0 ≤ 30)
    (hck : ∀ k < 6, annLo P.z (k + 1) ≤ 2 ^ 30) (hlb : 4 ≤ Nat.log2 P.bl ∧ Nat.log2 P.bl ≤ 34) :
    sizes P.bl (annLo P.z 0) ((List.range 6).map fun k => annLo P.z (k + 1)) =
      some ⟨annLo P.z 0, Nat.log2 P.bl - 4, max 16 (lc (wsum P 6)), (List.range 6).map (hsM P.z)⟩ := by
  simp only [sizes, eq_true hp, not_true_eq_false, ↓reduceIte, eq_true hlm.1, eq_true hlm.2, eq_true (rows_all hck),
    eq_true hlb.1, eq_true hlb.2, and_self]
  rfl

section
variable [XHostV]

/-- **`stack_log` above 30**: the replay fails. -/
theorem rpl_sl {P : CP} {s : Sponge} (hL : 8 ≤ P.z.L) (hz : ∀ k < 8, RVKc.c1 P.z k = 0)
    (hr : 1 ≤ annLo P.z 7 ∧ annLo P.z 7 ≤ 4) (hp : P.bl ≠ 0 ∧ 2 ^ Nat.log2 P.bl = P.bl)
    (hlm : 1 ≤ annLo P.z 0 ∧ annLo P.z 0 ≤ 30) (hck : ∀ k < 6, annLo P.z (k + 1) ≤ 2 ^ 30)
    (hlb : 4 ≤ Nat.log2 P.bl ∧ Nat.log2 P.bl ≤ 34) (h : 30 < lc (wsum P 6)) : rpl P s = none := by
  have e : nsN P.z 8 (s, 0, 0) = some (SkipScalars.absN P.z.d P.z.b s 0 8, 8, 0) :=
    nsN_absN P.z s 0 8 0 (by omega)
  have hz' : ∀ k ∈ List.range 8, RVKc.c1 P.z k = 0 := fun k hk => hz k (List.mem_range.mp hk)
  have hn : ¬(16 ≤ max 16 (lc (wsum P 6)) ∧ max 16 (lc (wsum P 6)) ≤ 30) := by omega
  unfold rpl
  rw [e]
  simp only [Option.bind_eq_bind, Option.bind_some, eq_true hz', eq_true hr, not_true_eq_false, ↓reduceIte,
    sizes_some hp hlm hck hlb, hn, not_false_eq_true]

/-! ## The tables -/

/-- `TABLE_LOG_FLOORS`' and the stacked widths' bytes, eight a word. -/
def flB : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]
def swB : List UInt8 := [13, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0,
  0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0]

omit [XHostV] in
theorem words_of {d : DataMem} {a : BitVec 64} {bs : List UInt8} {vs : List Nat} (h : BytesAt d a bs)
    (hl : bs.length = 48)
    (hv : ∀ k < 6, BitVec.ofNat 64 (Nat.ofBytes ((bs.drop (8 * k)).take 8)) = BitVec.ofNat 64 (vs.getD k 0)) :
    ∀ k < 6, word d (a + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (vs.getD k 0) := fun k hk =>
  (ImageFacts.word_of_bytesAt (h.drop (8 * k)) (by rw [List.length_drop]; omega)).trans (hv k hk)

/-- **The floors' table**. -/
theorem fl_word {m : MachineData} (h : X86.Code.ImageLoaded m) :
    ∀ k < 6, word m.dmem (KeccakF.tbl fL + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (floors.getD k 0) :=
  words_of (bs := flB) (Loaded.bytesAt h (by decide +kernel)) (by decide) (by decide)

/-- **The stacked widths' table**. -/
theorem sw_word {m : MachineData} (h : X86.Code.ImageLoaded m) :
    ∀ k < 6, word m.dmem (KeccakF.tbl swL + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (stackedW.getD k 0) :=
  words_of (bs := swB) (Loaded.bytesAt h (by decide +kernel)) (by decide) (by decide)

end

end

end X86.Pilot.NewCall0CCuts
