module

public import FieldAsm.Common.Inv

/-!
# The `K` inverse's tables, checked

Word `256 j + i` of `powers.bin` is `power j i`, which the kernel checks once.

Squaring is linear over GF(2), so `r` squarings are a 64 by 64 bit matrix, the list of the images of the monomials.

The squaring's columns are monomials reduced, and the runs' matrices are products of matrices.

Each row of sixteen words of a table is the image of a nibble by four columns.
-/

public section

namespace FieldAsm

open LeanVM.Parameters LeanVM.Fast.Field FieldAsm.Statement

/-- `K.powTwoPow` by `r` on a lane read as a number. -/
private def frob (r n : Nat) : Nat := (K.powTwoPow ⟨n.toUInt64⟩ r).lane.toNat

/-- `frob` is additive. -/
private theorem frob_xor (r a b : Nat) : frob r (a ^^^ b) = frob r a ^^^ frob r b := by
  rw [frob, Nat.toUInt64_eq, UInt64.ofNat_xor, show (⟨UInt64.ofNat a ^^^ UInt64.ofNat b⟩ : K) =
    ⟨UInt64.ofNat a⟩ + ⟨UInt64.ofNat b⟩ from rfl, powTwoPow_add, lane_add, UInt64.toNat_xor]
  rfl

/-- `frob` of zero. -/
private theorem frob_zero (r : Nat) : frob r 0 = 0 := by
  rw [frob, show (⟨(0 : Nat).toUInt64⟩ : K) = 0 from rfl, powTwoPow_zero_left]
  rfl

/-- `frob` is a 64-bit word. -/
private theorem frob_lt (r n : Nat) : frob r n < 2 ^ 64 := UInt64.toNat_lt _

/-- `r` squarings, then `s`. -/
theorem powTwoPow_powTwoPow (a : K) (r s : Nat) : K.powTwoPow (K.powTwoPow a r) s = K.powTwoPow a (r + s) := by
  induction r generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ r ih => rw [Nat.add_right_comm]; exact ih (a * a)

/-- `r` squarings, then `s`, as `frob`. -/
private theorem frob_frob (r s n : Nat) : frob s (frob r n) = frob (r + s) n := by
  rw [frob, frob, Nat.toUInt64_eq, UInt64.ofNat_toNat, frob, powTwoPow_powTwoPow]

/-- The image of `v`'s low bits by the matrix of columns `M`. -/
private def linApply : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, v => Nat.xor (Nat.mul c (Nat.mod v 2)) (linApply cs (Nat.div v 2))

/-- `v = v_0 + 2 (v / 2)`, moved up `k` bits. -/
private theorem shiftLeft_split (v k : Nat) : v <<< k = (v % 2) <<< k ^^^ (v / 2) <<< (k + 1) := by
  have hm (j : Nat) : (v % 2).testBit j = (decide (j < 1) && v.testBit j) := by
    rw [show v % 2 = v % 2 ^ 1 from rfl, Nat.testBit_mod_two_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_div_two, hm]
  rcases Nat.lt_or_ge i k with h | h
  · simp [show ¬ k ≤ i by omega, show ¬ k + 1 ≤ i by omega]
  · rcases Nat.eq_or_lt_of_le h with rfl | h'
    · simp [show ¬ k + 1 ≤ k by omega]
    · simp [h, show k + 1 ≤ i by omega, show ¬ i - k < 1 by omega, show i - (k + 1) + 1 = i - k by omega]

/-- The matrix whose columns are the images of the monomials from `x^k` maps `v` to the image of `v x^k`. -/
private theorem linApply_eq (r : Nat) :
    ∀ (M : List Nat) (k v : Nat), (∀ t < M.length, M.getD t 0 = frob r (2 ^ (k + t))) → v < 2 ^ M.length →
      linApply M v = frob r (v <<< k)
  | [], k, v, _, hv => by
    rw [show v = 0 by simp at hv; omega, Nat.zero_shiftLeft, frob_zero]
    rfl
  | c :: cs, k, v, hM, hv => by
    have hcs : ∀ t < cs.length, cs.getD t 0 = frob r (2 ^ (k + 1 + t)) := fun t ht => by
      rw [show k + 1 + t = k + (t + 1) by omega, ← hM (t + 1) (by simp; omega)]
      simp
    have hv' : v / 2 < 2 ^ cs.length := by
      rw [List.length_cons, Nat.pow_succ] at hv
      omega
    show c * (v % 2) ^^^ linApply cs (v / 2) = _
    rw [linApply_eq r cs (k + 1) (v / 2) hcs hv', shiftLeft_split v k, frob_xor]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · rw [h, Nat.mul_zero, Nat.zero_shiftLeft, frob_zero]
    · rw [h, Nat.mul_one, Nat.one_shiftLeft, ← Nat.add_zero k, ← hM 0 (by simp)]
      rfl

/-- The 64 columns of `K.powTwoPow` by `r`. -/
private def Cols (r : Nat) (M : List Nat) : Prop := M.length = 64 ∧ ∀ t < 64, M.getD t 0 = frob r (2 ^ t)

/-- The product of two matrices, `A` after `B`. -/
private def compose (A B : List Nat) : List Nat := B.map (linApply A)

/-- The product of the matrices of `s` and `r` squarings is the matrix of `r + s`. -/
private theorem compose_cols {r s : Nat} {A B : List Nat} (hA : Cols s A) (hB : Cols r B) :
    Cols (r + s) (compose A B) := by
  refine ⟨by rw [compose, List.length_map, hB.1], fun t ht => ?_⟩
  have hA' : ∀ t < A.length, A.getD t 0 = frob s (2 ^ (0 + t)) := fun t ht => by
    rw [Nat.zero_add]; exact hA.2 t (hA.1 ▸ ht)
  have hBt := hB.2 t ht
  have htB : t < B.length := hB.1 ▸ ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htB, Option.getD_some] at hBt
  rw [compose, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem htB, Option.map_some,
    Option.getD_some, hBt, linApply_eq s A 0 _ hA' (hA.1 ▸ frob_lt r _), Nat.shiftLeft_zero, frob_frob]

/-- The square of `x^t`: `x^(2t)` reduced. -/
private def sqMono (t : Nat) : Nat :=
  let x := (BitVec.ofNat 64 (2 ^ t)).zeroExtend 128 <<< t
  (reduceBV (high x) (low x)).toNat

/-- The carry-less product by `x^t`: a shift by `t`. -/
private theorem clmul_twoPow (a : BitVec 64) (t : Nat) (ht : t < 64) :
    BitVec.clmul a (BitVec.ofNat 64 (2 ^ t)) = a.zeroExtend 128 <<< t := by
  have hb : (BitVec.ofNat 64 (2 ^ t)).zeroExtend 128 = (1 : BitVec 128) <<< t := by
    have h64 : 2 ^ t < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) ht
    have h128 : 2 ^ t < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    show 2 ^ t % 2 ^ 64 % 2 ^ 128 = 1 <<< t % 2 ^ 128
    rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h128]
  have h1 : clmulWide 64 a (1 : BitVec 128) 0 = a.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [getLsbD_clmulWide_one, BitVec.getLsbD_setWidth]
    by_cases h : k < 64
    · simp [h, hk]
    · simp [h, BitVec.getLsbD_of_ge a k (by omega)]
  rw [clmul_eq_clmulWide, hb, clmulWide_shiftLeft, h1]

/-- The squaring's column `t` is `sqMono t`. -/
private theorem sqMono_eq (t : Nat) (ht : t < 64) : sqMono t = frob 1 (2 ^ t) := by
  rw [frob, show K.powTwoPow ⟨(2 ^ t : Nat).toUInt64⟩ 1 = ⟨(2 ^ t : Nat).toUInt64⟩ * ⟨(2 ^ t : Nat).toUInt64⟩ from rfl,
    ← UInt64.toNat_toBitVec, lane_mul]
  have hX : (((2 ^ t : Nat).toUInt64 : UInt64)).toBitVec = BitVec.ofNat 64 (2 ^ t) := rfl
  rw [sqMono, hX, clmul_twoPow _ t ht]

/-- The squaring's matrix. -/
private def m1 : List Nat := (List.range 64).map sqMono
/-- Two squarings. -/
private def m2 : List Nat := compose m1 m1

/-- Three squarings. -/
private def m3 : List Nat := compose m1 m2

/-- Four squarings. -/
private def m4 : List Nat := compose m2 m2

/-- Seven squarings, table `0`'s run. -/
private def m7 : List Nat := compose m4 m3

/-- Eight squarings. -/
private def m8 : List Nat := compose m1 m7

/-- Fifteen squarings, table `1`'s run. -/
private def m15 : List Nat := compose m8 m7

/-- Sixteen squarings. -/
private def m16 : List Nat := compose m1 m15

/-- Thirty-one squarings, table `2`'s run. -/
private def m31 : List Nat := compose m16 m15

/-- `m1` is the squaring's matrix. -/
private theorem cols_m1 : Cols 1 m1 := by
  refine ⟨by simp [m1], fun t ht => ?_⟩
  rw [m1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some,
    sqMono_eq t ht]

/-- `m7` is the matrix of seven squarings. -/
private theorem cols_m7 : Cols 7 m7 :=
  have h2 : Cols (1 + 1) m2 := compose_cols (r := 1) (s := 1) cols_m1 cols_m1
  have h3 : Cols (2 + 1) m3 := compose_cols (r := 2) (s := 1) cols_m1 h2
  have h4 : Cols (2 + 2) m4 := compose_cols (r := 2) (s := 2) h2 h2
  compose_cols (r := 3) (s := 4) h4 h3

/-- `m15` is the matrix of fifteen squarings. -/
private theorem cols_m15 : Cols 15 m15 :=
  have h8 : Cols (7 + 1) m8 := compose_cols (r := 7) (s := 1) cols_m1 cols_m7
  compose_cols (r := 7) (s := 8) h8 cols_m7

/-- `m31` is the matrix of thirty-one squarings. -/
private theorem cols_m31 : Cols 31 m31 :=
  have h16 : Cols (15 + 1) m16 := compose_cols (r := 15) (s := 1) cols_m1 cols_m15
  compose_cols (r := 15) (s := 16) h16 cols_m15

/-- Words `n` to `15` of a row, from the head of `ws`, are the images of their nibbles by the four columns `c`. -/
private def rowOK (c : List Nat) : Nat → List Nat → Bool
  | n, [] => Nat.ble 16 n
  | n, w :: ws => Nat.ble 16 n || (Nat.beq w (linApply c n) && rowOK c (n + 1) ws)

/-- A row `rowOK` accepts holds the images of its nibbles. -/
private theorem rowOK_eq (c : List Nat) :
    ∀ (ws : List Nat) (n : Nat), rowOK c n ws = true → ∀ i, n ≤ i → i < 16 → ws.getD (i - n) 0 = linApply c i
  | [], n, h, i, hn, hi => by
    simp only [rowOK, Nat.ble_eq] at h
    omega
  | w :: ws, n, h, i, hn, hi => by
    simp only [rowOK, Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with h | ⟨hw, hrest⟩
    · omega
    · rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · rw [Nat.sub_self, List.getD_cons_zero, hw]
      · rw [show i - n = i - (n + 1) + 1 by omega, List.getD_cons_succ]
        exact rowOK_eq c ws (n + 1) hrest i hlt hi

/-- Each row of sixteen words of `ws` is the image of its nibbles by the next four columns of `M`. -/
private def checkRows : List Nat → List Nat → Bool
  | c0 :: c1 :: c2 :: c3 :: M, ws => rowOK [c0, c1, c2, c3] 0 ws && checkRows M (ws.drop 16)
  | _, _ => true

/-- Rows `checkRows` accepts hold the images of their nibbles, row `p` from monomial `k + 4 p`. -/
private theorem checkRows_eq (r : Nat) :
    ∀ (q : Nat) (M ws : List Nat) (k : Nat), M.length = 4 * q →
      (∀ t < M.length, M.getD t 0 = frob r (2 ^ (k + t))) → checkRows M ws = true →
        ∀ i < 16 * q, ws.getD i 0 = frob r ((i % 16) <<< (k + 4 * (i / 16)))
  | 0, _, _, _, _, _, _, i, hi => absurd hi (by omega)
  | _ + 1, [], _, _, hl, _, _, _, _ | _ + 1, [_], _, _, hl, _, _, _, _ | _ + 1, [_, _], _, _, hl, _, _, _, _
  | _ + 1, [_, _, _], _, _, hl, _, _, _, _ => by simp at hl <;> omega
  | q + 1, c0 :: c1 :: c2 :: c3 :: M, ws, k, hl, hM, hc, i, hi => by
    simp only [checkRows, Bool.and_eq_true] at hc
    obtain ⟨hrow, hrest⟩ := hc
    have hrow := rowOK_eq _ ws 0 hrow
    rcases Nat.lt_or_ge i 16 with h | h
    · have h4 : ∀ t < [c0, c1, c2, c3].length, [c0, c1, c2, c3].getD t 0 = frob r (2 ^ (k + t)) := fun t ht => by
        rw [← hM t (by simp at ht ⊢; omega)]
        match t, ht with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      have hwi := hrow i (Nat.zero_le i) h
      rw [Nat.sub_zero] at hwi
      rw [hwi, linApply_eq r _ k i h4 (by simp; omega), Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.mul_zero,
        Nat.add_zero]
    · have hM' : ∀ t < M.length, M.getD t 0 = frob r (2 ^ (k + 4 + t)) := fun t ht => by
        rw [show k + 4 + t = k + (t + 4) by omega, ← hM (t + 4) (by simp; omega)]
        simp
      have hi' := checkRows_eq r q M (ws.drop 16) (k + 4) (by simp at hl; omega) hM' hrest (i - 16) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, show 16 + (i - 16) = i by omega,
        ← List.getD_eq_getElem?_getD, show (i - 16) % 16 = i % 16 by omega,
        show k + 4 + 4 * ((i - 16) / 16) = k + 4 * (i / 16) by omega] at hi'
      exact hi'

/-- The three tables of `powers.bin` against the matrices of their runs. -/
private def tablesOK : Bool :=
  checkRows m7 Code.powers && checkRows m15 (Code.powers.drop 256) && checkRows m31 (Code.powers.drop 512)

/-- The kernel's check of the three tables. -/
private theorem tablesOK_eq : tablesOK = true := by decide +kernel

/-- `powers.bin` holds three tables of 256 words. -/
theorem powers_length : Code.powers.length = 768 := by decide +kernel

/-- Word `256 j + i` of `powers.bin` is `power j i`. -/
theorem powers_getD (j : Fin 3) (i : Nat) (hi : i < 256) :
    Code.powers.getD (256 * j.val + i) 0 = (power j i).lane.toNat := by
  have hlane : ((i % 16) <<< (4 * (i / 16))).toUInt64 = (i % 16).toUInt64 <<< (4 * (i / 16)).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat_of_lt' (n := i % 16) (by unfold UInt64.size; omega),
      UInt64.toNat_ofNat_of_lt' (n := 4 * (i / 16)) (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (a := 4 * (i / 16)) (by omega)]
  have htable (M ws : List Nat) (hM : Cols (powerRuns j) M) (hc : checkRows M ws = true) :
      ws.getD i 0 = (power j i).lane.toNat := by
    rw [checkRows_eq (powerRuns j) 16 M ws 0 hM.1 (fun t ht => by rw [Nat.zero_add]; exact hM.2 t (hM.1 ▸ ht)) hc i
      (by omega), Nat.zero_add, frob, hlane]
    rfl
  have hT := tablesOK_eq
  simp only [tablesOK, Bool.and_eq_true] at hT
  obtain ⟨⟨h0, h1⟩, h2⟩ := hT
  have hdrop (d : Nat) : (Code.powers.drop d).getD i 0 = Code.powers.getD (d + i) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  match j with
  | 0 => rw [Fin.val_zero, Nat.mul_zero, Nat.zero_add]; exact htable _ _ cols_m7 h0
  | 1 => rw [← htable _ _ cols_m15 h1, hdrop]; rfl
  | 2 => rw [← htable _ _ cols_m31 h2, hdrop]; rfl

end FieldAsm

/-- From `base`, word `256 j + i` is `power j i`. -/
theorem FieldAsm.Statement.Powers.word {m : Mem 64} {base : BitVec 64} (h : Powers m base) (j : Fin 3) (i : Nat)
    (hi : i < 256) :
    Mem.loadInt m (base + BitVec.ofNat 64 (8 * (256 * j.val + i))) 8 =
      some ((FieldAsm.power j i).lane.toNat : Int) := by
  rw [← FieldAsm.powers_getD j i hi]
  exact h _ (by rw [FieldAsm.powers_length]; omega)
