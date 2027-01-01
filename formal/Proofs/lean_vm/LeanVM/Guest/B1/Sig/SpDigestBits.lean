/-
  LeanVM.Guest.B1.Sig.SpDigestBits

  The digest's bits the check's dispatches spell, as numbers: the constants `verify_lean_sphincs`
  adds to the digest's two cells, and the index and the FORS leaf indices the digest's first 27
  bytes give.
-/

module

public import LeanVM.Guest.B1.Sig.SpToNat
public import LeanVM.Guest.B1.Sig.Bytes
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The digest's bits

Read the digest's first 27 bytes as one big-endian number `T` (`HashSig.ofBigEndian`), 216 bits. It is 39
fields (`spE`, `spN`): FORS tree `c`'s low half (step `2 c`) and high half (step `2 c + 1`), five
bits each, from `T`'s bit `46` up (the leaf is `32 high + low`), then the bottom leaf (step `34`),
the middle leaf (step `35`) and the top leaf's three windows of `7`, `7` and `6` bits (steps `36`
to `38`). `T`'s bits `5` to `7`, `33` to `45` are unused. Step `s`'s dispatch adds to digest cell
`q` the constant `spCst s k q` of its value `k`: its value's bits at their places in the cell
(`spPlace`, `spCst_place`, checked for every step, value and cell). The cells are the constants'
sums with the hinted bits no window reads (`J`), which `T`'s used bits do not see
(`sp_field_nat`), so each field of `T` is its step's value, the FORS leaf indices are
`32 high + low` and the index the windows' (`sp_md_nat`).
-/

namespace LeanVM.Guest.B1.Sig

open Sphincs

@[expose] public section

/-! ## `XOR` of numbers -/

/-- The `XOR` of numbers. -/
def xorL (l : List ℕ) : ℕ := l.foldr (· ^^^ ·) 0

theorem xorL_append (a b : List ℕ) : xorL (a ++ b) = xorL a ^^^ xorL b := by
  induction a with
  | nil => simp [xorL]
  | cons x a ih => simp only [List.cons_append, xorL, List.foldr_cons] at ih ⊢; rw [ih, Nat.xor_assoc]

theorem xorL_range_succ (c : ℕ → ℕ) (n : ℕ) :
    xorL ((List.range (n + 1)).map c) = xorL ((List.range n).map c) ^^^ c n := by
  rw [List.range_succ, List.map_append, xorL_append]
  simp [xorL]

/-- Zeros past `a` add nothing. -/
theorem xorL_range_skip (c : ℕ → ℕ) (a : ℕ) : ∀ m, (∀ j, a ≤ j → j < a + m → c j = 0) →
    xorL ((List.range (a + m)).map c) = xorL ((List.range a).map c)
  | 0, _ => rfl
  | m + 1, h => by
    rw [← Nat.add_assoc, xorL_range_succ, xorL_range_skip c a m (fun j h1 h2 => h j h1 (by omega)),
      h (a + m) (by omega) (by omega), Nat.xor_zero]

theorem testBit_xorL_map {α : Type} (l : List α) (f : α → ℕ) (r : ℕ) :
    (xorL (l.map f)).testBit r = l.foldr (fun t b => (f t).testBit r ^^ b) false := by
  induction l with
  | nil => simp [xorL]
  | cons a l ih =>
    rw [List.map_cons, xorL, List.foldr_cons, Nat.testBit_xor, ← xorL, ih, List.foldr_cons]

/-- An `XOR` of bits of which at most `t0`'s may be set. -/
theorem foldr_xor_unique {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (g : α → Bool)
    (t0 : α) (h : ∀ t ∈ l, t ≠ t0 → g t = false) :
    l.foldr (fun t b => g t ^^ b) false = (decide (t0 ∈ l) && g t0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, ih hl' fun t ht hne => h t (List.mem_cons_of_mem a ht) hne]
    by_cases hat : a = t0
    · subst hat
      simp [ha]
    · rw [h a List.mem_cons_self hat]
      simp [Ne.symm hat]

theorem foldr_congr_mem {α β : Type} {l : List α} {f g : α → β → β} {z : β}
    (h : ∀ a ∈ l, ∀ b, f a b = g a b) : l.foldr f z = l.foldr g z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih fun a' ha' => h a' (List.mem_cons_of_mem a ha'),
      h a List.mem_cons_self]

theorem xorL_lt {l : List ℕ} {n : ℕ} (h : ∀ x ∈ l, x < 2 ^ n) : xorL l < 2 ^ n := by
  induction l with
  | nil => exact Nat.two_pow_pos n
  | cons a l ih =>
    exact Nat.xor_lt_two_pow (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-! ## The fields -/

/-- Step `s`'s field of `T`, its low bit. -/
def spE (s : ℕ) : ℕ :=
  if s < 34 then 206 - 10 * (s / 2) + 5 * (s % 2)
  else if s = 34 then 0 else if s = 35 then 8 else if s = 36 then 13 else if s = 37 then 20 else 27

/-- Step `s`'s field's width. -/
def spN (s : ℕ) : ℕ := if s < 34 then 5 else if s = 36 then 7 else if s = 37 then 7 else if s = 38 then 6 else 5

theorem spField_fits : ∀ s < 39, spE s + spN s ≤ 216 := by decide +kernel

theorem spField_disjoint : ∀ s < 39, ∀ s' < 39, s < s' →
    spE s + spN s ≤ spE s' ∨ spE s' + spN s' ≤ spE s := by decide +kernel

theorem spField_unique : ∀ s < 39, ∀ s' < 39, ∀ t < 216, spE s ≤ t → t < spE s + spN s →
    spE s' ≤ t → t < spE s' + spN s' → s' = s := by
  intro s hs s' hs' t _ h1 h2 h3 h4
  rcases lt_trichotomy s s' with h | h | h
  · have := spField_disjoint s hs s' hs' h
    omega
  · exact h.symm
  · have := spField_disjoint s' hs' s hs h
    omega

/-- `T`'s bit `t` in the digest: byte `26 - t / 8`, bit `t % 8`, in cell `spCellQ t` at its bit
`spCellR t`. -/
def spCellQ (t : ℕ) : ℕ := (26 - t / 8) / 16
def spCellR (t : ℕ) : ℕ := 8 * ((26 - t / 8) % 16) + t % 8

/-- The `n` bits of `k` at their places in digest cell `q`, as the field from `T`'s bit `e`. -/
def spPlace (e n k q : ℕ) : ℕ :=
  xorL ((List.range n).map fun i => if spCellQ (e + i) = q then k / 2 ^ i % 2 * 2 ^ spCellR (e + i) else 0)

/-- `sp_md_bits`: the bits digest cell `q` holds of FORS leaf `ch`'s half `w` at the value `k`. -/
def spMdBits (ch w k q : ℕ) : ℕ :=
  let p := 10 * ch + 10 - 1 - 5 * w
  let n := p % 8 + 1
  if n / 5 ≠ 0 then
    if p / 128 = q then k * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0
  else
    (if p / 128 = q then k % 2 ^ n * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0) +
      (if (p / 8 - 1) / 16 = q then k / 2 ^ n * 2 ^ (8 * ((p / 8 - 1) % 16)) else 0)

/-- `top_fold`: the digest bits of the top leaf's bits `lo` to `lo + n - 1`, `b`'s. -/
def spTopFold (b lo n : ℕ) : ℕ :=
  ((List.range n).map fun r => b / 2 ^ r % 2 * 2 ^ (8 * (9 - (lo + r + 5) / 8) + (lo + r + 5) % 8)).sum

/-- **Step `s`'s constant in digest cell `q`** at the value `k`, as the check adds it. -/
def spCst (s k q : ℕ) : ℕ :=
  if s < 34 then spMdBits (s / 2) (s % 2) k q
  else if q = 1 then
    (if s = 34 then k * 2 ^ 80 else if s = 35 then k * 2 ^ 72
     else spTopFold k (7 * (s - 36)) (7 - (s - 36) / 2))
  else 0

/-- **The check's constants place each step's bits**: for every step, value and cell. -/
theorem spCst_place : ∀ s < 39, ∀ k < 2 ^ spN s, ∀ q < 2,
    spCst s k q = spPlace (spE s) (spN s) k q ∧ spCst s k q < 2 ^ 128 := by
  decide +kernel

/-- Whether step `s` writes digest cell `q`'s accumulator. -/
def spWrites (q s : ℕ) : Bool :=
  if s < 34 then q == (10 * (s / 2)) / 128 ||
    (s % 2 == 0 && (10 * (s / 2) + 9) / 128 != (10 * (s / 2)) / 128 && q == (10 * (s / 2)) / 128 + 1)
  else q == 1

/-- No step from `26` on writes cell `0`. -/
theorem spWrites_late : ∀ j < 39, 26 ≤ j → spWrites 0 j = false := by decide +kernel

theorem spCst_zero : ∀ s < 39, ∀ k < 2 ^ spN s, ∀ q < 2, spWrites q s = false → spCst s k q = 0 := by
  decide +kernel

/-! ## The cells' bits -/

theorem testBit_small {c j : ℕ} (hc : c < 2) : c.testBit j = (decide (j = 0) && decide (c = 1)) := by
  interval_cases c <;> cases j <;> simp [Nat.testBit_succ]

/-- A term of `spPlace` at any bit `r`: `k`'s bit `i` where the field's bit `i` sits. -/
theorem testBit_placeTerm {e i k q r : ℕ} :
    (if spCellQ (e + i) = q then k / 2 ^ i % 2 * 2 ^ spCellR (e + i) else 0).testBit r =
      (decide (spCellQ (e + i) = q ∧ spCellR (e + i) = r) && k.testBit i) := by
  by_cases hq : spCellQ (e + i) = q
  · have hk : k.testBit i = decide (k / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [ite_eq_left hq, Nat.testBit_mul_two_pow, testBit_small (Nat.mod_lt _ (by norm_num)), hk]
    by_cases hr : spCellR (e + i) = r
    · subst hr; simp [hq]
    · by_cases hle : spCellR (e + i) ≤ r
      · have : r - spCellR (e + i) ≠ 0 := by omega
        simp [hq, hr, hle, this]
      · simp [hq, hr, hle]
  · simp [hq]

/-- **A field's place**: at `T`'s bit `t`, the field from `e` holds its value's bit `t - e`. -/
theorem testBit_spPlace {e n k t : ℕ} (hen : e + n ≤ 216) (ht : t < 216) :
    (spPlace e n k (spCellQ t)).testBit (spCellR t) = (decide (e ≤ t ∧ t < e + n) && k.testBit (t - e)) := by
  rw [spPlace, testBit_xorL_map]
  rw [foldr_congr_mem (g := fun i b => (decide (e + i = t) && k.testBit i) ^^ b)
    (fun i hi b => by
      have := List.mem_range.mp hi
      rw [testBit_placeTerm, decide_eq_decide.mpr (show _ ↔ e + i = t by unfold spCellQ spCellR; omega)])]
  rw [foldr_xor_unique _ List.nodup_range _ (t - e) (fun i _ hne => by
    rw [decide_eq_false (by omega), Bool.false_and])]
  by_cases h : e ≤ t ∧ t < e + n
  · rw [decide_eq_true (List.mem_range.mpr (by omega)), decide_eq_true (by omega), decide_eq_true h]
    simp
  · rw [decide_eq_false h, Bool.false_and]
    by_cases h' : t - e < n
    · rw [decide_eq_true (List.mem_range.mpr h'), decide_eq_false (by omega)]; simp
    · rw [decide_eq_false (fun hm => h' (List.mem_range.mp hm))]; simp

/-! ## The digest -/

/-- Digest cell `q`'s sum of the steps' constants and the hinted bits `J q` no window reads. -/
def spCellN (kv : ℕ → ℕ) (J : ℕ → ℕ) (q : ℕ) : ℕ :=
  xorL ((List.range 39).map fun s => spCst s (kv s) q) ^^^ J q

/-- The digest's bytes of two cells' numbers, little endian within a cell. -/
def spDigestBytes (N0 N1 : ℕ) : List UInt8 := leBytes N0 16 ++ leBytes N1 16

theorem length_spDigestBytes (N0 N1 : ℕ) : (spDigestBytes N0 N1).length = 32 := by simp [spDigestBytes]

/-- Byte `k < 32` of the digest is its cell's byte `k mod 16`. -/
theorem getD_spDigestBytes (N0 N1 : ℕ) {k : ℕ} (hk : k < 32) :
    ((spDigestBytes N0 N1).getD k 0).toNat = (if k < 16 then N0 else N1) / 2 ^ (8 * (k % 16)) % 256 := by
  have e : ∀ n, 2 ^ (8 * n) = 256 ^ n := fun n => pow_mul 2 8 n
  rw [spDigestBytes, List.getD_eq_getElem?_getD, e]
  split
  · rw [List.getElem?_append_left (by simpa), List.getElem?_eq_getElem (by simpa), Option.getD_some, getElem_leBytes,
      toNat_uint8_ofNat, show k % 16 = k by omega]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      getElem_leBytes, toNat_uint8_ofNat, length_leBytes, show k % 16 = k - 16 by omega]

/-- Byte `k < 32`'s bit `b < 8` of the digest is its cell's bit `8 (k mod 16) + b`. -/
theorem testBit_spDigestBytes (N0 N1 : ℕ) {k b : ℕ} (hk : k < 32) (hb : b < 8) :
    ((spDigestBytes N0 N1).getD k 0).toNat.testBit b =
      (if k < 16 then N0 else N1).testBit (8 * (k % 16) + b) := by
  rw [getD_spDigestBytes N0 N1 hk, show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    decide_eq_true hb, Bool.true_and, Nat.add_comm]

/-- `T`'s bit `t < 216`: bit `t % 8` of the digest's byte `26 - t / 8`. -/
theorem testBit_toNat27 (D : List UInt8) (hD : 27 ≤ D.length) {t : ℕ} (ht : t < 216) :
    (HashSig.ofBigEndian (D.take 27)).testBit t = (D.getD (26 - t / 8) 0).toNat.testBit (t % 8) := by
  have hl : (D.take 27).length = 27 := by simp; omega
  have hk : 26 - t / 8 < (D.take 27).length := by rw [hl]; omega
  have e := toNat_div_mod (D.take 27) hk
  rw [hl, show 27 - 1 - (26 - t / 8) = t / 8 by omega, List.getElem_take] at e
  rw [List.getD_eq_getElem _ _ (by omega), ← e, show (256 : ℕ) = 2 ^ 8 from rfl,
    show (2 ^ 8) ^ (t / 8) = 2 ^ (8 * (t / 8)) by rw [← pow_mul], Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, decide_eq_true (Nat.mod_lt _ (by omega)), Bool.true_and]
  congr 1
  omega

/-- `T` of the digest the two cells' numbers spell. -/
def spT (N0 N1 : ℕ) : ℕ := HashSig.ofBigEndian ((spDigestBytes N0 N1).take 27)

/-- **`T`'s bit `t` is its cell's**. -/
theorem testBit_spT (N0 N1 : ℕ) {t : ℕ} (ht : t < 216) :
    (spT N0 N1).testBit t = (if spCellQ t = 0 then N0 else N1).testBit (spCellR t) := by
  rw [spT, testBit_toNat27 _ (by simp [length_spDigestBytes]) ht,
    testBit_spDigestBytes _ _ (by omega) (Nat.mod_lt _ (by omega))]
  unfold spCellQ spCellR
  split_ifs <;> first | rfl | omega

/-- **A cell's bit is its field's**: step `s`'s value's bit `j` is at `T`'s bit `spE s + j`, when
the hinted bits `J` do not reach the used bits. -/
theorem sp_cellN_bit {kv J : ℕ → ℕ} (hk : ∀ s < 39, kv s < 2 ^ spN s)
    (hJ : ∀ s < 39, ∀ t < 216, spE s ≤ t → t < spE s + spN s → (J (spCellQ t)).testBit (spCellR t) = false)
    {s : ℕ} (hs : s < 39) {t : ℕ} (ht : t < 216) (h1 : spE s ≤ t) (h2 : t < spE s + spN s) :
    (spCellN kv J (spCellQ t)).testBit (spCellR t) = (kv s).testBit (t - spE s) := by
  have hq : spCellQ t < 2 := by unfold spCellQ; omega
  have e : xorL ((List.range 39).map fun s => spCst s (kv s) (spCellQ t)) =
      xorL ((List.range 39).map fun s => spPlace (spE s) (spN s) (kv s) (spCellQ t)) := by
    congr 1
    exact List.map_congr_left fun s hs => (spCst_place s (List.mem_range.mp hs) _
      (hk s (List.mem_range.mp hs)) _ hq).1
  rw [spCellN, Nat.testBit_xor, e, testBit_xorL_map,
    foldr_congr_mem (g := fun s b => (decide (spE s ≤ t ∧ t < spE s + spN s) && (kv s).testBit (t - spE s)) ^^ b)
      (fun s hs b => by rw [testBit_spPlace (spField_fits s (List.mem_range.mp hs)) ht]),
    foldr_xor_unique _ List.nodup_range _ s (fun s' hs' hne => by
      rw [decide_eq_false (fun h => hne (spField_unique s (by omega) s' (List.mem_range.mp hs') t ht h1 h2 h.1 h.2)),
        Bool.false_and]),
    decide_eq_true (List.mem_range.mpr hs), decide_eq_true ⟨h1, h2⟩, hJ s hs t ht h1 h2]
  simp

/-- **Each field of `T` is its step's value.** -/
theorem sp_field_nat {kv J : ℕ → ℕ} (hk : ∀ s < 39, kv s < 2 ^ spN s)
    (hJ : ∀ s < 39, ∀ t < 216, spE s ≤ t → t < spE s + spN s → (J (spCellQ t)).testBit (spCellR t) = false)
    (N0 N1 : ℕ) (h0 : N0 = spCellN kv J 0) (h1 : N1 = spCellN kv J 1) {s : ℕ} (hs : s < 39) :
    spT N0 N1 / 2 ^ spE s % 2 ^ spN s = kv s := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < spN s
  · have hfit := spField_fits s hs
    have ht : spE s + j < 216 := by omega
    rw [decide_eq_true hj, Bool.true_and, Nat.add_comm j (spE s), testBit_spT _ _ ht]
    have := sp_cellN_bit hk hJ hs ht (by omega) (by omega)
    rw [show spE s + j - spE s = j by omega] at this
    rw [← this]
    by_cases hq : spCellQ (spE s + j) = 0
    · rw [ite_eq_left hq, h0, ← hq]
    · have hq1 : spCellQ (spE s + j) = 1 := by unfold spCellQ at hq ⊢; omega
      rw [ite_eq_right hq, h1, ← hq1]
  · rw [decide_eq_false hj, Bool.false_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le (hk s hs)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- What `Sphincs.OverPermutation.messageDigest` reads off its digest `d`: the index, the FORS leaf indices. -/
def spMdOf (d : HashSig.HashInput) : ℕ × List ℕ :=
  (HashSig.ofBigEndian ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5,
    (List.range Sphincs.forsTreeCount).map fun c =>
      HashSig.ofBigEndian (d.take 22) / 2 ^ (176 - Sphincs.forsTreeHeight * (c + 1)) % 2 ^ Sphincs.forsTreeHeight)

theorem messageDigest_eq (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (R P root msg : HashSig.HashInput) :
    Id.run (Sphincs.OverPermutation.messageDigest (m := Id) π R P root msg) =
      spMdOf (Id.run (Sphincs.OverPermutation.keccak (m := Id) π (Sphincs.OverPermutation.messageDigestInput R P root msg))) := rfl

/-- The index the windows spell: the top leaf's three windows, the middle leaf, the bottom leaf. -/
def spIndexN (kv : ℕ → ℕ) : ℕ := (kv 36 + 2 ^ 7 * kv 37 + 2 ^ 14 * kv 38) * 2 ^ 10 + kv 35 * 2 ^ 5 + kv 34

/-- The FORS leaf indices the dispatches spell. -/
def spIndicesN (kv : ℕ → ℕ) : List ℕ :=
  (List.range Sphincs.forsTreeCount).map fun c => 32 * kv (2 * c + 1) + kv (2 * c)

/-- **The digest's fields give the windows' index and the FORS trees' leaves**. -/
theorem sp_md_fields (D : List UInt8) (hlen : D.length = 32) {kv : ℕ → ℕ}
    (hf : ∀ s < 39, HashSig.ofBigEndian (D.take 27) / 2 ^ spE s % 2 ^ spN s = kv s) :
    spMdOf D = (spIndexN kv, spIndicesN kv) := by
  generalize hT' : HashSig.ofBigEndian (D.take 27) = T at hf
  have hsplit : D.take 27 = D.take 22 ++ ((D.drop 22).take 4 ++ [D.getD 26 0]) := by
    have e1 := List.take_succ_eq_append_getElem (l := D) (i := 26) (by omega)
    have e2 : D.take 26 = D.take 22 ++ (D.drop 22).take 4 := by show D.take (22 + 4) = _; exact List.take_add ..
    rw [show (27 : ℕ) = 26 + 1 from rfl, e1, e2, List.getD_eq_getElem _ _ (by omega), List.append_assoc]
  have hl4 : ((D.drop 22).take 4).length = 4 := by simp; omega
  have hb4 := toNat_lt ((D.drop 22).take 4)
  rw [hl4] at hb4
  have hd26 := (D.getD 26 0).toNat_lt
  have hTe : T = HashSig.ofBigEndian (D.take 22) * 2 ^ 40 + (HashSig.ofBigEndian ((D.drop 22).take 4) * 256 +
      (D.getD 26 0).toNat) := by
    rw [← hT', hsplit, toNat_append, toNat_append]
    simp [HashSig.ofBigEndian, hl4]
  unfold spMdOf
  refine Prod.ext ?_ ?_
  · have f34 := hf 34 (by omega)
    have f35 := hf 35 (by omega)
    have f36 := hf 36 (by omega)
    have f37 := hf 37 (by omega)
    have f38 := hf 38 (by omega)
    simp only [spE, spN] at f34 f35 f36 f37 f38
    norm_num at f34 f35 f36 f37 f38
    show _ = spIndexN kv
    unfold spIndexN
    generalize (D.getD 26 0).toNat = b at hd26 hTe ⊢
    generalize HashSig.ofBigEndian ((D.drop 22).take 4) = B at hb4 hTe ⊢
    generalize HashSig.ofBigEndian (D.take 22) = X at hTe
    norm_num at hb4 hd26 ⊢
    omega
  · show _ = spIndicesN kv
    unfold spIndicesN
    refine List.map_congr_left fun c hc => ?_
    have hc : c < 17 := List.mem_range.mp hc
    have fl := hf (2 * c) (by omega)
    have fh := hf (2 * c + 1) (by omega)
    have el : spE (2 * c) = 206 - 10 * c := by unfold spE; rw [ite_eq_left (by omega)]; omega
    have eh : spE (2 * c + 1) = 206 - 10 * c + 5 := by unfold spE; rw [ite_eq_left (by omega)]; omega
    have nl : spN (2 * c) = 5 := by unfold spN; rw [ite_eq_left (by omega)]
    have nh : spN (2 * c + 1) = 5 := by unfold spN; rw [ite_eq_left (by omega)]
    rw [el, nl] at fl
    rw [eh, nh, pow_add, ← Nat.div_div_eq_div_mul] at fh
    have e : HashSig.ofBigEndian (D.take 22) / 2 ^ (176 - Sphincs.forsTreeHeight * (c + 1)) =
        T / 2 ^ (206 - 10 * c) := by
      rw [show 206 - 10 * c = 40 + (176 - Sphincs.forsTreeHeight * (c + 1)) by
        simp only [Sphincs.forsTreeHeight]; omega, pow_add, ← Nat.div_div_eq_div_mul, hTe]
      congr 1
      omega
    rw [e, show Sphincs.forsTreeHeight = 10 from rfl]
    generalize T / 2 ^ (206 - 10 * c) = X at fl fh
    omega

/-- **The digest's cells give the windows' index and the FORS trees' leaves.** -/
theorem sp_md_nat {kv J : ℕ → ℕ} (hk : ∀ s < 39, kv s < 2 ^ spN s)
    (hJ : ∀ s < 39, ∀ t < 216, spE s ≤ t → t < spE s + spN s → (J (spCellQ t)).testBit (spCellR t) = false)
    (N0 N1 : ℕ) (h0 : N0 = spCellN kv J 0) (h1 : N1 = spCellN kv J 1) :
    spMdOf (spDigestBytes N0 N1) = (spIndexN kv, spIndicesN kv) :=
  sp_md_fields _ (length_spDigestBytes _ _) fun _ h => sp_field_nat hk hJ N0 N1 h0 h1 h

end
end LeanVM.Guest.B1.Sig
