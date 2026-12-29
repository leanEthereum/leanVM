module

public import Init.Data.String.Basic

/-!
# `from_utf8`'s model: Lean core's UTF-8 validation

`String.fromUTF8? b` is `some` exactly when `b.validateUTF8` (`fromUTF8?_isSome`), and
`validateUTF8` is core's loop `validateUTF8.go b 0`, which checks the character at `i`
(`validateUTF8At b i`) and goes on past it (`b[i].utf8ByteSize`). The machine's loop keeps

  `Inv b i`: `i ≤ b.size` and `b.validateUTF8 = validateUTF8.go b i`,

the bytes before `i` checked as core checks them: `inv_zero` at the start, `inv_step` past a
character core accepts, `inv_end` at the end (valid), `inv_err` at a character core rejects
(invalid). The ASCII bytes, which the machine skips one at a time or sixteen at a time
(`ascii_run`), are characters of width one core accepts (`ascii_at`).

**The character check** (`char_at`, the place where the model's faithfulness lives): at a byte
`w = b[i] ≥ 0x80`, Rust's check (`rustW`, the non-ASCII arm of
`core::str::validations::run_utf8_validation` as `from_utf8` compiles it: the width from
`UTF8_CHAR_WIDTH`, then the second byte's range by the first byte, then continuation bytes, each
in bounds) accepts a character of width `c` exactly when core's `validateUTF8At b i` holds, and
then `c` is core's `b[i].utf8ByteSize`.
-/

namespace ProverX64V3Clmul.Shim.Start.FromUtf8

open ByteArray.utf8DecodeChar?

@[expose] public section

/-! ## `fromUTF8?` and the loop -/

/-- The bytes as a `ByteArray`, as `StartK.FromUtf8Post` reads them. -/
abbrev ba (bs : List UInt8) : ByteArray := ⟨bs.toArray⟩

theorem fromUTF8?_isSome (b : ByteArray) : (String.fromUTF8? b).isSome = b.validateUTF8 := by
  unfold String.fromUTF8?
  by_cases h : b.IsValidUTF8
  · rw [dite_eq_left h, ByteArray.validateUTF8_eq_true_iff.mpr h]; rfl
  · rw [dite_eq_right h, ByteArray.validateUTF8_eq_false_iff.mpr h]; rfl

/-- **The loop's invariant**: the bytes before `i` checked as core's loop checks them. -/
def Inv (b : ByteArray) (i : Nat) : Prop :=
  ∃ h : i ≤ b.size, b.validateUTF8 = ByteArray.validateUTF8.go b i h

theorem go_congr {b : ByteArray} {i j : Nat} {hi : i ≤ b.size} {hj : j ≤ b.size} (h : i = j) :
    ByteArray.validateUTF8.go b i hi = ByteArray.validateUTF8.go b j hj := by
  subst h; rfl

theorem inv_zero (b : ByteArray) : Inv b 0 := ⟨Nat.zero_le _, rfl⟩

theorem Inv.le {b : ByteArray} {i : Nat} (h : Inv b i) : i ≤ b.size := h.1

theorem inv_end {b : ByteArray} (h : Inv b b.size) : b.validateUTF8 = true := by
  obtain ⟨hs, e⟩ := h
  rw [e, ByteArray.validateUTF8.go, dite_eq_right (Nat.lt_irrefl _)]

theorem inv_err {b : ByteArray} {i : Nat} (h : Inv b i) (hi : i < b.size)
    (hv : b.validateUTF8At i = false) : b.validateUTF8 = false := by
  obtain ⟨hs, e⟩ := h
  rw [e, ByteArray.validateUTF8.go, dite_eq_left hi]
  split
  · rfl
  · rename_i heq; rw [hv] at heq; cases heq

theorem inv_step {b : ByteArray} {i c : Nat} (h : Inv b i) (hi : i < b.size)
    (hv : b.validateUTF8At i = true) (hc : ∀ h' : (b[i]'hi).IsUTF8FirstByte, b[i].utf8ByteSize h' = c) (hle : i + c ≤ b.size) :
    Inv b (i + c) := by
  obtain ⟨hs, e⟩ := h
  refine ⟨hle, ?_⟩
  rw [e, ByteArray.validateUTF8.go, dite_eq_left hi]
  split
  · rename_i heq; rw [hv] at heq; cases heq
  · exact go_congr (by rw [hc])

/-! ## Bytes -/

/-- A fact of every byte, by its value below `256`. -/
theorem u8 {P : UInt8 → Prop} (h : ∀ n < 256, P (UInt8.ofNat n)) (w : UInt8) : P w := by
  have := h w.toNat w.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

/-- `parseFirstByte`'s answer, as a number. -/
def tag : FirstByte → Nat
  | .invalid => 0 | .done => 1 | .oneMore => 2 | .twoMore => 3 | .threeMore => 4

/-- `parseFirstByte`'s answer by the byte's value. -/
def tagN (n : Nat) : Nat :=
  if n < 0x80 then 1 else if n < 0xC0 then 0 else if n < 0xE0 then 2 else if n < 0xF0 then 3
  else if n < 0xF8 then 4 else 0

theorem tag_parse (w : UInt8) : tag (parseFirstByte w) = tagN w.toNat :=
  u8 (P := fun w ↦ tag (parseFirstByte w) = tagN w.toNat) (by decide +kernel) w

theorem cont_iff (x : UInt8) :
    x.isUTF8ContinuationByte = decide (0x80 ≤ x.toNat ∧ x.toNat < 0xC0) :=
  u8 (P := fun x ↦ x.isUTF8ContinuationByte = decide (0x80 ≤ x.toNat ∧ x.toNat < 0xC0))
    (by decide +kernel) x

theorem and1f (w : UInt8) : (w &&& 0x1f).toNat = w.toNat % 32 :=
  u8 (P := fun w ↦ (w &&& 0x1f).toNat = w.toNat % 32) (by decide +kernel) w

theorem and0f (w : UInt8) : (w &&& 0x0f).toNat = w.toNat % 16 :=
  u8 (P := fun w ↦ (w &&& 0x0f).toNat = w.toNat % 16) (by decide +kernel) w

theorem and07 (w : UInt8) : (w &&& 0x07).toNat = w.toNat % 8 :=
  u8 (P := fun w ↦ (w &&& 0x07).toNat = w.toNat % 8) (by decide +kernel) w

theorem and3f (w : UInt8) : (w &&& 0x3f).toNat = w.toNat % 64 :=
  u8 (P := fun w ↦ (w &&& 0x3f).toNat = w.toNat % 64) (by decide +kernel) w

/-- The size `utf8ByteSize` gives by the byte's value. -/
theorem byteSize_eq (w : UInt8) (h : w.IsUTF8FirstByte) :
    w.utf8ByteSize h = if w.toNat < 0x80 then 1 else if w.toNat < 0xE0 then 2
      else if w.toNat < 0xF0 then 3 else 4 := by
  unfold UInt8.utf8ByteSize
  revert h
  exact u8 (P := fun w ↦ ∀ h : w.IsUTF8FirstByte,
    (if w &&& 0x80 = 0 then 1 else if w &&& 0xe0 = 0xc0 then 2 else if w &&& 0xf0 = 0xe0 then 3
      else 4) = if w.toNat < 0x80 then 1 else if w.toNat < 0xE0 then 2
      else if w.toNat < 0xF0 then 3 else 4) (by decide +kernel) w

theorem orShl {a b : Nat} (k : Nat) (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm a, Nat.two_pow_add_eq_or_of_lt hb]

theorem or_mul_pow (u v k : Nat) : u * 2 ^ k ||| v * 2 ^ k = (u ||| v) * 2 ^ k := by
  simp only [← Nat.shiftLeft_eq, Nat.shiftLeft_or_distrib]

theorem or2 {a b : Nat} (hb : b < 64) : a * 2 ^ 6 ||| b = a * 64 + b := by
  rw [orShl 6 hb]

theorem or3 {a b c : Nat} (hb : b < 64) (hc : c < 64) :
    a * 2 ^ 12 ||| b * 2 ^ 6 ||| c = a * 4096 + b * 64 + c := by
  have e1 : a * 2 ^ 12 ||| b * 2 ^ 6 = (a * 2 ^ 6 + b) * 2 ^ 6 := by
    rw [show a * 2 ^ 12 = a * 2 ^ 6 * 2 ^ 6 by rw [Nat.mul_assoc], or_mul_pow, orShl 6 hb]
  rw [e1, orShl 6 hc]
  simp only [Nat.reducePow]
  omega

theorem or4 {a b c d : Nat} (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    a * 2 ^ 18 ||| b * 2 ^ 12 ||| c * 2 ^ 6 ||| d = a * 262144 + b * 4096 + c * 64 + d := by
  have e1 : a * 2 ^ 18 ||| b * 2 ^ 12 = (a * 2 ^ 6 + b) * 2 ^ 12 := by
    rw [show a * 2 ^ 18 = a * 2 ^ 6 * 2 ^ 12 by rw [Nat.mul_assoc], or_mul_pow, orShl 6 hb]
  have e2 : (a * 2 ^ 6 + b) * 2 ^ 12 ||| c * 2 ^ 6 = ((a * 2 ^ 6 + b) * 2 ^ 6 + c) * 2 ^ 6 := by
    rw [show (a * 2 ^ 6 + b) * 2 ^ 12 = (a * 2 ^ 6 + b) * 2 ^ 6 * 2 ^ 6 by rw [Nat.mul_assoc],
      or_mul_pow, orShl 6 hc]
  rw [e1, e2, orShl 6 hd]
  simp only [Nat.reducePow]
  omega

theorem asm2_toNat (w x : UInt8) :
    (assemble₂Unchecked w x).toNat = w.toNat % 32 * 64 + x.toNat % 64 := by
  have ha := Nat.mod_lt w.toNat (show 32 > 0 by decide)
  have hb := Nat.mod_lt x.toNat (show 64 > 0 by decide)
  simp only [assemble₂Unchecked, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    and1f, and3f, UInt32.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  generalize w.toNat % 32 = a at *
  generalize x.toNat % 64 = b at *
  rw [Nat.mod_eq_of_lt (a := a * 2 ^ 6) (by omega), or2 hb]

theorem asm3_toNat (w x y : UInt8) :
    (assemble₃Unchecked w x y).toNat = w.toNat % 16 * 4096 + x.toNat % 64 * 64 + y.toNat % 64 := by
  have ha := Nat.mod_lt w.toNat (show 16 > 0 by decide)
  have hb := Nat.mod_lt x.toNat (show 64 > 0 by decide)
  have hc := Nat.mod_lt y.toNat (show 64 > 0 by decide)
  simp only [assemble₃Unchecked, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    and0f, and3f, UInt32.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  generalize w.toNat % 16 = a at *
  generalize x.toNat % 64 = b at *
  generalize y.toNat % 64 = c at *
  rw [Nat.mod_eq_of_lt (a := a * 2 ^ 12) (by omega), Nat.mod_eq_of_lt (a := b * 2 ^ 6) (by omega),
    or3 hb hc]

theorem asm4_toNat (w x y z : UInt8) :
    (assemble₄Unchecked w x y z).toNat =
      w.toNat % 8 * 262144 + x.toNat % 64 * 4096 + y.toNat % 64 * 64 + z.toNat % 64 := by
  have ha := Nat.mod_lt w.toNat (show 8 > 0 by decide)
  have hb := Nat.mod_lt x.toNat (show 64 > 0 by decide)
  have hc := Nat.mod_lt y.toNat (show 64 > 0 by decide)
  have hd := Nat.mod_lt z.toNat (show 64 > 0 by decide)
  simp only [assemble₄Unchecked, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    and07, and3f, UInt32.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  generalize w.toNat % 8 = a at *
  generalize x.toNat % 64 = b at *
  generalize y.toNat % 64 = c at *
  generalize z.toNat % 64 = d at *
  rw [Nat.mod_eq_of_lt (a := a * 2 ^ 18) (by omega), Nat.mod_eq_of_lt (a := b * 2 ^ 12) (by omega),
    Nat.mod_eq_of_lt (a := c * 2 ^ 6) (by omega), or4 hb hc hd]

theorem tagN_lt {n : Nat} (h : n < 0x80) : tagN n = 1 := by unfold tagN; rw [ite_eq_left h]

theorem tagN_0 {n : Nat} (h : 0 = tagN n) : n < 0x80 ∨ (0x80 ≤ n ∧ n < 0xC0) ∨ 0xF8 ≤ n := by
  unfold tagN at h
  repeat' split at h
  all_goals omega

theorem tagN_2 {n : Nat} (h : 2 = tagN n) : 0xC0 ≤ n ∧ n < 0xE0 := by
  unfold tagN at h
  repeat' split at h
  all_goals omega

theorem tagN_3 {n : Nat} (h : 3 = tagN n) : 0xE0 ≤ n ∧ n < 0xF0 := by
  unfold tagN at h
  repeat' split at h
  all_goals omega

theorem tagN_4 {n : Nat} (h : 4 = tagN n) : 0xF0 ≤ n ∧ n < 0xF8 := by
  unfold tagN at h
  repeat' split at h
  all_goals omega

theorem tagN_1 {n : Nat} (h : 1 = tagN n) : n < 0x80 := by
  unfold tagN at h
  repeat' split at h
  all_goals omega

/-! ## `verify` by the bytes' values -/

theorem v2 (w x : UInt8) : verify₂ w x =
    (decide (0x80 ≤ x.toNat ∧ x.toNat < 0xC0) && decide (0x80 ≤ w.toNat % 32 * 64 + x.toNat % 64)) := by
  unfold verify₂
  rw [cont_iff]
  by_cases h : 0x80 ≤ x.toNat ∧ x.toNat < 0xC0
  · simp [h, UInt32.le_iff_toNat_le, asm2_toNat]
  · simp [h]

theorem v3 (w x y : UInt8) : verify₃ w x y =
    (decide (0x80 ≤ x.toNat ∧ x.toNat < 0xC0) && decide (0x80 ≤ y.toNat ∧ y.toNat < 0xC0) &&
      decide (0x800 ≤ w.toNat % 16 * 4096 + x.toNat % 64 * 64 + y.toNat % 64 ∧
        (w.toNat % 16 * 4096 + x.toNat % 64 * 64 + y.toNat % 64 < 0xD800 ∨
          0xDFFF < w.toNat % 16 * 4096 + x.toNat % 64 * 64 + y.toNat % 64))) := by
  unfold verify₃
  rw [cont_iff, cont_iff]
  by_cases h : 0x80 ≤ x.toNat ∧ x.toNat < 0xC0 <;> by_cases h' : 0x80 ≤ y.toNat ∧ y.toNat < 0xC0
  · simp [h, h', UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, asm3_toNat]
  all_goals simp [h, h']

theorem v4 (w x y z : UInt8) : verify₄ w x y z =
    (decide (0x80 ≤ x.toNat ∧ x.toNat < 0xC0) && decide (0x80 ≤ y.toNat ∧ y.toNat < 0xC0) &&
      decide (0x80 ≤ z.toNat ∧ z.toNat < 0xC0) &&
      decide (0x10000 ≤ w.toNat % 8 * 262144 + x.toNat % 64 * 4096 + y.toNat % 64 * 64 + z.toNat % 64 ∧
        w.toNat % 8 * 262144 + x.toNat % 64 * 4096 + y.toNat % 64 * 64 + z.toNat % 64 ≤ 0x10ffff)) := by
  unfold verify₄
  rw [cont_iff, cont_iff, cont_iff]
  by_cases h : 0x80 ≤ x.toNat ∧ x.toNat < 0xC0 <;> by_cases h' : 0x80 ≤ y.toNat ∧ y.toNat < 0xC0 <;>
    by_cases h'' : 0x80 ≤ z.toNat ∧ z.toNat < 0xC0
  · simp [h, h', h'', UInt32.le_iff_toNat_le, asm4_toNat]
  all_goals simp [h, h', h'']

/-! ## ASCII -/

/-- **An ASCII byte** is a character of width one core accepts. -/
theorem ascii_at {b : ByteArray} {i : Nat} (hi : i < b.size) (ha : b[i].toNat < 0x80) :
    b.validateUTF8At i = true ∧ ∀ h : (b[i]'hi).IsUTF8FirstByte, b[i].utf8ByteSize h = 1 := by
  refine ⟨?_, fun h ↦ by rw [byteSize_eq, ite_eq_left ha]⟩
  have ht := tag_parse b[i]
  rw [tagN_lt ha] at ht
  simp only [ByteArray.validateUTF8At, dite_eq_left hi]
  split <;> rename_i heq <;> rw [heq] at ht <;> simp only [tag] at ht <;>
    first | rfl | (exact absurd ht (by decide))

/-- **A run of ASCII bytes** keeps the invariant. -/
theorem ascii_run {b : ByteArray} {i : Nat} (h : Inv b i) :
    ∀ n, i + n ≤ b.size → (∀ j (hj : j < b.size), i ≤ j → j < i + n → b[j].toNat < 0x80) →
      Inv b (i + n) := by
  intro n
  induction n with
  | zero => intro _ _; exact h
  | succ n ih =>
    intro hle ha
    have h1 := ih (by omega) fun j hj h1 h2 ↦ ha j hj h1 (by omega)
    have hi : i + n < b.size := by omega
    obtain ⟨hv, hw⟩ := ascii_at hi (ha _ hi (by omega) (by omega))
    rw [← Nat.add_assoc]
    exact inv_step h1 hi hv hw (by omega)

/-! ## The character check -/

/-- Byte `j` of `b`, `0` past its end. -/
def bt (b : ByteArray) (j : Nat) : Nat := if h : j < b.size then b[j].toNat else 0

/-- **Rust's check of a character** whose first byte `w` is `≥ 0x80`, at `i` of `n` bytes, the next
bytes `x`, `y`, `z` (`core::str::validations::run_utf8_validation`'s non-ASCII arm): the width
`UTF8_CHAR_WIDTH` gives the byte (`2` from `0xC2`, `3` from `0xE0`, `4` from `0xF0` to `0xF4`, else
an error), the second byte's range by the first, the others continuation bytes, each in bounds. -/
def rustW (n i w x y z : Nat) : Option Nat :=
  if 0xC2 ≤ w ∧ w < 0xE0 then
    if i + 1 < n ∧ 0x80 ≤ x ∧ x < 0xC0 then some 2 else none
  else if 0xE0 ≤ w ∧ w < 0xF0 then
    if i + 1 < n ∧
        (if w = 0xE0 then 0xA0 ≤ x ∧ x < 0xC0 else if w = 0xED then 0x80 ≤ x ∧ x < 0xA0
          else 0x80 ≤ x ∧ x < 0xC0) ∧ i + 2 < n ∧ 0x80 ≤ y ∧ y < 0xC0 then some 3 else none
  else if 0xF0 ≤ w ∧ w < 0xF5 then
    if i + 1 < n ∧
        (if w = 0xF0 then 0x90 ≤ x ∧ x < 0xC0 else if w = 0xF4 then 0x80 ≤ x ∧ x < 0x90
          else 0x80 ≤ x ∧ x < 0xC0) ∧ i + 2 < n ∧ 0x80 ≤ y ∧ y < 0xC0 ∧ i + 3 < n ∧
        0x80 ≤ z ∧ z < 0xC0 then some 4 else none
  else none

/-- `rustW` at `b`'s bytes. -/
abbrev rustAt (b : ByteArray) (i : Nat) : Option Nat :=
  rustW b.size i (bt b i) (bt b (i + 1)) (bt b (i + 2)) (bt b (i + 3))

theorem bt_of {b : ByteArray} {j : Nat} (h : j < b.size) : bt b j = b[j].toNat := by
  unfold bt; rw [dite_eq_left h]

theorem bt_lt (b : ByteArray) (j : Nat) : bt b j < 256 := by
  unfold bt; split
  · exact UInt8.toNat_lt _
  · decide

/-- **The character check**: at a byte `≥ 0x80`, Rust accepts a character exactly when core
does, of core's width. -/
theorem char_at {b : ByteArray} {i : Nat} (hi : i < b.size) (hw : 0x80 ≤ b[i].toNat) :
    b.validateUTF8At i = (rustAt b i).isSome ∧
      ∀ c, rustAt b i = some c → ∀ h : (b[i]'hi).IsUTF8FirstByte, b[i].utf8ByteSize h = c := by
  have ht := tag_parse b[i]
  have hb0 : bt b i = b[i].toNat := bt_of hi
  have l1 := bt_lt b (i + 1)
  have l2 := bt_lt b (i + 2)
  have l3 := bt_lt b (i + 3)
  have lw := UInt8.toNat_lt b[i]
  refine ⟨?_, fun c hc h ↦ ?_⟩
  · simp only [ByteArray.validateUTF8At, dite_eq_left hi]
    split <;> rename_i heq <;> rw [heq] at ht <;> simp only [tag] at ht
    · -- invalid
      have := tagN_0 ht
      simp only [rustAt, rustW, hb0]
      repeat' split
      all_goals first | rfl | omega
    · exact absurd (tagN_1 ht) (by omega)
    · -- two bytes
      have := tagN_2 ht
      by_cases h1 : i + 1 < b.size
      · rw [dite_eq_left h1, v2, ← bt_of h1]
        simp only [rustAt, rustW, hb0]
        repeat' split
        all_goals (try simp) <;> omega
      · rw [dite_eq_right h1]
        simp only [rustAt, rustW, hb0]
        repeat' split
        all_goals (try simp) <;> omega
    · -- three bytes
      have := tagN_3 ht
      by_cases h2 : i + 2 < b.size
      · have h1 : i + 1 < b.size := by omega
        rw [dite_eq_left h2, v3, ← bt_of h1, ← bt_of h2]
        simp only [rustAt, rustW, hb0]
        repeat' split
        all_goals (try simp) <;> omega
      · rw [dite_eq_right h2]
        simp only [rustAt, rustW, hb0]
        repeat' split
        all_goals (try simp) <;> omega
    · -- four bytes
      have := tagN_4 ht
      by_cases h3 : i + 3 < b.size
      · have h1 : i + 1 < b.size := by omega
        have h2 : i + 2 < b.size := by omega
        rw [dite_eq_left h3, v4, ← bt_of h1, ← bt_of h2, ← bt_of h3]
        simp only [rustAt, rustW, hb0]
        repeat' split
        all_goals (try simp) <;> omega
      · rw [dite_eq_right h3]
        simp only [rustAt, rustW, hb0]
        repeat' split
        all_goals (try simp) <;> omega
  · rw [byteSize_eq]
    simp only [rustAt, rustW, hb0] at hc
    repeat' split at hc
    all_goals (try cases hc)
    all_goals (repeat' split) <;> omega

end

end ProverX64V3Clmul.Shim.Start.FromUtf8
