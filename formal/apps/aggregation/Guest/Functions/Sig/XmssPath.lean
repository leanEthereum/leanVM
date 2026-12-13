/-
  Guest.Functions.Sig.XmssPath

  `verify_lean_xmss`'s path: the windows' arms, the leaf index they spell, and each node's
  address word.
-/

module

public import Guest.Functions.Sig.XmssRef
public import Guest.Functions.Sig.WordBits
public import Guest.Functions.Sig.Codeword
import Guest.Functions.Common.Basic
import Guest.Value.Bits
import Guest.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The index and the nodes' address words

* `xWindow_arm`: a window's dispatch takes the arm `b < 256` of its word `g^b`.
* `xHis_eq`: with the windows' arms `k w`, the arms' last commands pin `his[w]` to the leaf index
  they spell, shifted right by `8 w`.
* `xNodeAddr_eval`: with every window `m ≥ 1`'s `q` cells pinned by its arm, node `z = 8 w + s`'s
  address word in window `w`'s arm is `z x^24 + BE32(idx >> z) x^32`, `w2 = z` and `w3` its index
  (`be32`): the arm's constant gives `z` and window `w`'s own bits, the sums `p` the windows'
  above, each `x^(8 w)` times its part of node `s`'s word.
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Protocol.Verifier
open Common.Parameters

@[expose] public section

variable {rd : Reader} {ρ : XName → E}

/-! ## The windows -/

/-- The exponent of `g^a`, `a < 256`. -/
theorem logG_gen_pow_256 {a : ℕ} (ha : a < 256) : logG (gen ^ a) 256 = a :=
  logG_eq ha (by norm_num) (gen_pow_eq_ofK a)

/-- **A window's dispatch** takes the arm of its word, below `256`. -/
theorem xWindow_arm {w : ℕ} (h : Cmd.SatList rd ρ (xWindow w)) :
    logG (ρ (.win w)) 256 < 256 ∧ ρ (.win w) = gen ^ logG (ρ (.win w)) 256 ∧
      Cmd.SatList rd ρ (xWindowArm w (logG (ρ (.win w)) 256)) := by
  simp only [xWindow, Cmd.SatList] at h
  have hm := h.2.1
  simp only [Cmd.Sat, Tm.eval] at hm
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp hm
  simp only [List.length_map, List.length_range] at hi
  rw [zero_add, ← gen_pow_eq_ofK] at e
  rw [e, logG_gen_pow_256 hi]
  exact ⟨hi, rfl, by simpa using hs⟩

/-- An arm's last command pins `his[w]`. -/
theorem xWindowArm_his {w b : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) :
    ρ (.his w) = (hisTerm w b).eval ρ := by
  rw [xWindowArm, Cmd.satList_append] at h
  simpa [Cmd.SatList, Cmd.Sat, Tm.eval] using h.2

/-- An arm's node rows. -/
theorem xWindowArm_node {w b s : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) (h1 : 1 ≤ s)
    (h8 : s ≤ 8) : Cmd.Sat rd ρ (xNode w b s) := by
  rw [xWindowArm, Cmd.satList_append, lxLevels, Cmd.satList_unroll] at h
  exact (h.1 s h1 (by omega)).1

/-- **An arm's pins**: arm `b` of window `w ≥ 1` pins its `q` cell of node `s` of the window below
to window `w`'s part of that node's address word. -/
theorem xWindowArm_pin {w b s : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) (hw : w ≠ 0)
    (h1 : 1 ≤ s) (h8 : s ≤ 8) : ρ (.q (8 * (w - 1) + s - 1)) = word (beWordN b (8 * w) s) 0 := by
  rw [xWindowArm, Cmd.satList_append, lxLevels, Cmd.satList_unroll] at h
  have := (h.1 s h1 (by omega)).2
  simpa [hw, Cmd.SatList, Cmd.Sat, Tm.eval] using this

/-- **The index shifts**: with every window's arm `k w < 256`, `his[w]` is the leaf index above bit
`8 w`. -/
theorem xHis_eq {k : ℕ → ℕ} (hk : ∀ w < 4, k w < 256)
    (hp : ∀ w < 4, ρ (.his w) = (hisTerm w (k w)).eval ρ) :
    ∀ w < 4, ρ (.his w) =
      eOfNat ((k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) / 2 ^ (8 * w)) := by
  have k0 := hk 0 (by omega)
  have k1 := hk 1 (by omega)
  have k2 := hk 2 (by omega)
  have k3 := hk 3 (by omega)
  have step : ∀ w < 3, ∀ a, a < 2 ^ 24 → ρ (.his (w + 1)) = eOfNat a →
      ρ (.his w) = eOfNat (2 ^ 8 * a + k w) := by
    intro w hw a ha e
    have hmul : ρ (.his (w + 1)) * word (2 ^ 8) 0 = eOfNat (2 ^ 8 * a) := by
      rw [e, word_eOfNat, mul_comm, eOfNat_two_pow_mul (by omega)]
    rw [hp w (by omega)]
    simp only [hisTerm, show w ≠ 3 by omega, ↓reduceIte]
    split
    · rename_i h0; simp only [Tm.eval, hmul, h0, Nat.add_zero]
    · simp only [Tm.eval, hmul]
      rw [word_eOfNat, eOfNat_add_of_lt (by have := hk w (by omega); omega)]
  have e3 : ρ (.his 3) = eOfNat (k 3) := by
    rw [hp 3 (by omega)]
    simp only [hisTerm, ↓reduceIte]
    simp [Tm.eval, word_eOfNat]
  have e2 := step 2 (by omega) (k 3) (by omega) e3
  have e1 := step 1 (by omega) _ (by omega) e2
  have e0 := step 0 (by omega) _ (by omega) e1
  intro w hw
  interval_cases w
  · rw [e0]; congr 1; omega
  · rw [e1]; congr 1; omega
  · rw [e2]; congr 1; omega
  · rw [e3]; congr 1; omega

/-! ## The index's words -/

theorem byteAt_lt256 (v k : ℕ) : byteAt v k < 256 := Nat.mod_lt _ (by norm_num)

/-- The bytes past byte `k` above byte `k`: `(n >> 8 k) XOR x^8 (n >> 8 (k + 1))` is byte `k`. -/
theorem byte_split (n k : ℕ) : n / 2 ^ (8 * k) ^^^ 2 ^ 8 * (n / 2 ^ (8 * (k + 1))) = byteAt n k := by
  have h : n / 2 ^ (8 * k) = 2 ^ 8 * (n / 2 ^ (8 * (k + 1))) + byteAt n k := by
    have := Nat.div_add_mod (n / 2 ^ (8 * k)) (2 ^ 8)
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 8 * k + 8 = 8 * (k + 1) by ring] at this
    exact this.symm
  rw [h, ← two_pow_mul_xor (byteAt_lt n k), Nat.xor_assoc, Nat.xor_comm (byteAt n k),
    ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

variable {idx : ℕ}

/-- **The index's bytes**: with `his[w]` the index shifted by `8 w`, `b_k` is its byte `k`. -/
theorem xB_eval (hh : ∀ w < 4, ρ (.his w) = eOfNat (idx / 2 ^ (8 * w))) (hidx : idx < 2 ^ 32)
    {k : ℕ} (hk : k < 4) : (xB k).eval ρ = eOfNat (byteAt idx k) := by
  unfold xB
  split
  · subst k
    simp only [Tm.eval, hh 3 (by omega)]
    congr 1
    simp only [byteAt]
    rw [Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; norm_num; omega)]
  · simp only [Tm.eval, hh k hk, hh (k + 1) (by omega), word_eOfNat]
    have hq : idx / 2 ^ (8 * (k + 1)) < 2 ^ 24 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      exact lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [eOfNat_two_pow_mul (by omega), ← eOfNat_xor, byte_split]

/-- **The keypair word**: `BE32(idx)` at lane bits `32` to `64`. -/
theorem xKeypair_eval (hh : ∀ w < 4, ρ (.his w) = eOfNat (idx / 2 ^ (8 * w))) (hidx : idx < 2 ^ 32) :
    xKeypair.eval ρ = eOfNat (be32 idx) := by
  have e := fun k (hk : k < 4) => xB_eval hh hidx hk
  have h3 : ρ (.his 3) = eOfNat (byteAt idx 3) :=
    (show ρ (.his 3) = (xB 3).eval ρ by simp [xB, Tm.eval]).trans (e 3 (by omega))
  have b0 := byteAt_lt256 idx 0; have b1 := byteAt_lt256 idx 1
  have b2 := byteAt_lt256 idx 2; have b3 := byteAt_lt256 idx 3
  simp only [xKeypair, Tm.eval, e 0 (by omega), e 1 (by omega), e 2 (by omega), h3,
    word_eOfNat]
  rw [mul_comm (eOfNat (byteAt idx 0)), eOfNat_two_pow_mul (by omega), add_comm (eOfNat (byteAt idx 1)),
    eOfNat_add_of_lt (by omega), eOfNat_two_pow_mul (by omega), add_comm (eOfNat (byteAt idx 2)),
    eOfNat_add_of_lt (by omega), eOfNat_two_pow_mul (by omega), add_comm (eOfNat (byteAt idx 3)),
    eOfNat_add_of_lt (by omega), eOfNat_two_pow_mul (by omega), be32_horner]

/-- **The leaf index's bytes in the digest's cell `7`**: `BE32(idx)` at the input's bytes `118` to
`121`, the low limb's top two bytes and the high limb's bottom two. -/
theorem xLeafBytes_eval (hh : ∀ w < 4, ρ (.his w) = eOfNat (idx / 2 ^ (8 * w))) (hidx : idx < 2 ^ 32) :
    xLeafBytes.eval ρ =
      word (2 ^ 56 * byteAt idx 2 + 2 ^ 48 * byteAt idx 3) (2 ^ 8 * byteAt idx 0 + byteAt idx 1) := by
  have e := fun k (hk : k < 4) => xB_eval hh hidx hk
  have h3 : ρ (.his 3) = eOfNat (byteAt idx 3) :=
    (show ρ (.his 3) = (xB 3).eval ρ by simp [xB, Tm.eval]).trans (e 3 (by omega))
  have b0 := byteAt_lt256 idx 0; have b1 := byteAt_lt256 idx 1
  have b2 := byteAt_lt256 idx 2; have b3 := byteAt_lt256 idx 3
  simp only [xLeafBytes, Tm.eval, e 0 (by omega), e 1 (by omega), e 2 (by omega), h3,
    word_eOfNat]
  rw [mul_comm (eOfNat (byteAt idx 3)), eOfNat_two_pow_mul (by omega),
    mul_comm (eOfNat (byteAt idx 2)), eOfNat_two_pow_mul (by omega), add_comm (eOfNat (2 ^ 48 * _)),
    eOfNat_add_of_lt (by omega), mul_comm (eOfNat (byteAt idx 0)), eOfNat_two_pow_mul (by omega),
    add_comm (eOfNat (byteAt idx 1)), eOfNat_add_of_lt (by omega)]
  have hy : wordN 18446744073709551616 = y := by
    rw [wordN, y_eq, show 18446744073709551616 % 2 ^ 64 = 0 by norm_num,
      show 18446744073709551616 / 2 ^ 64 = 1 by norm_num, word, K.ofBits_zero, K.ofBits_one]
  rw [hy, mul_comm y, eOfNat_eq_ofLimbs, eOfNat_eq_ofLimbs, ofLimbs_mul_y, mul_zero, add_zero,
    show ∀ a b c d : K, E.ofLimbs a b + E.ofLimbs c d = E.ofLimbs (a + c) (b + d) from fun _ _ _ _ => rfl,
    add_zero, zero_add]
  rfl

/-! ## The nodes' address words -/

/-- **A node's address word**: with the windows' arms `k`, their `q` pins, node `z = 8 w + s` in
window `w`'s arm hashes `z x^24 + BE32(idx >> z) x^32`. -/
theorem xNodeAddr_eval {k : ℕ → ℕ} (hk : ∀ w < 4, k w < 256)
    (hq : ∀ m, 1 ≤ m → m < 4 → ∀ s, 1 ≤ s → s ≤ 8 →
      ρ (.q (8 * (m - 1) + s - 1)) = word (beWordN (k m) (8 * m) s) 0)
    {w s : ℕ} (hw : w < 4) (h1 : 1 ≤ s) (h8 : s ≤ 8) :
    (xNodeAddr w (k w) s).eval ρ =
      word ((8 * w + s) * 2 ^ 24 +
        be32 ((k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) / 2 ^ (8 * w + s))) 0 := by
  have k0 := hk 0 (by omega); have k1 := hk 1 (by omega)
  have k2 := hk 2 (by omega); have k3 := hk 3 (by omega)
  have q1 := hq 1 (by omega) (by omega) s h1 h8
  have q2 := hq 2 (by omega) (by omega) s h1 h8
  have q3 := hq 3 (by omega) (by omega) s h1 h8
  simp only [show 8 * (2 - 1) + s - 1 = 8 + (s - 1) by omega,
    show 8 * (3 - 1) + s - 1 = 16 + (s - 1) by omega, show 8 * (1 - 1) + s - 1 = s - 1 by omega,
    Nat.mul_one, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl] at q1 q2 q3
  -- the windows above, moved up by whole bytes, stay below `2^64`
  have up : ∀ {m w' : ℕ}, m ≤ 3 → w' < m → 2 ^ (8 * w') * beWordN (k m) (8 * m) s < 2 ^ 64 :=
    fun hm hwm => by rw [← be32_high (hk _ (by omega)) hm hwm h8]; exact be32_lt _
  have u21 : 2 ^ 8 * beWordN (k 2) 16 s < 2 ^ 64 := up (m := 2) (w' := 1) (by omega) (by omega)
  have u31 : 2 ^ 8 * beWordN (k 3) 24 s < 2 ^ 64 := up (m := 3) (w' := 1) (by omega) (by omega)
  have u32 : 2 ^ 16 * beWordN (k 3) 24 s < 2 ^ 64 := up (m := 3) (w' := 2) (by omega) (by omega)
  rw [nodeAddr_nat k0 k1 k2 k3 hw h8]
  interval_cases w
  · simp only [xNodeAddr, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte, Nat.mul_zero, Nat.zero_add, xP,
      show s - 1 < 8 by omega, xAbove, Tm.eval, q1, q2, q3, word_add_word, Nat.xor_self]
    simp only [List.getD_cons_zero, show ¬ (1 : ℕ) ≤ 0 by omega, show ¬ (2 : ℕ) ≤ 0 by omega,
      show ¬ (3 : ℕ) ≤ 0 by omega, ↓reduceIte, pow_zero, one_mul]
  · simp only [xNodeAddr, show (1 : ℕ) ≠ 3 by omega, ↓reduceIte, xP, show ¬ (8 * 1 + s - 1 < 8) by omega,
      show 8 * 1 + s - 1 < 16 by omega, show 8 * 1 + s - 1 - 8 = s - 1 by omega, xAbove, Tm.eval,
      q2, q3, word_add_word, Nat.xor_self]
    rw [mul_comm (word (2 ^ 8) 0), word_mul_two_pow (by rw [← xor_two_pow_mul]; exact Nat.xor_lt_two_pow u31 u21),
      word_add_word, Nat.xor_self]
    simp only [List.getD_cons_succ, List.getD_cons_zero, show (1 : ℕ) ≤ 1 by omega,
      show ¬ (2 : ℕ) ≤ 1 by omega, show ¬ (3 : ℕ) ≤ 1 by omega, ↓reduceIte, Nat.zero_xor,
      Nat.mul_one]
  · simp only [xNodeAddr, show (2 : ℕ) ≠ 3 by omega, ↓reduceIte, xP,
      show 8 * 2 + s - 1 = 16 + (s - 1) by omega, show ¬ (16 + (s - 1) < 8) by omega,
      show ¬ (16 + (s - 1) < 16) by omega, Tm.eval, q3]
    rw [mul_comm (word (2 ^ 16) 0), word_mul_two_pow u32, word_add_word, Nat.xor_self]
    simp only [List.getD_cons_succ, List.getD_cons_zero, show (1 : ℕ) ≤ 2 by omega,
      show (2 : ℕ) ≤ 2 by omega, show ¬ (3 : ℕ) ≤ 2 by omega, ↓reduceIte, Nat.zero_xor, Nat.xor_zero]
  · simp only [xNodeAddr, ↓reduceIte, Tm.eval, List.getD_cons_succ, List.getD_cons_zero,
      show (1 : ℕ) ≤ 3 by omega, show (2 : ℕ) ≤ 3 by omega, show (3 : ℕ) ≤ 3 by omega,
      Nat.xor_zero, Nat.mul_zero]

end
end LeanVM.Guest.Functions.Sig
