module

public import ProverAsm.Model.Bus.Leaves.Build
import all Init.Data.Nat.Power2.Basic

/-!
# The tasks' rows and chunks

A task of a group of height `2^κ` (`κ ≥ CHUNKED`) runs `R = taskRows` rows, a power of two from
sixteen to `2^κ`, in chunks of `len = min CHUNK R` rows from `R·i + CHUNK·k`. The chunks lie in the
block, aligned to sixteen (`chunk_in`), and cover it (`chunk_cover`), whatever the group's size.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

theorem nextPowerOfTwo_pow (m : Nat) : ∃ e, Nat.nextPowerOfTwo m = 2 ^ e :=
  Nat.isPowerOfTwo_nextPowerOfTwo m

theorem max_pow (e : Nat) : max (2 ^ e) 16 = 2 ^ max e 4 := by
  rcases Nat.le_total e 4 with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (by simpa using Nat.pow_le_pow_right (n := 2) (by omega) h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (by simpa using Nat.pow_le_pow_right (n := 2) (by omega) h)]

theorem min_pow (a b : Nat) : min (2 ^ a) (2 ^ b) = 2 ^ min a b := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.pow_le_pow_right (n := 2) (by omega) h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.pow_le_pow_right (n := 2) (by omega) h)]

/-- A task's rows: `2^ρ` with `4 ≤ ρ ≤ κ`. -/
theorem taskRows_pow (n κ : Nat) (hκ : chunked ≤ κ) : ∃ ρ, taskRows n κ = 2 ^ ρ ∧ 4 ≤ ρ ∧ ρ ≤ κ := by
  obtain ⟨e, he⟩ := nextPowerOfTwo_pow (taskLeaves / n)
  refine ⟨min (max e 4) κ, ?_, ?_, ?_⟩
  · unfold taskRows; rw [he, max_pow, min_pow]
  · have : chunked = 4 := rfl; omega
  · omega

/-- The arithmetic of a task's chunks, for `R = 2^ρ`, `C = 2^11`, `2^κ`. -/
theorem div_ceil_pow (a b : Nat) (h : a ≤ b) : (2 ^ b + 2 ^ a - 1) / 2 ^ a = 2 ^ (b - a) := by
  have hp : 0 < 2 ^ a := Nat.two_pow_pos a
  have e : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, show 2 ^ a * 2 ^ (b - a) + 2 ^ a - 1 = (2 ^ a - 1) + 2 ^ a * 2 ^ (b - a) by omega,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem pow_mul_succ_le {a b i : Nat} (h : a ≤ b) (hi : i < 2 ^ (b - a)) : 2 ^ a * (i + 1) ≤ 2 ^ b := by
  calc 2 ^ a * (i + 1) ≤ 2 ^ a * 2 ^ (b - a) := Nat.mul_le_mul_left _ hi
    _ = 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega

theorem dvd16_pow {a : Nat} (h : 4 ≤ a) : 16 ∣ 2 ^ a := by
  rw [show 16 = 2 ^ 4 from rfl]; exact Nat.pow_dvd_pow 2 h

/-- **The chunks lie in the block**, aligned to sixteen. -/
theorem chunk_in {κ ρ i k : Nat} (hρ : 4 ≤ ρ) (hρκ : ρ ≤ κ) (hi : i < (2 ^ κ + 2 ^ ρ - 1) / 2 ^ ρ)
    (hk : k < (2 ^ ρ + chunk - 1) / chunk) :
    16 ∣ 2 ^ ρ * i + chunk * k ∧ 2 ^ ρ * i + chunk * k + min chunk (2 ^ ρ) ≤ 2 ^ κ := by
  rw [div_ceil_pow _ _ hρκ] at hi
  refine ⟨Nat.dvd_add (Nat.dvd_mul_right_of_dvd (dvd16_pow hρ) _)
    (Nat.dvd_mul_right_of_dvd (by decide) _), ?_⟩
  have hR := pow_mul_succ_le hρκ hi
  rcases Nat.le_total ρ 11 with h | h
  · have hk0 : k = 0 := by
      have : (2 ^ ρ + chunk - 1) / chunk = 1 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) h
        have h1 := Nat.two_pow_pos ρ
        have h2 : (2 : Nat) ^ 11 = 2048 := rfl
        show (2 ^ ρ + 2 ^ 11 - 1) / 2 ^ 11 = 1
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this] at hk; omega
    subst hk0
    rw [Nat.mul_zero, Nat.add_zero, Nat.min_eq_right (Nat.pow_le_pow_right (n := 2) (by omega) h)]
    rw [Nat.mul_add_one] at hR; exact hR
  · rw [show chunk = 2 ^ 11 from rfl, div_ceil_pow _ _ h] at hk
    have hC := pow_mul_succ_le h hk
    have hR' : 2 ^ ρ * i + 2 ^ ρ ≤ 2 ^ κ := by rw [Nat.mul_add_one] at hR; exact hR
    rw [show chunk = 2 ^ 11 from rfl, Nat.min_eq_left (Nat.pow_le_pow_right (n := 2) (by omega) h)]
    rw [Nat.mul_add_one] at hC
    omega

/-- **The chunks cover the block.** -/
theorem chunk_cover {κ ρ y : Nat} (hρκ : ρ ≤ κ) (hy : y < 2 ^ κ) :
    ∃ i < (2 ^ κ + 2 ^ ρ - 1) / 2 ^ ρ, ∃ k < (2 ^ ρ + chunk - 1) / chunk,
      2 ^ ρ * i + chunk * k ≤ y ∧ y < 2 ^ ρ * i + chunk * k + min chunk (2 ^ ρ) := by
  have hp : 0 < 2 ^ ρ := Nat.two_pow_pos ρ
  have hκ : 2 ^ κ = 2 ^ ρ * 2 ^ (κ - ρ) := by rw [← Nat.pow_add]; congr 1; omega
  have hdm := Nat.div_add_mod y (2 ^ ρ)
  have hm := Nat.mod_lt y hp
  refine ⟨y / 2 ^ ρ, ?_, ?_⟩
  · rw [div_ceil_pow _ _ hρκ, Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, ← hκ]; exact hy
  rcases Nat.le_total ρ 11 with h | h
  · have hC : 2 ^ ρ ≤ chunk := Nat.pow_le_pow_right (by omega) h
    refine ⟨0, ?_, ?_⟩
    · show 0 < (2 ^ ρ + 2 ^ 11 - 1) / 2 ^ 11
      have h2 : (2 : Nat) ^ 11 = 2048 := rfl
      exact Nat.div_pos (by omega) (Nat.two_pow_pos _)
    · rw [Nat.min_eq_right hC]; omega
  · have hC : chunk ≤ 2 ^ ρ := Nat.pow_le_pow_right (by omega) h
    have hc : 0 < chunk := Nat.two_pow_pos _
    have e : 2 ^ ρ = chunk * 2 ^ (ρ - 11) := by
      show 2 ^ ρ = 2 ^ 11 * 2 ^ (ρ - 11); rw [← Nat.pow_add]; congr 1; omega
    have hdm2 := Nat.div_add_mod (y % 2 ^ ρ) chunk
    have hm2 := Nat.mod_lt (y % 2 ^ ρ) hc
    refine ⟨y % 2 ^ ρ / chunk, ?_, ?_⟩
    · rw [show chunk = 2 ^ 11 from rfl, div_ceil_pow _ _ h, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      have : y % 2 ^ ρ < 2 ^ 11 * 2 ^ (ρ - 11) := e ▸ hm
      rwa [Nat.mul_comm] at this
    · rw [Nat.min_eq_left hC]; omega

end ProverAsm.Model.Bus.Leaves

end
