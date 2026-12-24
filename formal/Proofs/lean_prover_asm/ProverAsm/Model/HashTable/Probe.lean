module

public import ProverAsm.Runtime.HashTable
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
import ProverAsm.Heavy

/-!
# hashbrown's probe sequence covers the table

The probe sequence from a hash visits the groups at `p₀ + 16·T(n)` (`T(n) = n(n+1)/2`, `p₀` the
hash's bucket) modulo the buckets' count `B = 2^b`. With `B ≥ 16`, the triangular numbers modulo
`B/16` are a permutation of the residues for `n < B/16`, so the windows of 16 buckets the first
`B/16` groups read cover every bucket (`probeAt_covers`). The probe loops of `find`, `insert` and
`reserve_rehash` end by it: the group holding a given `EMPTY` bucket comes within `B/16` steps.
-/

namespace ProverAsm.Runtime.HashTable

@[expose] public section

/-- The `n`th triangular number. -/
def tri (n : Nat) : Nat := n * (n + 1) / 2

theorem two_mul_tri (n : Nat) : 2 * tri n = n * (n + 1) := by
  unfold tri
  have : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  omega

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n + 1 := by
  have h1 := two_mul_tri n
  have h2 := two_mul_tri (n + 1)
  have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

/-- **The triangular numbers modulo `2^c` are distinct below `2^c`.** -/
theorem tri_mod_inj {c n m : Nat} (hn : n < 2 ^ c) (hm : m < 2 ^ c)
    (h : tri n % 2 ^ c = tri m % 2 ^ c) : n = m := by
  wlog hlt : m < n generalizing n m
  · rcases Nat.lt_or_ge n m with h' | h'
    · exact (this hm hn h.symm h').symm
    · omega
  exfalso
  have hle : tri m ≤ tri n := by
    have := two_mul_tri n; have := two_mul_tri m
    have : m * (m + 1) ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : 2 ^ c ∣ tri n - tri m := (Nat.modEq_iff_dvd' hle).1 h.symm
  have hprod : 2 * (tri n - tri m) = (n - m) * (n + m + 1) := by
    rw [Nat.mul_sub, two_mul_tri, two_mul_tri]
    zify [hlt.le, show m * (m + 1) ≤ n * (n + 1) from Nat.mul_le_mul (by omega) (by omega)]
    ring
  have hd2 : 2 ^ (c + 1) ∣ (n - m) * (n + m + 1) := by
    rw [← hprod, pow_succ, mul_comm (2 ^ c)]
    exact Nat.mul_dvd_mul_left 2 hd
  rcases Nat.even_or_odd (n - m) with he | ho
  · -- `n + m + 1` is odd: `2^(c+1)` divides `n - m`, which is below `2^c`.
    have hodd : Odd (n + m + 1) := by
      rcases he with ⟨r, hr⟩
      exact ⟨n - r - m + m, by omega⟩
    have hcop : Nat.Coprime (2 ^ (c + 1)) (n + m + 1) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hd2)
    have : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · -- `n - m` is odd: `2^(c+1)` divides `n + m + 1`, which is below `2^(c+1)`.
    have hcop : Nat.Coprime (2 ^ (c + 1)) (n - m) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ho)
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hd2)
    rw [pow_succ] at this
    omega

/-- **Every residue modulo `2^c` is a triangular number's, below `2^c`.** -/
theorem tri_mod_surj (c r : Nat) (hr : r < 2 ^ c) : ∃ n < 2 ^ c, tri n % 2 ^ c = r := by
  have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
  let f : Fin (2 ^ c) → Fin (2 ^ c) := fun n ↦ ⟨tri n % 2 ^ c, Nat.mod_lt _ hpos⟩
  have hf : Function.Injective f := fun a b h ↦
    Fin.ext (tri_mod_inj a.2 b.2 (congrArg Fin.val h))
  obtain ⟨n, hn⟩ := (Finite.injective_iff_surjective.1 hf) ⟨r, hr⟩
  exact ⟨n, n.2, congrArg Fin.val hn⟩

namespace RawTable

variable {K V : Type}

theorem and_mask {t : RawTable K V} {b : Nat} (hb : t.mask + 1 = 2 ^ b) (x : Nat) :
    x &&& t.mask = x % (t.mask + 1) :=
  calc x &&& t.mask = x &&& (2 ^ b - 1) := by rw [show t.mask = 2 ^ b - 1 by omega]
    _ = x % 2 ^ b := Nat.and_two_pow_sub_one_eq_mod x b
    _ = x % (t.mask + 1) := by rw [hb]

theorem probeAt_le (t : RawTable K V) (h : Nat) : ∀ n, t.probeAt h n ≤ t.mask
  | 0 => Nat.and_le_right
  | _ + 1 => Nat.and_le_right

/-- The probe sequence as a closed form. -/
theorem probeAt_eq {t : RawTable K V} {b : Nat} (hb : t.mask + 1 = 2 ^ b) (h : Nat) :
    ∀ n, t.probeAt h n = (h + 16 * tri n) % (t.mask + 1)
  | 0 => by simp [probeAt, tri, and_mask hb]
  | n + 1 => by
    rw [probeAt, and_mask hb, probeAt_eq hb h n, tri_succ, Nat.add_assoc, Nat.mod_add_mod]
    congr 1
    ring

/-- **The first `B/16` groups of the probe sequence cover every bucket** (`B = mask + 1`, a power of
two of at least 16): bucket `i` is byte `j` of group `n`. -/
theorem probeAt_covers {t : RawTable K V} {b : Nat} (hb : t.mask + 1 = 2 ^ b)
    (h16 : 16 ≤ t.mask + 1) (h : Nat) {i : Nat} (hi : i ≤ t.mask) :
    ∃ n < (t.mask + 1) / 16, ∃ j < 16, (t.probeAt h n + j) &&& t.mask = i := by
  set B := t.mask + 1 with hB
  -- `B = 16 · 2^c`.
  have hb4 : 4 ≤ b := by
    by_contra hlt
    have : 2 ^ b < 2 ^ 4 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 4 := ⟨b - 4, by omega⟩
  have hBc : B = 16 * 2 ^ c := by rw [hb, pow_add]; ring
  have hG : B / 16 = 2 ^ c := by omega
  have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
  -- The window of the target: `d = 16q + e` above the hash's offset in its group.
  set r := h % 16 with hr
  set d := (i + B - r) % B with hd
  have hdB : d < B := Nat.mod_lt _ (by omega)
  obtain ⟨n, hn, htri⟩ := tri_mod_surj c ((d / 16 + 2 ^ c - h / 16 % 2 ^ c) % 2 ^ c)
    (Nat.mod_lt _ hpos)
  refine ⟨n, hG ▸ hn, d % 16, Nat.mod_lt _ (by decide), ?_⟩
  rw [and_mask hb, probeAt_eq hb]
  -- Everything modulo `B = 16 · 2^c`.
  have hh : h = 16 * (h / 16) + r := by omega
  have key : (h + 16 * tri n) % B = r + 16 * ((h / 16 + tri n) % 2 ^ c) := by
    rw [hBc]
    conv_lhs => rw [hh]
    rw [show 16 * (h / 16) + r + 16 * tri n = r + 16 * (h / 16 + tri n) by ring,
      Nat.add_mod, Nat.mul_mod_mul_left]
    have : 16 * ((h / 16 + tri n) % 2 ^ c) + r < 16 * 2 ^ c := by
      have := Nat.mod_lt (h / 16 + tri n) hpos; omega
    rw [Nat.mod_eq_of_lt (show r < 16 * 2 ^ c by omega), Nat.mod_eq_of_lt (by omega)]
  have hq : (h / 16 + tri n) % 2 ^ c = d / 16 := by
    have hqG : d / 16 < 2 ^ c := by omega
    have ha := Nat.mod_lt (h / 16) hpos
    have e : (h / 16 + tri n) % 2 ^ c =
        (h / 16 % 2 ^ c + (d / 16 + 2 ^ c - h / 16 % 2 ^ c)) % 2 ^ c := by
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [Nat.add_mod (h / 16), htri]
    rw [e, show h / 16 % 2 ^ c + (d / 16 + 2 ^ c - h / 16 % 2 ^ c) = d / 16 + 2 ^ c by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hqG]
  rw [key, hq]
  have hrd : r + 16 * (d / 16) + d % 16 = r + d := by omega
  rw [hrd, hd]
  conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [show r + (i + B - r) = i + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end RawTable

end

#guard_axioms RawTable.probeAt_covers

end ProverAsm.Runtime.HashTable
