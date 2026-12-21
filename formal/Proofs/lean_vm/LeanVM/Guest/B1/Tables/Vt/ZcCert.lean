/-
  LeanVM.Guest.B1.Tables.Vt.ZcCert

  `verify_tables`' table sumcheck's round count: the hinted `g^n` is `g^(max τ_t)`, below the bus
  point's length.
-/

module

import LeanVM.Guest.B1.Tables.Vt.Sort
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.Vt.Base
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.IntervalCases

/-!
# The table sumcheck's rounds

`g_zc_n` is hinted; every `τ_t` is at most `n` (a range-checked quotient), some `τ_t` is `n` (the
product of `g^n + g^τ_t` is zero), and `n ≤ μ` (`vt_zc_n`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- `g^32`, as the data writes it. -/
abbrev vtW32 : E := word 4294967296 0

theorem vtW32_eq : vtW32 = ofK (Parameters.addressOfIndex 32) := by
  rw [vtW32, show (4294967296 : ℕ) = 2 ^ 32 by norm_num, word_two_pow (by norm_num),
    gen_pow_eq_ofK]

section
variable {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ)
include hμ

/-- **The round count.** -/
theorem vt_zc_n {rd : Reader} (hrd : rd = Lm.read) {σ : Val} (h : VtH rd σ) {τ : ℕ → ℕ}
    (hτ : ∀ t < 6, τ t < 33)
    (hkbt : ∀ t < 6, σ (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τ t) {m : ℕ} (hm : m < 33)
    (hmu : σ (.n (val% «verify_tables» "g_bus_mu")) = gen ^ m) :
    ∃ n, σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ n ∧ (∀ t < 6, τ t ≤ n) ∧ (∃ t < 6, τ t = n) ∧ n ≤ m := by
  have c0 := h.atomAt (pos% «verify_tables» "s50.u0.s1#0") (.const (.n (val% «verify_tables» "s50.u0.s1#0")) (word 4294967296 0)) (by decide +kernel)
  have m0 := h.atomAt (pos% «verify_tables» "s50.u0.s1#1") (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u0.s1#1")) (.n (val% «verify_tables» "kb[2]"))) (by decide +kernel)
  have r0 := h.atomAt (pos% «verify_tables» "s50.u0.s1#1" + 1) (.rangeCheck (.n (val% «verify_tables» "s50.u0.s1#1")) (.n (val% «verify_tables» "s50.u0.s1#2")) (.n (val% «verify_tables» "s50.u0.s1#3")) (.n (val% «verify_tables» "s50.u0.s1#4")) (.n (val% «verify_tables» "s50.u0.s1#0"))) (by decide +kernel)
  have a0 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@1") (.add (.n (val% «verify_tables» "zc_is_a_tau@1")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[2]"))) (by decide +kernel)
  have c1 := h.atomAt (pos% «verify_tables» "s50.u1.s1#0") (.const (.n (val% «verify_tables» "s50.u1.s1#0")) (word 4294967296 0)) (by decide +kernel)
  have m1 := h.atomAt (pos% «verify_tables» "s50.u1.s1#1") (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u1.s1#1")) (.n (val% «verify_tables» "kb[3]"))) (by decide +kernel)
  have r1 := h.atomAt (pos% «verify_tables» "s50.u1.s1#1" + 1) (.rangeCheck (.n (val% «verify_tables» "s50.u1.s1#1")) (.n (val% «verify_tables» "s50.u1.s1#2")) (.n (val% «verify_tables» "s50.u1.s1#3")) (.n (val% «verify_tables» "s50.u1.s1#4")) (.n (val% «verify_tables» "s50.u1.s1#0"))) (by decide +kernel)
  have a1 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@2~0") (.add (.n (val% «verify_tables» "zc_is_a_tau@2~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[3]"))) (by decide +kernel)
  have p1 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@2") (.mul (.n (val% «verify_tables» "zc_is_a_tau@2")) (.n (val% «verify_tables» "zc_is_a_tau@1")) (.n (val% «verify_tables» "zc_is_a_tau@2~0"))) (by decide +kernel)
  have c2 := h.atomAt (pos% «verify_tables» "s50.u2.s1#0") (.const (.n (val% «verify_tables» "s50.u2.s1#0")) (word 4294967296 0)) (by decide +kernel)
  have m2 := h.atomAt (pos% «verify_tables» "s50.u2.s1#1") (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u2.s1#1")) (.n (val% «verify_tables» "kb[4]"))) (by decide +kernel)
  have r2 := h.atomAt (pos% «verify_tables» "s50.u2.s1#1" + 1) (.rangeCheck (.n (val% «verify_tables» "s50.u2.s1#1")) (.n (val% «verify_tables» "s50.u2.s1#2")) (.n (val% «verify_tables» "s50.u2.s1#3")) (.n (val% «verify_tables» "s50.u2.s1#4")) (.n (val% «verify_tables» "s50.u2.s1#0"))) (by decide +kernel)
  have a2 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@3~0") (.add (.n (val% «verify_tables» "zc_is_a_tau@3~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[4]"))) (by decide +kernel)
  have p2 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@3") (.mul (.n (val% «verify_tables» "zc_is_a_tau@3")) (.n (val% «verify_tables» "zc_is_a_tau@2")) (.n (val% «verify_tables» "zc_is_a_tau@3~0"))) (by decide +kernel)
  have c3 := h.atomAt (pos% «verify_tables» "s50.u3.s1#0") (.const (.n (val% «verify_tables» "s50.u3.s1#0")) (word 4294967296 0)) (by decide +kernel)
  have m3 := h.atomAt (pos% «verify_tables» "s50.u3.s1#1") (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u3.s1#1")) (.n (val% «verify_tables» "kb[5]"))) (by decide +kernel)
  have r3 := h.atomAt (pos% «verify_tables» "s50.u3.s1#1" + 1) (.rangeCheck (.n (val% «verify_tables» "s50.u3.s1#1")) (.n (val% «verify_tables» "s50.u3.s1#2")) (.n (val% «verify_tables» "s50.u3.s1#3")) (.n (val% «verify_tables» "s50.u3.s1#4")) (.n (val% «verify_tables» "s50.u3.s1#0"))) (by decide +kernel)
  have a3 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@4~0") (.add (.n (val% «verify_tables» "zc_is_a_tau@4~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[5]"))) (by decide +kernel)
  have p3 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@4") (.mul (.n (val% «verify_tables» "zc_is_a_tau@4")) (.n (val% «verify_tables» "zc_is_a_tau@3")) (.n (val% «verify_tables» "zc_is_a_tau@4~0"))) (by decide +kernel)
  have c4 := h.atomAt (pos% «verify_tables» "s50.u4.s1#0") (.const (.n (val% «verify_tables» "s50.u4.s1#0")) (word 4294967296 0)) (by decide +kernel)
  have m4 := h.atomAt (pos% «verify_tables» "s50.u4.s1#1") (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u4.s1#1")) (.n (val% «verify_tables» "kb[6]"))) (by decide +kernel)
  have r4 := h.atomAt (pos% «verify_tables» "s50.u4.s1#1" + 1) (.rangeCheck (.n (val% «verify_tables» "s50.u4.s1#1")) (.n (val% «verify_tables» "s50.u4.s1#2")) (.n (val% «verify_tables» "s50.u4.s1#3")) (.n (val% «verify_tables» "s50.u4.s1#4")) (.n (val% «verify_tables» "s50.u4.s1#0"))) (by decide +kernel)
  have a4 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@5~0") (.add (.n (val% «verify_tables» "zc_is_a_tau@5~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[6]"))) (by decide +kernel)
  have p4 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@5") (.mul (.n (val% «verify_tables» "zc_is_a_tau@5")) (.n (val% «verify_tables» "zc_is_a_tau@4")) (.n (val% «verify_tables» "zc_is_a_tau@5~0"))) (by decide +kernel)
  have c5 := h.atomAt (pos% «verify_tables» "s50.u5.s1#0") (.const (.n (val% «verify_tables» "s50.u5.s1#0")) (word 4294967296 0)) (by decide +kernel)
  have m5 := h.atomAt (pos% «verify_tables» "s50.u5.s1#1") (.mul (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "s50.u5.s1#1")) (.n (val% «verify_tables» "kb[7]"))) (by decide +kernel)
  have r5 := h.atomAt (pos% «verify_tables» "s50.u5.s1#1" + 1) (.rangeCheck (.n (val% «verify_tables» "s50.u5.s1#1")) (.n (val% «verify_tables» "s50.u5.s1#2")) (.n (val% «verify_tables» "s50.u5.s1#3")) (.n (val% «verify_tables» "s50.u5.s1#4")) (.n (val% «verify_tables» "s50.u5.s1#0"))) (by decide +kernel)
  have a5 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@6~0") (.add (.n (val% «verify_tables» "zc_is_a_tau@6~0")) (.n (val% «verify_tables» "g_zc_n")) (.n (val% «verify_tables» "kb[7]"))) (by decide +kernel)
  have p5 := h.atomAt (pos% «verify_tables» "zc_is_a_tau@6") (.mul (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n (val% «verify_tables» "zc_is_a_tau@5")) (.n (val% «verify_tables» "zc_is_a_tau@6~0"))) (by decide +kernel)
  have z0 := h.atomAt (pos% «verify_tables» "s51#0") (.const (.n (val% «verify_tables» "s51#0")) (word 0 0)) (by decide +kernel)
  have z1 := h.atomAt (pos% «verify_tables» "s51#0" + 1) (.assertEq (.n (val% «verify_tables» "zc_is_a_tau@6")) (.n (val% «verify_tables» "s51#0"))) (by decide +kernel)
  have cm := h.atomAt (pos% «verify_tables» "s52#0") (.const (.n (val% «verify_tables» "s52#0")) (word 4294967296 0)) (by decide +kernel)
  have mm := h.atomAt (pos% «verify_tables» "s52#1") (.mul (.n (val% «verify_tables» "g_bus_mu")) (.n (val% «verify_tables» "s52#1")) (.n (val% «verify_tables» "g_zc_n"))) (by decide +kernel)
  have rm := h.atomAt (pos% «verify_tables» "s52#1" + 1) (.rangeCheck (.n (val% «verify_tables» "s52#1")) (.n (val% «verify_tables» "s52#2")) (.n (val% «verify_tables» "s52#3")) (.n (val% «verify_tables» "s52#4")) (.n (val% «verify_tables» "s52#0"))) (by decide +kernel)
  simp only [Atom.Holds] at c0 c1 c2 c3 c4 c5 m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 a5
  simp only [Atom.Holds] at p1 p2 p3 p4 p5 z0 z1 cm mm
  have rc := fun {x y t1 t2 k : V} (hk : σ k = vtW32)
      (hh : (Atom.rangeCheck x y t1 t2 k).Holds rd σ) =>
    vt_rc hμ Lm hrd (K := 33) (by omega) (by norm_num) (by rw [hk, vtW32_eq]) hh
  have hv : ∀ t < 6, σ (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τ t := fun t ht => hkbt t ht
  obtain ⟨d0, hd0, e0⟩ := rc c0 r0
  obtain ⟨d1, hd1, e1⟩ := rc c1 r1
  obtain ⟨d2, hd2, e2⟩ := rc c2 r2
  obtain ⟨d3, hd3, e3⟩ := rc c3 r3
  obtain ⟨d4, hd4, e4⟩ := rc c4 r4
  obtain ⟨d5, hd5, e5⟩ := rc c5 r5
  obtain ⟨dm, hdm, em⟩ := rc cm rm
  have b0 := hτ 0 (by norm_num); have b1 := hτ 1 (by norm_num); have b2 := hτ 2 (by norm_num)
  have b3 := hτ 3 (by norm_num); have b4 := hτ 4 (by norm_num); have b5 := hτ 5 (by norm_num)
  rw [e0, hv 0 (by norm_num), ← pow_add] at m0
  rw [e1, hv 1 (by norm_num), ← pow_add] at m1
  rw [e2, hv 2 (by norm_num), ← pow_add] at m2
  rw [e3, hv 3 (by norm_num), ← pow_add] at m3
  rw [e4, hv 4 (by norm_num), ← pow_add] at m4
  rw [e5, hv 5 (by norm_num), ← pow_add] at m5
  have i1 := gen_pow_inj (by omega) (by omega) (m0.symm.trans m1)
  have i2 := gen_pow_inj (by omega) (by omega) (m0.symm.trans m2)
  have i3 := gen_pow_inj (by omega) (by omega) (m0.symm.trans m3)
  have i4 := gen_pow_inj (by omega) (by omega) (m0.symm.trans m4)
  have i5 := gen_pow_inj (by omega) (by omega) (m0.symm.trans m5)
  rw [hmu, em, m0, ← pow_add] at mm
  have im := gen_pow_inj (by omega) (by omega) mm
  refine ⟨d0 + τ 0, m0, fun t ht => ?_, ?_, by omega⟩
  · interval_cases t <;> omega
  · rw [word_zero] at z0
    have hz : σ (.n (val% «verify_tables» "zc_is_a_tau@6")) = 0 := by
      rw [← z0]; exact e_add_eq_zero_iff.mp z1
    rw [p5, p4, p3, p2, p1, a0, a1, a2, a3, a4, a5] at hz
    have key : ∀ t < 6, σ (.n (val% «verify_tables» "g_zc_n")) + σ (.n ((val% «verify_tables» "kb[2]") + t)) = 0 →
        τ t = d0 + τ 0 := fun t ht h0 => by
      rw [m0, hv t ht] at h0
      exact (gen_pow_inj (by omega) (by have := hτ t ht; omega) (e_add_eq_zero_iff.mp h0)).symm
    rcases mul_eq_zero.mp hz with hz | h5
    · rcases mul_eq_zero.mp hz with hz | h4
      · rcases mul_eq_zero.mp hz with hz | h3
        · rcases mul_eq_zero.mp hz with hz | h2
          · rcases mul_eq_zero.mp hz with h0 | h1
            · exact ⟨0, by norm_num, key 0 (by norm_num) h0⟩
            · exact ⟨1, by norm_num, key 1 (by norm_num) h1⟩
          · exact ⟨2, by norm_num, key 2 (by norm_num) h2⟩
        · exact ⟨3, by norm_num, key 3 (by norm_num) h3⟩
      · exact ⟨4, by norm_num, key 4 (by norm_num) h4⟩
    · exact ⟨5, by norm_num, key 5 (by norm_num) h5⟩
end

end
end LeanVM.Guest.B1.Tables
