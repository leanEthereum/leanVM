/-
  LeanVM.Guest.B1.KeccakGkr.VkHead

  `verify_keccak`'s head: `pack_g`, `y`'s bits, `step_g`, `rem_g`, the segment, the value.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Core.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# `y` in the exponent

With the table's height `τ` (`tau_g = g^τ`), `pack_g = g^(τ - 4)` and `y_g = g^(τ - 3)`; the
hinted bits of `y = τ - 3`, pinned boolean, give `step_g = g^(y / 8)` and `rem_g = g^(y % 8)`,
which `assert step_g⁸·rem_g = y_g` ties back to `y`. Then the segment's squeeze from the four
words loaded through the pointer and the committed outputs' value.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- `INV_GEN^4`, as the data writes it, is `g⁻⁴`. -/
theorem word_ginv4_mul : word 8070450532247928836 0 * gen ^ 4 = 1 := by
  rw [show gen ^ 4 = ofK (K.ofBits 16) by rw [← word_two_pow (a := 4) (by decide)]; exact word_eOfNat _,
    show word 8070450532247928836 0 = ofK (K.ofBits 8070450532247928836) from word_eOfNat _,
    ← ofK_mul, show K.ofBits 8070450532247928836 * K.ofBits 16 = 1 by decide +kernel, ofK_one]

theorem word_3 : word 3 0 = gen ^ 2 ^ 0 + 1 := by
  rw [word_eOfNat, show (3 : ℕ) = 2 ^ 1 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one, ← word_eOfNat,
    word_two_pow (by decide)]; simp

theorem word_5 : word 5 0 = gen ^ 2 ^ 1 + 1 := by
  rw [word_eOfNat, show (5 : ℕ) = 2 ^ 2 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one, ← word_eOfNat,
    word_two_pow (by decide)]; norm_num

theorem word_17 : word 17 0 = gen ^ 2 ^ 2 + 1 := by
  rw [word_eOfNat, show (17 : ℕ) = 2 ^ 4 ^^^ 1 from rfl, eOfNat_xor, eOfNat_one, ← word_eOfNat,
    word_two_pow (by decide)]; norm_num

/-- A Boolean bit's factor `1 + b·(g^k + 1)` is `g^(k·b)`. -/
theorem bit_factor {b : E} (hb : b * b = b) (k : ℕ) :
    1 + b * (gen ^ k + 1) = gen ^ (k * (decide (b = 1)).toNat) := by
  rw [bitE_of_mul_self hb]
  cases hd : decide (b = 1) <;> simp [bitE]
  rw [add_comm, add_assoc, e_add_self, add_zero]

/-- **`verify_keccak`'s exponents at `τ`**: `INV_GEN^4` is `g⁻⁴`, `pack_g = g^(τ - 4)`, `y_g = g^(τ - 3)`, `step_g` and
`rem_g` the quotient and remainder of `y = τ - 3` by `8` (`krStep`), and their bits' factors. -/
theorem vkBits_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n v% "tau_g") = gen ^ τ)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkBitsT next kret) :
    (σ (.n v% "pack_g~0") * gen ^ 4 = 1 ∧ σ (.n v% "pack_g") = gen ^ (τ - 4) ∧ σ (.n v% "s4#1") = gen ^ (τ - 3) ∧
       σ (.n v% "step_g@2") = gen ^ ((τ - 3) / 8) ∧ σ (.n v% "rem_g@3") = gen ^ ((τ - 3) % 8) ∧
       σ (.n v% "step_g@1") = gen ^ ((τ - 3) / 8 % 2) ∧ σ (.n v% "step_g@2~3") = gen ^ (2 * ((τ - 3) / 16 % 2)) ∧
       σ (.n v% "rem_g@1") = gen ^ ((τ - 3) % 2) ∧ σ (.n v% "rem_g@2~3") = gen ^ (2 * ((τ - 3) / 2 % 2)) ∧
       σ (.n v% "rem_g@3~3") = gen ^ (4 * ((τ - 3) / 4 % 2))) ∧ next := by
  simp only [vkBitsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e11, e12, e13, e14, -, b0, b1, b2, b3, b4, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32,
    e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, hchk, hn⟩ := h
  have h12 : σ (.n v% "pack_g") = gen ^ (τ - 4) := by
    rw [e12, htg, e11, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4), word_ginv4_mul,
      mul_one]
    congr 1
  have h14 : σ (.n v% "s4#1") = gen ^ (τ - 3) := by
    rw [e14, h12, e13, word_gen, ← pow_succ]; congr 1; omega
  -- the bits' factors
  have f23 : σ (.n v% "step_g@1") = gen ^ (2 ^ 0 * (decide (σ (.n v% "y_bits[3]") = 1)).toNat) := by
    rw [e23, e22, e21, e20, word_one, word_3]; exact bit_factor b3.symm _
  have f27 : σ (.n v% "step_g@2~3") = gen ^ (2 ^ 1 * (decide (σ (.n v% "y_bits[4]") = 1)).toNat) := by
    rw [e27, e26, e25, e24, word_one, word_5]; exact bit_factor b4.symm _
  have f32 : σ (.n v% "rem_g@1") = gen ^ (2 ^ 0 * (decide (σ (.n v% "y_bits[0]") = 1)).toNat) := by
    rw [e32, e31, e30, e29, word_one, word_3]; exact bit_factor b0.symm _
  have f36 : σ (.n v% "rem_g@2~3") = gen ^ (2 ^ 1 * (decide (σ (.n v% "y_bits[1]") = 1)).toNat) := by
    rw [e36, e35, e34, e33, word_one, word_5]; exact bit_factor b1.symm _
  have f41 : σ (.n v% "rem_g@3~3") = gen ^ (2 ^ 2 * (decide (σ (.n v% "y_bits[2]") = 1)).toNat) := by
    rw [e41, e40, e39, e38, word_one, word_17]; exact bit_factor b2.symm _
  have l0 := Bool.toNat_le (decide (σ (.n v% "y_bits[0]") = 1))
  have l1 := Bool.toNat_le (decide (σ (.n v% "y_bits[1]") = 1))
  have l2 := Bool.toNat_le (decide (σ (.n v% "y_bits[2]") = 1))
  have l3 := Bool.toNat_le (decide (σ (.n v% "y_bits[3]") = 1))
  have l4 := Bool.toNat_le (decide (σ (.n v% "y_bits[4]") = 1))
  generalize (decide (σ (.n v% "y_bits[0]") = 1)).toNat = d0 at f32 l0
  generalize (decide (σ (.n v% "y_bits[1]") = 1)).toNat = d1 at f36 l1
  generalize (decide (σ (.n v% "y_bits[2]") = 1)).toNat = d2 at f41 l2
  generalize (decide (σ (.n v% "y_bits[3]") = 1)).toNat = d3 at f23 l3
  generalize (decide (σ (.n v% "y_bits[4]") = 1)).toNat = d4 at f27 l4
  have f28 : σ (.n v% "step_g@2") = gen ^ (d3 + 2 * d4) := by rw [e28, f23, f27, ← pow_add]; congr 1; ring
  have f42 : σ (.n v% "rem_g@3") = gen ^ (d0 + 2 * d1 + 4 * d2) := by
    rw [e42, e37, f32, f36, f41, ← pow_add, ← pow_add]; congr 1; ring
  -- the check ties them to `y`
  have hy : 8 * (d3 + 2 * d4) + (d0 + 2 * d1 + 4 * d2) = τ - 3 := by
    have h46 : σ (.n v% "s10#3") = gen ^ (8 * (d3 + 2 * d4) + (d0 + 2 * d1 + 4 * d2)) := by
      rw [e46, e45, e44, e43, f28, f42]; ring
    have h48 : σ (.n v% "s10#5") = gen ^ (τ - 3) := by
      rw [e48, h12, e47, word_gen, ← pow_succ]; congr 1; omega
    have h := eq_of_add_eq_zero' hchk
    rw [h46, h48] at h
    exact gen_pow_inj (by omega) (by omega) h
  refine ⟨⟨by rw [e11]; exact word_ginv4_mul, h12, h14, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hn⟩
  · rw [f28]; congr 1; omega
  · rw [f42]; congr 1; omega
  · rw [f23]; congr 1; omega
  · rw [f27]; congr 1; omega
  · rw [f32]; congr 1; omega
  · rw [f36]; congr 1; omega
  · rw [f41]; congr 1; omega

/-! ## Copies, the point, the squeezes -/

theorem copyWordsT_holds {src dst : V} {sOff dOff b n : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (copyWordsT src dst sOff dOff b n) next kret) :
    (∀ i < n, LoadHolds rd (σ src) (sOff + i) (σ (.n (b + i))) ∧
      LoadHolds rd (σ dst) (dOff + i) (σ (.n (b + i)))) ∧ next := by
  rw [copyWordsT, holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  refine ⟨fun i hi ↦ ?_, h.2⟩
  have := h.1 i hi
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at this
  exact this

/-- **The opening's rounds**: an allocation. -/
theorem vkRounds_holds {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ vkRoundsT next kret) : next := by
  simp only [vkRoundsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  exact h.2.2.2.2.2.2

/-- **The segment** and the committed outputs' value, from a pointer naming `S`: the four words
loaded through it (`seg_cap`), the padding run at `pad[0]`, the permutation (its run from `seg_run`), the segment
coordinate its challenge (`seg_r`), stored at `rho·g^4·pack_g` (`segment`); the value `committed` read at the
cursor, packed from `committed~0`. -/
theorem vkSeg_holds {S : KeccakState} (ht : PtrOf rd (σ (.n v% "fs0")) S) {next : Prop}
    {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkSegT next kret) :
    σ (.n v% "segment") = σ (.n v% "rho") * gen ^ 4 * σ (.n v% "pack_g") ∧ PadRunOk σ v% "pad[0]" ∧
      (⟨S, []⟩ : Fs).squeeze = (σ (.n v% "seg_r"), ⟨(⟨S, []⟩ : Fs).perm, []⟩) ∧
      RunOf σ (vRun v% "seg_run" 12) (⟨S, []⟩ : Fs).perm ∧
      LoadHolds rd (σ (.n v% "segment")) 0 (σ (.n v% "seg_r")) ∧
      (LoadHolds rd (σ (.n v% "cursor@1")) 0 (σ (.n v% "committed")) ∧
          FsPackOk σ (.n v% "committed") v% "committed~0" dsObserve) ∧ next := by
  rw [vkSegT] at h
  simp only [holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e54, e55, e56, h⟩ := h
  obtain ⟨hst, h⟩ := (holds_stLoadT _ _ _ _).1 h
  obtain ⟨hpad, h⟩ := (holds_padRunT _ _ _).1 h
  simp only [permA, Stmt.Holds] at h
  obtain ⟨hk, h⟩ := h
  obtain ⟨hch, l82, h⟩ := (holds_challengeT _ _ _ _ _).1 h
  obtain ⟨⟨l83, p83⟩, hn⟩ := (holds_fsNextT _ _ _ _ _).1 h
  have hr : (rateIns 0 [] v% "pad[1]").map σ = rateOf (⟨S, []⟩ : Fs).pend :=
    rateIns_words (σ := σ) (ps := []) (rate := []) (z := v% "pad[1]") (by simp) hpad.2.1
      rfl
  have hrun := permV (s := ⟨S, []⟩) hr (capV_of_load hst ht) hk
  have c82 := Tables.runOf_challenge hrun hch
  refine ⟨?_, hpad, by rw [c82]; rfl, hrun, l82, ⟨l83, p83⟩, hn⟩
  rw [e56, e55, e54, show (16 : ℕ) = 2 ^ 4 from rfl, word_two_pow (by norm_num)]

/-- **`verify_keccak`'s head**, from a pointer naming `S`. -/
theorem vkHeadT_holds {S : KeccakState} (ht : PtrOf rd (σ (.n v% "fs0")) S) {τ : ℕ} (hτ1 : 9 ≤ τ)
    (hτ2 : τ ≤ 28) (htg : σ (.n v% "tau_g") = gen ^ τ) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ vkHeadT next kret) :
    σ (.n v% "pack_g") = gen ^ (τ - 4) ∧ σ (.n v% "s4#1") = gen ^ (τ - 3) ∧
    σ (.n v% "step_g@2") = gen ^ ((τ - 3) / krStep) ∧ σ (.n v% "rem_g@3") = gen ^ ((τ - 3) % krStep) ∧
    σ (.n v% "segment") = σ (.n v% "rho") * gen ^ τ ∧ PadRunOk σ v% "pad[0]" ∧
    (⟨S, []⟩ : Fs).squeeze = (σ (.n v% "seg_r"), ⟨(⟨S, []⟩ : Fs).perm, []⟩) ∧
    RunOf σ (vRun v% "seg_run" 12) (⟨S, []⟩ : Fs).perm ∧
    LoadHolds rd (σ (.n v% "segment")) 0 (σ (.n v% "seg_r")) ∧
    (LoadHolds rd (σ (.n v% "cursor@1")) 0 (σ (.n v% "committed")) ∧
        FsPackOk σ (.n v% "committed") v% "committed~0" dsObserve) ∧ next := by
  rw [vkHeadT, holdsList_append, holdsList_append] at h
  obtain ⟨⟨-, h12, h14, h28, h42, -⟩, h⟩ := vkBits_holds hτ1 hτ2 htg h
  have h := vkRounds_holds h
  obtain ⟨e57, h⟩ := vkSeg_holds ht h
  refine ⟨h12, h14, h28, h42, ?_, h⟩
  rw [e57, h12, mul_assoc, ← pow_add, show 4 + (τ - 4) = τ by omega]

end
end LeanVM.Guest.B1.VerifySub
