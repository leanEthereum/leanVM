/-
  LeanVM.Guest.B1.KeccakGkr.VkHead

  `verify_keccak`'s head: `pack_g`, `y`'s bits, `step_g`, `rem_g`, the segment, the value.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# `y` in the exponent

With the table's height `τ` (`tau_g = g^τ`), `pack_g = g^(τ - 4)` and `y_g = g^(τ - 3)`; the
hinted bits of `y = τ - 3`, pinned boolean, give `step_g = g^(y / 8)` and `rem_g = g^(y % 8)`,
which `assert step_g⁸·rem_g = y_g` ties back to `y`. Then the segment's squeeze with `in_value`
waiting and the committed outputs' value.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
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

/-- **`y` in the exponent**: `step_g = g^⌊y/8⌋` (value `28`) and
`rem_g = g^(y % 8)` (value `42`), `y = τ - 3`. -/
theorem vkBits_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n 2) = gen ^ τ)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkBitsT next kret) :
    σ (.n 12) = gen ^ (τ - 4) ∧ σ (.n 14) = gen ^ (τ - 3) ∧
      σ (.n 28) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 42) = gen ^ ((τ - 3) % krStep) ∧ next := by
  simp only [vkBitsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e17, e18, e19, e20, -, b0, b1, b2, b3, b4, e26, e27, e28, e29, e30, e31, e32, e33, e34,
    e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52,
    e53, e54, heq, hn⟩ := h
  have h18 : σ (.n 12) = gen ^ (τ - 4) := by
    rw [e18, htg, e17, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4),
      word_ginv4_mul, mul_one]
    congr 1
  have h20 : σ (.n 14) = gen ^ (τ - 3) := by
    rw [e20, h18, e19, word_gen, ← pow_succ]; congr 1; omega
  -- the step chain: bits 3 and 4
  set c : ℕ → E := fun k ↦ σ (.n (18 + k)) with hc
  have hcb : ∀ k < 2, c k * c k = c k := by
    intro k hk
    interval_cases k
    · exact b3.symm
    · exact b4.symm
  have h34 : σ (.n 28) = ∏ j ∈ Finset.range 2, (1 + c j * (gen ^ 2 ^ j + 1)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hc]
    rw [e34, e33, e32, e31, e30, e29, e28, e27, e26]
    simp only [word_one, Nat.reduceAdd, word_3, word_5]
  rw [prod_gen_pow_of_bool hcb] at h34
  set S := bitsVal (fun j ↦ decide (c j = 1)) 2 with hS
  have hSlt : S < 4 := bitsVal_lt _ 2
  -- the remainder chain: bits 0, 1, 2
  set r : ℕ → E := fun k ↦ σ (.n (15 + k)) with hr
  have hrb : ∀ k < 3, r k * r k = r k := by
    intro k hk
    interval_cases k
    · exact b0.symm
    · exact b1.symm
    · exact b2.symm
  have h48 : σ (.n 42) = ∏ j ∈ Finset.range 3, (1 + r j * (gen ^ 2 ^ j + 1)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hr]
    rw [e48, e47, e46, e45, e44, e43, e42, e41, e40, e39, e38, e37, e36, e35]
    simp only [word_one, Nat.reduceAdd, word_3, word_5, word_17]
  rw [prod_gen_pow_of_bool hrb] at h48
  set R := bitsVal (fun j ↦ decide (r j = 1)) 3 with hR
  have hRlt : R < 8 := bitsVal_lt _ 3
  -- the check
  have hchk : gen ^ (8 * S + R) = gen ^ (τ - 3) := by
    have := eq_of_add_eq_zero' heq
    rw [e52, e51, e50, e49, h34, h48, e54, e53, h18, word_gen, ← pow_succ] at this
    rw [show 8 * S + R = S + S + (S + S) + (S + S + (S + S)) + R by ring]
    simp only [pow_add]
    rw [this]
    congr 1; omega
  have hy := gen_pow_inj (by omega) (by omega) hchk
  refine ⟨h18, h20, ?_, ?_, hn⟩
  · rw [h34]; congr 1; simp only [krStep]; omega
  · rw [h48]; congr 1; simp only [krStep]; omega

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

/-- **The segment** and the committed outputs' value, on a table's reader from a token naming
`S`: with `in_value` waiting, the permutation squeezes the segment coordinate `63`, stored at
`rho·g^4·pack_g` (`59`), the token `65` naming the state after; the value `66` read at the cursor,
its cells `67`, `68`. -/
theorem vkSeg_holds (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {S : KeccakState}
    (ht : rd.TokenOf (σ (.n 0)) S) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ vkSegT next kret) :
    σ (.n 59) = σ (.n 3) * gen ^ 4 * σ (.n 12) ∧ σ (.n 60) = word 1 0 ∧ σ (.n 61) = 0 ∧
      σ (.n 62) = 0 ∧
      (∃ S1, (⟨S, [(σ (.n 5), dsObserve)]⟩ : Fs).squeeze = (σ (.n 63), ⟨S1, []⟩) ∧
        rd.TokenOf (σ (.n 65)) S1) ∧
      LoadHolds rd (σ (.n 59)) 0 (σ (.n 63)) ∧
      (LoadHolds rd (σ (.n 1)) 0 (σ (.n 66)) ∧ FsPackOk σ (.n 66) 67 dsObserve) ∧ next := by
  rw [vkSegT, holdsList_append, holdsList_append, holdsList_append, holdsList_append] at h
  obtain ⟨p55, h⟩ := (holds_fsPackT _ _ _ _ _).1 h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e57, e58, e59, h⟩ := h
  obtain ⟨⟨z60, z61, z62⟩, h⟩ := (holds_padRunT _ _ _).1 h
  obtain ⟨hp, h⟩ := (holds_permA (C := C) (rd := rd) (σ := σ)
    (msgs := permIns 1 [.n 55, .n 56] 61) (tok := .n 0) (c := .n 63) (d := .n 64) (t' := .n 65)
    (by simp [permIns]) _ kret).1 h
  obtain ⟨l63, h⟩ := h
  obtain ⟨⟨l66, p66⟩, hn⟩ := (holds_fsNextT _ _ _ _ _).1 h
  set s0 : Fs := ⟨S, [(σ (.n 5), dsObserve)]⟩ with hs0
  have hmsg : (permIns 1 [.n 55, .n 56] 61).map σ = permMsgs s0.pend := by
    rw [permMsgs_eq _ (by simp [hs0])]
    have c55 := fsPackT_cells p55
    simp only [Prod.ext_iff] at c55
    simp [permIns, pendCells, hs0, c55.1, c55.2, z61, z62]
  rw [hmsg] at hp
  obtain ⟨q1, q2, q3⟩ := hp.squeeze hf hrows (by simp [hs0]) ht
  refine ⟨by rw [e59, e58, e57, word_16], z60, z61, z62, ⟨_, ?_, q2⟩, l63, ⟨l66, p66⟩, hn⟩
  rw [q1]
  exact congrArg (Prod.mk _) (Fs.eq_of_pend q3)

/-- **`verify_keccak`'s head**, on a table's reader from a token naming `S`. -/
theorem vkHeadT_holds (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {S : KeccakState}
    (ht : rd.TokenOf (σ (.n 0)) S) {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (htg : σ (.n 2) = gen ^ τ) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ vkHeadT next kret) :
    σ (.n 12) = gen ^ (τ - 4) ∧ σ (.n 14) = gen ^ (τ - 3) ∧
    σ (.n 28) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 42) = gen ^ ((τ - 3) % krStep) ∧
    σ (.n 59) = σ (.n 3) * gen ^ τ ∧ σ (.n 60) = word 1 0 ∧ σ (.n 61) = 0 ∧ σ (.n 62) = 0 ∧
    (∃ S1, (⟨S, [(σ (.n 5), dsObserve)]⟩ : Fs).squeeze = (σ (.n 63), ⟨S1, []⟩) ∧
      rd.TokenOf (σ (.n 65)) S1) ∧
    LoadHolds rd (σ (.n 59)) 0 (σ (.n 63)) ∧
    (LoadHolds rd (σ (.n 1)) 0 (σ (.n 66)) ∧ FsPackOk σ (.n 66) 67 dsObserve) ∧ next := by
  rw [vkHeadT, holdsList_append, holdsList_append] at h
  obtain ⟨h12, h14, h28, h42, h⟩ := vkBits_holds hτ1 hτ2 htg h
  have h := vkRounds_holds h
  obtain ⟨e59, h⟩ := vkSeg_holds hf hrows ht h
  refine ⟨h12, h14, h28, h42, ?_, h⟩
  rw [e59, h12, mul_assoc, ← pow_add, show 4 + (τ - 4) = τ by omega]

end
end LeanVM.Guest.B1.VerifySub
