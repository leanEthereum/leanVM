/-
  LeanVM.Guest.B1.KeccakGkr.VkHead

  `verify_keccak`'s head: `pack_g`, `y`'s bits, `step_g`, `rem_g`; the output word's coordinates.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# `y` in the exponent, the output word's coordinates

With the table's height `τ` (`tau_g = g^τ`), `pack_g = g^(τ - 4)` is `y_g`; the hinted bits of
`y = τ - 4`, pinned boolean, give `step_g = g^(y / 8)` and `rem_g = g^(y % 8)`, which
`assert step_g⁸·rem_g = y_g` ties back to `y`. Then six squeezes with nothing waiting draw the
output word's coordinates (`vkWordT_holds`).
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

/-- **`y` in the exponent**: `pack_g = g^y`, `step_g = g^⌊y/8⌋` and `rem_g = g^(y % 8)`,
`y = τ - 4`. -/
theorem vkBits_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkBitsT next kret) :
    σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) ∧
      σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 4) / krStep) ∧
      σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 4) % krStep) ∧ next := by
  simp only [vkBitsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e17, e18, -, b0, b1, b2, b3, b4, e26, e27, e28, e29, e30, e31, e32, e33, e34,
    e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52,
    heq, hn⟩ := h
  have h18 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) := by
    rw [e18, htg, e17, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4),
      word_ginv4_mul, mul_one]
    congr 1
  -- the step chain: bits 3 and 4
  set c : ℕ → E := fun k ↦ σ (.n (val% «verify_keccak» "y_bits[3]" + k)) with hc
  have hcb : ∀ k < 2, c k * c k = c k := by
    intro k hk
    interval_cases k
    · exact b3.symm
    · exact b4.symm
  have h34 : σ (.n (val% «verify_keccak» "step_g@2")) = ∏ j ∈ Finset.range 2, (1 + c j * (gen ^ 2 ^ j + 1)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hc]
    rw [e34, e33, e32, e31, e30, e29, e28, e27, e26]
    simp only [word_one, Nat.reduceAdd, word_3, word_5]
  rw [prod_gen_pow_of_bool hcb] at h34
  set S := bitsVal (fun j ↦ decide (c j = 1)) 2 with hS
  have hSlt : S < 4 := bitsVal_lt _ 2
  -- the remainder chain: bits 0, 1, 2
  set r : ℕ → E := fun k ↦ σ (.n (val% «verify_keccak» "y_bits[0]" + k)) with hr
  have hrb : ∀ k < 3, r k * r k = r k := by
    intro k hk
    interval_cases k
    · exact b0.symm
    · exact b1.symm
    · exact b2.symm
  have h48 : σ (.n (val% «verify_keccak» "rem_g@3")) = ∏ j ∈ Finset.range 3, (1 + r j * (gen ^ 2 ^ j + 1)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hr]
    rw [e48, e47, e46, e45, e44, e43, e42, e41, e40, e39, e38, e37, e36, e35]
    simp only [word_one, Nat.reduceAdd, word_3, word_5, word_17]
  rw [prod_gen_pow_of_bool hrb] at h48
  set R := bitsVal (fun j ↦ decide (r j = 1)) 3 with hR
  have hRlt : R < 8 := bitsVal_lt _ 3
  -- the check
  have hchk : gen ^ (8 * S + R) = gen ^ (τ - 4) := by
    have := eq_of_add_eq_zero' heq
    rw [e52, e51, e50, e49, h34, h48, h18] at this
    rw [show 8 * S + R = S + S + (S + S) + (S + S + (S + S)) + R by ring]
    simp only [pow_add]
    exact this
  have hy := gen_pow_inj (by omega) (by omega) hchk
  refine ⟨h18, ?_, ?_, hn⟩
  · rw [h34]; congr 1; simp only [krStep]; omega
  · rw [h48]; congr 1; simp only [krStep]; omega

/-- **`verify_keccak`'s head**: the capacity copied, `y` in the exponent. -/
theorem vkHeadT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ vkHeadT next kret) :
    (cap5 (val% «verify_keccak» "sp[0]@1")).map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] ∧
    σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4) ∧
    σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 4) / krStep) ∧
    σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 4) % krStep) ∧ next := by
  rw [vkHeadT, holdsList_append, holdsList_map_atoms] at h
  obtain ⟨hcp, h⟩ := h
  simp only [Atom.Holds] at hcp
  refine ⟨?_, vkBits_holds hτ1 hτ2 htg h⟩
  simp only [cap5, List.map_cons, List.map_nil]
  rw [hcp 0 (by omega), hcp 1 (by omega), hcp 2 (by omega), hcp 3 (by omega), hcp 4 (by omega)]

/-! ## Copies and squeezes -/

theorem copyWordsT_holds {src dst : V} {sOff dOff b n : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (copyWordsT src dst sOff dOff b n) next kret) :
    (∀ i < n, LoadHolds rd (σ src) (sOff + i) (σ (.n (b + i))) ∧
      LoadHolds rd (σ dst) (dOff + i) (σ (.n (b + i)))) ∧ next := by
  rw [copyWordsT, holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  refine ⟨fun i hi ↦ ?_, h.2⟩
  have := h.1 i hi
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at this
  exact this

/-- A squeeze with nothing waiting, on the zero cells from `z`. -/
theorem sqZeroT_holds {z capb o : ℕ} {cap : List E} (hcap : (cap5 capb).map σ = cap)
    (hz : ∀ k < 4, σ (.n (z + k)) = 0) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (sqZeroT z capb o) next kret) :
    σ (.n o) = (⟨cap, []⟩ : Fs).squeeze.1 ∧
      (cap5 (o + 8)).map σ = (⟨cap, []⟩ : Fs).squeeze.2.cap ∧ next := by
  rw [sqZeroT] at h
  simp only [keccakA, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨hk, hn⟩ := h
  have hin : ([V.n z, .n z, .n z, .n z, .n z, .n (z + 1), .n (z + 2), .n (z + 3)] ++ cap5 capb).map σ =
      rateOf (⟨cap, []⟩ : Fs).pend ++ (⟨cap, []⟩ : Fs).cap := by
    rw [List.map_append, hcap, rateOf_nil]
    have h0 := hz 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp [h0, hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]
  have := squeeze_atom (s := ⟨cap, []⟩) hk hin (b := o) rfl
  refine ⟨this.1, ?_, hn⟩
  rw [← this.2]
  simp [cap5, List.range_succ]

/-- The squeeze `i` of the output word's coordinates, from the capacity at `wordCap i`. -/
private theorem wordSq_holds {i : ℕ} (hz : ∀ k < 4,
      σ (.n (val% «verify_keccak» "s13.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s1.t.s0#0" + 1 + k)) = 0)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ
      (sqZeroT (val% «verify_keccak» "s13.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s1.t.s0#0" + 1) (wordCap i)
          (val% «verify_keccak» "nxt[0]@1" + 13 * i) ⧺
        [.atom (.load (.n (val% «verify_keccak» "nxt[0]@1" + 13 * i)) (.n (val% «verify_keccak» "r_word")) i)])
      next kret) :
    σ (.n (val% «verify_keccak» "nxt[0]@1" + 13 * i)) = (⟨(cap5 (wordCap i)).map σ, []⟩ : Fs).squeeze.1 ∧
      (⟨(cap5 (wordCap i)).map σ, []⟩ : Fs).squeeze.2 = ⟨(cap5 (wordCap (i + 1))).map σ, []⟩ ∧
      LoadHolds rd (σ (.n (val% «verify_keccak» "r_word"))) i (σ (.n (val% «verify_keccak» "nxt[0]@1" + 13 * i))) ∧
      next := by
  rw [holdsList_append] at h
  obtain ⟨q1, q2, h⟩ := sqZeroT_holds rfl hz h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  refine ⟨q1, ?_, h⟩
  rw [show (⟨(cap5 (wordCap i)).map σ, []⟩ : Fs).squeeze.2 =
    ⟨(⟨(cap5 (wordCap i)).map σ, []⟩ : Fs).squeeze.2.cap, []⟩ from rfl, ← q2]
  simp only [wordCap, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- **The output word's coordinates**: six squeezes with nothing waiting on the carried
capacity, stored at `r_word`. -/
theorem vkWordT_holds {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ vkWordT next kret) :
    ∃ wp : List E, wp.length = 6 ∧ ReadsAt rd (σ (.n (val% «verify_keccak» "r_word"))) wp ∧
      (⟨(cap5 (val% «verify_keccak» "sp[0]@1")).map σ, []⟩ : Fs).squeezeN 6 =
        (wp, ⟨(cap5 (val% «verify_keccak» "nxt[8]@6")).map σ, []⟩) ∧ next := by
  rw [vkWordT, holdsList_append, holdsList_append, holdsList_map_atoms,
    holdsList_range_flatten _ _ (fun _ ↦ rfl)] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨-, -, hzs, hall, hn⟩ := h
  have hz : ∀ k < 4,
      σ (.n (val% «verify_keccak» "s13.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s1.t.s0#0" + 1 + k)) = 0 :=
    fun k hk ↦ by rw [hzs k hk, word_zero]
  have hstep := fun i (hi : i < 6) ↦ wordSq_holds (rd := rd) (σ := σ) (C := C) hz (hall i hi)
  -- the squeezes from `j`, `m` of them
  have chain : ∀ m j, j + m ≤ 6 → (⟨(cap5 (wordCap j)).map σ, []⟩ : Fs).squeezeN m =
      ((List.range m).map (fun k ↦ σ (.n (val% «verify_keccak» "nxt[0]@1" + 13 * (j + k)))),
        ⟨(cap5 (wordCap (j + m))).map σ, []⟩) := by
    intro m
    induction m with
    | zero => intro j _; rfl
    | succ m ih =>
      intro j hj
      obtain ⟨s1, s2, -⟩ := hstep j (by omega)
      rw [Fs.squeezeN, s2, ih (j + 1) (by omega), ← s1, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.add_zero, Function.comp_def,
        show ∀ k, j + 1 + k = j + (k + 1) from fun k ↦ by omega]
  refine ⟨(List.range 6).map (fun k ↦ σ (.n (val% «verify_keccak» "nxt[0]@1" + 13 * k))), by simp,
    fun k hk ↦ ?_, ?_, hn⟩
  · simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    exact (hstep k hk).2.2.1
  · have := chain 6 0 (by omega)
    simp only [Nat.zero_add] at this
    rw [show wordCap 0 = val% «verify_keccak» "sp[0]@1" from rfl,
      show wordCap 6 = val% «verify_keccak» "nxt[8]@6" from rfl] at this
    exact this

end
end LeanVM.Guest.B1.VerifySub
