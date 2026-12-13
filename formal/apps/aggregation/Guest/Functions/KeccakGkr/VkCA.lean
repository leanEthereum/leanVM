/-
  Guest.Functions.KeccakGkr.VkCA

  `verify_keccak`'s head, completely: `y` in the exponent, the opening's rounds, the segment's
  squeeze, the committed word.
-/

module

import Guest.Functions.KeccakGkr.VkHead
public import Guest.Functions.KeccakGkr.VkCSpec
public import Guest.Functions.KeccakGkr.LayerCBlock
public import Guest.Value.Bits
import Guest.Functions.KeccakGkr.FsComplete
import Guest.Functions.KeccakGkr.Lib
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The head, completely

On a valuation satisfying the equations of the body (`GoodS`, the honest valuation `vkσ`):

* `vkBits_complete`: the bits of `y = τ - 3` hinted, `y` in the exponent (`y_g`,
  `step_g = g^(y/8)`, `rem_g = g^(y%8)`) is computed and the section holds (its pins, its check);
* `vkHead_complete`: from a pointer whose memory holds `capOf S0` at `8..12`, the segment's
  squeeze is the permutation of the five loaded words (its run from `68` holds `(⟨S0, []⟩).perm`),
  the committed word is read at the cursor, and the head holds once the segment's store does.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript
open LeanVM.Guest.Functions.ForwardEval
open Common

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem bitE_mul_self (b : Bool) : bitE b * bitE b = bitE b := by cases b <;> simp [bitE]

theorem mulG {d x y : ℕ} (hx : x < d) (hy : y < d)
    (h : Good rd S w σ (.mul (.n d) (.n x) (.n y))) : σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [Good] at h
  rwa [ite_pos' ⟨hx, hy⟩] at h

theorem div8_bits {y : ℕ} (hy : y < 32) : bitsVal (fun j ↦ y.testBit (j + 3)) 2 = y / 8 := by
  interval_cases y <;> rfl

theorem mod8_bits {y : ℕ} (hy : y < 32) : bitsVal (fun j ↦ y.testBit j) 3 = y % 8 := by
  interval_cases y <;> rfl

/-- **`y` in the exponent, completely**: `step_g = g^(y/8)` (`28`), `rem_g = g^(y%8)` (`42`). -/
theorem vkBits_complete {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (hg : ∀ s ∈ vkBitsT, pinB s = false → GoodS rd S w σ s) (h2 : σ (.n 2) = gen ^ τ)
    (hbits : ∀ j < 5, σ (.n (15 + j)) = bitE ((τ - 3).testBit j)) :
    σ (.n 12) = gen ^ (τ - 4) ∧ σ (.n 14) = gen ^ (τ - 3) ∧
      σ (.n 28) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 42) = gen ^ ((τ - 3) % krStep) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkBitsT next kret := by
  have gd : ∀ a, Stmt.atom a ∈ vkBitsT → pinB (.atom a) = false → Good rd S w σ a :=
    fun a h hp ↦ hg (.atom a) h hp
  have cst : ∀ d e, Stmt.atom (.const (.n d) e) ∈ vkBitsT → σ (.n d) = e :=
    fun d e hd ↦ gd (.const (.n d) e) hd rfl
  have mul : ∀ d x y, Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ vkBitsT → x < d → y < d →
      σ (.n d) = σ (.n x) * σ (.n y) := fun d x y hd hx hy ↦
    mulG hx hy (gd _ hd (by simp [pinB]; omega))
  have add : ∀ d x y, Stmt.atom (.add (.n d) (.n x) (.n y)) ∈ vkBitsT →
      σ (.n d) = σ (.n x) + σ (.n y) := fun d x y hd ↦ gd (.add (.n d) (.n x) (.n y)) hd rfl
  have c11 := cst 11 (word 8070450532247928836 0) (by simp [vkBitsT])
  have m12 := mul 12 2 11 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c13 := cst 13 (word 2 0) (by simp [vkBitsT])
  have m14 := mul 14 12 13 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c20 := cst 20 (word 1 0) (by simp [vkBitsT]); have c21 := cst 21 (word 3 0) (by simp [vkBitsT])
  have m22 := mul 22 18 21 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a23 := add 23 20 22 (by simp [vkBitsT])
  have c24 := cst 24 (word 1 0) (by simp [vkBitsT]); have c25 := cst 25 (word 5 0) (by simp [vkBitsT])
  have m26 := mul 26 19 25 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a27 := add 27 24 26 (by simp [vkBitsT])
  have m28 := mul 28 23 27 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c29 := cst 29 (word 1 0) (by simp [vkBitsT]); have c30 := cst 30 (word 3 0) (by simp [vkBitsT])
  have m31 := mul 31 15 30 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a32 := add 32 29 31 (by simp [vkBitsT])
  have c33 := cst 33 (word 1 0) (by simp [vkBitsT]); have c34 := cst 34 (word 5 0) (by simp [vkBitsT])
  have m35 := mul 35 16 34 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a36 := add 36 33 35 (by simp [vkBitsT])
  have m37 := mul 37 32 36 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c38 := cst 38 (word 1 0) (by simp [vkBitsT]); have c39 := cst 39 (word 17 0) (by simp [vkBitsT])
  have m40 := mul 40 17 39 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a41 := add 41 38 40 (by simp [vkBitsT])
  have m42 := mul 42 37 41 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m43 := mul 43 28 28 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m44 := mul 44 43 43 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m45 := mul 45 44 44 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m46 := mul 46 45 42 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c47 := cst 47 (word 2 0) (by simp [vkBitsT])
  have m48 := mul 48 12 47 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have b0 := hbits 0 (by norm_num); have b1 := hbits 1 (by norm_num)
  have b2 := hbits 2 (by norm_num); have b3 := hbits 3 (by norm_num)
  have b4 := hbits 4 (by norm_num)
  simp only [Nat.add_zero, Nat.reduceAdd] at b0 b1 b2 b3 b4
  set y := τ - 3 with hy
  have hy32 : y < 32 := by omega
  have h12 : σ (.n 12) = gen ^ (τ - 4) := by
    rw [m12, h2, c11, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4),
      word_ginv4_mul, mul_one]
    congr 1
  have h14 : σ (.n 14) = gen ^ y := by
    rw [m14, h12, c13, word_gen, ← pow_succ]; congr 1; omega
  have h28 : σ (.n 28) = gen ^ (y / 8) := by
    rw [m28, a27, m26, c25, c24, a23, m22, c21, c20, b3, b4, word_one, word_3, word_5,
      ← div8_bits hy32, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h42 : σ (.n 42) = gen ^ (y % 8) := by
    rw [m42, a41, m40, c39, c38, m37, a36, m35, c34, c33, a32, m31, c30, c29, b0, b1, b2, word_one,
      word_3, word_5, word_17, ← mod8_bits hy32, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h46 : σ (.n 46) = gen ^ y := by
    rw [m46, m45, m44, m43, h28, h42]
    simp only [← pow_add]
    congr 1; omega
  refine ⟨h12, h14, by simpa only [krStep] using h28, by simpa only [krStep] using h42,
    fun {next kret} hn ↦ ?_⟩
  simp only [vkBitsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨c11, m12, c13, m14, trivial, ?_, ?_, ?_, ?_, ?_, c20, c21, m22, a23, c24, c25, m26, a27,
    m28, c29, c30, m31, a32, c33, c34, m35, a36, m37, c38, c39, m40, a41, m42, m43, m44, m45, m46,
    c47, m48, ?_, hn⟩
  · rw [b0, bitE_mul_self]
  · rw [b1, bitE_mul_self]
  · rw [b2, bitE_mul_self]
  · rw [b3, bitE_mul_self]
  · rw [b4, bitE_mul_self]
  · rw [h46, m48, c47, h12, word_gen, ← pow_succ, show τ - 4 + 1 = y by omega]
    exact e_add_self _

/-- The loads of the head that read memory: through the pointer `fs0` and the cursor. -/
def headRdB : Atom → Bool
  | .load _ (.n 0) _ | .load _ (.n 1) _ => true
  | _ => false

theorem vkSt_head : vkSt.all (fun a ↦ !headRdB a) = true := by decide +kernel

theorem head_notSt {d : V} {p off : ℕ} (hp : p = 0 ∨ p = 1) : Atom.load d (.n p) off ∉ vkSt := by
  intro h
  have := List.all_eq_true.mp vkSt_head _ h
  rcases hp with rfl | rfl <;> simp [headRdB] at this

theorem vkHeadRest_noPin : (vkRoundsT ++ vkSegT).all (fun s ↦ !pinB s) = true := by decide +kernel

/-- **`verify_keccak`'s head, completely**, from the pointer `fs0` whose words `8..12` are
`capOf S0` and the committed word at the cursor. -/
theorem vkHead_complete (hg : ∀ s ∈ vkHeadT, pinB s = false → GoodS rd vkSt w σ s)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h2 : σ (.n 2) = gen ^ τ)
    (hbits : ∀ j < 5, σ (.n (15 + j)) = bitE ((τ - 3).testBit j)) {S0 : KeccakState}
    (hfs : ∀ j < 5, LoadHolds rd (σ (.n 0)) (8 + j) ((capOf S0).getD j 0)) {committed : E}
    (hcur : LoadHolds rd (σ (.n 1)) 0 committed) :
    σ (.n 12) = gen ^ (τ - 4) ∧ σ (.n 14) = gen ^ (τ - 3) ∧
    σ (.n 28) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 42) = gen ^ ((τ - 3) % krStep) ∧
    σ (.n 57) = σ (.n 3) * gen ^ τ ∧ PadRunOk σ 63 ∧
    RunOf σ (vRun 68 13) (⟨S0, []⟩ : Fs).perm ∧ σ (.n 68) = challengeOf (⟨S0, []⟩ : Fs).perm ∧
    σ (.n 81) = committed ∧ FsPackOk σ (.n 81) 82 dsObserve ∧
    ∀ {next : Prop} {kret : List E → Prop}, LoadHolds rd (σ (.n 57)) 0 (σ (.n 68)) → next →
      Stmt.HoldsList C rd σ vkHeadT next kret := by
  have gx : ∀ a, Stmt.atom a ∈ vkRoundsT ++ vkSegT → Good rd vkSt w σ a := fun a ha ↦
    hg (.atom a) (by simp only [vkHeadT, List.mem_append] at ha ⊢; tauto)
      (by simpa using List.all_eq_true.mp vkHeadRest_noPin _ ha)
  obtain ⟨h12, h14, h28, h42, HB⟩ := vkBits_complete (C := C) hτ1 hτ2
    (fun s hs hp ↦ hg s (by simp only [vkHeadT, List.mem_append]; tauto) hp) h2 hbits
  -- the rounds
  have c49 : σ (.n 49) = word 2 0 := gx (.const (.n 49) _) (by simp [vkRoundsT])
  have m50 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 50) (.n 12) (.n 49)) (by simp [vkRoundsT]))
  have m51 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 51) (.n 50) (.n 50)) (by simp [vkRoundsT]))
  have m52 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 52) (.n 51) (.n 51)) (by simp [vkRoundsT]))
  have m53 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 53) (.n 52) (.n 50)) (by simp [vkRoundsT]))
  -- the point and the segment
  have c55 : σ (.n 55) = word 16 0 := gx (.const (.n 55) _) (by simp [vkSegT])
  have m56 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 56) (.n 3) (.n 55)) (by simp [vkSegT]))
  have m57 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 57) (.n 56) (.n 12)) (by simp [vkSegT]))
  have h57 : σ (.n 57) = σ (.n 3) * gen ^ τ := by
    rw [m57, m56, c55, h12, show (16 : ℕ) = 2 ^ 4 from rfl, word_two_pow (by norm_num), mul_assoc,
      ← pow_add, show 4 + (τ - 4) = τ by omega]
  -- the five loads through `fs0`
  have hld : ∀ j < 5, σ (.n (58 + j)) = (capOf S0).getD j 0 := by
    intro j hj
    exact load_val (gx (.load (.n (58 + j)) (.n 0) (8 + j)) (by
      simp only [vkSegT, stLoadT, List.mem_append, List.mem_cons]
      interval_cases j <;> simp)) (head_notSt (Or.inl rfl)) (hfs j hj)
  have hcap : CapV σ (vRun 58 5) S0 := by
    unfold CapV
    refine List.ext_getElem (by simp [capOf]) fun j h1 h2 ↦ ?_
    have hj : j < 5 := by simpa using h1
    rw [List.getElem_map, getElem_vRun, hld j hj, List.getD_eq_getElem _ _ (by simpa [capOf] using hj)]
  -- the padding run
  have hpad : PadRunOk σ 63 := by
    refine ⟨gx (.const (.n 63) _) (by simp [vkSegT, padRunT]), gx (.const (.n 64) _) (by simp [vkSegT, padRunT]),
      gx (.const (.n 65) _) (by simp [vkSegT, padRunT]), gx (.const (.n 66) _) (by simp [vkSegT, padRunT]),
      gx (.const (.n 67) _) (by simp [vkSegT, padRunT])⟩
  have hz : σ (.n 64) = 0 ∧ σ (.n (64 + 1)) = 0 := ⟨hpad.2.1, hpad.2.2.1⟩
  -- the segment's squeeze
  have hk := keccakA_complete (ins := rateIns 0 [] 64 ++ vRun 58 5) (outs := vRun 68 13) (z := 64)
    (by simp [rateIns]) (by simp) (gx _ (by simp [vkSegT, permA])) hz
  have hr : (rateIns 0 [] 64).map σ = rateOf (⟨S0, []⟩ : Fs).pend :=
    rateIns_words (σ := σ) (ps := []) (rate := []) (z := 64) (by simp) (by simp) hpad (by omega)
      (by simp)
  have hrun := permV (s := ⟨S0, []⟩) hr hcap hz hk
  have c68 := (runOf_vRun hrun).1
  -- the committed word
  have l81 : σ (.n 81) = committed :=
    load_val (gx (.load (.n 81) (.n 1) 0) (by simp [vkSegT, fsNextT])) (head_notSt (Or.inr rfl)) hcur
  have p81 : FsPackOk σ (.n 81) 82 dsObserve :=
    ⟨gx (.copy (.n 82) (.n 81)) (by simp [vkSegT, fsNextT, fsPackT]),
      gx (.const (.n 83) _) (by simp [vkSegT, fsNextT, fsPackT])⟩
  refine ⟨h12, h14, h28, h42, h57, hpad, hrun, c68, l81, p81, fun {next kret} l68 hn ↦ ?_⟩
  rw [vkHeadT, holdsList_append, holdsList_append]
  refine HB ?_
  simp only [vkRoundsT, vkSegT, holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨c49, m50, m51, m52, m53, trivial, c55, m56, m57, ?_⟩
  refine (holds_stLoadT _ _ _ _).2 ⟨fun j hj ↦ by rw [hld j hj]; exact hfs j hj, ?_⟩
  refine (holds_padRunT _ _ _).2 ⟨hpad, ?_⟩
  simp only [permA, Stmt.Holds]
  refine ⟨hk, l68, ?_⟩
  exact (holds_fsNextT _ _ _ _ _).2 ⟨⟨by rw [l81]; exact hcur, p81⟩, hn⟩

end
end LeanVM.Guest.Functions.VerifySub
