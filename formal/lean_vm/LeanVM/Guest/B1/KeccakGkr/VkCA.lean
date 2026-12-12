/-
  LeanVM.Guest.B1.KeccakGkr.VkCA

  `verify_keccak`'s head, completely: `y` in the exponent, the opening's rounds, the segment's
  squeeze, the committed word.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkHead
public import LeanVM.Guest.B1.KeccakGkr.VkCSpec
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.Value.Bits
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.KeccakGkr.PackLoop
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The head, completely

On a valuation satisfying the equations of the body (`GoodS`, the honest valuation `vkσ`):

* `vkBits_complete`: the bits of `y = τ - 3` hinted, `y` in the exponent (`y_g`,
  `step_g = g^(y/8)`, `rem_g = g^(y%8)`) is computed and the section holds (its pins, its check);
* `vkHead_complete`: from a pointer whose memory holds `capOf S0` at `8..12`, the segment's
  squeeze is the permutation of the five loaded words (its run from `67` holds `(⟨S0, []⟩).perm`, its
  challenge at `82`),
  the committed word is read at the cursor, and the head holds once the segment's store does.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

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
    (hbits : ∀ j < 5, σ (.n (14 + j)) = bitE ((τ - 3).testBit j)) :
    σ (.n 11) = gen ^ (τ - 4) ∧ σ (.n 13) = gen ^ (τ - 3) ∧
      σ (.n 27) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 41) = gen ^ ((τ - 3) % krStep) ∧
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
  have c10 := cst 10 (word 8070450532247928836 0) (by simp [vkBitsT])
  have m11 := mul 11 2 10 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c12 := cst 12 (word 2 0) (by simp [vkBitsT])
  have m13 := mul 13 11 12 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c19 := cst 19 (word 1 0) (by simp [vkBitsT]); have c20 := cst 20 (word 3 0) (by simp [vkBitsT])
  have m21 := mul 21 17 20 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a22 := add 22 19 21 (by simp [vkBitsT])
  have c23 := cst 23 (word 1 0) (by simp [vkBitsT]); have c24 := cst 24 (word 5 0) (by simp [vkBitsT])
  have m25 := mul 25 18 24 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a26 := add 26 23 25 (by simp [vkBitsT])
  have m27 := mul 27 22 26 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c28 := cst 28 (word 1 0) (by simp [vkBitsT]); have c29 := cst 29 (word 3 0) (by simp [vkBitsT])
  have m30 := mul 30 14 29 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a31 := add 31 28 30 (by simp [vkBitsT])
  have c32 := cst 32 (word 1 0) (by simp [vkBitsT]); have c33 := cst 33 (word 5 0) (by simp [vkBitsT])
  have m34 := mul 34 15 33 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a35 := add 35 32 34 (by simp [vkBitsT])
  have m36 := mul 36 31 35 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c37 := cst 37 (word 1 0) (by simp [vkBitsT]); have c38 := cst 38 (word 17 0) (by simp [vkBitsT])
  have m39 := mul 39 16 38 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have a40 := add 40 37 39 (by simp [vkBitsT])
  have m41 := mul 41 36 40 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m42 := mul 42 27 27 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m43 := mul 43 42 42 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m44 := mul 44 43 43 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have m45 := mul 45 44 41 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have c46 := cst 46 (word 2 0) (by simp [vkBitsT])
  have m47 := mul 47 11 46 (by simp [vkBitsT]) (by norm_num) (by norm_num)
  have b0 := hbits 0 (by norm_num); have b1 := hbits 1 (by norm_num)
  have b2 := hbits 2 (by norm_num); have b3 := hbits 3 (by norm_num)
  have b4 := hbits 4 (by norm_num)
  simp only [Nat.add_zero, Nat.reduceAdd] at b0 b1 b2 b3 b4
  set y := τ - 3 with hy
  have hy32 : y < 32 := by omega
  have h11 : σ (.n 11) = gen ^ (τ - 4) := by
    rw [m11, h2, c10, show τ = τ - 4 + 4 by omega, pow_add, mul_assoc, mul_comm (gen ^ 4),
      word_ginv4_mul, mul_one]
    congr 1
  have h13 : σ (.n 13) = gen ^ y := by
    rw [m13, h11, c12, word_gen, ← pow_succ]; congr 1; omega
  have h27 : σ (.n 27) = gen ^ (y / 8) := by
    rw [m27, a26, m25, c24, c23, a22, m21, c20, c19, b3, b4, word_one, word_3, word_5,
      ← div8_bits hy32, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h41 : σ (.n 41) = gen ^ (y % 8) := by
    rw [m41, a40, m39, c38, c37, m36, a35, m34, c33, c32, a31, m30, c29, c28, b0, b1, b2, word_one,
      word_3, word_5, word_17, ← mod8_bits hy32, ← prod_bitE_gen_pow]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h45 : σ (.n 45) = gen ^ y := by
    rw [m45, m44, m43, m42, h27, h41]
    simp only [← pow_add]
    congr 1; omega
  refine ⟨h11, h13, by simpa only [krStep] using h27, by simpa only [krStep] using h41,
    fun {next kret} hn ↦ ?_⟩
  simp only [vkBitsT, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨c10, m11, c12, m13, trivial, ?_, ?_, ?_, ?_, ?_, c19, c20, m21, a22, c23, c24, m25, a26,
    m27, c28, c29, m30, a31, c32, c33, m34, a35, m36, c37, c38, m39, a40, m41, m42, m43, m44, m45,
    c46, m47, ?_, hn⟩
  · rw [b0, bitE_mul_self]
  · rw [b1, bitE_mul_self]
  · rw [b2, bitE_mul_self]
  · rw [b3, bitE_mul_self]
  · rw [b4, bitE_mul_self]
  · rw [h45, m47, c46, h11, word_gen, ← pow_succ, show τ - 4 + 1 = y by omega]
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
    (hbits : ∀ j < 5, σ (.n (14 + j)) = bitE ((τ - 3).testBit j)) {S0 : KeccakState}
    (hfs : ∀ j < 5, LoadHolds rd (σ (.n 0)) (8 + j) ((capOf S0).getD j 0)) {committed : E}
    (hcur : LoadHolds rd (σ (.n 1)) 0 committed) :
    σ (.n 11) = gen ^ (τ - 4) ∧ σ (.n 13) = gen ^ (τ - 3) ∧
    σ (.n 27) = gen ^ ((τ - 3) / krStep) ∧ σ (.n 41) = gen ^ ((τ - 3) % krStep) ∧
    σ (.n 56) = σ (.n 3) * gen ^ τ ∧ PadRunOk σ 62 ∧
    RunOf σ (vRun 67 13) (⟨S0, []⟩ : Fs).perm ∧ σ (.n 82) = challengeOf (⟨S0, []⟩ : Fs).perm ∧
    σ (.n 83) = committed ∧ FsPackOk σ (.n 83) 84 dsObserve ∧
    ∀ {next : Prop} {kret : List E → Prop}, LoadHolds rd (σ (.n 56)) 0 (σ (.n 82)) → next →
      Stmt.HoldsList C rd σ vkHeadT next kret := by
  have gx : ∀ a, Stmt.atom a ∈ vkRoundsT ++ vkSegT → Good rd vkSt w σ a := fun a ha ↦
    hg (.atom a) (by simp only [vkHeadT, List.mem_append] at ha ⊢; tauto)
      (by simpa using List.all_eq_true.mp vkHeadRest_noPin _ ha)
  obtain ⟨h11, h13, h27, h41, HB⟩ := vkBits_complete (C := C) hτ1 hτ2
    (fun s hs hp ↦ hg s (by simp only [vkHeadT, List.mem_append]; tauto) hp) h2 hbits
  -- the rounds
  have c48 : σ (.n 48) = word 2 0 := gx (.const (.n 48) _) (by simp [vkRoundsT])
  have m49 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 49) (.n 11) (.n 48)) (by simp [vkRoundsT]))
  have m50 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 50) (.n 49) (.n 49)) (by simp [vkRoundsT]))
  have m51 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 51) (.n 50) (.n 50)) (by simp [vkRoundsT]))
  have m52 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 52) (.n 51) (.n 49)) (by simp [vkRoundsT]))
  -- the point and the segment
  have c54 : σ (.n 54) = word 16 0 := gx (.const (.n 54) _) (by simp [vkSegT])
  have m55 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 55) (.n 3) (.n 54)) (by simp [vkSegT]))
  have m56 := mulG (by norm_num) (by norm_num) (gx (.mul (.n 56) (.n 55) (.n 11)) (by simp [vkSegT]))
  have h56 : σ (.n 56) = σ (.n 3) * gen ^ τ := by
    rw [m56, m55, c54, h11, show (16 : ℕ) = 2 ^ 4 from rfl, word_two_pow (by norm_num), mul_assoc,
      ← pow_add, show 4 + (τ - 4) = τ by omega]
  -- the five loads through `fs0`
  have hld : ∀ j < 5, σ (.n (57 + j)) = (capOf S0).getD j 0 := by
    intro j hj
    exact load_val (gx (.load (.n (57 + j)) (.n 0) (8 + j)) (by
      simp only [vkSegT, stLoadT, List.mem_append, List.mem_cons]
      interval_cases j <;> simp)) (head_notSt (Or.inl rfl)) (hfs j hj)
  have hcap : CapV σ (vRun 57 5) S0 := by
    unfold CapV
    refine List.ext_getElem (by simp [capOf]) fun j h1 h2 ↦ ?_
    have hj : j < 5 := by simpa using h1
    rw [List.getElem_map, getElem_vRun, hld j hj, List.getD_eq_getElem _ _ (by simpa [capOf] using hj)]
  -- the padding run
  have hpad : PadRunOk σ 62 := by
    refine ⟨gx (.const (.n 62) _) (by simp [vkSegT, padRunT]), gx (.const (.n 63) _) (by simp [vkSegT, padRunT]),
      gx (.const (.n 64) _) (by simp [vkSegT, padRunT]), gx (.const (.n 65) _) (by simp [vkSegT, padRunT]),
      gx (.const (.n 66) _) (by simp [vkSegT, padRunT])⟩
  have hz : σ (.n 63) = 0 ∧ σ (.n (63 + 1)) = 0 := ⟨hpad.2.1, hpad.2.2.1⟩
  -- the segment's squeeze
  have hins : ∀ v ∈ rateIns 0 [] 63 ++ vRun 57 5, (σ v).limb 2 = 0 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · simp only [rateIns, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact zero_limb2 hpad.2.1 | exact zero_limb2 hpad.2.2.1 | exact zero_limb2 hpad.2.2.2.1
        | exact zero_limb2 hpad.2.2.2.2
    · exact capV_limb2 hcap v hv
  have hk := keccakA_complete (ins := rateIns 0 [] 63 ++ vRun 57 5) (outs := vRun 67 13) (z := 63)
    (by simp [rateIns]) (by simp) (gx _ (by simp [vkSegT, permA])) hz hins
  have hr : (rateIns 0 [] 63).map σ = rateOf (⟨S0, []⟩ : Fs).pend :=
    rateIns_words (σ := σ) (ps := []) (rate := []) (z := 63) (by simp) (by simp) hpad (by omega) rfl
  have hrun := permV (s := ⟨S0, []⟩) hr hcap hz hk
  -- `challenge_from_state`
  have gc : ∀ x, Stmt.atom x ∈ challengeT (.n 67) (.n 68) 80 → Good rd vkSt w σ x :=
    fun x hx ↦ gx x (by simp [vkSegT, hx])
  have c80 : σ (.n 80) = word 0 0 1 := gc (.const (.n 80) _) (by simp [challengeT])
  have m81 := mulG (by norm_num) (by norm_num) (gc (.mul (.n 81) (.n 80) (.n 68)) (by simp [challengeT]))
  have a82 : σ (.n 82) = σ (.n 67) + σ (.n 81) := gc (.add (.n 82) (.n 67) (.n 81)) (by simp [challengeT])
  have hch : ChallengeOk σ (.n 67) (.n 68) 80 := ⟨c80, m81, a82⟩
  have c82 : σ (.n 82) = challengeOf (⟨S0, []⟩ : Fs).perm := runOf_challengeT hrun hch
  -- the committed word
  have l83 : σ (.n 83) = committed :=
    load_val (gx (.load (.n 83) (.n 1) 0) (by simp [vkSegT, fsNextT])) (head_notSt (Or.inr rfl)) hcur
  obtain ⟨-, -, H83⟩ := fsNext_complete (C := C) (S := vkSt) (w := w) (cur := .n 1) (off := 0) (b := 83)
    (fun s hs ↦ hg s (by simp only [vkHeadT, vkSegT, List.mem_append]; tauto)
      (by simpa using List.all_eq_true.mp vkHeadRest_noPin s (by simp only [vkSegT, List.mem_append]; tauto)))
    (head_notSt (Or.inr rfl)) hcur
  have p83 : FsPackOk σ (.n 83) 84 dsObserve :=
    (fsNextT_facts (rd := rd) (σ := σ) ((holdsList_atoms (C := C) (fsNextT_atoms (.n 1) 0 83) True
      (fun _ ↦ False)).1 (H83 trivial)).1).2
  refine ⟨h11, h13, h27, h41, h56, hpad, hrun, c82, l83, p83, fun {next kret} l82 hn ↦ ?_⟩
  rw [vkHeadT, holdsList_append, holdsList_append]
  refine HB ?_
  simp only [vkRoundsT, vkSegT, holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨c48, m49, m50, m51, m52, trivial, c54, m55, m56, ?_⟩
  refine (holds_stLoadT _ _ _ _).2 ⟨fun j hj ↦ by rw [hld j hj]; exact hfs j hj, ?_⟩
  refine (holds_padRunT _ _ _).2 ⟨hpad, ?_⟩
  simp only [permA, Stmt.Holds]
  refine ⟨hk, (holds_challengeT _ _ _ _ _).2 ⟨hch, ?_⟩⟩
  exact ⟨l82, H83 hn⟩

end
end LeanVM.Guest.B1.VerifySub
