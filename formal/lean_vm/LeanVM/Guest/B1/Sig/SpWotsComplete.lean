/-
  LeanVM.Guest.B1.Sig.SpWotsComplete

  `sp_wots` is complete: on the honest hints, its body holds and returns the leaf `SpWotsOk`
  names.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsSound

/-!
# `sp_wots`, complete

`spHon` is the valuation of `sp_wots`'s names an honest run gives: each group's word at its arm,
each chain's start (its two cells), its windows along the chain, the tips, the running product and
encoding, the leaf's sponge and the leaf. `spWotsRef_honest`: it satisfies the commands. Then
`sp_wots_complete`: whenever `SpWotsOk`'s conditions hold of arms `a` and starts below `2^144`, some
frame of the body takes the arguments to the returns.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-- The valuation of `sp_wots`'s names in an honest run at the arms `a`, the starts `starts`, the
side `b` and the range checks' words `rcs p j` (group `p`) and `src j` (the side). -/
noncomputable def spHon (seedLo c1 c2 : E) (a starts : ℕ → ℕ) (b : ℕ) (rcs : ℕ → ℕ → E)
    (src : ℕ → E) : SpName → E
  | .seedLo => seedLo
  | .c1 => c1
  | .c2 => c2
  | .encLo => ∑ p ∈ Finset.range 16, lit (spDigitsC p (a p))
  | .encHi => ∑ q ∈ Finset.range 8, lit (spDigitsC (16 + q) (a (16 + q)))
  | .side => ofK (addressOfIndex b)
  | .group p => ofK (addressOfIndex (a p))
  | .rc p j => rcs p j
  | .start i _ j => eOfNat128 (starts i / 2 ^ (128 * j) % 2 ^ 128)
  | .run i _ t j => wcell 1 (spChainN seedLo c1 c2 i (t - spDigitOf a i) (spDigitOf a i) (starts i)) j
  | .tip i j => wcell ((1 + i) % 8) (spTipsOf seedLo c1 c2 a starts i) j
  | .prod p => gen ^ ∑ q ∈ Finset.range p, digitSum (a q) 3
  | .enc p => if p ≤ 16 then ∑ q ∈ Finset.range p, lit (spDigitsC q (a q))
      else ∑ q ∈ Finset.range (p - 16), lit (spDigitsC (16 + q) (a (16 + q)))
  | .sideRc j => src j
  | .st _ blk c => if h : c < 13 then
      spongeSt (padCells (spLeafCells seedLo c1 c2 (spTipsOf seedLo c1 c2 a starts)) spLeafLen) 10 blk
        ⟨c, h⟩
      else 0
  | .leaf j => wcell (1 + b) (spLeafV seedLo c1 c2 (spTipsOf seedLo c1 c2 a starts)) j
  | .bit => lit b

theorem valueOf_halves {v : ℕ} (hv : v < 2 ^ 144) :
    (valueOf (eOfNat128 (v / 2 ^ (128 * 0) % 2 ^ 128)) (eOfNat128 (v / 2 ^ (128 * 1) % 2 ^ 128))).toNat
      = v := by
  rw [toNat_valueOf, cellNat_eOfNat128 (Nat.mod_lt _ (by positivity)),
    cellNat_eOfNat128 (Nat.mod_lt _ (by positivity))]
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one]
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 16 ∣ 2 ^ 128),
    Nat.mod_eq_of_lt (show v / 2 ^ 128 < 2 ^ 16 by omega)]
  omega

variable {rd : Reader}

/-- **An honest run of `sp_wots`'s reference function**: at arms `a` below `64` whose words are
range checked, digits of sum `142`, starts below `2^144` and a range checked side `b < 2`, the
honest valuation satisfies the commands, takes the parameters to `SpWotsOk`'s arguments and
returns its leaf and bit. -/
theorem spWotsRef_honest (seedLo c1 c2 : E) {a starts : ℕ → ℕ} {b : ℕ} (hb : b < 2)
    (hs : ∀ i < 72, starts i < 2 ^ 144)
    (ha : ∀ p < 24, a p < 64 ∧ RangeChecked rd (ofK (addressOfIndex (a p))) (word (2 ^ 63) 0))
    (hsum : ∑ i ∈ Finset.range 72, spDigitOf a i = 142)
    (hside : RangeChecked rd (ofK (addressOfIndex b)) (word 2 0)) :
    ∃ ρ : SpName → E, spWotsRef.params.map ρ = [seedLo, c1, c2,
        ∑ p ∈ Finset.range 16, lit (spDigitsC p (a p)),
        ∑ q ∈ Finset.range 8, lit (spDigitsC (16 + q) (a (16 + q))), ofK (addressOfIndex b)] ∧
      Cmd.SatList rd ρ spWotsRef.body ∧
      spWotsRef.rets.map (Tm.eval ρ) =
        [wcell (1 + b) (spLeafV seedLo c1 c2 (spTipsOf seedLo c1 c2 a starts)) 0,
          wcell (1 + b) (spLeafV seedLo c1 c2 (spTipsOf seedLo c1 c2 a starts)) 1, lit b] := by
  choose y t1 t2 hl1 hk hl2 using fun p (hp : p < 24) => (ha p hp).2
  obtain ⟨sy, st1, st2, sl1, sk, sl2⟩ := hside
  let rcs : ℕ → ℕ → E := fun p j =>
    if hp : p < 24 then (if j = 0 then y p hp else if j = 1 then t1 p hp else t2 p hp) else 0
  let src : ℕ → E := fun j => if j = 0 then sy else if j = 1 then st1 else st2
  set ρ := spHon seedLo c1 c2 a starts b rcs src
  have hd : ∀ i, spDigitOf a i ≤ 3 := fun i => Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  -- a walk, in the arm its group takes
  have hwalk : ∀ i < 72, Cmd.SatList rd ρ (spWalk i (a (i / 3)) (spDigitOf a i)) := by
    intro i hi
    have hv := hs i hi
    have hstart : (valueOf (ρ (.start i (a (i / 3)) 0)) (ρ (.start i (a (i / 3)) 1))).toNat = starts i :=
      valueOf_halves hv
    unfold spWalk
    split
    · rename_i h3
      refine Cmd.satList_cons.mpr ⟨sat_place_iff.mpr ?_, trivial⟩
      simp only [Tm.eval, hstart]
      simp [ρ, spHon, spTipsOf, h3, spChainN]
    · rename_i h3
      refine Cmd.satList_cons.mpr ⟨sat_place_iff.mpr ?_, ?_⟩
      · simp only [Tm.eval, hstart]
        simp [ρ, spHon, spChainN]
      · rw [Cmd.satList_unroll]
        intro s hs1 hs2
        have hlt := spChainN_lt seedLo c1 c2 i (s - spDigitOf a i) (spDigitOf a i) _ hv
        refine Cmd.satList_cons.mpr ⟨?_, trivial⟩
        split
        · rename_i h2
          subst h2
          refine (sat_step_iff hlt rfl rfl).mpr ?_
          simp only [Tm.eval, ρ, spHon, spTipsOf, Nat.mod_mod]
          rw [show 3 - spDigitOf a i = 2 - spDigitOf a i + 1 by omega, spChainN_succ,
            show spDigitOf a i + (2 - spDigitOf a i) = 2 by omega]
        · rename_i h2
          refine (sat_step_iff hlt rfl rfl).mpr ?_
          simp only [Tm.eval, ρ, spHon]
          rw [show s + 1 - spDigitOf a i = s - spDigitOf a i + 1 by omega, spChainN_succ,
            show spDigitOf a i + (s - spDigitOf a i) = s by omega]
  have hdig : ∀ p r, r < 3 → spDigit (3 * p + r) (a p) = spDigitOf a (3 * p + r) := fun p r hr => by
    simp [spDigitOf, show (3 * p + r) / 3 = p by omega]
  have hgroup : ∀ p < 24, Cmd.SatList rd ρ (spGroup p (a p)) := by
    intro p hp
    refine satList_spGroup_iff.mpr ⟨fun r hr => ?_, ?_, ?_⟩
    · rw [hdig p r hr, show a p = a ((3 * p + r) / 3) by rw [show (3 * p + r) / 3 = p by omega]]
      exact hwalk _ (by omega)
    · have hle := digitSum_le (a p)
      simp only [ρ, spHon, Finset.sum_range_succ, pow_add, word_two_pow (show digitSum (a p) 3 < 64 by omega)]
      split_ifs with h0
      · subst h0; simp
      · rfl
    · simp only [ρ, spHon]
      by_cases h0 : p = 0
      · subst h0; simp
      by_cases h16 : p = 16
      · subst h16; simp
      by_cases hl : p < 16
      · simp only [show p + 1 ≤ 16 by omega, show p ≤ 16 by omega,
          show ¬(p = 0 ∨ p = 16) by omega, ↓reduceIte, Finset.sum_range_succ]
      · simp only [show ¬p + 1 ≤ 16 by omega, show ¬p ≤ 16 by omega,
          show ¬(p = 0 ∨ p = 16) by omega, ↓reduceIte, show p + 1 - 16 = p - 16 + 1 by omega,
          Finset.sum_range_succ, show 16 + (p - 16) = p by omega]
  have htips : ∀ i < 72, ρ (.tip i 0) = wcell ((1 + i) % 8) (spTipsOf seedLo c1 c2 a starts i) 0 ∧
      ρ (.tip i 1) = wcell ((1 + i) % 8) (spTipsOf seedLo c1 c2 a starts i) 1 :=
    fun _ _ => ⟨rfl, rfl⟩
  have hleaf : Cmd.SatList rd ρ (spLeaf b) := by
    refine (satList_spLeaf_iff (w := spTipsOf seedLo c1 c2 a starts)
      (fun i hi => spChainN_lt _ _ _ _ _ _ _ (hs i hi)) htips).mpr ⟨fun blk _ _ c => ?_, ?_, ?_, rfl⟩
    · simp [ρ, spHon, c.isLt]
    · simp [ρ, spHon, Nat.mod_eq_of_lt (show 1 + b < 8 by omega)]
    · simp [ρ, spHon, Nat.mod_eq_of_lt (show 1 + b < 8 by omega)]
  have hprod : ∑ q ∈ Finset.range 24, digitSum (a q) 3 = 142 := by
    rw [← hsum, sum_range_three_mul (fun i => spDigitOf a i) 24]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [spDigitOf, spDigit, show (3 * p) / 3 = p by omega, show (3 * p + 1) / 3 = p by omega,
      show (3 * p + 2) / 3 = p by omega, show (3 * p) % 3 = 0 by omega,
      show (3 * p + 1) % 3 = 1 by omega, show (3 * p + 2) % 3 = 2 by omega, digitSum_three]
    norm_num
  refine ⟨ρ, by simp [spWotsRef, ρ, spHon], ?_, by simp [spWotsRef, Tm.eval, ρ, spHon]⟩
  simp only [spWotsRef, appR_eq, Cmd.satList_append, Cmd.satList_unroll, zero_le, true_implies,
    ref_norm, and_true]
  refine ⟨fun p hp => ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ⟨sl1, sk, sl2⟩, ?_⟩⟩
  · simpa [ρ, spHon, rcs, hp] using hl1 p hp
  · simpa [ρ, spHon, rcs, hp] using hk p hp
  · simpa [ρ, spHon, rcs, hp] using hl2 p hp
  · exact (Cmd.satArms_iff 0 _).mpr ⟨a p, by simpa using (ha p hp).1, by simp [ρ, spHon],
      by simpa using hgroup p hp⟩
  · simp [ρ, spHon]
  · simp [ρ, spHon]
  · simp only [ρ, spHon, spTarget_eq, hprod]
  · exact (Cmd.satArms_iff 0 _).mpr ⟨b, by simpa using hb, by simp [ρ, spHon], by
      match b, hb, hleaf with
      | 0, _, h => exact h
      | 1, _, h => exact h⟩

/-- **`sp_wots` is complete**: whenever `SpWotsOk`'s conditions hold of arms `a`, starts below
`2^144` and a side `b`, some frame of the body takes the arguments to the returns. -/
theorem sp_wots_complete {C : CallRel} (seedLo c1 c2 : E) {a starts : ℕ → ℕ} {b : ℕ} (hb : b < 2)
    (hs : ∀ i < 72, starts i < 2 ^ 144)
    (ha : ∀ p < 24, a p < 64 ∧ RangeChecked rd (ofK (addressOfIndex (a p))) (word (2 ^ 63) 0))
    (hsum : ∑ i ∈ Finset.range 72, spDigitOf a i = 142)
    (hside : RangeChecked rd (ofK (addressOfIndex b)) (word 2 0)) :
    ∃ σ : Val, Fn.«sp_wots».core.params.map σ = [seedLo, c1, c2,
        ∑ p ∈ Finset.range 16, lit (spDigitsC p (a p)),
        ∑ q ∈ Finset.range 8, lit (spDigitsC (16 + q) (a (16 + q))), ofK (addressOfIndex b)] ∧
      Stmt.HoldsList C rd σ Fn.«sp_wots».core.body False (· =
        [wcell (1 + b) (spLeafV seedLo c1 c2 (spTipsOf seedLo c1 c2 a starts)) 0,
          wcell (1 + b) (spLeafV seedLo c1 c2 (spTipsOf seedLo c1 c2 a starts)) 1, lit b]) := by
  obtain ⟨ρ, hp, hsat, hr⟩ := spWotsRef_honest seedLo c1 c2 hb hs ha hsum hside
  obtain ⟨σ, hσ, -, hb'⟩ := sp_wots_bwd (C := C) hsat
  exact ⟨σ, hσ.trans hp, hr ▸ hb'⟩

end
end LeanVM.Guest.B1.Sig
