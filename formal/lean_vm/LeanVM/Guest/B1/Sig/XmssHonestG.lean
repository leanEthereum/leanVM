/-
  LeanVM.Guest.B1.Sig.XmssHonestG

  `verify_lean_xmss`'s codeword at the honest words: the groups' range checks, dispatches, products
  and encodings, and the chains' rows.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestP
public import LeanVM.Guest.B1.Sig.XmssHonestStream
public import LeanVM.Guest.B1.Sig.XmssHonestEnc
public import LeanVM.Guest.B1.Sig.XmssHonestPre
public import LeanVM.Guest.B1.Sig.XmssHonestData
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The groups and the chains, honestly
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Prover
  LeanVM.Guest.Ref LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Verifier
open HashSig LeanXmss

@[expose] public section

/-! ## Range checks -/

theorem xh_loadHolds_memWord {rd : Reader} {i : ℕ} (h : (rd (addressOfIndex i)).isSome = true) :
    LoadHolds rd (ofK (addressOfIndex i)) 0 (memWord rd i) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  simp only [limb_ofK, memWord, hw, Option.getD_some]
  simpa [addressOfIndex] using hw

/-- **A range check of `g^a` under `g^n`**, its witnesses read from a memory defined at `g^a` and
`g^(n - a)`. -/
theorem xh_range_honest {X : Type} {rd : Reader} {ρ : X → E} {x y t1 t2 k : Tm X} {a n : ℕ} (ha : a ≤ n)
    (h1 : (rd (addressOfIndex a)).isSome = true) (h2 : (rd (addressOfIndex (n - a))).isSome = true)
    (hx : x.eval ρ = ofK (addressOfIndex a)) (hy : y.eval ρ = ofK (addressOfIndex (n - a)))
    (ht1 : t1.eval ρ = memWord rd a) (ht2 : t2.eval ρ = memWord rd (n - a))
    (hk : k.eval ρ = ofK (addressOfIndex n)) : Cmd.Sat rd ρ (.range x y t1 t2 k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, ht1]; exact xh_loadHolds_memWord h1
  · rw [hk, hx, hy, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← pow_add, Nat.add_sub_cancel' ha]
  · rw [hy, ht2]; exact xh_loadHolds_memWord h2

/-- **An 8-bit range check at the honest witnesses.** -/
theorem xh_rangeW_sat {rd : Reader} {ρ : XName → E} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    {a : ℕ} (ha : a < 256) {x y t1 t2 : XName} (hx : ρ x = gen ^ a) (hy : ρ y = rangeW rd a 0)
    (h1 : ρ t1 = rangeW rd a 1) (h2 : ρ t2 = rangeW rd a 2) :
    Cmd.Sat rd ρ (.range (.v x) (.v y) (.v t1) (.v t2) (.const xBound)) := by
  have hy : ρ y = gen ^ (255 - a) := by simpa [rangeW] using hy
  have h1 : ρ t1 = memWord rd a := by simpa [rangeW] using h1
  have h2 : ρ t2 = memWord rd (255 - a) := by simpa [rangeW] using h2
  refine xh_range_honest (a := a) (n := 255) (by omega) (hm a ha) (hm _ (by omega)) ?_ ?_ h1 h2 rfl
  · rw [Tm.eval, hx, gen_pow_eq_ofK]
  · rw [Tm.eval, hy, gen_pow_eq_ofK]

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

theorem xdByte_lt (g : ℕ) : xdByte pk e m sig g < 256 := UInt8.toNat_lt _

/-- **A group's range check.** -/
theorem xh_groupRange (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (g : ℕ) :
    Cmd.Sat rd (xHonest rd p pk e m sig) (xGroupRange g) :=
  xh_rangeW_sat hm (xdByte_lt g) rfl rfl rfl rfl

/-- **A window's range check.** -/
theorem xh_windowRange (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) (w : ℕ) :
    Cmd.Sat rd (xHonest rd p pk e m sig)
      (.range (.v (.win w)) (.v (.rcw w 0)) (.v (.rcw w 1)) (.v (.rcw w 2)) (.const xBound)) :=
  xh_rangeW_sat hm (Nat.mod_lt _ (by norm_num)) rfl rfl rfl rfl

/-! ## The products and the encodings -/

theorem xh_digSum (v : ℕ) : digSum v = digitSum4 v := by
  unfold digSum digitSum4 byteDigit
  norm_num
  omega

/-- **The product after group `g`** in arm `f g`, given the one before. -/
theorem xh_prodTerm_eval {ρ : XName → E} {f : ℕ → ℕ} {g : ℕ}
    (hp : 0 < g → ρ (.prod (g - 1)) = gen ^ ∑ j ∈ Finset.range g, digitSum4 (f j)) :
    (prodTerm g (f g)).eval ρ = gen ^ ∑ j ∈ Finset.range (g + 1), digitSum4 (f j) := by
  have h12 := digitSum4_le (f g)
  have hw : word (2 ^ digSum (f g)) 0 = gen ^ digitSum4 (f g) := by
    rw [xh_digSum, xh_word_two_pow (by omega)]
  unfold prodTerm
  split
  · rename_i h0
    subst h0
    simp only [Tm.eval, hw, Nat.zero_add, Finset.sum_range_one]
  · rename_i h0
    simp only [Tm.eval, hp (Nat.pos_of_ne_zero h0), hw, ← pow_add, Finset.sum_range_succ]

/-- **A group's product** in the arm its byte takes. -/
theorem xh_prodTerm (g : ℕ) :
    (prodTerm g (xdByte pk e m sig g)).eval (xHonest rd p pk e m sig) =
      xHonest rd p pk e m sig (.prod g) :=
  xh_prodTerm_eval (f := xdByte pk e m sig) fun hg ↦ by
    show gen ^ _ = _
    rw [Nat.sub_add_cancel hg]

/-- **A group's encoding** in the arm its byte takes. -/
theorem xh_encTerm {g : ℕ} (hg : g < 20) :
    (encTerm g (xdByte pk e m sig g)).eval (xHonest rd p pk e m sig) =
      xHonest rd p pk e m sig (.encd g) := by
  have hD := length_xdD pk e m sig
  have hv := xdByte_lt (pk := pk) (e := e) (m := m) (sig := sig) g
  show _ = wordN (encN (xdD pk e m sig) g)
  unfold encTerm
  split
  · rename_i h
    have h16 : g % 16 = 0 := by omega
    simp only [Tm.eval, encConst, h16, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    rw [encN_start (by omega) h16]
    rfl
  · rename_i h
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have h16 : (g' + 1) % 16 ≠ 0 := by omega
    rw [encN_step (by omega) h16]
    have hlt := encN_lt (D := xdD pk e m sig) (g := g') (by omega)
    split
    · rename_i h0
      simp only [Nat.add_sub_cancel, Tm.eval]
      show wordN (encN (xdD pk e m sig) g') = _
      rw [show ((xdD pk e m sig).getD (g' + 1) 0).toNat = 0 from h0, Nat.zero_mul, Nat.add_zero]
    · rename_i h0
      simp only [Nat.add_sub_cancel, Tm.eval, encConst]
      show wordN (encN (xdD pk e m sig) g') + _ = _
      rw [wordN_add, Nat.xor_comm]
      have hs : encN (xdD pk e m sig) g' < 2 ^ (8 * ((g' + 1) % 16)) := by
        have e1 : g' % 16 + 1 = (g' + 1) % 16 := by omega
        rw [e1, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul] at hlt
        exact hlt
      rw [mul_comm (xdByte pk e m sig (g' + 1)), two_pow_mul_xor hs, Nat.add_comm]
      congr 1
      rw [Nat.mul_comm]
      rfl

/-! ## A chain's rows -/

/-- The address term of chain `i`'s step `j` (`wots_chain`'s). -/
abbrev xaTm (i j : ℕ) : Tm XName := if chainAddr i j = 0 then xKp else .add xKp (cn (chainAddr i j))

theorem wordN_zero' : wordN 0 = (0 : E) := rfl

theorem limb2_wordN (n : ℕ) : (wordN n).limb 2 = 0 := rfl

section Chain

variable {h : Hint} {rn : ℕ}

theorem xh_hhis (e : LeafIndex) (rd : Reader) (p : E) (pk : PublicKey) (m : Message) (sig : Signature) :
    ∀ k < 4, xHonest rd p pk e m sig (.his k) = word (e.val / 2 ^ (8 * k)) 0 := fun _ _ ↦ rfl

theorem xh_xaTm_eval (i j : ℕ) :
    (xaTm i j).eval (xHonest rd p pk e m sig) = wordN (kpNum e.val) + wordN (chainAddr i j) := by
  have hkp := xh_xKp_word (ρ := xHonest rd p pk e m sig) (e := e.val) e.isLt (xh_hhis e rd p pk m sig)
  by_cases h0 : chainAddr i j = 0
  · simp only [xaTm, h0, ↓reduceIte, hkp, wordN_zero', add_zero]
  · simp only [xaTm, h0, ↓reduceIte, Tm.eval, hkp, cn]

theorem xh_xaTm_pre {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    thPre ((xC0 : Tm XName).eval (xHonest rd p pk e m sig)) ((xTc : Tm XName).eval (xHonest rd p pk e m sig))
      ((xaTm i j).eval (xHonest rd p pk e m sig)) = xChainPre (xdP pk) e.val i j := by
  have hw := xdHint_words (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have ho := xdHint_ok (pk := pk) (m := m)
  have := xh_chain_pre hw ho e.isLt (xh_hhis e rd p pk m sig) hi hj
  rw [xdHint_pBytes] at this
  have e1 : (xaTm i j).eval (xHonest rd p pk e m sig) =
      (Tm.add xKp (cn (chainAddr i j)) : Tm XName).eval (xHonest rd p pk e m sig) := by
    rw [xh_xaTm_eval (rd := rd) (p := p) (pk := pk) (m := m) (sig := sig)]
    simp only [Tm.eval, xh_xKp_word e.isLt (xh_hhis e rd p pk m sig)]
  rw [e1]
  exact this

/-- **Chain `i`'s slot pair `k`** in the arm its group's byte takes: the cells of its value `k` steps
past its digit (the hinted start at `k = 0`). -/
theorem xh_slot_pair (i k : ℕ) :
    [(xSlot i (xdByte pk e m sig (i / 4)) (2 * k)).eval (xHonest rd p pk e m sig),
      (xSlot i (xdByte pk e m sig (i / 4)) (2 * k + 1)).eval (xHonest rd p pk e m sig)] =
      bytesCells (xdWalk pk e m sig i k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [xSlot, Nat.mul_zero, Nat.zero_add, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
      ↓reduceIte, Tm.eval]
    show [(bytesCells (xdVal sig (2 * i / 2))).getD (2 * i % 2) 0,
      (bytesCells (xdVal sig ((2 * i + 1) / 2))).getD ((2 * i + 1) % 2) 0] = _
    rw [show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, show 2 * i % 2 = 0 by omega,
      show (2 * i + 1) % 2 = 1 by omega]
    rfl
  · simp only [xSlot, show ¬ 2 * k < 2 by omega, show ¬ 2 * k + 1 < 2 by omega, ↓reduceIte, Tm.eval]
    show [(if xdByte pk e m sig (i / 4) = xdByte pk e m sig (i / 4) then
        (bytesCells (xdWalk pk e m sig i (2 * k / 2))).getD (2 * k % 2) 0 else 0),
      (if xdByte pk e m sig (i / 4) = xdByte pk e m sig (i / 4) then
        (bytesCells (xdWalk pk e m sig i ((2 * k + 1) / 2))).getD ((2 * k + 1) % 2) 0 else 0)] = _
    rw [ite_eq_left rfl, ite_eq_left rfl, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
      show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega]
    rfl

end Chain

end
end LeanVM.Guest.B1.Sig
