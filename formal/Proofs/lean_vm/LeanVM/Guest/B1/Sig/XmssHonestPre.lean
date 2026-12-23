/-
  LeanVM.Guest.B1.Sig.XmssHonestPre

  The terms of `verify_lean_xmss` at the words of a run: the key pair's cell, the T cells, the
  address cells and the digest input's tail, from the hint's words and the index's shifts.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.XmssDigest
public import LeanVM.Guest.B1.Sig.XmssWots
public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.B1.Sig.ClaimHint
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The terms at the words of a run

Over any valuation `ρ` whose hint words are a `Hint`'s (`Hint.Words`) and whose `his[k]` are the
leaf index's shifts: `xh_xC0_bytes` (`EP0`), `xh_xTc_word`, `xh_xTpk_word`, `xh_xTt_word` (the T
cells), `xh_xKp_word` (the key pair's cell), `xh_xTail_word` (the digest input's tail), and the
rows' prefixes `xh_chain_pre`, `xh_key_pre`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

variable {ρ : XName → E} {h : Hint} {rn e : ℕ}

/-- `x^s` as a word, `s < 64`. -/
theorem xh_word_two_pow {s : ℕ} (hs : s < 64) : word (2 ^ s) 0 = gen ^ s := by
  rw [word_eq_eOfNat, gen_pow_eq_eOfNat hs]

theorem xh_pBytes_take (h : Hint) :
    h.pBytes.take 16 = leBytes (h.p 0) 4 ++ leBytes (h.p 1) 4 ++ leBytes (h.p 2) 4 ++ leBytes (h.p 3) 4 := by
  unfold Hint.pBytes
  exact List.take_left' (by simp)

theorem xh_pBytes_drop (h : Hint) : h.pBytes.drop 16 = leBytes (h.p 4) 4 := by
  unfold Hint.pBytes
  exact List.drop_left' (by simp)

/-- **`EP0`**: `c0` is the cell of `P`'s first sixteen bytes' numbers. -/
theorem xh_xC0_cell (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) :
    (xC0 : Tm XName).eval ρ = cellOf (h.p 0 + 2 ^ 32 * h.p 1) (h.p 2 + 2 ^ 32 * h.p 3) := by
  have e01 : ρ (.h 0) + word (2 ^ 32) 0 * ρ (.h 1) = word (h.p 0 + 2 ^ 32 * h.p 1) 0 :=
    hw.pack_p ho (i := 0) (j := 1) (by native_decide) (by native_decide)
  have e23 : ρ (.h 2) + word (2 ^ 32) 0 * ρ (.h 3) = word (h.p 2 + 2 ^ 32 * h.p 3) 0 :=
    hw.pack_p ho (i := 2) (j := 3) (by native_decide) (by native_decide)
  simp only [xC0, xh, xPow, kn, Tm.eval]
  rw [e01, e23, ← y_word, pack_y]

/-- **`EP0`**: `c0` holds `P`'s first sixteen bytes. -/
theorem xh_xC0_bytes (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) :
    cellBytes ((xC0 : Tm XName).eval ρ) = h.pBytes.take 16 := by
  have p : ∀ i < 5, h.p i < 2 ^ 32 := ho.p
  rw [xh_xC0_cell hw ho, cellBytes_cellOf (by have := p 0 (by native_decide); have := p 1 (by native_decide); omega)
    (by have := p 2 (by native_decide); have := p 3 (by native_decide); omega), xh_pBytes_take,
    leBytes_pack32 (p 0 (by native_decide)), leBytes_pack32 (p 2 (by native_decide))]
  simp only [List.append_assoc]

/-- **The index's bytes**: `b_k = his[k] + x^8 his[k + 1]` is the word of byte `k` of the index. -/
theorem xh_xB_word (he : e < 2 ^ 32) (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) {k : ℕ}
    (hk : k < 4) : (xB k : Tm XName).eval ρ = word (e / 2 ^ (8 * k) % 256) 0 := by
  by_cases h3 : k = 3
  · subst h3
    have : e / 2 ^ (8 * 3) < 256 := by norm_num; omega
    simp only [xB, ↓reduceIte, xHis, Tm.eval, hhis 3 (by norm_num), Nat.mod_eq_of_lt this]
  · have hx : e / 2 ^ (8 * k) < 2 ^ 56 := by
      interval_cases k <;> norm_num <;> omega
    have := byte_word hx
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 8 * k + 8 = 8 * (k + 1) by ring] at this
    simp only [xB, h3, ↓reduceIte, xHis, xPow, kn, Tm.eval, hhis k hk, hhis (k + 1) (by omega),
      xh_word_two_pow (s := 8) (by norm_num)]
    exact this

/-- **The key pair's cell**: `kp` is the word of the index's low two bytes. -/
theorem xh_xKp_word (he : e < 2 ^ 32) (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    (xKp : Tm XName).eval ρ = wordN (kpNum e) := by
  rw [← kp_word he (his := fun k ↦ word (e / 2 ^ (8 * k)) 0) fun k ↦ rfl]
  simp only [xKp, xB, show (1 : ℕ) ≠ 3 by native_decide, show (0 : ℕ) ≠ 3 by native_decide, ↓reduceIte, xHis, xPow, kn,
    Tm.eval, hhis 0 (by norm_num), hhis 1 (by norm_num), hhis 2 (by norm_num),
    xh_word_two_pow (s := 8) (by norm_num)]
  rw [mul_comm _ (gen ^ 8)]

/-- **The chain steps' T cell**: `P`'s last four bytes and the index's second and third bytes. -/
theorem xh_xTc_word (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    (xTc : Tm XName).eval ρ =
      wordN (h.p 4 + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256)) := by
  have b3 := xh_xB_word (ρ := ρ) he hhis (k := 3) (by norm_num)
  have b2 := xh_xB_word (ρ := ρ) he hhis (k := 2) (by norm_num)
  have hp4 : ρ (.h 4) = word (h.p 4) 0 := hw.p 4 (by native_decide)
  have := tc_word (p4 := h.p 4) (b3 := e / 2 ^ 24 % 256) (b2 := e / 2 ^ 16 % 256)
    (by have := ho.p 4 (by native_decide); omega) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  rw [← this]
  simp only [xTc, xh, yT, Tm.eval, xPow, kn, b3, b2, hp4, xh_word_two_pow (s := 48) (by norm_num), xh_word_two_pow (s := 8) (by norm_num),
    show (8 * 3 : ℕ) = 24 from rfl, show (8 * 2 : ℕ) = 16 from rfl]
  rw [← y_word, show gen ^ 56 = gen ^ 8 * gen ^ 48 by rw [← pow_add]]
  ring

/-- **The key's T cell**: `tpk = tc + LX_LEAF_TYPE`, the leaf type `1`. -/
theorem xh_xTpk_word (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    (xTpk : Tm XName).eval ρ =
      wordN (h.p 4 + 2 ^ 104 * 1 + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256)) := by
  have hty : (cn (guest_const% LX_LEAF_TYPE) : Tm XName).eval ρ = tType 1 := by
    simp only [Tm.eval, tType, word_two_eq_wordN (a := 0) (b := 1 * 2 ^ 40) (by norm_num)]
    norm_num
  show (xTc : Tm XName).eval ρ + (cn (guest_const% LX_LEAF_TYPE) : Tm XName).eval ρ = _
  rw [xh_xTc_word hw ho he hhis, hty]
  exact tpk_word (ho.p 4 (by native_decide)) (by norm_num)

/-- **The nodes' T cell**: `P`'s last four bytes and the type `2`. -/
theorem xh_xTt_word (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) :
    (xTt : Tm XName).eval ρ = wordN (h.p 4 + 2 ^ 104 * 2) := by
  have h4 : ρ (.h 4) = word (h.p 4) 0 := hw.p 4 (by native_decide)
  have ht : wordN (guest_const% LX_NODE_TYPE) = tType 2 := by
    simp only [tType, wordN, word]
    norm_num
  simp only [xTt, xh, Tm.eval, h4, cn, ht]
  exact tt_word (ho.p 4 (by native_decide))

/-- **The digest input's tail**: the index's big-endian bytes and the padding's `0x01`. -/
theorem xh_xTail_word (he : e < 2 ^ 32) (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    (xTail : Tm XName).eval ρ =
      word (tailNum (e % 256) (e / 2 ^ 8 % 256) (e / 2 ^ 16 % 256) (e / 2 ^ 24 % 256)) 0 := by
  have b0 := xh_xB_word (ρ := ρ) he hhis (k := 0) (by norm_num)
  have b1 := xh_xB_word (ρ := ρ) he hhis (k := 1) (by norm_num)
  have b2 := xh_xB_word (ρ := ρ) he hhis (k := 2) (by norm_num)
  have b3 := xh_xB_word (ρ := ρ) he hhis (k := 3) (by norm_num)
  rw [← tail_word (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]
  simp only [xTail, xPow, kn, Tm.eval, b0, b1, b2, b3, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    show (8 * 1 : ℕ) = 8 from rfl, show (8 * 2 : ℕ) = 16 from rfl, show (8 * 3 : ℕ) = 24 from rfl]
  have h24 : word (2 ^ 8) 0 * word (2 ^ 16) 0 = word (2 ^ 24) 0 := by
    rw [word_two_pow_mul (s := 8) (a := 2 ^ 16) (by norm_num)]
    norm_num
  rw [← h24]
  ring

/-- **A chain step's row prefix** is `P ‖ address 0 0 0 e i j`, over the key pair's cell plus
`adrsW i j`. -/
theorem xh_chain_pre (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    thPre ((xC0 : Tm XName).eval ρ) ((xTc : Tm XName).eval ρ)
      ((chainStepAddr xKp i j : Tm XName).eval ρ) = xChainPre h.pBytes e i j := by
  rw [chainStepAddr_eval hi hj, xh_xKp_word he hhis]
  exact thPre_address (xh_xC0_bytes hw ho)
    (tcell_thPre (ty := 0) (xh_pBytes_drop h) (ho.p 4 (by native_decide)) (by norm_num)
      (by rw [xh_xTc_word hw ho he hhis]; simp))
    (chainAddr_bytes hi hj rfl)

/-- **The key's row prefix**: `P ‖ address 0 0 1 e`. -/
theorem xh_key_pre (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) (he : e < 2 ^ 32)
    (hhis : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0) :
    thPre ((xC0 : Tm XName).eval ρ) ((xTpk : Tm XName).eval ρ) ((xKp : Tm XName).eval ρ) =
      h.pBytes ++ HashSig.address 0 0 1 e := by
  exact thPre_address (xh_xC0_bytes hw ho)
    (tcell_thPre (xh_pBytes_drop h) (ho.p 4 (by native_decide)) (by norm_num) (xh_xTpk_word hw ho he hhis))
    (kpAddr_bytes (xh_xKp_word he hhis))

/-- **A node row's prefix**: `P ‖ address 0 0 2 0 z v`, for the address cell of node `z` and the
index above it. -/
theorem xh_node_pre (hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn) (ho : h.Ok) {a : E} {z v : ℕ}
    (hz : z < 256) (ha : a = wordN (adrsW z v)) :
    thPre ((xC0 : Tm XName).eval ρ) ((xTt : Tm XName).eval ρ) a =
      h.pBytes ++ HashSig.address 0 0 2 0 z v :=
  thPre_address (layer := 0) (tree := 0) (type := 2) (keyPair := 0) (xh_xC0_bytes hw ho)
    (tcell_thPre (e := 0) (xh_pBytes_drop h) (ho.p 4 (by native_decide)) (by norm_num)
      (by rw [xh_xTt_word hw ho]; simp))
    (by rw [ha]; exact nodeAddr_bytes hz)

end
end LeanVM.Guest.B1.Sig
