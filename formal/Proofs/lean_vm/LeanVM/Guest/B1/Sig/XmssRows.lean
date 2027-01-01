/-
  LeanVM.Guest.B1.Sig.XmssRows

  The words `verify_lean_xmss`'s rows read, from its hint and its index: what each hash of the
  scheme reads and what its row says.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.XmssWots
public import LeanVM.Guest.B1.Sig.Addr
public import LeanVM.Guest.B1.Sig.ClaimHint
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Tower
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# leanXMSS's rows

`XmssWords ρ h rn e` says what the names' words `ρ` hold: the claim's hint the numbers `h`, `R`'s last
four bytes the number `rn`, and the index's words the leaf index `e`. A verifying run's words are so
(soundness), and an honest prover's (completeness). From it, each hash's words `0`, `1` and `2` hold
`P ‖ address` (`chain_row`, `leaf_row`), and a node's row is the step `kstep` of the scheme on bytes, read in either
direction (`node_row`).

A path's node `z` reads its address word from its window's arm and the hinted `q` cells of the windows
above (`nodeAddr_eval`), and window `w`'s arm writes the index above it (`hisTerm_eval`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-- **What the rows' words hold**: the hint's numbers `h`, the number `rn` of `R`'s last four bytes, and
the leaf index `e`, `his[k]` being `e >> 8 k`. -/
structure XmssWords (ρ : XName → E) (h : Hint) (rn e : ℕ) : Prop where
  ok : h.Ok
  words : h.Words (fun i ↦ ρ (.h i)) (ρ (.rnd 1)) rn
  rn_lt : rn < 2 ^ 32
  index_lt : e < 2 ^ 32
  his : ∀ k < 4, ρ (.his k) = word (e / 2 ^ (8 * k)) 0

/-! ## The index -/

/-- **An arm's index**: `his[w + 1] x^8 + b` is the index above window `w` with the arm's bits. -/
theorem hisTerm_eval {ρ : XName → E} {w a b : ℕ} (hw : w ≠ 3) (ha : a < 2 ^ 24) (hb : b < 256)
    (h : ρ (.his (w + 1)) = word a 0) : (hisTerm w b).eval ρ = word (2 ^ 8 * a + b) 0 := by
  have hmul : word a 0 * word (2 ^ 8) 0 = word (2 ^ 8 * a) 0 := by
    rw [mul_comm, word_two_pow_mul (by omega)]
  unfold hisTerm
  rw [ite_eq_right hw]
  split
  · rename_i h0
    simp only [Tm.eval, h, hmul, h0, Nat.add_zero]
  · simp only [Tm.eval, h, hmul]
    rw [word_add_word, two_pow_mul_xor (s := 8) hb, Nat.xor_self]

/-- **Bit `8 w + j` of the index** is bit `j` of window `w`'s byte. -/
theorem testBit_index (e : ℕ) {w j : ℕ} (hj : j < 8) :
    e.testBit (8 * w + j) = true ↔ e / 2 ^ (8 * w) % 256 / 2 ^ j % 2 = 1 := by
  have h1 : e.testBit (8 * w + j) = (e / 2 ^ (8 * w) % 2 ^ 8).testBit j := by
    rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    simp [hj]
  rw [h1, Nat.testBit_eq_decide_div_mod_eq]
  simp

/-! ## A node's address word -/

private theorem eval_foldl {ρ : XName → E} (f : ℕ → Tm XName) : ∀ (l : List ℕ) (c : Tm XName),
    (l.foldl (fun a u ↦ Tm.add a (f u)) c).eval ρ = c.eval ρ + (l.map fun u ↦ (f u).eval ρ).sum
  | [], c => by simp
  | a :: l, c => by
    rw [List.foldl_cons, eval_foldl f l, List.map_cons, List.sum_cons, ← add_assoc]
    rfl

private theorem sum_map_range' (g : ℕ → E) : ∀ n s : ℕ,
    ((List.range' s n).map g).sum = ∑ u ∈ Finset.Ico s (s + n), g u
  | 0, s => by simp
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, sum_map_range' g n (s + 1),
      show s + (n + 1) = s + 1 + n by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show s < s + 1 + n by omega)]

/-- **A node's address word**: when the `q` cells of the windows above hold their parts of the index `e`,
node `8 w + s`'s word in the arm of window `w`'s byte is `adrs_words(z, e >> z)`. -/
theorem nodeAddr_eval {ρ : XName → E} {e : ℕ} (he : e < 2 ^ 32)
    (hq : ∀ u, 1 ≤ u → u < 4 → ∀ z, 1 ≤ z → z ≤ 8 * u →
      ρ (.q (4 * u * (u - 1) + z - 1)) = wordN (adrsW 0 (e / 2 ^ (8 * u) % 256 * 2 ^ (8 * u - z))))
    {w s : ℕ} (hw : w < 4) (h1 : 1 ≤ s) (h8 : s ≤ 8) :
    (xNodeAddr w (e / 2 ^ (8 * w) % 256) s).eval ρ =
      wordN (adrsW (8 * w + s) (e / 2 ^ (8 * w + s))) := by
  have hb : ∀ u < 4, e / 2 ^ (8 * u) % 256 < 256 := fun _ _ ↦ Nat.mod_lt _ (by norm_num)
  have hidx : e / 2 ^ (8 * 0) % 256 + 2 ^ 8 * (e / 2 ^ (8 * 1) % 256) +
      2 ^ 16 * (e / 2 ^ (8 * 2) % 256) + 2 ^ 24 * (e / 2 ^ (8 * 3) % 256) = e := by omega
  have := nodeAddr_word (b := fun u ↦ e / 2 ^ (8 * u) % 256) hb hw h8
    (q := fun u ↦ ρ (.q (4 * u * (u - 1) + (8 * w + s) - 1)))
    fun u hu1 hu2 ↦ by rw [hq u (by omega) hu2 (8 * w + s) (by omega) (by omega)]
  rw [hidx] at this
  rw [xNodeAddr, eval_foldl fun u ↦ .v (.q (4 * u * (u - 1) + (8 * w + s) - 1)), sum_map_range',
    show w + 1 + (4 - (w + 1)) = 4 by omega]
  exact this

/-! ## The hashes' words -/

namespace XmssWords

variable {rd : Reader} {ρ : XName → E} {h : Hint} {rn e : ℕ}

theorem p4_lt (c : XmssWords ρ h rn e) : h.p 4 < 2 ^ 32 := c.ok.p 4 (by decide)

/-- **The index's byte `k`**: `his[k] + x^8 his[k + 1]`, the shift's high part cancelling. -/
theorem byte_eval (c : XmssWords ρ h rn e) {k : ℕ} (hk : k < 4) :
    (xB k).eval ρ = word (e / 2 ^ (8 * k) % 256) 0 := by
  have he := c.index_lt
  by_cases h3 : k = 3
  · subst h3
    simp only [xB, ↓reduceIte, xHis, Tm.eval, c.his 3 (by norm_num)]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have hx : e / 2 ^ (8 * k) < 2 ^ 56 := (Nat.div_le_self _ _).trans_lt (by omega)
    have := byte_word hx
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 8 * k + 8 = 8 * (k + 1) by ring] at this
    simp only [xB, h3, ↓reduceIte, xHis, xPow, kn, Tm.eval, c.his k hk, c.his (k + 1) (by omega),
      word_two_pow_eq_gen (s := 8) (by norm_num)]
    exact this

/-- The key pair's last two bytes. -/
theorem kp_eval (c : XmssWords ρ h rn e) : xKp.eval ρ = wordN (kpNum e) := by
  rw [← kp_word c.index_lt (his := fun k ↦ word (e / 2 ^ (8 * k)) 0) fun k ↦ rfl]
  simp only [xKp, xB, show (1 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 3 by decide, ↓reduceIte, xHis, xPow, kn,
    Tm.eval, c.his 0 (by norm_num), c.his 1 (by norm_num), c.his 2 (by norm_num), Nat.zero_add,
    word_two_pow_eq_gen (s := 8) (by norm_num)]
  rw [mul_comm _ (gen ^ 8)]

/-- **A chain step's word `1`**: `P`'s last four bytes, layer, tree and type `0`, the key pair. -/
theorem tc_eval (c : XmssWords ρ h rn e) : xTc.eval ρ = eOfNat192 (addrWord1 (h.p 4) 0 0 0 e) := by
  rw [← tc_word c.p4_lt e]
  simp only [xTc, xh, xPow, yT, y2T, kn, Tm.eval, c.byte_eval (k := 3) (by norm_num),
    c.byte_eval (k := 2) (by norm_num), c.kp_eval, show ρ (.h 4) = word (h.p 4) 0 from c.words.p 4 (by decide),
    word_two_pow_eq_gen (s := 48) (by norm_num), word_two_pow_eq_gen (s := 8) (by norm_num)]
  rw [← y_word, show gen ^ 56 = gen ^ 8 * gen ^ 48 by rw [← pow_add]]
  ring

/-- **The words `0` and `1`** of the chains and, but for its type, of the one-time key. -/
theorem key_words (c : XmssWords ρ h rn e) : HashWords (xC0.eval ρ) (xTc.eval ρ) h.pBytes 0 0 e :=
  c.words.hashWords c.ok (by norm_num) (by norm_num) c.tc_eval

/-- **The words `0` and `1`** of the nodes, but for their type: the key pair `0`. -/
theorem tree_words (c : XmssWords ρ h rn e) : HashWords (xC0.eval ρ) ((xh 4).eval ρ) h.pBytes 0 0 0 :=
  c.words.hashWords c.ok (by norm_num) (by norm_num) (by
    rw [addrWord1_zero, ← word_eq0 (by have := c.p4_lt; omega)]
    exact c.words.p 4 (by decide))

/-! ## The rows -/

/-- **A chain step's first three words** hold `P ‖ address 0 0 0 e i j`. -/
theorem chain_row (c : XmssWords ρ h rn e) {i : ℕ} (hi : i < 256) (j : ℕ) :
    ThHolds (xC0.eval ρ) (xTc.eval ρ) (wordN (adrsW i j)) ∧
      thPre (xC0.eval ρ) (xTc.eval ρ) (wordN (adrsW i j)) = xChainPre h.pBytes e i j :=
  c.key_words.row_chain hi j

/-- **The key's first three words** hold `P ‖ address 0 0 1 e`. -/
theorem leaf_row (c : XmssWords ρ h rn e) :
    ThHolds (xC0.eval ρ) (xTpk.eval ρ) 0 ∧ thPre (xC0.eval ρ) (xTpk.eval ρ) 0 = xLeafPre h.pBytes e := by
  have ht : xTpk.eval ρ = xTc.eval ρ + wordN (1 * 2 ^ 104) := congrArg (_ + wordN ·) (by norm_num)
  exact ht ▸ c.key_words.row_zero (by norm_num)

/-- **Node `z`'s row**, over the words `l` and `r` of its children: they hold values, and the word it
writes is that of the step over them. -/
theorem node_row (c : XmssWords ρ h rn e) {z : ℕ} (hz : z < 256) {a l r o : Tm XName}
    (ha : a.eval ρ = wordN (adrsW z (e / 2 ^ z))) :
    (thNode xC0 xTt a l r [o] 0).Sat rd ρ ↔ (WordHolds 20 (l.eval ρ) ∧ WordHolds 20 (r.eval ρ)) ∧
      o.eval ρ = valueWord (kstep (xNodePre h.pBytes e z) (wordValue (l.eval ρ) ++ wordValue (r.eval ρ))) := by
  have ht : xTt.eval ρ = (xh 4).eval ρ + wordN (2 * 2 ^ 104) := congrArg (_ + wordN ·) (by norm_num)
  obtain ⟨hh, hp⟩ := c.tree_words.row (ty := 2) (by norm_num) hz (e / 2 ^ z)
  rw [thNode_iff (.inl rfl) rfl, ha, ht, hp, and_iff_right hh]
  simp only [List.map_cons, List.map_nil, cutWords, ↓reduceIte, List.cons.injEq, and_true]
  rfl

/-- **The root's word** holds the hint's root. -/
theorem root_eval (c : XmssWords ρ h rn e) : xRoot.eval ρ = valueWord h.rootBytes := c.words.groot_eq c.ok

end XmssWords

end
end LeanVM.Guest.B1.Sig
