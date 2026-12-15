module

public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Extractor.LinkAsmRunner
import LeanVM.Ram.Price.Decoder.LinkConst
import LeanVM.Ram.Price.Decoder.LinkSplit

/-!
# Compiled prices: a raw leanXMSS check off its frame

`xmssCheckR` (`Guest/DecodeR/Xmss.lean`) reads `main_loop2`'s words off its frame (`xwR_le`), the
digest's number (`xDigestR_le`), `80` chains' values off the grid or the hinted start cells
(`xChainNumR_le`, a digit off the digest's number, `xDigitR_le`) and `32` siblings', each value's
`20` bytes off a window of two or three cells' number (`windowNumR_le`, `digest20Onto_le`), the
key's and the message's bytes and the randomizer's: **`xmssCheck_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-! ## Primitives on three limbs -/

/-- A product of a word and a number, below `2^192`: `21`. -/
theorem op_mul_le_192 {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 192) (hm : a * b < 2 ^ 192) :
    op .multiply a b ≤ 21 := by
  have h1 := limbs_eq_one ha
  have h2 := limbs_le_three' hb
  have h3 := limbs_le_three' hm
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A, h1, Nat.one_mul]
  omega

/-- A sum of a word and a number, below `2^192`: `21`. -/
theorem op_add_le_192 {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 192) (hs : a + b < 2 ^ 192) :
    op .add a b ≤ 21 := by
  have h1 := limbs_eq_one ha
  have h2 := limbs_le_three' hb
  have h3 := limbs_le_three' hs
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A, h1]
  omega

/-- A remainder of numbers below `2^192`: `39`. -/
theorem op_mod_le_192 {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) : op .modulo a b ≤ 39 := by
  have h1 := limbs_le_three' ha
  have h2 := limbs_le_three' hb
  have h3 := limbs_le_three' (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)
  have h4 := limbs_le_three' (Nat.lt_of_le_of_lt (Nat.mul_div_le a b) ha)
  have h5 := limbs_le_three' (Nat.lt_of_le_of_lt (Nat.sub_le a (b * (a / b))) ha)
  have h6 := Nat.mul_le_mul h1 h2
  have h7 := Nat.mul_le_mul h2 h3
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A]
  omega

theorem limbs_le_four {x : ℕ} (h : x < 2 ^ 256) : limbs x ≤ 4 :=
  (LeanVM.Ram.Lang.limbs_le_iff (L := 4) (by omega)).2 h

/-- A product below `2^256` of numbers below `2^256`: `34`. -/
theorem op_mul_le_256 {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hm : a * b < 2 ^ 256) :
    op .multiply a b ≤ 34 := by
  have h1 := limbs_le_four ha
  have h2 := limbs_le_four hb
  have h3 := limbs_le_four hm
  have h4 := Nat.mul_le_mul h1 h2
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A]
  omega

/-- A sum below `2^256`: `22`. -/
theorem op_add_le_256 {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hs : a + b < 2 ^ 256) :
    op .add a b ≤ 22 := by
  have h1 := limbs_le_four ha
  have h2 := limbs_le_four hb
  have h3 := limbs_le_four hs
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A]
  omega

/-- A quotient of numbers below `2^256`: `34`. -/
theorem op_div_le_256 {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : op .divide a b ≤ 34 := by
  have h1 := limbs_le_four ha
  have h2 := limbs_le_four hb
  have h3 := limbs_le_four (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)
  have h4 := Nat.mul_le_mul h1 h2
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A]
  omega

/-- A remainder of numbers below `2^256`: `54`. -/
theorem op_mod_le_256 {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : op .modulo a b ≤ 54 := by
  have h1 := limbs_le_four ha
  have h2 := limbs_le_four hb
  have h3 := limbs_le_four (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)
  have h4 := limbs_le_four (Nat.lt_of_le_of_lt (Nat.mul_div_le a b) ha)
  have h5 := limbs_le_four (Nat.lt_of_le_of_lt (Nat.sub_le a (b * (a / b))) ha)
  have h6 := Nat.mul_le_mul h1 h2
  have h7 := Nat.mul_le_mul h2 h3
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A]
  omega

/-- `2^k`, `k < 192`, as the compiled code builds it: `21`. -/
theorem op_shl_one_le_192 {k : ℕ} (hk : k < 192) : op .shiftLeft 1 k ≤ 21 := by
  have h1 := limbs_le_three' (show 1 <<< k < 2 ^ 192 by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hk)
  have h2 := limbs_eq_one (show 1 < 2 ^ 64 by norm_num)
  have h3 := limbs_eq_one (show k < 2 ^ 64 by omega)
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A, h2, h3]
  omega

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## Indices, digits -/

/-- **`a ^ n` on numbers by squaring, `n < 2^k`**, `a^(2^k)` a word: `400` a round. -/
theorem powSqN_le : ∀ (k n a : ℕ), k ≤ 64 → n < 2 ^ k → a ^ 2 ^ k < 2 ^ 64 →
    LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c1.price a n ≤ k * 400 + 100
  | 0, n, a, _, hn, _ => by
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c1.price_eq]
    simp only [↓reduceIte]
    bound_ops
    link_norm
    omega
  | k + 1, n, a, hk, hn, ha => by
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
    have hsq : (a * a) ^ 2 ^ k = a ^ 2 ^ (k + 1) := by rw [← pow_two, ← pow_mul, pow_succ, mul_comm 2]
    have ha64 : a < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · omega
      · have := Nat.pow_le_pow_right hpos (show 1 ≤ 2 ^ (k + 1) from Nat.one_le_two_pow)
        rw [pow_one] at this
        omega
    rw [LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c1.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [↓reduceIte]
      bound_ops
      link_norm
      omega
    · have ih := powSqN_le k (n / 2) (a * a) (by omega) (by rw [pow_succ] at hn; omega)
        (by rw [hsq]; exact ha)
      have hr : LeanVM.Ram.Lang.Rewrite.powSq (a * a) (n / 2) < 2 ^ 64 := by
        rw [LeanVM.Ram.Lang.Rewrite.powSq_eq, ← pow_two, ← pow_mul]
        rcases Nat.eq_zero_or_pos a with rfl | hpos'
        · rcases Nat.eq_zero_or_pos (2 * (n / 2)) with h0 | h0
          · rw [h0]; norm_num
          · rw [Nat.zero_pow h0]; norm_num
        · have := Nat.pow_le_pow_right hpos' (show 2 * (n / 2) ≤ 2 ^ (k + 1) by omega)
          omega
      have e1 := Ext.op_le_word (o := .multiply) ha64 ha64
      have e2 := Ext.op_le_word (o := .multiply) ha64 hr
      simp only [show n ≠ 0 by omega, ↓reduceIte, show n / 2 < n by omega]
      have : n % 2 < 2 := Nat.mod_lt _ (by omega)
      bound_ops
      link_norm
      split <;> omega

/-- **A cell's number** (`B1.Sig.cellNat`): its two limbs, `2^64` and its product, the sum. -/
theorem cellNat_le (x : E) : Auto.LeanVM.Guest.B1.Sig.cellNat.c0.price x ≤ 127 := by
  have h0 := Guest.Value.kToNat_lt (x.limb 0)
  have h1 := Guest.Value.kToNat_lt (x.limb 1)
  have := op_shl_le_128 (a := 1) (b := 64) (by norm_num) (by norm_num) (by norm_num)
  have := op_mul_le_128 (a := 2 ^ 64) (b := Protocol.Verifier.kToNat (x.limb 1)) (by norm_num)
    (by omega) (by omega)
  have := op_add_le_128 (a := Protocol.Verifier.kToNat (x.limb 0))
    (b := 2 ^ 64 * Protocol.Verifier.kToNat (x.limb 1)) (by omega)
  rw [Auto.LeanVM.Guest.B1.Sig.cellNat.c0.price_eq]
  link_norm
  omega

theorem getD_toArray_lt {l : List ℕ} {b : ℕ} (hb : 0 < b) (h : ∀ x ∈ l, x < b) (i : ℕ) :
    l.toArray.getD i 0 < b := by
  unfold Array.getD
  split
  · exact h _ (List.getElem_mem (l := l) (by simpa using ‹_›))
  · exact hb

theorem logGTList_lt (d : Dict) {b : ℕ} (hb : 0 < b) (l : List E) (i : ℕ) :
    (logGTList d b l).toArray.getD i 0 < b := by
  refine getD_toArray_lt hb (fun x hx ↦ ?_) i
  rw [logGTList_eq] at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact logGTR_lt d y hb

/-! ## The frame's words -/

/-- **A frame word of leanXMSS's owner table** (`xwR`, a site's cell and a frame's word, inlined
where it is read): the cell's lookup and the word. -/
theorem xw_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame) (fo : Option K)
    {j : ℕ} (hj : j < 2 ^ 14) :
    siteAt.c0.price T.xmssFrame j + fwRC.price d L fo (siteAt T.xmssFrame j) ≤ cW + 1176 := by
  have e1 := siteAt_le hT (k := j) (by omega)
  have e2 := fwR_le h fo (siteAt_lt14 hT j)
  omega

/-- A grid's name's entry (`Fast.xNameIdx`) at a grid cell or an edge. -/
theorem xNameIdx_le {x : Guest.B1.Sig.XName}
    (hx : (∃ k, x = .st k ∧ k < 2 ^ 32) ∨ ∃ j, x = .edge j ∧ j < 2 ^ 32) :
    Auto.LeanVM.Guest.Fast.xNameIdx.c0.price x ≤ 300 := by
  rw [Auto.LeanVM.Guest.Fast.xNameIdx.c0.price_eq]
  rcases hx with ⟨k, rfl, hk⟩ | ⟨j, rfl, hj⟩
  · simp only []
    bound_ops
    link_norm
    split_ifs <;> omega
  · simp only []
    bound_ops
    link_norm
    split_ifs <;> omega

/-- **A grid's name's word** (`xnR`): its entry, the site's cell, the frame's word. -/
theorem xnR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame) (fo : Option K)
    {x : Guest.B1.Sig.XName}
    (hx : (∃ k, x = .st k ∧ k < 2 ^ 32) ∨ ∃ j, x = .edge j ∧ j < 2 ^ 32) :
    xnR.c0.price T d L fo x ≤ cW + 1720 := by
  have e0 := xNameIdx_le hx
  rw [xnR.c0.price_eq]
  cases hj : Guest.Fast.xNameIdx x with
  | none => simp only []; link_norm; omega
  | some j =>
    have hj' := (Guest.Fast.xNameIdx_spec hj).1
    have := xw_le h hT fo (j := j) (by unfold Guest.Fast.xWordsSize at hj'; omega)
    simp only []
    link_norm
    omega

/-- **A window's number**, at a window below `8`: `900`. -/
theorem windowNumR_le {c : ℕ} (hc : c < 8) (a b e : E) : windowNumR.c0.price c a b e ≤ 900 := by
  have ha := Guest.B1.Sig.cellNat_lt a
  have hb := Guest.B1.Sig.cellNat_lt b
  have he := Guest.B1.Sig.cellNat_lt e
  have c1 := cellNat_le a
  have c2 := cellNat_le b
  have c3 := cellNat_le e
  have s1 := op_shl_one_le_192 (k := 112) (by norm_num)
  have s2 := op_shl_one_le_192 (k := 16) (by norm_num)
  have s3 := op_shl_one_le_192 (k := 144) (by norm_num)
  have s4 := op_shl_one_le_192 (k := 128) (by norm_num)
  have s5 := op_shl_one_le_192 (k := 160) (by norm_num)
  have s6 := op_shl_one_le_192 (k := 16 * c) (by omega)
  have hp : 2 ^ (16 * c) < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) (by omega)
  have m6 := Ext.op_le_word (o := .multiply) (a := 16) (b := c) (by norm_num) (by omega)
  have q1 := op_div_le_256 (a := Guest.B1.Sig.cellNat a) (b := 2 ^ 112) (by omega) (by norm_num)
  have h1 : Guest.B1.Sig.cellNat a / 2 ^ 112 < 2 ^ 16 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  have m1 := op_mul_le_256 (a := 2 ^ 16) (b := Guest.B1.Sig.cellNat b) (by norm_num) (by omega)
    (by omega)
  have a1 := op_add_le_256 (a := Guest.B1.Sig.cellNat a / 2 ^ 112)
    (b := 2 ^ 16 * Guest.B1.Sig.cellNat b) (by omega) (by omega) (by omega)
  have r1 := op_mod_le_256 (a := Guest.B1.Sig.cellNat e) (b := 2 ^ 16) (by omega) (by norm_num)
  have h2 : Guest.B1.Sig.cellNat e % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by norm_num)
  have m2 := op_mul_le_256 (a := 2 ^ 144) (b := Guest.B1.Sig.cellNat e % 2 ^ 16) (by norm_num)
    (by omega) (by omega)
  have a2 := op_add_le_256 (a := Guest.B1.Sig.cellNat a / 2 ^ 112 + 2 ^ 16 * Guest.B1.Sig.cellNat b)
    (b := 2 ^ 144 * (Guest.B1.Sig.cellNat e % 2 ^ 16)) (by omega) (by omega) (by omega)
  have m3 := op_mul_le_256 (a := 2 ^ 128) (b := Guest.B1.Sig.cellNat b) (by norm_num) (by omega)
    (by omega)
  have a3 := op_add_le_256 (a := Guest.B1.Sig.cellNat a) (b := 2 ^ 128 * Guest.B1.Sig.cellNat b)
    (by omega) (by omega) (by omega)
  have hq := Nat.div_le_self (Guest.B1.Sig.cellNat a + 2 ^ 128 * Guest.B1.Sig.cellNat b)
    (2 ^ (16 * c))
  have q2 := op_div_le_256 (a := Guest.B1.Sig.cellNat a + 2 ^ 128 * Guest.B1.Sig.cellNat b)
    (b := 2 ^ (16 * c)) (by omega) hp
  have r2 := op_mod_le_256 (a := (Guest.B1.Sig.cellNat a + 2 ^ 128 * Guest.B1.Sig.cellNat b) /
    2 ^ (16 * c)) (b := 2 ^ 160) (by omega) (by norm_num)
  have e7 := Ext.op_le_word (o := .equal) (a := c) (b := 7) (by omega) (by norm_num)
  rw [windowNumR.c0.price_eq]
  split_ifs <;> (link_norm; omega)

/-- A window's number is below `2^192`. -/
theorem windowNumR_lt (c : ℕ) (a b e : E) : windowNumR c a b e < 2 ^ 192 := by
  have ha := Guest.B1.Sig.cellNat_lt a
  have hb := Guest.B1.Sig.cellNat_lt b
  have he := Guest.B1.Sig.cellNat_lt e
  unfold windowNumR
  split_ifs
  · have h1 : Guest.B1.Sig.cellNat a / 2 ^ 112 < 2 ^ 16 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    have h2 : Guest.B1.Sig.cellNat e % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by norm_num)
    omega
  · have := Nat.mod_lt ((Guest.B1.Sig.cellNat a + 2 ^ 128 * Guest.B1.Sig.cellNat b) / 2 ^ (16 * c))
      (show 0 < 2 ^ 160 by norm_num)
    omega

/-- A window's number off two cells is below `2^160`. -/
theorem windowNumR_lt_160 {c : ℕ} (a b e : E) (h7 : c ≠ 7) : windowNumR c a b e < 2 ^ 160 := by
  unfold windowNumR
  split_ifs with h
  · exact absurd h h7
  · exact Nat.mod_lt _ (by norm_num)

/-- **Grid cell `k`'s word** (`xGridR`) at the zero cell or a hinted one: a name's word. -/
theorem xGridR_le_ne (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) {k : ℕ} (hk : k < 2 ^ 32) (h98 : k ≠ 98) :
    xGridR.c0.price T d L fo k ≤ cW + 2400 := by
  have e2 := xnR_le h hT fo (x := .st k) (.inl ⟨k, rfl, hk⟩)
  have e3 := Ext.op_le_word (o := .equal) (a := k) (b := 98) (by omega) (by norm_num)
  have e4 := Ext.op_le_word (o := .equal) (a := k) (b := 0) (by omega) (by norm_num)
  rw [xGridR.c0.price_eq]
  by_cases h0 : k = 0
  · simp only [eq_true h0, ↓reduceIte]
    bound_ops
    link_norm
    omega
  · simp only [eq_false h0, eq_false h98, ↓reduceIte]
    bound_ops
    link_norm
    omega

set_option maxRecDepth 4000 in
/-- **The last grid cell's word** (`xGridR` at `98`): `edge[0] + y (edge[1] + x^16)`, two names'
words and the product's limbs. -/
theorem xGridR_le_98 (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) : xGridR.c0.price T d L fo 98 ≤ 2 * cW + 20000 := by
  have e0 := xnR_le h hT fo (x := .edge 0) (.inr ⟨0, rfl, by norm_num⟩)
  have e1 := xnR_le h hT fo (x := .edge 1) (.inr ⟨1, rfl, by norm_num⟩)
  have a0 := Ext.op_le_word (o := .bitwiseAnd) (a := 0) (b := 18446744073709551615) (by norm_num)
    (by norm_num)
  have a1 := Ext.op_le_word (o := .bitwiseAnd) (a := 1) (b := 18446744073709551615) (by norm_num)
    (by norm_num)
  have a2 := Ext.op_le_word (o := .bitwiseAnd) (a := 2 ^ 16) (b := 18446744073709551615)
    (by norm_num) (by norm_num)
  have a3 := op_shl_one_le_192 (k := 16) (by norm_num)
  have e3 := Ext.op_le_word (o := .equal) (a := 98) (b := 98) (by norm_num) (by norm_num)
  have e4 := Ext.op_le_word (o := .equal) (a := 98) (b := 0) (by norm_num) (by norm_num)
  rw [xGridR.c0.price_eq]
  generalize op .bitwiseAnd 0 18446744073709551615 = w0 at *
  generalize op .bitwiseAnd 1 18446744073709551615 = w1 at *
  generalize op .bitwiseAnd (2 ^ 16) 18446744073709551615 = w2 at *
  generalize op .shiftLeft 1 16 = w3 at *
  simp only [show (98 : ℕ) ≠ 0 by norm_num, ↓reduceIte]
  link_norm
  omega

/-- **Three consecutive grid cells' words**: at most one is the last, the edge. -/
theorem xGridR_le_three (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) {k : ℕ} (hk : k + 2 < 2 ^ 32) :
    xGridR.c0.price T d L fo k + xGridR.c0.price T d L fo (k + 1) +
      xGridR.c0.price T d L fo (k + 2) ≤ 4 * cW + 27200 := by
  have n0 := fun h98 ↦ xGridR_le_ne h hT fo (k := k) (by omega) h98
  have n1 := fun h98 ↦ xGridR_le_ne h hT fo (k := k + 1) (by omega) h98
  have n2 := fun h98 ↦ xGridR_le_ne h hT fo (k := k + 2) (by omega) h98
  have e := xGridR_le_98 h hT fo
  by_cases a : k = 98
  · subst a
    have := n1 (by omega)
    have := n2 (by omega)
    omega
  by_cases b : k + 1 = 98
  · have := n0 a
    have := n2 (by omega)
    rw [b]
    omega
  by_cases c : k + 2 = 98
  · have := n0 a
    have := n1 b
    rw [c]
    omega
  have := n0 a
  have := n1 b
  have := n2 c
  omega

/-- **The digest's number**: two frame words, a window's number. -/
theorem xDigestR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) : xDigestR.c0.price T d L fo ≤ 2 * cW + 4000 := by
  have f0 := xw_le h hT fo (j := 16) (by norm_num)
  have f1 := xw_le h hT fo (j := 17) (by norm_num)
  have w := windowNumR_le (c := 0) (by norm_num) (xwR T d L fo 16) (xwR T d L fo 17) 0
  rw [xDigestR.c0.price_eq]
  link_norm
  omega

/-- **Chain `i`'s digit**, off the digest's number below `2^160`: `3200`. -/
theorem xDigitR_le {D i : ℕ} (hD : D < 2 ^ 160) (hi : i < 80) : xDigitR.c0.price D i ≤ 3200 := by
  have p := powSqN_le 2 (3 - i % 4) 4 (by omega) (by omega) (by norm_num)
  have h1 := Ext.op_le_word (o := .divide) (a := i) (b := 4) (by omega) (by norm_num)
  have h2 := Ext.op_le_word (o := .multiply) (a := 8) (b := i / 4) (by norm_num) (by omega)
  have s := op_shl_one_le_192 (k := 8 * (i / 4)) (by omega)
  have hp : 2 ^ (8 * (i / 4)) < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) (by omega)
  have d1 := op_div_le_256 (a := D) (b := 2 ^ (8 * (i / 4))) (by omega) hp
  have hq := Nat.div_le_self D (2 ^ (8 * (i / 4)))
  have m1 := op_mod_le_256 (a := D / 2 ^ (8 * (i / 4))) (b := 256) (by omega) (by norm_num)
  have h3 := Ext.op_le_word (o := .modulo) (a := i) (b := 4) (by omega) (by norm_num)
  have h4 := Ext.op_le_word (o := .truncatedSubtract) (a := 3) (b := i % 4) (by norm_num) (by omega)
  have h44 : 4 ^ (3 - i % 4) ≤ 64 := le_trans (Nat.pow_le_pow_right (by omega) (by omega))
    (show 4 ^ 3 ≤ 64 by norm_num)
  have hm := Nat.mod_lt (D / 2 ^ (8 * (i / 4))) (show 0 < 256 by norm_num)
  have d2 := op_div_le_256 (a := D / 2 ^ (8 * (i / 4)) % 256) (b := 4 ^ (3 - i % 4))
    (by omega) (by omega)
  have hd := Nat.div_le_self (D / 2 ^ (8 * (i / 4)) % 256) (4 ^ (3 - i % 4))
  have m2 := op_mod_le_256 (a := D / 2 ^ (8 * (i / 4)) % 256 / 4 ^ (3 - i % 4)) (b := 4)
    (by omega) (by norm_num)
  rw [xDigitR.c0.price_eq]
  link_norm
  omega

/-- The digest's number is below `2^160`. -/
theorem xDigestR_lt (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    xDigestR T d L fo < 2 ^ 160 :=
  windowNumR_lt_160 _ _ _ (by norm_num)

/-- A chain's value's number is below `2^192`. -/
theorem xChainNumR_lt (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (D i : ℕ) :
    xChainNumR T d L fo D i < 2 ^ 192 := by
  unfold xChainNumR
  split_ifs <;> exact windowNumR_lt _ _ _ _

/-- **Chain `i`'s value's number**: its digit, three grid cells' words and a window, or two frame
words and a window. -/
theorem xChainNumR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) {D i : ℕ} (hD : D < 2 ^ 160) (hi : i < 80) :
    xChainNumR.c0.price T d L fo D i ≤ 4 * cW + 34000 := by
  have dg := xDigitR_le hD hi
  have dgl : xDigitR D i < 4 := by unfold xDigitR; exact Nat.mod_lt _ (by norm_num)
  have g := xGridR_le_three h hT fo (k := (42 + 20 * i) / 16 - 4) (by omega)
  have w1 := windowNumR_le (c := (42 + 20 * i) % 16 / 2) (by omega)
    (xGridR T d L fo ((42 + 20 * i) / 16 - 4)) (xGridR T d L fo ((42 + 20 * i) / 16 - 4 + 1))
    (xGridR T d L fo ((42 + 20 * i) / 16 - 4 + 2))
  have f0 := xw_le h hT fo (j := 117 + 2 * i) (by omega)
  have f1 := xw_le h hT fo (j := 117 + (2 * i + 1)) (by omega)
  have w2 := windowNumR_le (c := 0) (by norm_num) (xwR T d L fo (117 + 2 * i))
    (xwR T d L fo (117 + (2 * i + 1))) 0
  have e := Ext.op_le_word (o := .equal) (a := xDigitR D i) (b := 3) (by omega) (by norm_num)
  rw [xChainNumR.c0.price_eq]
  split_ifs <;> (bound_ops; link_norm; omega)

/-- **Chains' values**, `n` from chain `i`: `3 cW + 22500` a chain. -/
theorem xChainsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) {D : ℕ} (hD : D < 2 ^ 160) :
    ∀ (n i : ℕ) (tl : List UInt8), i + n ≤ 80 →
      xChainsOnto.c0.price T d L fo D n i tl ≤ n * (4 * cW + 36500) + 100
  | 0, i, tl, _ => by
    rw [xChainsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, tl, hn => by
    have ih := xChainsOnto_le h hT fo hD n (i + 1) tl (by omega)
    have c := xChainNumR_le h hT fo hD (i := i) (by omega)
    have b := digest20Onto_le (xChainNumR_lt T d L fo D i) (xChainsOnto T d L fo D n (i + 1) tl)
    rw [xChainsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul n]
    omega

/-- **Siblings' bytes**, `n` from sibling `z`: `2 cW + 5000` a sibling. -/
theorem xSibsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) : ∀ (n z : ℕ) (tl : List UInt8), z + n ≤ 32 →
      xSibsOnto.c0.price T d L fo n z tl ≤ n * (2 * cW + 6500) + 100
  | 0, z, tl, _ => by
    rw [xSibsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, tl, hn => by
    have ih := xSibsOnto_le h hT fo n (z + 1) tl (by omega)
    have f0 := xw_le h hT fo (j := 277 + 2 * z) (by omega)
    have f1 := xw_le h hT fo (j := 277 + (2 * z + 1)) (by omega)
    have w := windowNumR_le (c := 0) (by norm_num) (xwR T d L fo (277 + 2 * z))
      (xwR T d L fo (277 + (2 * z + 1))) 0
    have b := digest20Onto_le (windowNumR_lt 0 (xwR T d L fo (277 + 2 * z))
      (xwR T d L fo (277 + (2 * z + 1))) 0) (xSibsOnto T d L fo n (z + 1) tl)
    rw [xSibsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul n]
    omega


/-- A `K` word's `k` low bytes: `300` each. -/
theorem bytesOnto_kToNat_le (k : ℕ) (x : K) (hk : k < 2 ^ 64) (tl : List UInt8) :
    bytesOntoC.price k (kToNat x) tl ≤ 300 * k + 100 :=
  bytesOnto_le k _ tl (lt_of_lt_of_le (Guest.Value.kToNat_lt x) (by norm_num)) hk

/-- **The key's bytes** (`xKeyBytesR`): eight frame words, `40` bytes. -/
theorem xKeyBytesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) : xKeyBytesR.c0.price T d L fo ≤ 8 * cW + 26000 := by
  have hb4 : ∀ (x : K) (tl : List UInt8), bytesOntoC.price 4 (kToNat x) tl ≤ 1300 :=
    fun x tl ↦ bytesOnto_kToNat_le 4 x (by norm_num) tl
  have hb8 : ∀ (x : K) (tl : List UInt8), bytesOntoC.price 8 (kToNat x) tl ≤ 2500 :=
    fun x tl ↦ bytesOnto_kToNat_le 8 x (by norm_num) tl
  have f0 := xw_le h hT fo (j := 0) (by norm_num)
  have f1 := xw_le h hT fo (j := 1) (by norm_num)
  have f2 := xw_le h hT fo (j := 2) (by norm_num)
  have f3 := xw_le h hT fo (j := 3) (by norm_num)
  have f4 := xw_le h hT fo (j := 4) (by norm_num)
  have f5 := xw_le h hT fo (j := 5) (by norm_num)
  have f6 := xw_le h hT fo (j := 6) (by norm_num)
  have f7 := xw_le h hT fo (j := 7) (by norm_num)
  rw [xKeyBytesR.c0.price_eq]
  bound_by [hb4, hb8]
  link_norm
  omega

/-- **The message's bytes** (`xMsgBytesR`): five frame words, `40` bytes. -/
theorem xMsgBytesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) : xMsgBytesR.c0.price T d L fo ≤ 5 * cW + 20000 := by
  have hb8 : ∀ (x : K) (tl : List UInt8), bytesOntoC.price 8 (kToNat x) tl ≤ 2500 :=
    fun x tl ↦ bytesOnto_kToNat_le 8 x (by norm_num) tl
  have f0 := xw_le h hT fo (j := 8) (by norm_num)
  have f1 := xw_le h hT fo (j := 9) (by norm_num)
  have f2 := xw_le h hT fo (j := 10) (by norm_num)
  have f3 := xw_le h hT fo (j := 11) (by norm_num)
  have f4 := xw_le h hT fo (j := 12) (by norm_num)
  rw [xMsgBytesR.c0.price_eq]
  bound_by [hb8]
  link_norm
  omega

/-- **The signature's bytes** (`xmssBytesR`): the randomizer, `80` chains' values, `32`
siblings'. -/
theorem xmssBytesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) :
    xmssBytesR.c0.price T d L fo ≤ 388 * cW + 3200000 := by
  have f0 := xw_le h hT fo (j := 13) (by norm_num)
  have f1 := xw_le h hT fo (j := 14) (by norm_num)
  have dg := xDigestR_le h hT fo
  have c := Guest.B1.Sig.cellNat_lt (xwR T d L fo 13)
  have cn := cellNat_le (xwR T d L fo 13)
  have hb16 : ∀ tl, bytesOntoC.price 16 (Guest.B1.Sig.cellNat (xwR T d L fo 13)) tl ≤ 4900 :=
    fun tl ↦ bytesOnto_le 16 _ tl (by omega) (by norm_num)
  have hb4 : ∀ (x : K) (tl : List UInt8), bytesOntoC.price 4 (kToNat x) tl ≤ 1300 :=
    fun x tl ↦ bytesOnto_kToNat_le 4 x (by norm_num) tl
  have hch : ∀ tl, xChainsOnto.c0.price T d L fo (xDigestR T d L fo) 80 0 tl ≤
      80 * (4 * cW + 36500) + 100 := fun tl ↦
    xChainsOnto_le h hT fo (xDigestR_lt T d L fo) 80 0 tl (by norm_num)
  have hsb : ∀ tl, xSibsOnto.c0.price T d L fo 32 0 tl ≤ 32 * (2 * cW + 6500) + 100 := fun tl ↦
    xSibsOnto_le h hT fo 32 0 tl (by norm_num)
  rw [xmssBytesR.c0.price_eq]
  bound_by [hb16, hb4, hch, hsb]
  link_norm
  omega

theorem length_xKeyBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    (xKeyBytesR T d L fo).length = 40 := by
  simp [xKeyBytesR, Ram.Decoder.length_bytesOnto]

theorem length_xMsgBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    (xMsgBytesR T d L fo).length = 40 := by
  simp [xMsgBytesR, Ram.Decoder.length_bytesOnto]

/-- **A raw leanXMSS check off its frame**: the key's and the message's bytes, the leaf index,
the signature's bytes (`2260`), the claim's two `40` bytes. -/
theorem xmssCheck_le {Dl : ℕ} (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (fo : Option K) : xmssCheckRC.price T d L fo ≤ 3800000 := by
  have hF := hT.xmssFrame
  have k := xKeyBytesR_le (h L) hF fo
  have m := xMsgBytesR_le (h L) hF fo
  have b := xmssBytesR_le (h L) hF fo
  have f15 := xw_le (h L) hF fo (j := 15) (by norm_num)
  have v0 := vec40Of_le (xKeyBytesR T d L fo).toArray (e := 40) (a := 0) (b := 0) (by norm_num)
    (by norm_num)
  have v1 := vec40Of_le (xMsgBytesR T d L fo).toArray (e := 40) (a := 0) (b := 0) (by norm_num)
    (by norm_num)
  have s32 := op_shl_one_le_192 (k := LeanXmss.logLifetime) (by decide)
  have hlt : LeanXmss.lifetime = 2 ^ 32 := rfl
  have hsig : LeanXmss.signatureByteCount = 2260 := rfl
  have m32 := op_mod_le_192 (a := kToNat ((xwR T d L fo 15).limb 0)) (b := LeanXmss.lifetime)
    (lt_of_lt_of_le (Guest.Value.kToNat_lt _) (by norm_num)) (by rw [hlt]; norm_num)
  rw [xmssCheckRC.price_eq, length_xKeyBytesR, length_xMsgBytesR, length_xmssBytesR]
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
