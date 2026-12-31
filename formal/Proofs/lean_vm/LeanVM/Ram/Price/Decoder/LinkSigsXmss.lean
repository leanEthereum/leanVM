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

`xmssCheckR` (`Guest/DecodeR/Xmss.lean`) reads `main_loop3`'s words off its frame (`xw_le`), the
digest's number (`xDigestR_le`), `80` chains' values off the key's stream or the hinted starts
(`xChainNumR_le`, a digit off the digest's number, `xDigitR_le`) and `32` siblings', each value's
`20` bytes off its word's number (`wordNat_le`) or its two words' (`cutNat_le`, `digest20Onto_le`), the
key's and the message's bytes and the randomizer's: **`xmssCheck_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)

set_option exponentiation.threshold 512

@[expose] public section

/-! ## Primitives on three limbs -/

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

/-- A product of numbers below `2^192`: `27`. -/
theorem op_mul_le_384 {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) : op .multiply a b ≤ 27 := by
  have h1 := limbs_le_three ha
  have h2 := limbs_le_three hb
  have h3 := limbs_le_six (show a * b < 2 ^ 384 from
    lt_of_lt_of_le (Nat.mul_lt_mul'' ha hb) (by norm_num))
  have h4 := Nat.mul_le_mul h1 h2
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A]
  omega

/-- A sum below `2^384`: `24`. -/
theorem op_add_le_384 {a b : ℕ} (hs : a + b < 2 ^ 384) : op .add a b ≤ 24 := by
  have h1 := limbs_le_six (show a < 2 ^ 384 by omega)
  have h2 := limbs_le_six (show b < 2 ^ 384 by omega)
  have h3 := limbs_le_six hs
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
  have h0 := Core.Value.kToNat_lt (x.limb 0)
  have h1 := Core.Value.kToNat_lt (x.limb 1)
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

/-! ## The frame's words -/

/-- **A frame word of leanXMSS's owner table** (`xwR`, a site's cell and a frame's word, inlined
where it is read): the cell's lookup and the word. -/
theorem xw_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame) (fo : Option K)
    {j : ℕ} (hj : j < 2 ^ 14) :
    siteAt.c0.price T.xmssFrame j + fwRC.price d L fo (siteAt T.xmssFrame j) ≤ cW + 1176 := by
  have e1 := siteAt_le hT (k := j) (by omega)
  have e2 := fwR_le h fo (siteAt_lt14 hT j)
  omega

/-! ## A value's number -/

/-- **A word's number** (`wordNat`): its cell's, its top limb's shifted, the sum. -/
theorem wordNat_le (w : E) : wordNat.c0.price w ≤ 300 := by
  have h0 := Guest.B1.Sig.cellNat_lt w
  have h2 := Core.Value.kToNat_lt (w.limb 2)
  have := cellNat_le w
  have := op_shl_one_le_192 (k := 128) (by norm_num)
  have := op_mul_le_256 (a := 2 ^ 128) (b := kToNat (w.limb 2)) (by norm_num) (by omega) (by omega)
  have := op_add_le_256 (a := Guest.B1.Sig.cellNat w) (b := 2 ^ 128 * kToNat (w.limb 2)) (by omega)
    (by omega) (by omega)
  rw [wordNat.c0.price_eq]
  link_norm
  omega

/-- A word's number is below `2^192`. -/
theorem wordNat_lt (w : E) : wordNat w < 2 ^ 192 := by
  have := Guest.B1.Sig.cellNat_lt w
  have := Core.Value.kToNat_lt (w.limb 2)
  unfold wordNat
  omega

/-- The cut value's second word's number, shifted. -/
theorem shiftedNat_lt {cut : ℕ} (hc : cut ≤ 20) (w : E) : 2 ^ (8 * cut) * wordNat w < 2 ^ 352 :=
  calc 2 ^ (8 * cut) * wordNat w < 2 ^ (8 * cut) * 2 ^ 192 :=
        Nat.mul_lt_mul_of_pos_left (wordNat_lt w) (Nat.two_pow_pos _)
    _ = 2 ^ (8 * cut + 192) := (pow_add ..).symm
    _ ≤ 2 ^ 352 := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A cut value's number is below `2^384`. -/
theorem cutNat_lt {cut : ℕ} (hc : cut ≤ 20) (a b : E) : cutNat cut a b < 2 ^ 384 := by
  have h1 := wordNat_lt a
  have h2 := shiftedNat_lt hc b
  have h3 := Nat.mod_le (wordNat a) (2 ^ (8 * cut))
  unfold cutNat
  split_ifs <;> omega

/-- **A cut value's number** (`cutNat`): one word's number, or two words', the first cut, the second shifted. -/
theorem cutNat_le {cut : ℕ} (hc : cut ≤ 20) (a b : E) : cutNat.c0.price cut a b ≤ 1000 := by
  have n1 := wordNat_le a
  have n2 := wordNat_le b
  have l1 := wordNat_lt a
  have l2 := wordNat_lt b
  have l3 := shiftedNat_lt hc b
  have l4 := Nat.mod_le (wordNat a) (2 ^ (8 * cut))
  have hp : 2 ^ (8 * cut) < 2 ^ 192 := Nat.pow_lt_pow_right (by omega) (by omega)
  have m1 := Ext.op_le_word (o := .multiply) (a := 8) (b := cut) (by norm_num) (by omega)
  have q0 := Ext.op_le_word (o := .equal) (a := cut) (b := 0) (by omega) (by norm_num)
  have s1 := op_shl_one_le_192 (k := 8 * cut) (by omega)
  have r1 := op_mod_le_256 (a := wordNat a) (b := 2 ^ (8 * cut)) (by omega) (by omega)
  have m2 := op_mul_le_384 (a := 2 ^ (8 * cut)) (b := wordNat b) hp l2
  have a1 := op_add_le_384 (a := wordNat a % 2 ^ (8 * cut)) (b := 2 ^ (8 * cut) * wordNat b) (by omega)
  rw [cutNat.c0.price_eq]
  split_ifs <;> (link_norm; omega)

/-- The word of a key's stream a value starts in (`stream_at`), and the bytes of its first word
(`stream_cut`). -/
theorem streamAt_le {i : ℕ} (hi : i < 80) : Auto.LeanVM.Guest.B1.Sig.streamAt.c0.price i ≤ 200 := by
  rw [Auto.LeanVM.Guest.B1.Sig.streamAt.c0.price_eq]
  bound_ops
  link_norm
  omega

theorem streamCut_price_le {i : ℕ} (hi : i < 80) : Auto.LeanVM.Guest.B1.Sig.streamCut.c0.price i ≤ 600 := by
  rw [Auto.LeanVM.Guest.B1.Sig.streamCut.c0.price_eq]
  bound_ops
  link_norm
  split_ifs <;> omega

theorem streamAt_lt {i : ℕ} (hi : i < 80) : Guest.B1.Sig.streamAt i < 91 := by
  unfold Guest.B1.Sig.streamAt
  omega

/-- **The digest's number**: a frame word, its number. -/
theorem xDigestR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) : xDigestR.c0.price T d L fo ≤ cW + 1600 := by
  have f := xw_le h hT fo (j := 16) (by norm_num)
  have w := wordNat_le (xwR T d L fo 16)
  rw [xDigestR.c0.price_eq]
  link_norm
  omega

/-- **Chain `i`'s digit**, off the digest's number below `2^192`: `3200`. -/
theorem xDigitR_le {D i : ℕ} (hD : D < 2 ^ 192) (hi : i < 80) : xDigitR.c0.price D i ≤ 3200 := by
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

/-- A chain's value's number is below `2^384`. -/
theorem xChainNumR_lt (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (D i : ℕ) :
    xChainNumR T d L fo D i < 2 ^ 384 := by
  unfold xChainNumR
  split_ifs
  · exact cutNat_lt (Guest.B1.Sig.streamCut_le i) _ _
  · exact (wordNat_lt _).trans (by norm_num)

/-- **Chain `i`'s value's number**: its digit, then two of the stream's words and their number, or its
start's. -/
theorem xChainNumR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) {D i : ℕ} (hD : D < 2 ^ 192) (hi : i < 80) :
    xChainNumR.c0.price T d L fo D i ≤ 2 * cW + 8500 := by
  have dg := xDigitR_le hD hi
  have dgl : xDigitR D i < 4 := by unfold xDigitR; exact Nat.mod_lt _ (by norm_num)
  have at_ := streamAt_le hi
  have atl := streamAt_lt hi
  have ct := streamCut_price_le hi
  have w0 := xw_le h hT fo (j := 17 + Guest.B1.Sig.streamAt i) (by omega)
  have w1 := xw_le h hT fo (j := 17 + (Guest.B1.Sig.streamAt i + 1)) (by omega)
  have n := cutNat_le (Guest.B1.Sig.streamCut_le i) (xwR T d L fo (17 + Guest.B1.Sig.streamAt i))
    (xwR T d L fo (17 + (Guest.B1.Sig.streamAt i + 1)))
  have s0 := xw_le h hT fo (j := 109 + i) (by omega)
  have sn := wordNat_le (xwR T d L fo (109 + i))
  rw [xChainNumR.c0.price_eq]
  split_ifs <;> (bound_ops; link_norm; omega)

/-- **Chains' values**, `n` from chain `i`: `2 cW + 11000` a chain. -/
theorem xChainsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) {D : ℕ} (hD : D < 2 ^ 192) :
    ∀ (n i : ℕ) (tl : List UInt8), i + n ≤ 80 →
      xChainsOnto.c0.price T d L fo D n i tl ≤ n * (2 * cW + 11000) + 100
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

/-- **Siblings' bytes**, `n` from sibling `z`: `cW + 4000` a sibling. -/
theorem xSibsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) : ∀ (n z : ℕ) (tl : List UInt8), z + n ≤ 32 →
      xSibsOnto.c0.price T d L fo n z tl ≤ n * (cW + 4000) + 100
  | 0, z, tl, _ => by
    rw [xSibsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, tl, hn => by
    have ih := xSibsOnto_le h hT fo n (z + 1) tl (by omega)
    have f := xw_le h hT fo (j := 189 + z) (by omega)
    have w := wordNat_le (xwR T d L fo (189 + z))
    have b := digest20Onto_le ((wordNat_lt (xwR T d L fo (189 + z))).trans (by norm_num))
      (xSibsOnto T d L fo n (z + 1) tl)
    rw [xSibsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul n]
    omega

/-- A `K` word's `k` low bytes: `300` each. -/
theorem bytesOnto_kToNat_le (k : ℕ) (x : K) (hk : k < 2 ^ 64) (tl : List UInt8) :
    bytesOntoC.price k (kToNat x) tl ≤ 300 * k + 100 :=
  bytesOnto_le k _ tl (lt_of_lt_of_le (Core.Value.kToNat_lt x) (by norm_num)) hk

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

/-- **The signature's bytes** (`xmssBytesR`): the leaf index, the randomizer, `80` chains' values,
`32` siblings'. -/
theorem xmssBytesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) :
    xmssBytesRC.price T d L fo ≤ 196 * cW + 1040000 := by
  have f15 := xw_le h hT fo (j := 15) (by norm_num)
  have f0 := xw_le h hT fo (j := 13) (by norm_num)
  have f1 := xw_le h hT fo (j := 14) (by norm_num)
  have dg := xDigestR_le h hT fo
  have c := Guest.B1.Sig.cellNat_lt (xwR T d L fo 13)
  have cn := cellNat_le (xwR T d L fo 13)
  have hb16 : ∀ tl, bytesOntoC.price 16 (Guest.B1.Sig.cellNat (xwR T d L fo 13)) tl ≤ 4900 :=
    fun tl ↦ bytesOnto_le 16 _ tl (by omega) (by norm_num)
  have hb4 : ∀ (x : K) (tl : List UInt8), bytesOntoC.price 4 (kToNat x) tl ≤ 1300 :=
    fun x tl ↦ bytesOnto_kToNat_le 4 x (by norm_num) tl
  have hbe : ∀ (x : K) (tl : List UInt8), Auto.LeanVM.Ram.Decoder.beOnto.c0.price 4 (kToNat x) tl ≤ 1300 :=
    fun x tl ↦ beOnto_le 4 _ tl (lt_of_lt_of_le (Core.Value.kToNat_lt x) (by norm_num)) (by norm_num)
  have hch : ∀ tl, xChainsOnto.c0.price T d L fo (xDigestR T d L fo) 80 0 tl ≤
      80 * (2 * cW + 11000) + 100 := fun tl ↦
    xChainsOnto_le h hT fo (wordNat_lt _) 80 0 tl (by norm_num)
  have hsb : ∀ tl, xSibsOnto.c0.price T d L fo 32 0 tl ≤ 32 * (cW + 4000) + 100 := fun tl ↦
    xSibsOnto_le h hT fo 32 0 tl (by norm_num)
  rw [xmssBytesRC.price_eq]
  bound_by [hb16, hb4, hbe, hch, hsb]
  link_norm
  omega

theorem length_xKeyBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    (xKeyBytesR T d L fo).length = 40 := by
  simp [xKeyBytesR, Ram.Decoder.length_bytesOnto]

theorem length_xMsgBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    (xMsgBytesR T d L fo).length = 40 := by
  simp [xMsgBytesR, Ram.Decoder.length_bytesOnto]

/-- **A raw leanXMSS check off its frame**: the key's and the message's bytes, the signature's
bytes (`2264`, the leaf index first), the claim's two `40` bytes. -/
theorem xmssCheck_le {Dl : ℕ} (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (fo : Option K) : xmssCheckRC.price T d L fo ≤ 1400000 := by
  have hF := hT.xmssFrame
  have k := xKeyBytesR_le (h L) hF fo
  have m := xMsgBytesR_le (h L) hF fo
  have b := xmssBytesR_le (h L) hF fo
  have v0 := vec40Of_le (xKeyBytesR T d L fo).toArray (e := 40) (a := 0) (b := 0) (by norm_num)
    (by norm_num)
  have v1 := vec40Of_le (xMsgBytesR T d L fo).toArray (e := 40) (a := 0) (b := 0) (by norm_num)
    (by norm_num)
  have hsig : LeanXmss.signatureByteCount = 2264 := rfl
  rw [xmssCheckRC.price_eq, length_xKeyBytesR, length_xMsgBytesR, length_xmssBytesR]
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
