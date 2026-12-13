module

public import Guest.Cost.Price.Decoder.LinkRead
import Guest.Cost.Price.Decoder.LinkKit
import Guest.Cost.Price.Decoder.LinkBytes
import Zkvm.Cost.Price.Extractor.LinkKit
import Zkvm.Cost.Price.Extractor.LinkAsmRunner
import Guest.Cost.Price.Decoder.LinkConst

/-!
# Compiled prices: a raw leanXMSS check off its frame

The signatures' readers (`Guest/DecodeR/Main.lean`, `Sphincs.lean`) read a digest off two cells'
number (`windowDigR_le`). `xmssCheckR` reads `main_loop2`'s words off its frame (`siteWordsR_le`),
the windows' and groups' exponents off the lane table, `72` chains' digests off the grid or the
arms' hinted cells (`xChainR_le`), `32` siblings' and the randomizer's: **`xmssCheck_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open Cost.Ram Cost.Ram.Price

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder
open Cost.Ram.Auto Cost.Ram.Auto.LeanVM.Guest.DecodeR
open _root_.LeanVM.Parameters _root_.Common.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR _root_.LeanVM.Protocol.Verifier
  Cost.Ram.Auto.LeanVM.Protocol.Verifier Common.Parameters
open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open Cost.Machine (Op limbs)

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

/-- `2^144`, as the compiled code builds it: `21`. -/
theorem op_shl_144_le : op .shiftLeft 1 (8 * 18) ≤ 21 := by
  have h1 := limbs_le_three' (show 1 <<< (8 * 18) < 2 ^ 192 by norm_num)
  have h2 := limbs_eq_one (show 1 < 2 ^ 64 by norm_num)
  have h3 := limbs_eq_one (show 8 * 18 < 2 ^ 64 by norm_num)
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A, h2, h3]
  omega

theorem limbs_le_four {x : ℕ} (h : x < 2 ^ 256) : limbs x ≤ 4 :=
  (Cost.Ram.Lang.limbs_le_iff (L := 4) (by omega)).2 h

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

/-- `2^k`, `k ≤ 128`, as the compiled code builds it: `21`. -/
theorem op_shl_one_le_129 {k : ℕ} (hk : k ≤ 128) : op .shiftLeft 1 k ≤ 21 := by
  have h1 := limbs_le_three' (show 1 <<< k < 2 ^ 192 by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) (by omega))
  have h2 := limbs_eq_one (show 1 < 2 ^ 64 by norm_num)
  have h3 := limbs_eq_one (show k < 2 ^ 64 by omega)
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A, h2, h3]
  omega

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## Bytes' number -/

theorem leNum_lt : ∀ l : List UInt8, leNum l < 256 ^ l.length
  | [] => by simp [leNum]
  | b :: l => by
    have := leNum_lt l
    have := b.toNat_lt
    rw [leNum, List.length_cons, pow_succ']
    omega

/-- **Bytes' number**, at most `18` bytes: `200` a byte. -/
theorem leNum_le : ∀ l : List UInt8, l.length ≤ 18 →
    Auto.LeanVM.Ram.Decoder.leNum.c0.price l ≤ 200 * l.length + 60
  | [], _ => by
    rw [Auto.LeanVM.Ram.Decoder.leNum.c0.price_eq]
    link_norm
    omega
  | b :: l, hl => by
    have ih := leNum_le l (by simp at hl; omega)
    have hn := leNum_lt l
    have hp : 256 ^ l.length ≤ 256 ^ 17 := Nat.pow_le_pow_right (by omega) (by simp at hl; omega)
    have hb := b.toNat_lt
    have e1 := op_mul_le_192 (a := 256) (b := leNum l) (by norm_num) (by omega) (by omega)
    have e2 := op_add_le_192 (a := b.toNat) (b := 256 * leNum l) (by omega) (by omega) (by omega)
    rw [Auto.LeanVM.Ram.Decoder.leNum.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    omega

/-! ## Indices, digits -/

/-- **`a ^ n` on numbers by squaring, `n < 2^k`**, `a^(2^k)` a word: `400` a round. -/
theorem powSqN_le : ∀ (k n a : ℕ), k ≤ 64 → n < 2 ^ k → a ^ 2 ^ k < 2 ^ 64 →
    Cost.Ram.Auto.Cost.Ram.Lang.Rewrite.powSq.c1.price a n ≤ k * 400 + 100
  | 0, n, a, _, hn, _ => by
    obtain rfl : n = 0 := by omega
    rw [Cost.Ram.Auto.Cost.Ram.Lang.Rewrite.powSq.c1.price_eq]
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
    rw [Cost.Ram.Auto.Cost.Ram.Lang.Rewrite.powSq.c1.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [↓reduceIte]
      bound_ops
      link_norm
      omega
    · have ih := powSqN_le k (n / 2) (a * a) (by omega) (by rw [pow_succ] at hn; omega)
        (by rw [hsq]; exact ha)
      have hr : Cost.Ram.Lang.Rewrite.powSq (a * a) (n / 2) < 2 ^ 64 := by
        rw [Cost.Ram.Lang.Rewrite.powSq_eq, ← pow_two, ← pow_mul]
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

/-- `Functions.Sig.byteDigit v j`, `j < 4`: `4^(3-j)`, a quotient, a remainder. -/
theorem byteDigit_le {v j : ℕ} (hv : v < 2 ^ 64) (hj : j < 4) :
    Auto.LeanVM.Guest.Functions.Sig.byteDigit.c0.price v j ≤ 1040 := by
  have := powSqN_le 2 (3 - j) 4 (by omega) (by omega) (by norm_num)
  have := Nat.div_le_self v (4 ^ (3 - j))
  have h4 : 4 ^ (3 - j) ≤ 64 := le_trans (Nat.pow_le_pow_right (by omega) (by omega))
    (show 4 ^ 3 ≤ 64 by norm_num)
  rw [Auto.LeanVM.Guest.Functions.Sig.byteDigit.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- **A cell's number** (`Functions.Sig.cellNat`): its two limbs, `2^64` and its product, the sum. -/
theorem cellNat_le (x : E) : Auto.LeanVM.Guest.Functions.Sig.cellNat.c0.price x ≤ 127 := by
  have h0 := Guest.Value.kToNat_lt (x.limb 0)
  have h1 := Guest.Value.kToNat_lt (x.limb 1)
  have := op_shl_le_128 (a := 1) (b := 64) (by norm_num) (by norm_num) (by norm_num)
  have := op_mul_le_128 (a := 2 ^ 64) (b := Iop.kToNat (x.limb 1)) (by norm_num)
    (by omega) (by omega)
  have := op_add_le_128 (a := Iop.kToNat (x.limb 0))
    (b := 2 ^ 64 * Iop.kToNat (x.limb 1)) (by omega)
  rw [Auto.LeanVM.Guest.Functions.Sig.cellNat.c0.price_eq]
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

/-- **A stream's window's digest off two cells' number**, at a window below `8`: `800`. -/
theorem windowDigR_le {c : ℕ} (hc : c < 8) (a b : E) : windowDigR.c0.price c a b ≤ 600 := by
  have ha := Guest.Functions.Sig.cellNat_lt a
  have hb := Guest.Functions.Sig.cellNat_lt b
  have e1 := cellNat_le a
  have e2 := cellNat_le b
  have e3 := op_shl_one_le_129 (k := 128) le_rfl
  have e4 := op_mul_le_256 (a := 2 ^ 128) (b := Guest.Functions.Sig.cellNat b) (by norm_num) (by omega)
    (by omega)
  have e5 := op_add_le_256 (a := Guest.Functions.Sig.cellNat a) (b := 2 ^ 128 * Guest.Functions.Sig.cellNat b)
    (by omega) (by omega) (by omega)
  have e6 := Ext.op_le_word (o := .multiply) (a := 16) (b := c) (by norm_num) (by omega)
  have e7 := op_shl_one_le_129 (k := 16 * c) (by omega)
  have hp : 2 ^ (16 * c) < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) (by omega)
  have e8 := op_div_le_256 (a := Guest.Functions.Sig.cellNat a + 2 ^ 128 * Guest.Functions.Sig.cellNat b)
    (b := 2 ^ (16 * c)) (by omega) hp
  have e9 := Ext.op_le_word (o := .multiply) (a := 8) (b := 18) (by norm_num) (by norm_num)
  have e10 := op_shl_144_le
  have hq := Nat.div_le_self (Guest.Functions.Sig.cellNat a + 2 ^ 128 * Guest.Functions.Sig.cellNat b)
    (2 ^ (16 * c))
  have e11 := op_mod_le_256 (a := (Guest.Functions.Sig.cellNat a + 2 ^ 128 * Guest.Functions.Sig.cellNat b) /
    2 ^ (16 * c)) (b := 2 ^ (8 * 18)) (by omega) (by norm_num)
  rw [windowDigR.c0.price_eq]
  link_norm
  omega

/-! ## The frame's words -/

/-- **The words of `n` entries of a site**, from entry `j`: `cW + 1600` a word. -/
theorem siteWordsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {a : Array ℕ} (ha : Small a) (fo : Option K) :
    ∀ n j, j + n < 2 ^ 64 → siteWordsR.c0.price d L fo a n j ≤ n * (cW + 1600) + 100
  | 0, j, _ => by
    rw [siteWordsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, j, hn => by
    have ih := siteWordsR_le h ha fo n (j + 1) (by omega)
    have e1 := siteAt_le ha (k := j) (by omega)
    have e2 := fwR_le h fo (siteAt_lt14 ha j)
    rw [siteWordsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul n]
    omega

/-- **A claim's cells, the third plus a word** (`addThird`). -/
theorem addThird_le (cs : List E) (x : E) : addThird.c0.price cs x ≤ 1000 := by
  rcases cs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rw [addThird.c0.price_eq] <;> dsimp only <;>
    link_norm <;> omega

/-- A grid's name's entry (`Fast.xNameIdx`), its index below `2^64`. -/
theorem xNameIdx_le {x : Guest.Functions.Sig.XName} (hx : ∀ k, x = .st k ∨ x = .edge k → k < 2 ^ 32) :
    Auto.LeanVM.Guest.Fast.xNameIdx.c0.price x ≤ 300 := by
  rw [Auto.LeanVM.Guest.Fast.xNameIdx.c0.price_eq]
  cases x with
  | st k =>
    have := hx k (.inl rfl)
    simp only []
    bound_ops
    link_norm
    split_ifs <;> omega
  | edge j =>
    have := hx j (.inr rfl)
    simp only []
    bound_ops
    link_norm
    split_ifs <;> omega
  | _ => link_norm; omega

/-- **A grid's name's word** (`xnR`): its entry, the site's cell, the frame's word. -/
theorem xnR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame) (fo : Option K)
    {x : Guest.Functions.Sig.XName} (hx : ∀ k, x = .st k ∨ x = .edge k → k < 2 ^ 32) :
    xnR.c0.price T d L fo x ≤ cW + 1720 := by
  have e0 := xNameIdx_le hx
  rw [xnR.c0.price_eq]
  cases hj : Guest.Fast.xNameIdx x with
  | none => simp only []; link_norm; omega
  | some j =>
    have hj' := (Guest.Fast.xNameIdx_spec hj).1
    have e1 := siteAt_le hT (k := j) (by unfold Guest.Fast.xWordsSize Guest.Fast.xCvIdx at hj'; omega)
    have e2 := fwR_le h fo (siteAt_lt14 hT j)
    simp only []
    link_norm
    omega

/-- **Grid cell `k`'s word** (`xGridR`): a name's word, at the edges `0`, `81`, `82` a product or a
sum with a constant. -/
theorem xGridR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame) (fo : Option K)
    {k : ℕ} (hk : k < 2 ^ 32) : xGridR.c0.price T d L fo k ≤ cW + 4020 := by
  have e0 := xnR_le h hT fo (x := .edge 0) fun j hj ↦ by
    rcases hj with hj | hj <;> cases hj
    norm_num
  have e1 := xnR_le h hT fo (x := .edge 1) fun j hj ↦ by
    rcases hj with hj | hj <;> cases hj
    norm_num
  have e2 := xnR_le h hT fo (x := .st k) fun j hj ↦ by
    rcases hj with hj | hj <;> cases hj
    exact hk
  have e3 := Ext.op_le_word (o := .bitwiseAnd) (a := 2) (b := 18446744073709551615) (by norm_num)
    (by norm_num)
  rw [xGridR.c0.price_eq]
  generalize op .bitwiseAnd 2 18446744073709551615 = w at *
  split_ifs <;> (bound_ops; link_norm; omega)

/-- **An inner grid cell's word**, `1 ≤ k ≤ 80`: a name's word. -/
theorem xGridR_le_inner (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 80) : xGridR.c0.price T d L fo k ≤ cW + 2020 := by
  have e2 := xnR_le h hT fo (x := .st k) fun j hj ↦ by
    rcases hj with hj | hj <;> cases hj
    omega
  rw [xGridR.c0.price_eq]
  simp only [show k ≠ 0 by omega, show k ≠ 81 by omega, show k ≠ 82 by omega, ↓reduceIte]
  bound_ops
  link_norm
  omega

/-- **Chain `i`'s digest at its group's arm** (`xChainR`): the digit, then the grid's two cells or
the arm's two hinted cells, a window's digest. -/
theorem xChainR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame) (fo : Option K)
    {a i : ℕ} (ha : a < 256) (hi : i < 72) :
    xChainR.c0.price T d L fo a i ≤
      2 * cW + 6290 + (if i = 0 then 2000 else 0) + if i = 71 then 2000 else 0 := by
  have e0 := byteDigit_le (v := a) (j := i % 4) (by omega) (Nat.mod_lt _ (by omega))
  have hd : Guest.Functions.Sig.byteDigit a (i % 4) < 4 := by unfold Guest.Functions.Sig.byteDigit; omega
  have g0 : xGridR.c0.price T d L fo ((8 + 18 * i) / 16) ≤
      cW + 2020 + if i = 0 then 2000 else 0 := by
    by_cases h0 : i = 0
    · exact (xGridR_le h hT fo (by omega)).trans (by simp only [h0, ↓reduceIte]; omega)
    · exact (xGridR_le_inner h hT fo (by omega) (by omega)).trans (by simp only [h0, ↓reduceIte]; omega)
  have g1 : xGridR.c0.price T d L fo ((8 + 18 * i) / 16 + 1) ≤
      cW + 2020 + if i = 71 then 2000 else 0 := by
    by_cases h0 : i = 71
    · exact (xGridR_le h hT fo (by omega)).trans (by simp only [h0, ↓reduceIte]; omega)
    · exact (xGridR_le_inner h hT fo (by omega) (by omega)).trans (by simp only [h0, ↓reduceIte]; omega)
  have hc : Guest.Fast.xCvIdx i a 0 < 2 ^ 64 ∧ Guest.Fast.xCvIdx i a 1 < 2 ^ 64 := by
    unfold Guest.Fast.xCvIdx; omega
  have c0 : Auto.LeanVM.Guest.Fast.xCvIdx.c0.price i a 0 ≤ 150 := by
    rw [Auto.LeanVM.Guest.Fast.xCvIdx.c0.price_eq]; bound_ops; link_norm; omega
  have c1 : Auto.LeanVM.Guest.Fast.xCvIdx.c0.price i a 1 ≤ 150 := by
    rw [Auto.LeanVM.Guest.Fast.xCvIdx.c0.price_eq]; bound_ops; link_norm; omega
  have s0 := siteAt_le hT hc.1
  have s1 := siteAt_le hT hc.2
  have f0 := fwR_le h fo (siteAt_lt14 hT (Guest.Fast.xCvIdx i a 0))
  have f1 := fwR_le h fo (siteAt_lt14 hT (Guest.Fast.xCvIdx i a 1))
  have d0 := windowDigR_le (c := (4 + i) % 8) (Nat.mod_lt _ (by omega))
    (xGridR T d L fo ((8 + 18 * i) / 16)) (xGridR T d L fo ((8 + 18 * i) / 16 + 1))
  have d1 := windowDigR_le (c := 0) (by omega) (xwR T d L fo (Guest.Fast.xCvIdx i a 0))
    (xwR T d L fo (Guest.Fast.xCvIdx i a 1))
  rw [xChainR.c0.price_eq]
  bound_ops
  link_norm
  split_ifs at g0 g1 ⊢ <;> omega

@[simp] theorem length_xChainsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K)
    (arms : Array ℕ) : ∀ n i, (xChainsR T d L fo arms n i).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg (· + 1) (length_xChainsR T d L fo arms n (i + 1))

@[simp] theorem length_xSibsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n z, (xSibsR T d L fo n z).length = n
  | 0, _ => rfl
  | n + 1, z => congrArg (· + 1) (length_xSibsR T d L fo n (z + 1))

/-- **Chains' digests**, the groups' arms below `256`: `2 cW + 6790` a chain, chains `0` and `71`
an edge's term more. -/
theorem xChainsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) {arms : Array ℕ} (harm : ∀ j, arms.getD j 0 < 256) :
    ∀ n i, i + n ≤ 72 → xChainsR.c0.price T d L fo arms n i ≤
      n * (2 * cW + 6790) + 100 + (if i = 0 then 2000 else 0) + if i ≤ 71 then 2000 else 0
  | 0, i, _ => by
    rw [xChainsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, hn => by
    have ih := xChainsR_le h hT fo harm n (i + 1) (by omega)
    have e1 := xChainR_le h hT fo (harm (i / 4)) (i := i) (by omega)
    rw [xChainsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul n]
    have h1 : ¬i + 1 = 0 := by omega
    have h3 : i ≤ 71 := by omega
    rcases (show i = 0 ∨ (¬i = 0 ∧ i = 71) ∨ (¬i = 0 ∧ ¬i = 71) by omega) with h0 | ⟨h0, h71⟩ | ⟨h0, h71⟩
    · have h2 : i + 1 ≤ 71 := by omega
      have h71 : ¬i = 71 := by omega
      simp only [eq_true h0, eq_false h1, eq_true h2, eq_true h3, eq_false h71, reduceIte] at e1 ih ⊢
      omega
    · have h2 : ¬i + 1 ≤ 71 := by omega
      simp only [eq_false h0, eq_false h1, eq_false h2, eq_true h3, eq_true h71, reduceIte] at e1 ih ⊢
      omega
    · have h2 : i + 1 ≤ 71 := by omega
      simp only [eq_false h0, eq_false h1, eq_true h2, eq_true h3, eq_false h71, reduceIte] at e1 ih ⊢
      omega

/-- **Siblings' digests**: two words and a window's digest each, `2 cW + 3720` a sibling. -/
theorem xSibsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.xmssFrame)
    (fo : Option K) : ∀ n z, z + n < 2 ^ 32 → xSibsR.c0.price T d L fo n z ≤ n * (2 * cW + 3720) + 100
  | 0, z, _ => by
    rw [xSibsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, hn => by
    have ih := xSibsR_le h hT fo n (z + 1) (by omega)
    have s0 := siteAt_le hT (k := 115 + 2 * z) (by omega)
    have s1 := siteAt_le hT (k := 115 + (2 * z + 1)) (by omega)
    have f0 := fwR_le h fo (siteAt_lt14 hT (115 + 2 * z))
    have f1 := fwR_le h fo (siteAt_lt14 hT (115 + (2 * z + 1)))
    have d0 := windowDigR_le (c := 0) (by omega) (xwR T d L fo (115 + 2 * z))
      (xwR T d L fo (115 + (2 * z + 1)))
    rw [xSibsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul n]
    omega

/-- **A raw leanXMSS check off its frame**: `30` words and their exponents off the lane table,
`72` chains' and `32` siblings' digests, the claim's `8` words, the randomizer's bytes. -/
theorem xmssCheck_le {Dl : ℕ} (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (fo : Option K) : xmssCheckRC.price T d L fo ≤ 1035000 := by
  have hF := hT.xmssFrame
  have w0 := siteWordsR_le (h L) hF fo 4 8 (by norm_num)
  have w1 := siteWordsR_le (h L) hF fo 18 12 (by norm_num)
  have w2 := siteWordsR_le (h L) hF fo 8 0 (by norm_num)
  have w4 : Auto.LeanVM.Guest.Fast.xCvIdx.c0.price 72 0 0 ≤ 150 := by
    rw [Auto.LeanVM.Guest.Fast.xCvIdx.c0.price_eq]; bound_ops; link_norm; omega
  have w5 := siteAt_le hF (k := Guest.Fast.xC15Idx) (by decide)
  have w6 := fwR_le (h L) fo (siteAt_lt14 hF Guest.Fast.xC15Idx)
  have w7 := addThird_le (siteWordsR d L fo T.xmssFrame 8 0) (xwR T d L fo Guest.Fast.xC15Idx)
  have l0 := logGTList_le (h L) (b := 256) (by norm_num) (siteWordsR d L fo T.xmssFrame 4 8)
  have l1 := logGTList_le (h L) (b := 256) (by norm_num) (siteWordsR d L fo T.xmssFrame 18 12)
  have hwin := logGTList_lt d (b := 256) (by norm_num) (siteWordsR d L fo T.xmssFrame 4 8)
  have harm := logGTList_lt d (b := 256) (by norm_num) (siteWordsR d L fo T.xmssFrame 18 12)
  have ec := xChainsR_le (h L) hF fo harm 72 0 le_rfl
  have es := xSibsR_le (h L) hF fo 32 0 (by norm_num)
  have r0 := siteAt_le hF (k := 112) (by norm_num)
  have r1 := siteAt_le hF (k := 113) (by norm_num)
  have r2 := siteAt_le hF (k := 114) (by norm_num)
  have f0 := fwR_le (h L) fo (siteAt_lt14 hF 112)
  have f1 := fwR_le (h L) fo (siteAt_lt14 hF 113)
  have f2 := fwR_le (h L) fo (siteAt_lt14 hF 114)
  have g1 := logGTR_le (h L) (xwR T d L fo 113) (b := 256) (by norm_num)
  have g2 := logGTR_le (h L) (xwR T d L fo 114) (b := 256) (by norm_num)
  have hg1 := logGTR_lt d (xwR T d L fo 113) (b := 256) (by norm_num)
  have hg2 := logGTR_lt d (xwR T d L fo 114) (b := 256) (by norm_num)
  have tb := eToBytes_price_le (xwR T d L fo 112)
  have hb : (xwR T d L fo 112).toBytes.length = 16 := rfl
  have ap := append_c0_le (xwR T d L fo 112).toBytes
    [(logGTR d (xwR T d L fo 113) 256).toUInt8, (logGTR d (xwR T d L fo 114) 256).toUInt8]
  generalize hrb : (xwR T d L fo 112).toBytes ++
    [(logGTR d (xwR T d L fo 113) 256).toUInt8, (logGTR d (xwR T d L fo 114) 256).toUInt8] = rb
  have hrl : rb.length = 18 := by rw [← hrb, List.length_append, hb]; rfl
  have en := leNum_le rb hrl.le
  have hn := leNum_lt rb
  rw [hrl] at hn
  have e4 := op_mod_le_192 (a := leNum rb) (b := 2 ^ (8 * 18)) (by omega) (by norm_num)
  have e5 := op_shl_144_le
  have h72 : ∀ (f : Fin LeanXmss.chainCount → BitVec (8 * 18)) (c0 : Array (BitVec (8 * 18))),
      Cost.Ram.Auto.Cost.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun i ↦ xmssCheckRC.lam0.price c0 i + capture 1) 0 ≤
          LeanXmss.chainCount * (100 + Ext.step) + last := fun f c0 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun i ↦ by
      have := op_and_le_192 (a := 0) (b := 2 ^ (8 * 18) - 1) (by norm_num) (by norm_num)
      rw [xmssCheckRC.lam0.price_eq]
      link_norm
      omega
  have h32 : ∀ (f : Fin LeanXmss.logLifetime → BitVec (8 * 18)) (c0 : Array (BitVec (8 * 18))),
      Cost.Ram.Auto.Cost.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun z ↦ xmssCheckRC.lam1.price c0 z + capture 1) 0 ≤
          LeanXmss.logLifetime * (100 + Ext.step) + last := fun f c0 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun z ↦ by
      have := op_and_le_192 (a := 0) (b := 2 ^ (8 * 18) - 1) (by norm_num) (by norm_num)
      rw [xmssCheckRC.lam1.price_eq]
      link_norm
      omega
  have hw0 := hwin 0
  have hw1 := hwin 1
  have hw2 := hwin 2
  have hw3 := hwin 3
  have hc72 : LeanXmss.chainCount = 72 := rfl
  have hl32 : LeanXmss.logLifetime = 32 := rfl
  have hlt : LeanXmss.lifetime = 2 ^ 32 := rfl
  rw [xmssCheckRC.price_eq, length_ofFnFrom, length_ofFnFrom]
  simp only [hrb]
  bound_by [h72, h32]
  simp only [length_siteWordsR, length_xChainsR, length_xSibsR, logGTList_eq, List.length_map,
    hc72, hl32, hlt, ↓reduceIte, Nat.zero_le] at *
  generalize op .shiftLeft 1 (8 * 18) = w at *
  generalize op .shiftLeft 1 144 = w' at *
  generalize op .modulo (leNum rb) (2 ^ (8 * 18)) = w2 at *
  generalize op .modulo (leNum rb) (2 ^ 144) = w3 at *
  have hfo : (Option.rec 0 (fun _ ↦ 12) fo : ℕ) ≤ 12 := by cases fo <;> simp
  bound_ops
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
