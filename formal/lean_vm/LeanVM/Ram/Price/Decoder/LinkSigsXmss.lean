module

public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: a raw leanXMSS check off its frame

The hinted values' readers (`Guest/DecodeR/Main.lean`, `Sphincs.lean`) read a digest off the rows
index (`rowDigR_le`) at a position's `pc` (`xPcIdx_le`, `spPcIdx_le`), or a stream's window off two
cells (`windowDig_le`). `xmssCheckR` reads `main_loop2`'s `111` words, the windows' and groups'
exponents off the lane table, `72` chains and `32` nodes: **`xmssCheck_le`**.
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

/-- `2^144`, as the compiled code builds it: `21`. -/
theorem op_shl_144_le : op .shiftLeft 1 (8 * 18) ≤ 21 := by
  have h1 := limbs_le_three' (show 1 <<< (8 * 18) < 2 ^ 192 by norm_num)
  have h2 := limbs_eq_one (show 1 < 2 ^ 64 by norm_num)
  have h3 := limbs_eq_one (show 8 * 18 < 2 ^ 64 by norm_num)
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A, h2, h3]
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

/-- `2^k`, `k ≤ 128`, as the compiled code builds it: `21`. -/
theorem op_shl_one_le_129 {k : ℕ} (hk : k ≤ 128) : op .shiftLeft 1 k ≤ 21 := by
  have h1 := limbs_le_three' (show 1 <<< k < 2 ^ 192 by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) (by omega))
  have h2 := limbs_eq_one (show 1 < 2 ^ 64 by norm_num)
  have h3 := limbs_eq_one (show k < 2 ^ 64 by omega)
  simp only [op, opBody, Op.price, Op.eval, fetch, put, A, h2, h3]
  omega

/-! ## A row's digest -/

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- **A row's digest off the index**: the key, the read, its low `18` bytes. -/
theorem rowDigR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pc fp : K) :
    rowDigR.c0.price d pc fp ≤ 500 := by
  have hv := h.rows pc fp
  have e1 := rowKey_c0_le pc fp
  have e2 := dict_le_191 (Nat.lt_trans (rowKey_lt pc fp) (by norm_num))
  have e3 := Ext.op_le_word (o := .multiply) (a := 8) (b := 18) (by norm_num) (by norm_num)
  have e4 := op_mod_le_192 (a := d.get (rowKey pc fp)) (b := 2 ^ (8 * 18)) (by omega) (by norm_num)
  have e5 := op_shl_144_le
  rw [rowDigR.c0.price_eq]
  link_norm
  omega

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

/-- `B1.Sig.byteDigit v j`, `j < 4`: `4^(3-j)`, a quotient, a remainder. -/
theorem byteDigit_le {v j : ℕ} (hv : v < 2 ^ 64) (hj : j < 4) :
    Auto.LeanVM.Guest.B1.Sig.byteDigit.c0.price v j ≤ 1200 := by
  have := powSqN_le 2 (3 - j) 4 (by omega) (by omega) (by norm_num)
  have := Nat.div_le_self v (4 ^ (3 - j))
  have h4 : 4 ^ (3 - j) ≤ 64 := le_trans (Nat.pow_le_pow_right (by omega) (by omega))
    (show 4 ^ 3 ≤ 64 by norm_num)
  rw [Auto.LeanVM.Guest.B1.Sig.byteDigit.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- `B1.Sig.xEndCell i`, `i < 2^32`. -/
theorem xEndCell_le {i : ℕ} (hi : i < 2 ^ 32) :
    Auto.LeanVM.Guest.B1.Sig.xEndCell.c0.price i ≤ 120 := by
  rw [Auto.LeanVM.Guest.B1.Sig.xEndCell.c0.price_eq]
  bound_ops
  link_norm
  omega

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

/-- `xPcIdx s k`, a node or a chain below `2^32` and an arm below `2^32`. -/
theorem xPcIdx_le {s : Guest.B1.Sig.XSlot} {k : ℕ} (hk : k < 2 ^ 32)
    (hs : ∀ i, s = .chain i ∨ s = .sib i → i < 2 ^ 32) :
    Auto.LeanVM.Guest.Fast.xPcIdx.c0.price s k ≤ 150 := by
  rw [Auto.LeanVM.Guest.Fast.xPcIdx.c0.price_eq]
  rcases s with _ | i | z
  · link_norm; omega
  · have := hs i (.inl rfl)
    simp only []
    bound_ops
    link_norm
    omega
  · have := hs z (.inr rfl)
    simp only []
    bound_ops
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

@[simp] theorem length_xChainsR (d : Dict) (pcs : Array K) (arms : Array ℕ) (fp : K) :
    ∀ n i, (xChainsR d pcs arms fp n i).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg (· + 1) (length_xChainsR d pcs arms fp n (i + 1))

@[simp] theorem length_xSibsR (d : Dict) (pcs : Array K) (wins : Array ℕ) (fp : K) :
    ∀ n z, (xSibsR d pcs wins fp n z).length = n
  | 0, _ => rfl
  | n + 1, z => congrArg (· + 1) (length_xSibsR d pcs wins fp n (z + 1))

/-- **Chains' digests**, the groups' arms below `256`: `1500` a chain. -/
theorem xChainsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pcs : Array K) {arms : Array ℕ}
    (harm : ∀ j, arms.getD j 0 < 256) (fp : K) :
    ∀ n i, i + n < 2 ^ 32 → xChainsR.c0.price d pcs arms fp n i ≤ n * 1500 + 100
  | 0, i, _ => by
    rw [xChainsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, hn => by
    have ih := xChainsR_le h pcs harm fp n (i + 1) (by omega)
    have e1 := xPcIdx_le (s := .chain i) (k := arms.getD (i / 4) 0)
      (by have := harm (i / 4); omega) fun j hj ↦ by
        rcases hj with hj | hj <;> cases hj
        omega
    have e2 := rowDigR_le h (pcs.getD (Guest.Fast.xPcIdx (.chain i) (arms.getD (i / 4) 0)) 1) fp
    rw [xChainsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **Nodes' digests**, the windows' arms below `256`: `1500` a node. -/
theorem xSibsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pcs : Array K) {wins : Array ℕ}
    (hwin : ∀ j, wins.getD j 0 < 256) (fp : K) :
    ∀ n z, z + n < 2 ^ 32 → xSibsR.c0.price d pcs wins fp n z ≤ n * 1500 + 100
  | 0, z, _ => by
    rw [xSibsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, hn => by
    have ih := xSibsR_le h pcs hwin fp n (z + 1) (by omega)
    have e1 := xPcIdx_le (s := .sib z) (k := wins.getD (z / 8) 0)
      (by have := hwin (z / 8); omega) fun j hj ↦ by
        rcases hj with hj | hj <;> cases hj
        omega
    have e2 := rowDigR_le h (pcs.getD (Guest.Fast.xPcIdx (.sib z) (wins.getD (z / 8) 0)) 1) fp
    rw [xSibsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **A stream's window's digest off two cells' number**, at a window below `8`: `800`. -/
theorem windowDigR_le {c : ℕ} (hc : c < 8) (a b : E) : windowDigR.c0.price c a b ≤ 800 := by
  have ha := Guest.B1.Sig.cellNat_lt a
  have hb := Guest.B1.Sig.cellNat_lt b
  have e1 := cellNat_le a
  have e2 := cellNat_le b
  have e3 := op_shl_one_le_129 (k := 128) le_rfl
  have e4 := op_mul_le_256 (a := 2 ^ 128) (b := Guest.B1.Sig.cellNat b) (by norm_num) (by omega)
    (by omega)
  have e5 := op_add_le_256 (a := Guest.B1.Sig.cellNat a) (b := 2 ^ 128 * Guest.B1.Sig.cellNat b)
    (by omega) (by omega) (by omega)
  have e6 := Ext.op_le_word (o := .multiply) (a := 16) (b := c) (by norm_num) (by omega)
  have e7 := op_shl_one_le_129 (k := 16 * c) (by omega)
  have hp : 2 ^ (16 * c) < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) (by omega)
  have e8 := op_div_le_256 (a := Guest.B1.Sig.cellNat a + 2 ^ 128 * Guest.B1.Sig.cellNat b)
    (b := 2 ^ (16 * c)) (by omega) hp
  have e9 := Ext.op_le_word (o := .multiply) (a := 8) (b := 18) (by norm_num) (by norm_num)
  have e10 := op_shl_144_le
  have hq := Nat.div_le_self (Guest.B1.Sig.cellNat a + 2 ^ 128 * Guest.B1.Sig.cellNat b)
    (2 ^ (16 * c))
  have e11 := op_mod_le_256 (a := (Guest.B1.Sig.cellNat a + 2 ^ 128 * Guest.B1.Sig.cellNat b) /
    2 ^ (16 * c)) (b := 2 ^ (8 * 18)) (by omega) (by norm_num)
  rw [windowDigR.c0.price_eq]
  link_norm
  omega

/-- A chain's digest (`xmssCheckRC`'s closure): the group's digit, the window's or the row's. -/
theorem xChainLam_le (cap0 : Array (BitVec (8 * 18))) {cap1 : Array ℕ}
    (h1 : ∀ j, cap1.getD j 0 < 256) (cap2 : Array E) (i : LeanXmss.ChainIndex) :
    xmssCheckRC.lam3.price cap0 cap1 cap2 i ≤ 3000 := by
  have hi : i.val < 72 := i.isLt
  have e1 := byteDigit_le (v := cap1.getD (i.val / 4) 0) (j := i.val % 4)
    (by have := h1 (i.val / 4); omega) (Nat.mod_lt _ (by omega))
  have e2 := xEndCell_le (i := i.val) (by omega)
  have e3 := windowDigR_le (c := i.val % 8) (Nat.mod_lt _ (by omega))
    (cap2.getD (30 + Guest.B1.Sig.xEndCell i.val) 0) (cap2.getD (30 + (Guest.B1.Sig.xEndCell i.val + 1)) 0)
  have hx : Guest.B1.Sig.xEndCell i.val < 2 ^ 32 := by unfold Guest.B1.Sig.xEndCell; omega
  have hd : Guest.B1.Sig.byteDigit (cap1.getD (i.val / 4) 0) (i.val % 4) < 4 := by
    unfold Guest.B1.Sig.byteDigit; omega
  have e4 := op_and_le_192 (a := 0) (b := 2 ^ (8 * 18) - 1) (by norm_num) (by norm_num)
  rw [xmssCheckRC.lam3.price_eq]
  generalize op .bitwiseAnd 0 (2 ^ (8 * 18) - 1) = w at *
  bound_ops
  link_norm
  split <;> omega

/-- A node's digest (`xmssCheckRC`'s closure). -/
theorem xSibLam_le (cap0 : Array (BitVec (8 * 18))) (z : Fin LeanXmss.logLifetime) :
    xmssCheckRC.lam4.price cap0 z ≤ 100 := by
  have e4 := op_and_le_192 (a := 0) (b := 2 ^ (8 * 18) - 1) (by norm_num) (by norm_num)
  rw [xmssCheckRC.lam4.price_eq]
  link_norm
  omega

theorem xmssWordsList_price_le : Auto.LeanVM.Guest.Fast.xmssWordsList.c0.price ≤ 6000 := by
  rw [Auto.LeanVM.Guest.Fast.xmssWordsList.c0.price_eq]
  link_norm
  omega

/-- **A raw leanXMSS check off its frame**: `111` words read, `22` exponents off the lane table, `72`
chains' and `32` nodes' digests, the randomizer's, the chains' windows. -/
theorem xmssCheck_le {Dl : ℕ} (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (pcs : Array K) (fo : Option K) : xmssCheckRC.price T d L pcs fo ≤ 950000 := by
  have hlen : Guest.Fast.xmssWordsList.length = 111 := rfl
  have e0 := xmssWordsList_price_le
  have e1 := Ext.length_le Guest.Fast.xmssWordsList (by rw [hlen]; norm_num)
  have e2 := siteMap_le hT.xmssFrame (n := 111) (by norm_num)
  have e3 := fwList_le (h L) fo (siteList T.xmssFrame 111) fun c hc ↦ mem_siteList_lt hT.xmssFrame hc
  generalize hws : (fwList d L fo (siteList T.xmssFrame 111)).toArray = ws
  have hmap : ∀ (n : ℕ) (f : ℕ → E) (pf : ℕ → ℕ), (∀ x < n, pf x ≤ 200) →
      List.map.c0.price f pf (List.range n) ≤ n * (200 + Ext.step) + (case + body) := by
    intro n f pf hpf
    simpa using Sharp.map_le f pf (c := 200) (List.range n) fun x hx ↦
      (hpf x (List.mem_range.1 hx)).trans (by unfold room; link_norm; omega)
  have l0 := hmap 4 (fun w ↦ ws.getD (8 + w) 0) (fun w ↦ xmssCheckRC.lam0.price ws w + capture 1)
    fun w hw ↦ by rw [xmssCheckRC.lam0.price_eq]; bound_ops; link_norm; omega
  have l1 := hmap 18 (fun g ↦ ws.getD (12 + g) 0) (fun g ↦ xmssCheckRC.lam1.price ws g + capture 1)
    fun g hg ↦ by rw [xmssCheckRC.lam1.price_eq]; bound_ops; link_norm; omega
  have l2 := hmap 8 (fun x ↦ ws.getD x 0) (fun x ↦ xmssCheckRC.lam2.price ws x + capture 1)
    fun x _ ↦ by rw [xmssCheckRC.lam2.price_eq]; link_norm; omega
  have e4 := logGTList_le (h L) (b := 256) (by norm_num) ((List.range 4).map fun w ↦ ws.getD (8 + w) 0)
  have e5 := logGTList_le (h L) (b := 256) (by norm_num) ((List.range 18).map fun g ↦ ws.getD (12 + g) 0)
  have hwin := logGTList_lt d (b := 256) (by norm_num) ((List.range 4).map fun w ↦ ws.getD (8 + w) 0)
  have harm := logGTList_lt d (b := 256) (by norm_num) ((List.range 18).map fun g ↦ ws.getD (12 + g) 0)
  generalize hwins : (logGTList d 256 ((List.range 4).map fun w ↦ ws.getD (8 + w) 0)).toArray = wins
    at hwin
  generalize harms : (logGTList d 256 ((List.range 18).map fun g ↦ ws.getD (12 + g) 0)).toArray = arms
    at harm
  have e6 := xChainsR_le (h L) pcs harm (fo.getD 0) 72 0 (by norm_num)
  have e7 := xSibsR_le (h L) pcs hwin (fo.getD 0) 32 0 (by norm_num)
  have e8 := rowDigR_le (h L) (pcs.getD 0 1) (fo.getD 0)
  have h72 : ∀ {α : Type} (f : Fin LeanXmss.chainCount → α) (c0 : Array (BitVec (8 * 18))),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun i ↦ xmssCheckRC.lam3.price c0 arms ws i + capture 3) 0 ≤
          LeanXmss.chainCount * (3000 + Ext.step) + last := fun f c0 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun i ↦ by
      have := xChainLam_le c0 harm ws i
      link_norm
      omega
  have h32 : ∀ {α : Type} (f : Fin LeanXmss.logLifetime → α) (c0 : Array (BitVec (8 * 18))),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun z ↦ xmssCheckRC.lam4.price c0 z + capture 1) 0 ≤
          LeanXmss.logLifetime * (100 + Ext.step) + last := fun f c0 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun z ↦ by
      have := xSibLam_le c0 z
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
  simp only [hlen, hws, hwins, harms]
  bound_by [Sharp.rangeLoop_le, h72, h32]
  simp only [length_fwList, length_siteList, length_xChainsR, length_xSibsR, logGTList_eq,
    List.length_map, List.length_range, hc72, hl32, hlt] at *
  have hfo : (Option.rec 0 (fun _ ↦ 12) fo : ℕ) ≤ 12 := by cases fo <;> simp
  bound_ops
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
