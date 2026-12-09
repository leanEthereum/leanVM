module

import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Price.Decoder.CellTabs
public import LeanVM.Ram.Decoder.CompiledRead
public import LeanVM.Ram.Decoder.CompiledFlat
public import LeanVM.Ram.Price.Kit
public import LeanVM.Ram.Extractor.CompiledUpTo

/-!
# The decoder compiled: the links' kit

The tactics and the small bounds every link of the decoder's prices uses:

* `dl_ops` bounds each scalar primitive of the goal by `word` or `wide`, `dl_omega` closes a price
  bound; `gen_apps f` generalizes the applications of `f`, `bound_with [l, …]` instantiates
  bounds at the goal's subterms (the elaborators in `Price/Tactic.lean`);
* the primitives on numbers of a few limbs, `g^c` off the two tables or by squaring (`cellPow_le`,
  with the extractor's kit's `powSq_le`);
* a site's cell `176` (`siteAt_le`), its packed cells being small (`CellTabs.lean`);
* an 18-byte value of two cells (`valueOps_le`, `op_mask_le`);
* a cell's number (`cellNat_le`), a digest of two cells (`digestOfCells_le`) or of two halves
  (`digestFromHalves_le`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-- `1 <<< k`, `k < 127`: at most `wide`. -/
theorem op_shl_one_le_wide {k : ℕ} (hk : k < 127) :
    op .shiftLeft 1 k ≤ LeanVM.Ram.Glue.wide := by
  have h1 : 1 <<< k < 2 ^ 127 := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hk
  have := limbs_le_two (show 1 <<< k < 2 ^ 128 by omega)
  have := limbs_eq_one (show 1 < 2 ^ 64 by omega)
  have := limbs_le_two (show k < 2 ^ 128 by omega)
  simp only [op, opBody, LeanVM.CostMachine.Op.price, LeanVM.CostMachine.Op.eval, Glue.wide, fetch, put,
    A] at *
  omega

/-- `x = y` or `x - y` on numbers below `2^128`: at most `wide`. -/
theorem op_eqsub_le_wide {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 128)
    (hb : b < 2 ^ 128) (ho : o = .equal ∨ o = .truncatedSubtract) :
    op o a b ≤ LeanVM.Ram.Glue.wide := by
  have := limbs_le_two ha
  have := limbs_le_two hb
  have := limbs_le_two (Nat.xor_lt_two_pow (n := 128) ha hb)
  have := limbs_le_two (show a - b < 2 ^ 128 by omega)
  rcases ho with rfl | rfl <;>
    simp only [op, opBody, LeanVM.CostMachine.Op.price, LeanVM.CostMachine.Op.eval, Glue.wide, fetch,
      put, A] <;> omega

end

/-! ## The tactics -/

/-- **`omega` on a price bound**: any `if` split, the constructs' prices as numerals. -/
macro "dl_omega" : tactic =>
  `(tactic| ((try split_ifs) <;> first | omega | (link_norm; omega) |
    (simp only [LeanVM.Ram.Glue.wide] at *; link_norm; omega) | link_norm))

@[expose] public section

/-! ## Primitives -/

/-- A primitive on numbers below `2^127`, but a product or a left shift: at most `30`. -/
theorem op_le_wide {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 127) (hb : b < 2 ^ 127)
    (hs : o ≠ .shiftLeft) (hm : o ≠ .multiply) (hc : o ≠ .carrylessMultiply) : op o a b ≤ 30 :=
  (Glue.op_le_wide ha hb hs hm hc).trans (by simp [Glue.values])

/-! Primitives on two limbs: at most `word`. -/

theorem op_add_le_128 {a b : ℕ} (h : a + b < 2 ^ 128) : op .add a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .add) (by omega) (by omega)
    (by simp only [Op.eval]; omega))

theorem op_mul_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : a * b < 2 ^ 128) :
    op .multiply a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .mul) ha hb (by simp only [Op.eval]; omega))

theorem op_shl_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : a <<< b < 2 ^ 128) :
    op .shiftLeft a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .shiftLeft) ha hb (by simp only [Op.eval]; omega))

theorem op_div_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .divide a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .div) ha hb
    (by simp only [Op.eval]; exact lt_of_le_of_lt (Nat.div_le_self a b) ha))

/-- A remainder of two limbs: its quotient, product, difference. -/
theorem op_mod_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .modulo a b ≤ 30 := by
  have hq : a / b < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hm : b * (a / b) < 2 ^ 128 := lt_of_le_of_lt (Nat.mul_div_le a b) ha
  have h1 := Price.opPrice_le_four (o := .div) ha hb (by simpa [Op.eval] using hq)
  have h2 := Price.opPrice_le_four (o := .mul) hb hq (by simpa [Op.eval] using hm)
  have h3 := Price.opPrice_le_four (o := .sub) ha hm (by simp only [Op.eval]; omega)
  simp only [op, opBody, fetch, put, A]
  omega

/-! Primitives on three limbs (`18`-byte values): at most `word`. -/

theorem limbs_le_three {x : ℕ} (h : x < 2 ^ 192) : limbs x ≤ 3 :=
  (LeanVM.Ram.Lang.limbs_le_iff (by omega)).2 h

theorem op_and_le_192 {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) :
    op .bitwiseAnd a b ≤ word := by
  have := limbs_le_three ha
  have := limbs_le_three hb
  have := limbs_le_three (x := a &&& b) (lt_of_le_of_lt Nat.and_le_left ha)
  apply Price.op_le_word
  simp only [opBody, Op.price, Op.eval]
  omega

theorem op_shr_le_192 {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) :
    op .shiftRight a b ≤ word := by
  have := limbs_le_three ha
  have := limbs_le_three hb
  have := limbs_le_three (x := a >>> b) (lt_of_le_of_lt (Nat.shiftRight_le a b) ha)
  apply Price.op_le_word
  simp only [opBody, Op.price, Op.eval]
  omega

theorem op_shl_le_192 {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) (h : a <<< b < 2 ^ 192) :
    op .shiftLeft a b ≤ word := by
  have := limbs_le_three ha
  have := limbs_le_three hb
  have := limbs_le_three h
  apply Price.op_le_word
  simp only [opBody, Op.price, Op.eval]
  omega

theorem op_add_le_192 {a b : ℕ} (h : a + b < 2 ^ 192) : op .add a b ≤ word := by
  have := limbs_le_three (x := a) (by omega)
  have := limbs_le_three (x := b) (by omega)
  have := limbs_le_three h
  apply Price.op_le_word
  simp only [opBody, Op.price, Op.eval]
  omega

theorem op_mul_le_192 {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 64) (h : a * b < 2 ^ 192) :
    op .multiply a b ≤ word := by
  have h3 := limbs_le_three ha
  have h1 : limbs b ≤ 1 := (LeanVM.Ram.Lang.limbs_le_iff (by omega)).2 hb
  have := limbs_le_three h
  have := Nat.mul_le_mul h3 h1
  apply Price.op_le_word
  simp only [opBody, Op.price, Op.eval]
  omega

/-- **An 18-byte value of two cells** (`B1.Sig.valueOf`, as `Decoder.valueOf_eq` compiles it):
`2^128`, `2^16`, the tail's low two bytes, their place, the sum. -/
theorem valueOps_le {lo tl : ℕ} (hlo : lo < 2 ^ 128) (htl : tl < 2 ^ 128) :
    op .shiftLeft 1 128 ≤ word ∧ op .shiftLeft 1 16 ≤ word ∧ op .modulo tl (2 ^ 16) ≤ 30 ∧
      op .multiply (2 ^ 128) (tl % 2 ^ 16) ≤ word ∧ op .add lo (2 ^ 128 * (tl % 2 ^ 16)) ≤ word := by
  have hm : tl % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by norm_num)
  exact ⟨op_shl_le_192 (by norm_num) (by norm_num) (by rw [Nat.one_shiftLeft]; norm_num),
    op_shl_le_128 (by norm_num) (by norm_num) (by rw [Nat.one_shiftLeft]; norm_num),
    op_mod_le_128 htl (by norm_num), op_mul_le_192 (by norm_num) (by omega) (by omega),
    op_add_le_192 (by omega)⟩

/-- `value_ops lo, tl`: `valueOps_le`'s bounds for the cells `lo`, `tl`, their primitives
generalized (`bound_ops` would try them on words). -/
macro "value_ops " lo:term:max ", " tl:term:max : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _⟩ := valueOps_le (Guest.B1.Sig.cellNat_lt $lo) (Guest.B1.Sig.cellNat_lt $tl)
  generalize op .shiftLeft 1 128 = v1 at *
  generalize op .shiftLeft 1 16 = v2 at *
  generalize op .modulo (Guest.B1.Sig.cellNat $tl) (2 ^ 16) = v3 at *
  generalize op .multiply (2 ^ 128) (Guest.B1.Sig.cellNat $tl % 2 ^ 16) = v4 at *
  generalize op .add (Guest.B1.Sig.cellNat $lo) (2 ^ 128 * (Guest.B1.Sig.cellNat $tl % 2 ^ 16)) = v5
    at *))

/-- An 18-byte value's mask (`BitVec.ofNat 144`), `144` bits wide or less. -/
theorem op_mask_le {x w : ℕ} (hx : x < 2 ^ 192) (hw : w ≤ 144) :
    op .bitwiseAnd x (2 ^ w - 1) ≤ word :=
  op_and_le_192 hx (lt_of_le_of_lt (Nat.sub_le _ _)
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hw) (by norm_num)))

/-- `mask_op x, hx, w`: `op_mask_le`'s bound for `x < 2^192` (`hx`) and the width `w`, the
primitive generalized. -/
macro "mask_op " x:term:max ", " hx:term:max ", " w:term:max : tactic => `(tactic| (
  have := op_mask_le (x := $x) (w := $w) $hx (by decide)
  generalize op .bitwiseAnd $x (2 ^ $w - 1) = v at *))

/-! ## Powers of `g` -/

/-- An array of words. -/
def Words (a : Array ℕ) : Prop := ∀ i, a.getD i 0 < 2 ^ 64

theorem words_of_all {l : List ℕ} (h : (l.all fun x ↦ decide (x < 2 ^ 64)) = true) :
    Words l.toArray := by
  intro i
  unfold Array.getD
  split
  · rename_i hi
    exact of_decide_eq_true (List.all_eq_true.1 h _ (List.getElem_mem (by simpa using hi)))
  · exact Nat.two_pow_pos 64

theorem gLoTab_words : Words gLoTab := words_of_all (l := Guest.Fast.gLanes) (by decide +kernel)

theorem gHiTab_words : Words gHiTab :=
  words_of_all (l := Guest.Fast.gHiLanes) (by decide +kernel)

/-- **`g^c`**: for `c < 2^14` two tables' entries and a product, else by squaring. -/
theorem cellPow_le {c k : ℕ} (hc : c < 2 ^ k) (hk : k ≤ 64) :
    Auto.LeanVM.Ram.Decoder.cellPow.c0.price c ≤ 656 * k + 500 := by
  have h1 := gLoTab_words (c % 256)
  have h2 := gHiTab_words (c / 256)
  have h64 : c < 2 ^ 64 := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hk)
  have := powSq_le g hc hk
  rw [Auto.LeanVM.Ram.Decoder.cellPow.c0.price_eq]
  bound_ops
  split <;> link_norm <;> omega

/-- **`g^c`, `c < 2^14`**: two tables' entries and a product. -/
theorem cellPow_le_small {c : ℕ} (hc : c < 16384) :
    Auto.LeanVM.Ram.Decoder.cellPow.c0.price c ≤ 500 := by
  have h1 := gLoTab_words (c % 256)
  have h2 := gHiTab_words (c / 256)
  rw [Auto.LeanVM.Ram.Decoder.cellPow.c0.price_eq]
  bound_ops
  simp only [hc, ↓reduceIte]
  link_norm
  omega

/-! ## The sites' cells -/

theorem siteAt_lt (a : Array ℕ) (k : ℕ) : siteAt a k < 2 ^ 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- **A site's cell**: its packed number, shifted, masked. -/
theorem siteAt_le {a : Array ℕ} (ha : Small a) {k : ℕ} (hk : k < 2 ^ 64) :
    Auto.LeanVM.Guest.DecodeR.siteAt.c0.price a k ≤ 176 := by
  have h1 := (ha (k / 4)).1
  have h2 := Nat.shiftRight_le (a.getD (k / 4) 0) (16 * (k % 4))
  have h3 : k % 4 < 4 := Nat.mod_lt _ (by omega)
  rw [Auto.LeanVM.Guest.DecodeR.siteAt.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- **A site's cell is below `2^14`.** -/
theorem siteAt_lt14 {a : Array ℕ} (ha : Small a) (k : ℕ) : siteAt a k < 2 ^ 14 := by
  have := (ha (k / 4)).2 (k % 4) (Nat.mod_lt _ (by omega))
  unfold siteAt
  rwa [show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem mem_siteList_lt {a : Array ℕ} (ha : Small a) {n c : ℕ} (h : c ∈ siteList a n) :
    c < 2 ^ 14 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  exact siteAt_lt14 ha k

@[simp] theorem length_siteList (a : Array ℕ) (n : ℕ) : (siteList a n).length = n := by
  simp [siteList]

/-! ## Cells' numbers -/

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

/-- A digest of two cells (`B1.Main.digestOfCells`). -/
theorem digestOfCells_le (a b : E) :
    Auto.LeanVM.Guest.B1.Main.digestOfCells.c0.price a b ≤ 379 := by
  rw [Auto.LeanVM.Guest.B1.Main.digestOfCells.c0.price_eq]
  link_norm
  omega

/-- A digest of its two halves (`digestFromHalves`). -/
theorem digestFromHalves_le (p : E × E) :
    Auto.LeanVM.Protocol.KeccakHash.digestFromHalves.c0.price p ≤ 500 := by
  rw [Auto.LeanVM.Protocol.KeccakHash.digestFromHalves.c0.price_eq]
  link_norm
  omega

/-- `B1.Main.gLog` off the table: below `2^34`. -/
theorem gLogR_lt (d : Dict) (dl₀ : K → Option ℕ) (x : E) : gLogR d dl₀ x < 2 ^ 34 := by
  unfold gLogR
  split
  · split <;> omega
  · omega

end

end LeanVM.Ram.Price.Dec
