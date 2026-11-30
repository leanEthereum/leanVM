module

public import LeanVM.Ram.Decoder.CompiledEntry
public import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: the decoder's reads

The decoder's readers (`Guest/DecodeR/*.lean`, compiled in `Ram/Decoder/Compiled*.lean`) reach
the memory through three reads of the dictionary: a word (`wordR`), a logarithm (`dlR`), a frame
(`frR`). Their bounds belong to the replay's links; here they are hypotheses (`Reads`), and every
reader built on them is bounded by a number, a site's packed cells below `2^64` (`Small`):

* a site's cell (`siteAt`) `176`, a frame's word (`fwR`) `12062` (`g` to the cell by squaring,
  the read), `main`'s (`mw`) `12432`; a list of them `12363` a word;
* the words from an address (`wordsFromR`): `1631` a word;
* `B1.Main.gLog` off the dictionary (`gLogR`): the logarithm's read and `214`.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Cost (PrimitiveOperation)

@[expose] public section

/-- **The dictionary's three reads within their bounds**, the memory of `2^κ` words: a word
`1074`, a logarithm `306` and the fallback `dl₀`'s price `pdl₀` (at most `Dl`), a frame on a key
of `w ≤ 94` words `8w² + 1380w + 2057` (`frR.priceModel_le`'s bound). -/
structure Reads (d : Dict) (κ : ℕ) (dl₀ : K → Option ℕ) (pdl₀ : K → ℕ) (Dl : ℕ) : Prop where
  word : ∀ (L : MemoryImage κ) (a : K), wordRC.price d L a ≤ 1074
  dl : ∀ x : K, dlRC.price d dl₀ pdl₀ x ≤ 306 + Dl
  fr : ∀ (j : ℕ) (args rets : List E), args.length + rets.length ≤ 94 →
    frRC.price d j args rets ≤ 8 * ((args.length + rets.length) * (args.length + rets.length)) +
      1380 * (args.length + rets.length) + 2057

/-- Every packed cell of every site below `2^64`. -/
def Small (a : Array ℕ) : Prop := ∀ i, a.getD i 0 < 2 ^ 64

/-! ## Primitives -/

/-- A comparison with a word costs at most `word`, whatever the other operand. -/
theorem op_lt_le_word {a b : ℕ} (hb : b < 2 ^ 64) : op .lessThan a b ≤ word := by
  have := LeanVM.Ram.limbs_eq_one hb
  simp only [op, opBody, LeanVM.Machine.Op.price, word, fetch, put]
  omega

/-- A comparison of a word costs at most `word`, whatever the other operand. -/
theorem op_lt_le_word_left {a b : ℕ} (ha : a < 2 ^ 64) : op .lessThan a b ≤ word := by
  have := LeanVM.Ram.limbs_eq_one ha
  simp only [op, opBody, LeanVM.Machine.Op.price, word, fetch, put]
  omega

/-- `a ^ n` by squaring, `n < 2^k`: at most `k` rounds. -/
theorem powSq_le (a : K) : ∀ (k n : ℕ), n < 2 ^ k → k ≤ 64 →
    LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.powSq.c0.price a n ≤ k * 656 + 76
  | 0, n, hn, _ => by
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.powSq.c0.price_eq]
    simp only [↓reduceIte]
    bound_ops
    link_norm
    omega
  | k + 1, n, hn, hk => by
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    rw [LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.powSq.c0.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [↓reduceIte]
      bound_ops
      link_norm
      omega
    · have ih := powSq_le (a * a) k (n / 2) (by rw [pow_succ] at hn; omega) (by omega)
      simp only [show n ≠ 0 by omega, ↓reduceIte, show n / 2 < n by omega]
      have : n % 2 < 2 := Nat.mod_lt _ (by omega)
      bound_ops
      link_norm
      split <;> omega

/-! ## Cells and frames -/

/-- **A site's cell**: its packed number, shifted, masked. -/
theorem siteAt_le {a : Array ℕ} (ha : Small a) {k : ℕ} (hk : k < 2 ^ 64) :
    siteAt.c0.price a k ≤ 176 := by
  have h1 := ha (k / 4)
  have h2 := Nat.shiftRight_le (a.getD (k / 4) 0) (16 * (k % 4))
  have h3 : k % 4 < 4 := Nat.mod_lt _ (by omega)
  rw [siteAt.c0.price_eq]
  bound_ops
  link_norm
  omega

theorem siteAt_lt (a : Array ℕ) (k : ℕ) : siteAt a k < 2 ^ 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-- **A frame's word at a cell below `2^16`**: `g` to the cell, the product, the read. -/
theorem fwR_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (fo : Option K) {c : ℕ}
    (hc : c < 2 ^ 16) : fwRC.price d L fo c ≤ 12062 := by
  rw [fwRC.price_eq]
  cases fo with
  | none => link_norm; omega
  | some fp =>
    have := powSq_le g 16 c hc (by omega)
    have := h.word L (fp * addressOfIndex c)
    dsimp only
    bound_ops
    link_norm
    omega

theorem mem_siteList_lt {a : Array ℕ} {n c : ℕ} (h : c ∈ siteList a n) : c < 2 ^ 16 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  exact siteAt_lt a k

@[simp] theorem length_siteList (a : Array ℕ) (n : ℕ) : (siteList a n).length = n := by
  simp [siteList]

@[simp] theorem length_fwList {κ : ℕ} (d : Dict) (L : MemoryImage κ) (fo : Option K)
    (cs : List ℕ) : (fwList d L fo cs).length = cs.length := by
  rw [fwList_eq, List.length_map]

/-- **A frame's words at cells below `2^16`**: `12363` a word. -/
theorem fwList_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) (fo : Option K) :
    ∀ cs : List ℕ, (∀ c ∈ cs, c < 2 ^ 16) → fwList.c0.price d L fo cs ≤ cs.length * 12363 + 54
  | [], _ => by rw [fwList.c0.price_eq]; link_norm; omega
  | c :: cs, hc => by
    have ih := fwList_le h L fo cs fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)
    have := fwR_le h L fo (hc c List.mem_cons_self)
    rw [fwList.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    rw [Nat.succ_mul]
    omega

/-- `List.map`, every element of the list costing at most `c` (`map_le'` on the list's elements
only). -/
theorem map_le_mem {α β : Type} (f : α → β) (pf : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pf x ≤ c + room) →
      List.map.c0.price f pf l ≤ l.length * (c + Ext.step) + (case + body)
  | [], _ => by rw [List.map.c0.price_nil]; simp
  | x :: l, h => by
    have := map_le_mem f pf l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.map.c0.price_cons, List.length_cons, Nat.succ_mul]
    link_norm
    omega

/-- A site's first `n` cells, `siteList`'s loop (`518` a cell). -/
theorem siteMap_le {a : Array ℕ} (ha : Small a) {n : ℕ} (hn : n < 2 ^ 64) :
    List.map.c0.price (siteAt a) (fun k ↦ vsPiRC.lam0.price a k + capture 1) (List.range n) ≤
      n * 518 + 54 := by
  have := map_le_mem (siteAt a) (fun k ↦ vsPiRC.lam0.price a k + capture 1) (c := 79)
    (List.range n) fun k hk ↦ by
      have := siteAt_le ha (k := k) (by have := List.mem_range.1 hk; omega)
      rw [vsPiRC.lam0.price_eq]
      link_norm
      omega
  simp only [List.length_range] at this
  link_norm
  omega

/-! Primitives on two limbs: at most `word`. -/

theorem op_add_le_128 {a b : ℕ} (h : a + b < 2 ^ 128) : op .add a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .add) (by omega) (by omega)
    (by simp only [LeanVM.Machine.Op.eval]; omega))

theorem op_mul_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : a * b < 2 ^ 128) :
    op .multiply a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .mul) ha hb
    (by simp only [LeanVM.Machine.Op.eval]; omega))

theorem op_shl_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : a <<< b < 2 ^ 128) :
    op .shiftLeft a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .shiftLeft) ha hb
    (by simp only [LeanVM.Machine.Op.eval]; omega))

theorem op_div_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .divide a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .div) ha hb
    (by simp only [LeanVM.Machine.Op.eval]; exact lt_of_le_of_lt (Nat.div_le_self a b) ha))

/-- A remainder of two limbs: its quotient, product, difference. -/
theorem op_mod_le_128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .modulo a b ≤ 30 := by
  have hq : a / b < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hm : b * (a / b) < 2 ^ 128 := lt_of_le_of_lt (Nat.mul_div_le a b) ha
  have h1 := Price.opPrice_le_four (o := .div) ha hb (by simpa [LeanVM.Machine.Op.eval] using hq)
  have h2 := Price.opPrice_le_four (o := .mul) hb hq (by simpa [LeanVM.Machine.Op.eval] using hm)
  have h3 := Price.opPrice_le_four (o := .sub) ha hm
    (by simp only [LeanVM.Machine.Op.eval]; omega)
  simp only [op, opBody, fetch, put, A]
  omega

/-! ## `main`'s words, the memory's -/

/-- **`main`'s word `k`**: its cell, the frame's word. -/
theorem mw_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : Small T.main)
    (L : MemoryImage κ) {k : ℕ} (hk : k < 2 ^ 64) : mwC.price T d L k ≤ 12432 := by
  have := siteAt_le hT hk
  have := fwR_le h L (some 1) (siteAt_lt T.main k)
  rw [mwC.price_eq]
  link_norm
  omega

/-- **`main`'s words `ks`**: `12881` a word. -/
theorem mwList_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : Small T.main)
    (L : MemoryImage κ) (ks : List ℕ) (hks : ∀ k ∈ ks, k < 2 ^ 64) :
    mwList.c0.price T d L ks ≤ ks.length * 12881 + 334 := by
  have h1 := map_le_mem (siteAt T.main) (fun k ↦ vsPiRC.lam0.price T.main k + capture 1)
    (c := 79) ks fun k hk ↦ by
      have := siteAt_le hT (hks k hk)
      rw [vsPiRC.lam0.price_eq]
      link_norm
      omega
  have h2 := fwList_le h L (some 1) (ks.map (siteAt T.main)) fun c hc ↦ by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
    exact siteAt_lt _ k
  rw [mwList.c0.price_eq]
  simp only [List.length_map] at h2
  link_norm
  omega

/-- **The `n` words from an address**: `1631` a word. -/
theorem wordsFromR_le (h : Reads d κ dl₀ pdl₀ Dl) (L : MemoryImage κ) :
    ∀ (n : ℕ) (a : K), n < 2 ^ 64 → wordsFromR.c0.price d L a n ≤ n * 1631 + 76
  | 0, a, _ => by
    rw [wordsFromR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, a, hn => by
    have ih := wordsFromR_le h L n (a * g) (by omega)
    have := h.word L a
    rw [wordsFromR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **`B1.Main.gLog` off the dictionary**: the logarithm's read, `214` more. -/
theorem gLogR_le (h : Reads d κ dl₀ pdl₀ Dl) (x : E) : gLogRC.price d dl₀ pdl₀ x ≤ 520 + Dl := by
  have := h.dl (x.limb 0)
  rw [gLogRC.price_eq]
  cases dlR d dl₀ (x.limb 0) with
  | none => dsimp only; link_norm; omega
  | some v =>
    have := op_lt_le_word (a := v) (b := 2 ^ 34) (by norm_num)
    dsimp only
    generalize op .lessThan v (2 ^ 34) = y at *
    bound_ops
    link_norm
    split <;> omega

/-! ## Library -/

/-- **A cell's number** (`B1.Sig.cellNat`): its two limbs, `2^64` and its product, the sum. -/
theorem cellNat_le (x : E) : LeanVM.Guest.B1.Sig.cellNat.c0.price x ≤ 127 := by
  have h0 := LeanVM.Guest.Value.kToNat_lt (x.limb 0)
  have h1 := LeanVM.Guest.Value.kToNat_lt (x.limb 1)
  have := op_shl_le_128 (a := 1) (b := 64) (by norm_num) (by norm_num) (by norm_num)
  have := op_mul_le_128 (a := 2 ^ 64) (b := kToNat (x.limb 1)) (by norm_num) (by omega)
    (by omega)
  have := op_add_le_128 (a := kToNat (x.limb 0)) (b := 2 ^ 64 * kToNat (x.limb 1)) (by omega)
  rw [LeanVM.Guest.B1.Sig.cellNat.c0.price_eq]
  link_norm
  omega

/-- `as[i]?`: `208` an index passed. -/
theorem getInternal_le {α : Type} : ∀ (as : List α) (i : ℕ), i < 2 ^ 64 →
    List.get?Internal.c0.price as i ≤ i * 208 + 154
  | [], i, _ => by rw [List.get?Internal.c0.price_eq]; link_norm; omega
  | a :: as, 0, _ => by
    rw [List.get?Internal.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | a :: as, i + 1, hi => by
    have ih := getInternal_le as i (by omega)
    rw [List.get?Internal.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- `as.getD i x`: `as[i]?`, the default. -/
theorem getD_le {α : Type} (as : List α) {i : ℕ} (hi : i < 2 ^ 64) (x : α) :
    List.getD.c0.price as i x ≤ i * 208 + 265 := by
  have := getInternal_le as i hi
  rw [List.getD.c0.price_eq]
  cases as[i]? <;> (dsimp only; link_norm; omega)

/-- A digest of two cells (`B1.Main.digestOfCells`). -/
theorem digestOfCells_le (a b : E) : LeanVM.Guest.B1.Main.digestOfCells.c0.price a b ≤ 379 := by
  rw [LeanVM.Guest.B1.Main.digestOfCells.c0.price_eq]
  link_norm
  omega

/-- `xs ++ ys`: `160` an element of `xs`. -/
theorem append_le {α : Type} : ∀ (xs ys : List α),
    List.append.c0.price xs ys ≤ xs.length * 160 + 54
  | [], ys => by rw [List.append.c0.price_eq]; link_norm; omega
  | x :: xs, ys => by
    have := append_le xs ys
    rw [List.append.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **A frame's lookup on a key of `w ≤ 94` words**: `8w² + 1380w + 2057`. -/
theorem fr_le (h : Reads d κ dl₀ pdl₀ Dl) (j : ℕ) (args rets : List E) {w : ℕ}
    (hw : args.length + rets.length = w) (h94 : w ≤ 94) :
    frRC.price d j args rets ≤ 8 * (w * w) + 1380 * w + 2057 := by
  have := h.fr j args rets (by omega)
  rw [hw] at this
  exact this

end

end LeanVM.Ram.Price.Dec
