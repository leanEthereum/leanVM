module

public import LeanVM.Ram.Price.Decoder.LinkWhirKit
public import LeanVM.Ram.Price.Decoder.Key

/-!
# The decoder's readers within their bounds: the reads

`Guest/DecodeR/Read.lean`'s reads and `main`'s words, compiled (`Ram/Decoder/CompiledRead.lean`),
under `ReadOK` (a memory word within `cW`, a logarithm within `cL`):

* a frame's word at a cell below `2^16` (`fwR_le`): the cell's address `g^c` by squaring, the
  word, at most `cW + 12000`; a list of them (`fwList_le`);
* `n` words from an address (`wordsFromR_le`): `cW + 600` a word;
* the logarithms (`gLogR_le`, `gLogList_le`, `cursorLenR_le`);
* `main`'s word (`mw_le`), the seed (`decSeedR_le`).
-/

namespace LeanVM.Ram.Price.Whir

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- **A frame's word at a cell below `2^16`**: the frame's case, `g^c`, the product, the word. -/
theorem fwR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {c : ℕ} (hc : c < 2 ^ 16) :
    fwRC.price d L fo c ≤ cW + 12000 := by
  rw [fwRC.price_eq]
  cases fo with
  | none => simp only; link_norm; link_omega
  | some fp =>
    have h1 := powSq_le g (k := 16) hc (by omega)
    have h2 := h.word (fp * addressOfIndex c)
    simp only
    bound_ops
    link_norm
    link_omega

theorem length_wordsFromR {κ : ℕ} (d : Dict) (L : MemoryImage κ) :
    ∀ (a : K) (n : ℕ), (wordsFromR d L a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by rw [wordsFromR, List.length_cons, length_wordsFromR d L _ n]

/-- **`n` words from `a`**: `cW + 600` a word. -/
theorem wordsFromR_le (h : ReadOK d L dl₀ pdl₀ cW cL) :
    ∀ (n : ℕ) (a : K), n < 2 ^ 64 →
      Auto.LeanVM.Guest.DecodeR.wordsFromR.c0.price d L a n ≤ n * (cW + 600) + 100
  | 0, a, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.wordsFromR.c0.price_eq]
    bound_ops
    simp only [Nat.rec_zero]
    link_norm
    link_omega
  | n + 1, a, hn => by
    have ih := wordsFromR_le h n (a * g) (by omega)
    have hw := h.word a
    rw [Auto.LeanVM.Guest.DecodeR.wordsFromR.c0.price_eq]
    simp only [show n < n + 1 by omega, ↓reduceIte]
    bound_ops
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **A frame's words at cells below `2^16`**: `cW + 12400` a word. -/
theorem fwList_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) :
    ∀ cs : List ℕ, (∀ c ∈ cs, c < 2 ^ 16) →
      Auto.LeanVM.Guest.DecodeR.fwList.c0.price d L fo cs ≤ cs.length * (cW + 12400) + 60
  | [], _ => by
    rw [Auto.LeanVM.Guest.DecodeR.fwList.c0.price_eq]
    simp only
    link_norm
    link_omega
  | c :: cs, hc => by
    have ih := fwList_le h fo cs fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)
    have h1 := fwR_le h fo (hc c List.mem_cons_self)
    rw [Auto.LeanVM.Guest.DecodeR.fwList.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **`B1.Main.gLog` off the table**: the logarithm and a comparison. -/
theorem gLogR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (x : E) :
    gLogRC.price d dl₀ pdl₀ x ≤ cL + 250 := by
  have h1 := h.dl (x.limb 0)
  rw [gLogRC.price_eq]
  cases dlR d dl₀ (x.limb 0) with
  | none => simp only; link_norm; link_omega
  | some n =>
    have h2 := op_lt_le_word (a := n) (b := 2 ^ 34) (by decide)
    have h3 : op .shiftLeft 1 34 ≤ word := op_shl_one_le_word (by omega)
    simp only
    split <;> link_norm <;> link_omega

/-- **Each word's `gLogR`**: `cL + 520` a word. -/
theorem gLogList_le (h : ReadOK d L dl₀ pdl₀ cW cL) :
    ∀ xs : List E, Auto.LeanVM.Guest.DecodeR.gLogList.c0.price d dl₀ pdl₀ xs ≤
      xs.length * (cL + 520) + 60
  | [] => by
    rw [Auto.LeanVM.Guest.DecodeR.gLogList.c0.price_eq]
    simp only
    link_norm
    link_omega
  | x :: xs => by
    have ih := gLogList_le h xs
    have h1 := gLogR_le h x
    rw [Auto.LeanVM.Guest.DecodeR.gLogList.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **The cursor's length**: a limb's inverse, the logarithm, its check. -/
theorem cursorLenR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (p q : E) :
    cursorLenRC.price d dl₀ pdl₀ p q ≤ cL + 52000 := by
  have h1 := h.dl (Guest.Fast.limbQuot p q)
  have h2 : Auto.LeanVM.Guest.Fast.limbQuot.c0.price p q ≤ 48000 := by
    rw [Auto.LeanVM.Guest.Fast.limbQuot.c0.price_eq]
    have := invItohTsujii_le (p.limb 0)
    have := invItohTsujii_le (p.limb 1)
    split <;> link_norm <;> link_omega
  have h3 : ∀ n, cursorLenRC.lam0.price p q (Guest.Fast.limbQuot p q) n ≤ 1400 := fun n ↦ by
    rw [cursorLenRC.lam0.price_eq]
    have := op_lt_le_word_left (a := 2 ^ 32) (b := n) (by decide)
    have := op_shl_one_le_word (k := 32) (by omega)
    split
    · split <;> link_norm <;> link_omega
    · link_norm; link_omega
  rw [cursorLenRC.price_eq]
  generalize hf : Option.filter _ (dlR d dl₀ (Guest.Fast.limbQuot p q)) = fo
  have h4 : Auto.Option.filter.c0.price (fun n ↦ decide (n ≤ 2 ^ 32 ∧
      q = E.ofLimbs (p.limb 0 * Guest.Fast.limbQuot p q) (p.limb 1 * Guest.Fast.limbQuot p q)))
      (fun n ↦ cursorLenRC.lam0.price p q (Guest.Fast.limbQuot p q) n + capture 3)
      (dlR d dl₀ (Guest.Fast.limbQuot p q)) ≤ 1800 := by
    rw [Auto.Option.filter.c0.price_eq]
    cases dlR d dl₀ (Guest.Fast.limbQuot p q) with
    | none => simp only; link_norm; link_omega
    | some n =>
      have := h3 n
      simp only
      split <;> link_norm <;> link_omega
  cases fo <;> simp only <;> link_norm <;> link_omega

/-- **`main`'s word `k`**: its cell, the word. -/
theorem mw_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.main) {k : ℕ}
    (hk : k < 2 ^ 64) : mwC.price T d L k ≤ cW + 12400 := by
  have h1 := siteAt_le hT hk
  have h2 := fwR_le h (some 1) (siteAt_lt T.main k)
  rw [mwC.price_eq]
  link_norm
  link_omega

/-- A digest of two words. -/
theorem digestOfCells_le (a b : E) :
    Auto.LeanVM.Guest.B1.Main.digestOfCells.c0.price a b ≤ 400 := by
  rw [Auto.LeanVM.Guest.B1.Main.digestOfCells.c0.price_eq]
  link_norm
  link_omega

/-- **The seed**: two of `main`'s words. -/
theorem decSeedR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.main) :
    decSeedRC.price T d L ≤ 2 * cW + 26000 := by
  have h1 := mw_le h hT (k := 26) (by omega)
  have h2 := mw_le h hT (k := 27) (by omega)
  have h3 := digestOfCells_le (mw T d L 26) (mw T d L 27)
  rw [decSeedRC.price_eq]
  link_norm
  link_omega

/-! ## A frame's lookup -/

theorem isFunctionIndex_le (j : ℕ) : Auto.LeanVM.Guest.Fast.isFunctionIndex.c0.price j ≤ 200 := by
  have := op_lt_le_word (a := j) (b := 1) (by decide)
  have := op_lt_le_word_left (a := 983) (b := j) (by decide)
  rw [Auto.LeanVM.Guest.Fast.isFunctionIndex.c0.price_eq]
  split <;> link_norm <;> link_omega

/-- The compiled codes' digits are the model's. -/
theorem codeDigits_eq : ∀ ps : List (ℕ × ℕ),
    Auto.LeanVM.Guest.DecodeR.codeDigits.c0.price ps = codeDigits.priceModel ps
  | [] => by
    rw [Auto.LeanVM.Guest.DecodeR.codeDigits.c0.price_eq, codeDigits.priceModel]
    simp only [Glue.listE, Nat.zero_add]
  | p :: ps => by
    rw [Auto.LeanVM.Guest.DecodeR.codeDigits.c0.price_eq, codeDigits.priceModel,
      ← codeDigits_eq ps]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    omega

/-- The compiled packing is the model's. -/
theorem packF_eq : ∀ (acc : ℕ) (xs : List ℕ),
    Auto.LeanVM.Guest.DecodeR.packF.c0.price keyBase acc xs = packF.priceModel acc xs
  | _, [] => by
    rw [Auto.LeanVM.Guest.DecodeR.packF.c0.price_eq, packF.priceModel]
    simp only [Glue.listE, Nat.zero_add]
  | acc, x :: xs => by
    rw [Auto.LeanVM.Guest.DecodeR.packF.c0.price_eq, packF.priceModel,
      ← packF_eq (acc * keyBase + x) xs]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    omega

/-- **A call's key's digits**: `1100` a word. -/
theorem keyDigits_le (k : Guest.Located.CallKey) :
    Auto.LeanVM.Guest.DecodeR.keyDigits.c0.price k ≤
      1400 * (k.2.1.length + k.2.2.length) + 800 := by
  have h1 := codeDigits_eq k.2.1
  have h2 := codeDigits_eq k.2.2
  have h3 := append_le (keySep :: codeDigits k.2.2) (codeDigits k.2.1)
  rw [codeDigits.priceModel_eq] at h1 h2
  rw [length_codeDigits] at h3
  rw [Auto.LeanVM.Guest.DecodeR.keyDigits.c0.price_eq]
  link_norm
  link_omega

/-- **A call's key**: both lists' codes. -/
theorem callKey_le (j : ℕ) (args rets : List E) :
    Auto.LeanVM.Guest.Located.callKey.c0.price j args rets ≤
      600 * (args.length + rets.length) + 1000 := by
  have hc : ∀ x, Auto.LeanVM.Guest.Located.callKey.c0.lam0.price x + capture 0 ≤
      160 + capture cap := fun x ↦ by
    rw [Auto.LeanVM.Guest.Located.callKey.c0.lam0.price_eq,
      Auto.LeanVM.Guest.Located.wordCode.c0.price_eq]
    link_norm
    link_omega
  have h1 := map_le Guest.Located.wordCode _ args fun x _ ↦ hc x
  have h2 := map_le Guest.Located.wordCode _ rets fun x _ ↦ hc x
  rw [Auto.LeanVM.Guest.Located.callKey.c0.price_eq]
  link_norm
  link_omega

/-- **The frame of a call of `w ≤ 94` words**: the callee's index, the key, its digits packed,
the map's read. -/
theorem frR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (j : ℕ) {args rets : List E}
    (hw : args.length + rets.length ≤ 94) :
    frRC.price d j args rets ≤ 8 * ((args.length + rets.length) * (args.length + rets.length)) +
      3000 * (args.length + rets.length) + 4000 := by
  have hk := keyOk_callKey ((canonIndex_lt j).trans nFns_lt) args rets
  have hl : (Guest.Located.callKey (Guest.Fast.canonIndex j) args rets).2.1.length +
      (Guest.Located.callKey (Guest.Fast.canonIndex j) args rets).2.2.length =
        args.length + rets.length := by
    simp [Guest.Located.callKey]
  have h1 := isFunctionIndex_le j
  have h2 := callKey_le (Guest.Fast.canonIndex j) args rets
  have h3 := keyDigits_le (Guest.Located.callKey (Guest.Fast.canonIndex j) args rets)
  have hP := (packF.priceModel_le (keyDigits (Guest.Located.callKey (Guest.Fast.canonIndex j) args
    rets)) 1 1 (by rw [pow_one]; exact keyBase_pos) (keyDigits_lt hk)
    (by rw [length_keyDigits]; omega)).1
  have hP' := packF_eq 1 (keyDigits (Guest.Located.callKey (Guest.Fast.canonIndex j) args rets))
  have hlt := callAddr_lt hk (by rw [hl]; exact hw)
  rw [hl] at hlt
  have h256 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 255) (mul256_lt hlt)
  have hT := tagKey.priceModel_le (t := tagEntries) (by decide) (by omega) h256
  have hT' : Auto.LeanVM.Ram.tagKey.c0.price tagEntries (packF keyBase 1 (keyDigits
      (Guest.Located.callKey (Guest.Fast.canonIndex j) args rets))) = tagKey.priceModel tagEntries
      (packF keyBase 1 (keyDigits (Guest.Located.callKey (Guest.Fast.canonIndex j) args
        rets))) := by
    rw [Auto.LeanVM.Ram.tagKey.c0.price_eq, tagKey.priceModel]
  have hA := limbs_callAddr_le hk (by rw [hl]; exact hw)
  have hv :
      d.get (callAddr (Guest.Located.callKey (Guest.Fast.canonIndex j) args rets)) < 2 ^ 127 :=
    by have := h.ent (Guest.Located.callKey (Guest.Fast.canonIndex j) args rets); omega
  rw [length_keyDigits, hl] at hP
  rw [hl] at h3
  rw [frRC.price_eq, hP', hT', ite_self]
  clear hP' hT'
  generalize d.get (callAddr (Guest.Located.callKey (Guest.Fast.canonIndex j) args rets)) = v at *
  have e1 := op_le_wide (o := .equal) hv (b := 0) (by decide) (by decide) (by decide) (by decide)
  have e3 := op_le_wide (o := .truncatedSubtract) hv (b := 1) (by decide) (by decide)
    (by decide) (by decide)
  generalize args.length + rets.length = w at *
  have e : (2 * w + 2) * (2 * w + 2) = 4 * (w * w) + 8 * w + 4 := by ring
  simp only [Price.dictGet, Price.dictCell] at *
  cases v with
  | zero => simp only [Nat.rec_zero]; link_norm; link_omega
  | succ k =>
    have := op_le_wide (o := .bitwiseAnd) (a := k) (b := 18446744073709551615) (by omega)
      (by decide) (by decide) (by decide) (by decide)
    simp only []
    link_norm
    link_omega

end

end LeanVM.Ram.Price.Whir
