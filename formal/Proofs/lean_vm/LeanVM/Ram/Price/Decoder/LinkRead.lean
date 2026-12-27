module

import LeanVM.Ram.Price.Decoder.LinkKit
public import LeanVM.Ram.Price.Decoder.LinkLanes
public import LeanVM.Ram.Price.Decoder.Key
import LeanVM.Ram.Price.Extractor.LinkTransforms
public import LeanVM.Ram.Price.Decoder.CellTabs
public import LeanVM.Ram.Decoder.CompiledEntry
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main

/-!
# The decoder compiled: the readers' reads

The readers of the fast decoder (`Guest/DecodeR/*.lean`, compiled in `Ram/Decoder/Compiled*.lean`)
reach the dictionary through two functions the core prices: a memory word (`wordRC`) and the
table's logarithm (`dlRC`). Their bounds, and the entry map's values at most `2^64`, are the
hypotheses (`ReadOK`, at the core's numbers `Reads`). On them, every read is bounded:

* a frame's word at a cell below `2^14` (`fwR_le`): `g^c` off the tables, the word, at most
  `cW + 1000`; at a shifted place code (`fwR_le_code`) `cW + 5400`; lists of them (`fwList_le`,
  `fwList_le_code`), `main`'s (`mw_le`, `mwList_le`);
* `n` words from an address (`wordsFromR_le`): `cW + 600` a word;
* the logarithms (`gLogR_le`, `cursorLenR_le`);
* the IV (`decIvR_le`), a frame's lookup on a key of `w` words (`frR_le`, `fr_le`);
* a power in `E` by squaring (`powSqE_le`): `4900` a bit.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-- **What the readers take from the core**: a memory word within `cW`, a table logarithm within
`cL`, the entry map's values at most `2^64` (a frame plus one), the lane table's below `2^64`. -/
structure ReadOK {κ : ℕ} (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (pdl₀ : K → ℕ)
    (cW cL : ℕ) : Prop where
  word : ∀ a, wordRC.price d L a ≤ cW
  dl : ∀ x, dlRC.price d dl₀ pdl₀ x ≤ cL
  ent : ∀ k, d.get (Guest.DecodeR.callAddr k) ≤ 2 ^ 64
  lanes : LanesSmall d

/-- **The reads at the core's numbers**, at every memory: a word `1086`, a logarithm `306` and
the fallback's `Dl`. -/
abbrev Reads (d : Dict) (κ : ℕ) (dl₀ : K → Option ℕ) (pdl₀ : K → ℕ) (Dl : ℕ) : Prop :=
  ∀ L : MemoryImage κ, ReadOK d L dl₀ pdl₀ 1086 (306 + Dl)

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- **A frame's word at a place code** (`CodeOk`): the frame's case, the code's tests, `g^c` of
its cell off the tables, the product, the word, and for a shifted code `g^e` of its shift and a
product. -/
theorem fwR_le_code (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {c : ℕ} (hc : CodeOk c) :
    fwRC.price d L fo c ≤ cW + 5400 := by
  obtain ⟨hc1, hc2⟩ := hc
  have hc64 : c < 2 ^ 34 := by omega
  rw [fwRC.price_eq]
  cases fo with
  | none => simp only; link_norm; link_omega
  | some fp =>
    simp only
    bound_ops
    split_ifs with h0 h20
    · link_norm
      link_omega
    · have h1 := cellPow_le_small (c := c) (by omega)
      have h2 := h.word (fp * addressOfIndex c)
      link_norm
      link_omega
    · have h1 := cellPow_le_small (c := c % 2 ^ 20) hc1
      have h1' := cellPow_le_small (c := c / 2 ^ 20 - 1) (by omega)
      have h2 := h.word (fp * addressOfIndex (c % 2 ^ 20))
      link_norm
      link_omega

/-- **A frame's word at a cell below `2^14`**: the frame's case, the code's tests, `g^c` off the
tables, the product, the word. -/
theorem fwR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {c : ℕ} (hc : c < 2 ^ 14) :
    fwRC.price d L fo c ≤ cW + 1000 := by
  rw [fwRC.price_eq]
  cases fo with
  | none => simp only; link_norm; link_omega
  | some fp =>
    simp only
    bound_ops
    split_ifs with h0 h20
    · link_norm
      link_omega
    · have h1 := cellPow_le_small (c := c) hc
      have h2 := h.word (fp * addressOfIndex c)
      link_norm
      link_omega
    · omega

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

@[simp] theorem length_fwList {κ : ℕ} (d : Dict) (L : MemoryImage κ) (fo : Option K)
    (cs : List ℕ) : (fwList d L fo cs).length = cs.length := by
  rw [fwList_eq, List.length_map]

/-- **A frame's words at cells below `2^14`**: `cW + 1400` a word. -/
theorem fwList_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) :
    ∀ cs : List ℕ, (∀ c ∈ cs, c < 2 ^ 14) →
      Auto.LeanVM.Guest.DecodeR.fwList.c0.price d L fo cs ≤ cs.length * (cW + 1400) + 60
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

/-- **A frame's words at place codes** (`CodeOk`): `cW + 5800` a word. -/
theorem fwList_le_code (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) :
    ∀ cs : List ℕ, (∀ c ∈ cs, CodeOk c) →
      Auto.LeanVM.Guest.DecodeR.fwList.c0.price d L fo cs ≤ cs.length * (cW + 5800) + 60
  | [], _ => by
    rw [Auto.LeanVM.Guest.DecodeR.fwList.c0.price_eq]
    simp only
    link_norm
    link_omega
  | c :: cs, hc => by
    have ih := fwList_le_code h fo cs fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)
    have h1 := fwR_le_code h fo (hc c List.mem_cons_self)
    rw [Auto.LeanVM.Guest.DecodeR.fwList.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **`B1.Main.gLog` off the table**: the logarithm and a comparison. -/
theorem gLogR_le_of {x : E} {c : ℕ} (hx : dlRC.price d dl₀ pdl₀ (x.limb 0) ≤ c) :
    gLogRC.price d dl₀ pdl₀ x ≤ c + 250 := by
  rw [gLogRC.price_eq]
  cases dlR d dl₀ (x.limb 0) with
  | none => simp only; link_norm; link_omega
  | some n =>
    have h2 := op_lt_le_word (a := n) (b := 2 ^ 34) (by decide)
    have h3 : op .shiftLeft 1 34 ≤ word := op_shl_one_le_word (by omega)
    simp only
    split <;> link_norm <;> link_omega

theorem gLogR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (x : E) :
    gLogRC.price d dl₀ pdl₀ x ≤ cL + 250 :=
  gLogR_le_of (h.dl (x.limb 0))

/-- **Each word's `gLogR`**, each logarithm within `c`: `c + 520` a word. -/
theorem gLogList_le_of {c : ℕ} :
    ∀ xs : List E, (∀ x ∈ xs, dlRC.price d dl₀ pdl₀ (x.limb 0) ≤ c) →
      Auto.LeanVM.Guest.DecodeR.gLogList.c0.price d dl₀ pdl₀ xs ≤ xs.length * (c + 520) + 60
  | [], _ => by
    rw [Auto.LeanVM.Guest.DecodeR.gLogList.c0.price_eq]
    simp only
    link_norm
    link_omega
  | x :: xs, hx => by
    have ih := gLogList_le_of xs fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)
    have h1 := gLogR_le_of (hx x List.mem_cons_self)
    rw [Auto.LeanVM.Guest.DecodeR.gLogList.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    rw [Nat.succ_mul]
    link_norm
    link_omega

/-- **The cursor's length**: a limb's inverse, the logarithm, its check. -/
theorem cursorLenR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (p q : E) :
    cursorLenRC.price d dl₀ pdl₀ p q ≤ cL + 54000 := by
  have h1 := h.dl (Guest.Fast.limbQuot p q)
  have h2 : Auto.LeanVM.Guest.Fast.limbQuot.c0.price p q ≤ 48000 := by
    rw [Auto.LeanVM.Guest.Fast.limbQuot.c0.price_eq]
    have := invItohTsujii_le (p.limb 0)
    have := invItohTsujii_le (p.limb 1)
    have := invItohTsujii_le (p.limb 2)
    split <;> (try split) <;> link_norm <;> link_omega
  have h3 : ∀ n, cursorLenRC.lam0.price p q (Guest.Fast.limbQuot p q) n ≤ 2600 := fun n ↦ by
    rw [cursorLenRC.lam0.price_eq]
    have := op_lt_le_word_left (a := 2 ^ 32) (b := n) (by decide)
    have := op_shl_one_le_word (k := 32) (by omega)
    split_ifs <;> link_norm <;> link_omega
  rw [cursorLenRC.price_eq]
  generalize hf : Option.filter _ (dlR d dl₀ (Guest.Fast.limbQuot p q)) = fo
  have h4 : Auto.Option.filter.c0.price (fun n ↦ decide (n ≤ 2 ^ 32 ∧
      q = E.ofLimbs (p.limb 0 * Guest.Fast.limbQuot p q) (p.limb 1 * Guest.Fast.limbQuot p q)
        (p.limb 2 * Guest.Fast.limbQuot p q)))
      (fun n ↦ cursorLenRC.lam0.price p q (Guest.Fast.limbQuot p q) n + capture 3)
      (dlR d dl₀ (Guest.Fast.limbQuot p q)) ≤ 3000 := by
    rw [Auto.Option.filter.c0.price_eq]
    cases dlR d dl₀ (Guest.Fast.limbQuot p q) with
    | none => simp only; link_norm; link_omega
    | some n =>
      have := h3 n
      simp only
      split_ifs <;> link_norm <;> link_omega
  cases fo <;> simp only <;> link_norm <;> link_omega

/-- **`main`'s word `k`**: its cell, the word. -/
theorem mw_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.main) {k : ℕ}
    (hk : k < 2 ^ 64) : mwC.price T d L k ≤ cW + 1400 := by
  have h1 := siteAt_le hT hk
  have h2 := fwR_le h (some 1) (siteAt_lt14 hT k)
  rw [mwC.price_eq]
  link_norm
  link_omega

/-- A site's first `n` cells, `siteList`'s loop (`518` a cell). -/
theorem siteMap_le {a : Array ℕ} (ha : Small a) {n : ℕ} (hn : n < 2 ^ 64) :
    List.map.c0.price (siteAt a) (fun k ↦ vsPiRC.lam0.price a k + capture 1) (List.range n) ≤
      n * 518 + 54 := by
  have := Sharp.map_le (siteAt a) (fun k ↦ vsPiRC.lam0.price a k + capture 1) (c := 79)
    (List.range n) fun k hk ↦ by
      have := siteAt_le ha (k := k) (by have := List.mem_range.1 hk; omega)
      rw [vsPiRC.lam0.price_eq]
      link_norm
      omega
  simp only [List.length_range] at this
  link_norm
  omega

/-- **`main`'s words `ks`**: `cW + 2000` a word. -/
theorem mwList_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.main)
    (ks : List ℕ) (hks : ∀ k ∈ ks, k < 2 ^ 64) :
    mwList.c0.price T d L ks ≤ ks.length * (cW + 2000) + 400 := by
  have h1 := Sharp.map_le (siteAt T.main) (fun k ↦ vsPiRC.lam0.price T.main k + capture 1)
    (c := 79) ks fun k hk ↦ by
      have := siteAt_le hT (hks k hk)
      rw [vsPiRC.lam0.price_eq]
      link_norm
      omega
  have h2 := fwList_le h (some 1) (ks.map (siteAt T.main)) fun c hc ↦ by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
    exact siteAt_lt14 hT k
  rw [mwList.c0.price_eq]
  simp only [List.length_map, Nat.mul_add] at h2 ⊢
  link_norm
  link_omega

/-- **The IV**: two of `main`'s words. -/
theorem decIvR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.main) :
    decIvRC.price T d L ≤ 2 * cW + 4000 := by
  have h1 := mw_le h hT (k := val% «main» "fiat_shamir_iv[0]") (by omega)
  have h2 := mw_le h hT (k := val% «main» "fiat_shamir_iv[1]") (by omega)
  have h3 := digestOfCells_le (mw T d L (val% «main» "fiat_shamir_iv[0]"))
    (mw T d L (val% «main» "fiat_shamir_iv[1]"))
  rw [decIvRC.price_eq]
  link_norm
  link_omega

/-! ## Primitives on numbers below `2^192` -/

theorem limbs_le_three' {x : ℕ} (h : x < 2 ^ 192) : limbs x ≤ 3 :=
  (LeanVM.Ram.Lang.limbs_le_iff (L := 3) (by omega)).2 h

/-! ## Logarithms off the lane table, cells -/

/-- **A logarithm off the lane table** (`logGTR`), below `b < 2^64`: one lookup. -/
theorem logGTR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (x : E) {b : ℕ} (hb : b < 2 ^ 64) :
    Auto.LeanVM.Guest.DecodeR.logGTR.c0.price d x b ≤ 500 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) (x.limb 0)
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 (x.limb 0))).1
  have hv := h.lanes (x.limb 0)
  rw [Auto.LeanVM.Guest.DecodeR.logGTR.c0.price_eq]
  generalize d.get (tagKey tagLanes (Guest.Located.laneCode (x.limb 0))) = v at *
  generalize LeanVM.Ram.tagKey.c0.price tagLanes (Guest.Located.laneCode (x.limb 0)) = u at *
  by_cases hx : IsInK x
  · have e1 : x.limb 1 = 0 := hx.1
    simp only [hx, e1, ↓reduceIte]
    cases v with
    | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
    | succ k => simp only []; bound_ops; dl_omega
  · simp only [hx, ↓reduceIte]
    split_ifs <;> dl_omega

/-- The deferred claim off its cells. -/
theorem deferOfCells_le (cs : List E) :
    Auto.LeanVM.Guest.B1.Main.deferOfCells.c0.price cs ≤ 22000 := by
  have h1 := Ext.take_le Guest.B1.Main.bytecodeVars cs (by decide)
  have h2 := Ext.getD_le cs (i := Guest.B1.Main.bytecodeVars) (by decide) 0
  rw [Auto.LeanVM.Guest.B1.Main.deferOfCells.c0.price_eq]
  simp only [nth, Guest.B1.Main.bytecodeVars] at h1 h2 ⊢
  link_norm
  link_omega

/-! ## A frame's lookup -/

theorem isFunctionIndex_le (j : ℕ) : Auto.LeanVM.Guest.Fast.isFunctionIndex.c0.price j ≤ 200 := by
  have h1 := op_lt_le_word (a := j) (b := 1) (by decide)
  have h2 : ∀ a : ℕ, a < 2 ^ 64 → op .lessThan a j ≤ word := fun a ha ↦
    op_lt_le_word_left (a := a) (b := j) ha
  rw [Auto.LeanVM.Guest.Fast.isFunctionIndex.c0.price_eq]
  bound_by [h2]
  split <;> link_norm <;> link_omega

/-- The compiled codes' digits are the model's. -/
theorem codeDigits_eq : ∀ ps : List (ℕ × ℕ × ℕ),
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

/-- **A call's key's digits**: `1800` a word. -/
theorem keyDigits_le (k : Guest.Located.CallKey) :
    Auto.LeanVM.Guest.DecodeR.keyDigits.c0.price k ≤
      1800 * (k.2.1.length + k.2.2.length) + 800 := by
  have h1 := codeDigits_eq k.2.1
  have h2 := codeDigits_eq k.2.2
  have h3 := append_le (keySep :: codeDigits k.2.2) (codeDigits k.2.1)
  rw [codeDigits.priceModel_eq] at h1 h2
  rw [length_codeDigits] at h3
  rw [Auto.LeanVM.Guest.DecodeR.keyDigits.c0.price_eq]
  link_norm
  link_omega

/-- **A call's key**: both lists' codes, three lanes a word. -/
theorem callKey_le (j : ℕ) (args rets : List E) :
    Auto.LeanVM.Guest.Located.callKey.c0.price j args rets ≤
      700 * (args.length + rets.length) + 1000 := by
  have hc : ∀ x, Auto.LeanVM.Guest.Located.callKey.c0.lam0.price x + capture 0 ≤
      250 + capture cap := fun x ↦ by
    rw [Auto.LeanVM.Guest.Located.callKey.c0.lam0.price_eq,
      Auto.LeanVM.Guest.Located.wordCode.c0.price_eq]
    link_norm
    link_omega
  have h1 := map_le Guest.Located.wordCode _ args fun x _ ↦ hc x
  have h2 := map_le Guest.Located.wordCode _ rets fun x _ ↦ hc x
  rw [Auto.LeanVM.Guest.Located.callKey.c0.price_eq]
  link_norm
  link_omega

/-- **The frame of a call of `w ≤ 84` words**: the callee's index, the key, its digits packed,
the map's read. -/
theorem frR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (j : ℕ) {args rets : List E}
    (hw : args.length + rets.length ≤ 84) :
    frRC.price d j args rets ≤ 20 * ((args.length + rets.length) * (args.length + rets.length)) +
      4000 * (args.length + rets.length) + 5000 := by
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
  have e : (3 * w + 2) * (3 * w + 2) = 9 * (w * w) + 12 * w + 4 := by ring
  simp only [Price.dictGet, Price.dictCell] at *
  cases v with
  | zero => simp only [Nat.rec_zero]; link_norm; link_omega
  | succ k =>
    have := op_le_wide (o := .bitwiseAnd) (a := k) (b := 18446744073709551615) (by omega)
      (by decide) (by decide) (by decide) (by decide)
    simp only []
    link_norm
    link_omega

/-- **A frame's lookup on a key of `w ≤ 84` words**: `20w² + 4000w + 5000`. -/
theorem fr_le (h : ReadOK d L dl₀ pdl₀ cW cL) (j : ℕ) (args rets : List E) {w : ℕ}
    (hw : args.length + rets.length = w) (h84 : w ≤ 84) :
    frRC.price d j args rets ≤ 20 * (w * w) + 4000 * w + 5000 := by
  have := frR_le h j (args := args) (rets := rets) (by omega)
  rwa [hw] at this

/-! ## Powers in `E` -/

/-- `x ^ n` in `E` by squaring, `n < 2^k`: at most `k` rounds. -/
theorem powSqE_le (a : E) : ∀ (k n : ℕ), n < 2 ^ k → k ≤ 64 →
    LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c2.price a n ≤ k * 4900 + 130
  | 0, n, hn, _ => by
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c2.price_eq]
    simp only [↓reduceIte]
    bound_ops
    link_norm
    omega
  | k + 1, n, hn, hk => by
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    rw [LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.powSq.c2.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [↓reduceIte]
      bound_ops
      link_norm
      omega
    · have ih := powSqE_le (a * a) k (n / 2) (by rw [pow_succ] at hn; omega) (by omega)
      simp only [show n ≠ 0 by omega, ↓reduceIte, show n / 2 < n by omega]
      have : n % 2 < 2 := Nat.mod_lt _ (by omega)
      bound_ops
      link_norm
      split <;> omega

end

end LeanVM.Ram.Price.Dec
