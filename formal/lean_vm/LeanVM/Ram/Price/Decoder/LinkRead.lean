module

import LeanVM.Ram.Price.Decoder.LinkKit
public import LeanVM.Ram.Price.Decoder.LinkLanes
public import LeanVM.Ram.Price.Decoder.Key
import LeanVM.Ram.Price.Extractor.LinkTransforms
public import LeanVM.Ram.Price.Decoder.CellTabs
public import LeanVM.Ram.Decoder.CompiledEntry
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder compiled: the readers' reads

The readers of the fast decoder (`Guest/DecodeR/*.lean`, compiled in `Ram/Decoder/Compiled*.lean`)
reach the dictionary through two functions the core prices: a memory word (`wordRC`) and the
table's logarithm (`dlRC`). Their bounds, and the entry map's values at most `2^64`, are the
hypotheses (`ReadOK`, at the core's numbers `Reads`). On them, every read is bounded:

* a frame's word at a cell below `2^14` (`fwR_le`): `g^c` off the tables, the word, at most
  `cW + 1000`; a list of them (`fwList_le`), `main`'s (`mw_le`, `mwList_le`);
* `n` words from an address (`wordsFromR_le`): `cW + 600` a word;
* the logarithms (`gLogR_le`, `gLogList_le`, `cursorLenR_le`);
* the IV (`decIvR_le`), a frame's lookup on a key of `w` words (`frR_le`, `fr_le`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-- **What the readers take from the core**: a memory word within `cW`, a table logarithm within
`cL`, the entry map's values at most `2^64` (a frame plus one), the lane table's below `2^64`, the
rows index's below `2^152` (a row's `18` bytes packed). -/
structure ReadOK {κ : ℕ} (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (pdl₀ : K → ℕ)
    (cW cL : ℕ) : Prop where
  word : ∀ a, wordRC.price d L a ≤ cW
  dl : ∀ x, dlRC.price d dl₀ pdl₀ x ≤ cL
  ent : ∀ k, d.get (Guest.DecodeR.callAddr k) ≤ 2 ^ 64
  lanes : LanesSmall d
  rows : ∀ pc fp, d.get (rowKey pc fp) < 2 ^ 152

/-- **The reads at the core's numbers**, at every memory: a word `1074`, a logarithm `306` and
the fallback's `Dl`. -/
abbrev Reads (d : Dict) (κ : ℕ) (dl₀ : K → Option ℕ) (pdl₀ : K → ℕ) (Dl : ℕ) : Prop :=
  ∀ L : MemoryImage κ, ReadOK d L dl₀ pdl₀ 1074 (306 + Dl)

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- **A frame's word at a cell below `2^14`**: the frame's case, `g^c` off the tables, the
product, the word. -/
theorem fwR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {c : ℕ} (hc : c < 2 ^ 14) :
    fwRC.price d L fo c ≤ cW + 1000 := by
  rw [fwRC.price_eq]
  cases fo with
  | none => simp only; link_norm; link_omega
  | some fp =>
    have h1 := cellPow_le_small (c := c) (by omega)
    have h2 := h.word (fp * addressOfIndex c)
    simp only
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

/-- **Each word's `gLogR`**: `cL + 520` a word. -/
theorem gLogList_le (h : ReadOK d L dl₀ pdl₀ cW cL) (xs : List E) :
    Auto.LeanVM.Guest.DecodeR.gLogList.c0.price d dl₀ pdl₀ xs ≤ xs.length * (cL + 520) + 60 :=
  gLogList_le_of xs fun x _ ↦ h.dl (x.limb 0)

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
  have h1 := mw_le h hT (k := 26) (by omega)
  have h2 := mw_le h hT (k := 27) (by omega)
  have h3 := digestOfCells_le (mw T d L 26) (mw T d L 27)
  rw [decIvRC.price_eq]
  link_norm
  link_omega

/-! ## The rows index -/

theorem limbs_le_three' {x : ℕ} (h : x < 2 ^ 192) : limbs x ≤ 3 :=
  (LeanVM.Ram.Lang.limbs_le_iff (L := 3) (by omega)).2 h

/-- A primitive on a number below `2^192` and a word, whose result is at most the first: `27`. -/
theorem op_le_192 {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 64)
    (ho : o = .modulo ∨ o = .divide ∨ o = .equal ∨ o = .bitwiseAnd ∨ o = .truncatedSubtract) :
    op o a b ≤ 27 := by
  have h1 := limbs_le_three' ha
  have h2 := limbs_eq_one hb
  have h3 := limbs_le_three' (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)
  have h4 := limbs_le_three' (Nat.lt_of_le_of_lt (Nat.and_le_left (n := a) (m := b)) ha)
  have h5 := limbs_le_three' (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)
  have h6 := limbs_le_three' (Nat.lt_of_le_of_lt (Nat.mul_div_le a b) ha)
  have h7 := limbs_le_three' (Nat.lt_of_le_of_lt (Nat.sub_le a (b * (a / b))) ha)
  have h8 := limbs_le_three' (show a ^^^ b < 2 ^ 192 from Nat.xor_lt_two_pow ha (by omega))
  rcases ho with rfl | rfl | rfl | rfl | rfl <;>
    simp only [op, opBody, Op.price, Op.eval, fetch, put, A, h2, Nat.mul_one, Nat.one_mul] <;>
    omega

/-- The dictionary's read and write at a key below `2^191`: `28`, `34`. -/
theorem dict_le_191 {k : ℕ} (hk : k < 2 ^ 191) : Price.dictGet k ≤ 28 ∧ Price.dictSet k ≤ 34 := by
  have := limbs_le_three' (x := k + 1) (by omega)
  simp only [Price.dictGet, Price.dictSet, Price.dictCell, fetch, put, A]
  omega

/-- A row's key: below `2^136`. -/
theorem rowKey_lt (pc fp : K) : rowKey pc fp < 2 ^ 136 := by
  have h1 := laneCode_lt64 pc
  have h2 := laneCode_lt64 fp
  have ht : tagRows = 2 := rfl
  rw [rowKey, tagKey_eq (by decide), ht]
  omega

/-- **A row's key**: two lanes, the tag. -/
theorem rowKey_c0_le (pc fp : K) : Auto.LeanVM.Guest.DecodeR.rowKey.c0.price pc fp ≤ 250 := by
  have h1 := laneCode_lt64 pc
  have h2 := laneCode_lt64 fp
  have e1 := op_shl_le_128 (a := 1) (b := 64) (by norm_num) (by norm_num) (by norm_num)
  have e2 := op_mul_le_128 (a := 2 ^ 64) (b := Guest.Located.laneCode fp) (by norm_num) (by omega)
    (by omega)
  have e3 := op_add_le_128 (a := Guest.Located.laneCode pc) (b := 2 ^ 64 * Guest.Located.laneCode fp)
    (by omega)
  have e4 := tagKey.priceModel_le (t := tagRows) (m := 3)
    (k := Guest.Located.laneCode pc + 2 ^ 64 * Guest.Located.laneCode fp) (by decide) (by omega)
    (by omega)
  rw [Auto.LeanVM.Guest.DecodeR.rowKey.c0.price_eq, tagKey_c0_eq]
  link_norm
  omega

/-- **`n` bytes of a number below `2^152`**: `400` a byte. -/
theorem unpackBytes_c0_le : ∀ (n c : ℕ), c < 2 ^ 152 → n < 2 ^ 64 →
    Auto.LeanVM.Guest.DecodeR.unpackBytes.c0.price n c ≤ 400 * n + 100
  | 0, c, _, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.unpackBytes.c0.price_eq]
    have := op_le_192 (o := .equal) (a := 0) (b := 0) (by norm_num) (by norm_num) (by simp)
    simp only [Nat.rec_zero]
    link_norm
    omega
  | n + 1, c, hc, hn => by
    have ih := unpackBytes_c0_le n (c / 256) (Nat.lt_of_le_of_lt (Nat.div_le_self c 256) hc)
      (by omega)
    have e1 := op_le_192 (o := .equal) (a := n + 1) (b := 0) (by omega) (by norm_num) (by simp)
    have e2 := op_le_192 (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by norm_num)
      (by simp)
    have e3 := op_le_192 (o := .modulo) (a := c) (b := 256) (by omega) (by norm_num) (by simp)
    have e4 := op_le_192 (o := .bitwiseAnd) (a := c % 256) (b := 255) (by omega) (by norm_num)
      (by simp)
    have e5 := op_le_192 (o := .divide) (a := c) (b := 256) (by omega) (by norm_num) (by simp)
    rw [Auto.LeanVM.Guest.DecodeR.unpackBytes.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    link_norm
    omega

@[simp] theorem length_unpackBytes : ∀ n c, (unpackBytes n c).length = n
  | 0, _ => rfl
  | n + 1, c => by rw [unpackBytes, List.length_cons, length_unpackBytes n]

@[simp] theorem length_rowValR (d : Dict) (pc fp : K) : (rowValR d pc fp).length = 18 := by
  unfold rowValR; split <;> simp

/-- **A row's value off the index**: the key, the read, `18` bytes. -/
theorem rowValR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pc fp : K) :
    Auto.LeanVM.Guest.DecodeR.rowValR.c0.price d pc fp ≤ 9000 := by
  have hv := h.rows pc fp
  have e1 := rowKey_c0_le pc fp
  have e2 := dict_le_191 (Nat.lt_trans (rowKey_lt pc fp) (by norm_num))
  have e3 := op_le_192 (o := .equal) (a := d.get (rowKey pc fp)) (b := 0) (by omega) (by norm_num)
    (by simp)
  have e4 := unpackBytes_c0_le 18 (d.get (rowKey pc fp)) hv (by norm_num)
  have e5 := replicate_le_closed (0 : UInt8) (n := 18) (by norm_num)
  rw [Auto.LeanVM.Guest.DecodeR.rowValR.c0.price_eq]
  split <;> link_norm <;> omega

/-- Digits below `256`, packed: below `256` to their number plus one. -/
theorem packDigits_lt : ∀ l : List ℕ, (∀ x ∈ l, x < 256) → packDigits 256 l < 256 ^ (l.length + 1)
  | [], _ => by simp [packDigits]
  | x :: l, h => by
    have ih := packDigits_lt l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [packDigits, List.length_cons, pow_succ' 256 (l.length + 1)]
    omega

/-- **A row's value packed**: below `2^152`. -/
theorem packRow_lt (v : Vector UInt8 18) : packRow v < 2 ^ 152 := by
  have h := packDigits_lt (v.toList.map UInt8.toNat) fun x hx ↦ by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    exact b.toNat_lt
  simp only [List.length_map, Vector.length_toList] at h
  unfold packRow
  exact h.trans_le (by norm_num)

/-- **The rows index the decoder files**, then its tables and its replay: below `2^152`. -/
theorem rows_replay_lt (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) (L : MemoryImage κ) (Pw : Array E)
    (S : ℕ) (R : List (Registers K × Vector UInt8 18)) (r : Registers K) (pc fp : K) :
    (replayR dl₀ prog L Pw S (tablesR (fileRows Dict.empty R) κ prog) r).get (rowKey pc fp) <
      2 ^ 152 := by
  rw [get_replayR_rows, get_tablesR_rows, get_fileRows,
    show Dict.empty.get (rowKey pc fp) = 0 from fresh_empty tagRows _, ite_eq_left rfl]
  unfold firstRow
  split
  · exact packRow_lt _
  · norm_num

/-! ## Logarithms off the lane table, cells -/

/-- **A logarithm off the lane table** (`logGTR`), below `b < 2^64`: one lookup. -/
theorem logGTR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (x : E) {b : ℕ} (hb : b < 2 ^ 64) :
    Auto.LeanVM.Guest.DecodeR.logGTR.c0.price d x b ≤ 420 := by
  have h1 := tagKey_c0_le (t := tagLanes) (by decide) (x.limb 0)
  have h2 := (dict_lane_le (t := tagLanes) (by decide) (laneCode_lt64 (x.limb 0))).1
  have hv := h.lanes (x.limb 0)
  rw [Auto.LeanVM.Guest.DecodeR.logGTR.c0.price_eq]
  generalize d.get (tagKey tagLanes (Guest.Located.laneCode (x.limb 0))) = v at *
  generalize LeanVM.Ram.tagKey.c0.price tagLanes (Guest.Located.laneCode (x.limb 0)) = u at *
  split
  · cases v with
    | zero => simp only [Nat.rec_zero]; bound_ops; dl_omega
    | succ k => simp only []; bound_ops; dl_omega
  · dl_omega

/-- `logGTR` of each word of a list. -/
theorem logGTList_le (h : ReadOK d L dl₀ pdl₀ cW cL) {b : ℕ} (hb : b < 2 ^ 64) :
    ∀ l : List E, Auto.LeanVM.Guest.DecodeR.logGTList.c0.price d b l ≤ l.length * 700 + 60
  | [] => by
    rw [Auto.LeanVM.Guest.DecodeR.logGTList.c0.price_eq]
    link_norm
    omega
  | x :: l => by
    have := logGTR_le h x hb
    have := logGTList_le h hb l
    rw [Auto.LeanVM.Guest.DecodeR.logGTList.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    omega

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

/-- **A frame's lookup on a key of `w ≤ 94` words**: `8w² + 3000w + 4000`. -/
theorem fr_le (h : ReadOK d L dl₀ pdl₀ cW cL) (j : ℕ) (args rets : List E) {w : ℕ}
    (hw : args.length + rets.length = w) (h94 : w ≤ 94) :
    frRC.price d j args rets ≤ 8 * (w * w) + 3000 * w + 4000 := by
  have := frR_le h j (args := args) (rets := rets) (by omega)
  rwa [hw] at this

end

end LeanVM.Ram.Price.Dec
