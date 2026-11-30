module

public import LeanVM.Ram.Price.Extractor.LinkAsmKit
public import LeanVM.Ram.Price.Extractor.AsmWords

/-!
# Compiled prices within the models: the committed words

`wordsGoD`'s compiled price (`Ram/Extractor/CompiledWords.lean`) within the models of
`AsmWords.lean`, the preimage lookup's within its model (`preimageInM`, a hypothesis `hpre`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor
open LeanVM.Cost (PrimitiveOperation)
open LeanVM.Machine (Op limbs)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Extraction LeanVM.Extraction.AS.Direct

@[expose] public section

/-- The atoms the words read, at `A = 3`. -/
theorem words_link_atoms : closure 0 = 20 ∧ closure 1 = 32 ∧ closure 5 = 80 ∧ field = 18 ∧
    arrGet = 41 ∧ capture 0 = 0 ∧ capture 1 = 17 ∧ capture 5 = 85 ∧ fields 1 = 12 ∧
    fields 2 = 24 ∧ call 0 = 21 ∧ call 4 = 69 ∧ call 5 = 81 ∧ ctor 4 = 61 ∧ lam = 223 ∧
    apply 1 = 63 ∧ case = 29 ∧ body = 25 ∧ letIn = 12 ∧ word = 22 ∧ natCase = 85 ∧ num = 24 ∧
    opt = 53 ∧ pow2 = 22 ∧ call 1 = 33 ∧ call 2 = 45 ∧ call 3 = 57 ∧ ctor 1 = 25 ∧
    ctor 2 = 37 ∧ step = 439 ∧ stop = 249 ∧ capture cap = 136 ∧ apply 2 = 75 ∧ call 6 = 93 ∧
    call 7 = 105 ∧ closure 2 = 44 ∧ capture 2 = 34 ∧ ctor 3 = 49 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

theorem word_eq : word = 22 := rfl

theorem arrOfList_eq (n : ℕ) : arrOfList n = 25 * n + 34 := by
  unfold arrOfList A; omega

/-- `omega` with the price atoms' values, loops in closed form. -/
macro "words_omega" : tactic => `(tactic| ((try simp only [nth, loop_eq, arrOfList_eq, word_eq,
  Nat.zero_add] at *) <;> (have := words_link_atoms; omega)))

/-! ## Generic -/

/-- `1 <<< h` below `2^64`. -/
theorem op_shl1_le_word {h : ℕ} (hh : h < 64) : op .shiftLeft 1 h ≤ word := by
  have h1 : 1 <<< h < 2 ^ 64 := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) hh
  have := Price.op_le_word (o := .shiftLeft) (a := 1) (b := h) (by
    simp only [opBody, Op.price, Op.eval, limbs_eq_one h1, limbs_eq_one (by omega : h < 2 ^ 64),
      limbs_eq_one (by decide : (1 : ℕ) < 2 ^ 64)]
    omega)
  exact this

/-- A little-endian fold of bytes is below `256 ^ length`. -/
theorem foldr_bytes_lt : ∀ l : List UInt8,
    l.foldr (fun x acc ↦ x.toNat + 256 * acc) 0 < 256 ^ l.length
  | [] => by simp
  | x :: l => by
    have := foldr_bytes_lt l
    have := x.toNat_lt
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    omega

/-! ## Bytes to words -/

/-- `bytesWord`'s fold, on at most `8` bytes. -/
theorem bytesFoldr_le : ∀ l : List UInt8, l.length ≤ 8 →
    List.foldr.c0.price (fun x acc ↦ x.toNat + 256 * acc)
      (fun x acc ↦ bytesWord.c0.lam0.price x acc + capture 0) 0 l ≤ loop l.length 0
  | [], _ => by rw [List.foldr.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, hl => by
    simp only [List.length_cons] at hl
    have ih := bytesFoldr_le l (by omega)
    have hacc := foldr_bytes_lt l
    have h7 : 256 ^ l.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have hx := x.toNat_lt
    rw [List.foldr.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    rw [bytesWord.c0.lam0.price_eq]
    generalize List.foldr (fun x acc ↦ x.toNat + 256 * acc) 0 l = a at hacc ⊢
    have := op_le_word (o := .multiply) (a := 256) (b := a) (by omega) (by omega) (by decide)
    have := op_le_word (o := .add) (a := x.toNat) (b := 256 * a) (by omega) (by omega)
      (by decide)
    words_omega

/-- **`bytesWord b`**. -/
theorem bytesWord_le (b : List UInt8) : bytesWord.c0.price b ≤ bytesWordM := by
  have h8 : (b.take 8).length ≤ 8 := by simp
  have := bytesFoldr_le (b.take 8) h8
  have := take_le 8 b (by decide)
  have := foldr_bytes_lt (b.take 8)
  have h64 : 256 ^ (b.take 8).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) h8
  have := op_le_word (o := .bitwiseAnd)
    (a := List.foldr (fun x acc ↦ x.toNat + 256 * acc) 0 (b.take 8))
    (b := 18446744073709551615) (by omega) (by decide) (by decide)
  have hl := Nat.mul_le_mul_right 439 h8
  rw [bytesWord.c0.price_eq]
  unfold bytesWordM
  words_omega

/-- **`bytesLanes w b`**, `w` lanes. -/
theorem bytesLanes_le : ∀ (w : ℕ) (b : List UInt8), w < 2 ^ 64 →
    bytesLanes.c0.price w b ≤ bytesLanesM w
  | 0, b, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [bytesLanes.c0.price_eq, bytesLanesM]
    simp only [Nat.rec_zero]
    words_omega
  | w + 1, b, hw => by
    have ih := bytesLanes_le w (b.drop 8) (by omega)
    have := op_eq0_le_word hw
    have := op_le_word (o := .truncatedSubtract) hw (b := 1) (by decide)
    have := bytesWord_le b
    have := drop_le 8 b (by decide)
    rw [bytesLanes.c0.price_eq, bytesLanesM]
    simp only [Nat.lt_add_one, ↓reduceIte]
    words_omega

theorem bytesLanes_length : ∀ (w : ℕ) (b : List UInt8), (bytesLanes w b).length = w
  | 0, _ => rfl
  | w + 1, b => by rw [bytesLanes, List.length_cons, bytesLanes_length w]

/-- `bytesDigest b`: the model and the compiled entry's call and return. -/
theorem bytesDigest_le (b : List UInt8) : bytesDigest.c0.price b ≤ bytesDigestM + 56 := by
  have hl := bytesLanes_le 4 b (by decide)
  have h := ofFnFrom_zero_le (n := 4) (fun i ↦ (bytesLanes 4 b).getD (↑i) 0)
    (fun i ↦ bytesDigest.c0.lam0.price b i + capture 1) (c := bytesLanesM 4 + nth 4)
    (by decide) fun i ↦ by
      have := getD_le (bytesLanes 4 b) (i := i) (by omega) 0
      have := nth_mono (show (i : ℕ) ≤ 4 by omega)
      rw [bytesDigest.c0.lam0.price_eq]
      words_omega
  have hn : (LeanVM.Cost.Rewrite.ofFnFrom (fun i : Fin 4 ↦ (bytesLanes 4 b).getD (↑i) 0)
      0).length = 4 := by
    rw [LeanVM.Cost.Rewrite.ofFnFrom_eq _ 4 0 rfl]; simp
  rw [bytesDigest.c0.price_eq, hn]
  unfold bytesDigestM ofFn
  words_omega

/-! ## A root's leaves -/

theorem leafOfD_length (d : LeanVM.Ram.Dict) (w : ℕ) (dg : Digest256) :
    (leafOfD d w dg).length = w := by
  unfold leafOfD
  cases preimageInN d dg (8 * w) <;>
    simp [bytesWords, bytesLanes_length]

theorem leavesGo_length (d : LeanVM.Ram.Dict) (w : ℕ) : ∀ (h : ℕ) (dg : Digest256)
    (acc : List (List K)), (leavesGo d w h dg acc).length = 2 ^ h + acc.length
  | 0, dg, acc => by simp [leavesGo]; omega
  | h + 1, dg, acc => by
    rw [leavesGo]
    cases preimageInN d dg 64 with
    | none => simp
    | some x =>
      simp only []
      rw [leavesGo_length d w h, leavesGo_length d w h, pow_succ]
      omega

/-- Every leaf `leavesGo` adds has `w` words. -/
theorem leavesGo_rows (d : LeanVM.Ram.Dict) (w : ℕ) : ∀ (h : ℕ) (dg : Digest256)
    (acc : List (List K)), ∀ r ∈ leavesGo d w h dg acc, r ∈ acc ∨ r.length = w
  | 0, dg, acc, r, hr => by
    rw [leavesGo, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact .inr (leafOfD_length d w dg)
    · exact .inl hr
  | h + 1, dg, acc, r, hr => by
    rw [leavesGo] at hr
    cases hp : preimageInN d dg 64 with
    | none =>
      rw [hp] at hr
      simp only [List.mem_append, List.mem_replicate] at hr
      rcases hr with ⟨-, rfl⟩ | hr
      · exact .inr List.length_replicate
      · exact .inl hr
    | some x =>
      rw [hp] at hr
      simp only [] at hr
      rcases leavesGo_rows d w h _ _ r hr with hr | hr
      · exact leavesGo_rows d w h _ _ r hr
      · exact .inr hr

/-- A row of a root's leaves has `w` words. -/
theorem leafAt_leavesD_length (d : LeanVM.Ram.Dict) (x : Digest256 × ℕ × ℕ) (v : ℕ) :
    (leafAt (leavesD d x) x.2.1 x.2.2 v).length = x.2.2 := by
  unfold leafAt leavesD
  rw [Array.getD_eq_getD_getElem?]
  cases hg : (leavesGo d x.2.2 x.2.1 x.1 []).toArray[v % 2 ^ x.2.1]? with
  | none => simp
  | some r =>
    have hm : r ∈ leavesGo d x.2.2 x.2.1 x.1 [] := by
      rw [← List.mem_toArray]; exact Array.mem_of_getElem? hg
    rcases leavesGo_rows d _ _ _ _ r hm with h | h
    · simp at h
    · simpa using h

section Leaves

variable {d : LeanVM.Ram.Dict} (hpre : ∀ dg len, preimageInDC.price d dg len ≤ preimageInM len)
include hpre

/-- **`leafOfD d w dg`**. -/
theorem leafOfD_le {w : ℕ} (hw : w < 2 ^ 32) (dg : Digest256) :
    leafOfD.c0.price d w dg ≤ leafOfM w := by
  have := hpre dg (8 * w)
  have := op_le_word (o := .multiply) (a := 8) (b := w) (by decide) (by omega) (by decide)
  rw [leafOfD.c0.price_eq]
  unfold leafOfM bytesWordsM
  cases preimageInN d dg (8 * w) with
  | none =>
    have := replicate_le (0 : K) w (by omega)
    simp only []
    have := le_max_right (call 2 + (call 2 + bytesLanesM w + loop w word + body)) (loop w 0)
    words_omega
  | some x =>
    have := bytesLanes_le w x (by omega)
    have hm := map_le K.ofLane (fun w ↦ leafOfD.c0.lam0.price w + capture 0) (c := 0)
      (bytesLanes w x) fun y _ ↦ by rw [leafOfD.c0.lam0.price_eq]; words_omega
    rw [bytesLanes_length] at hm
    simp only []
    have := le_max_left (call 2 + (call 2 + bytesLanesM w + loop w word + body)) (loop w 0)
    words_omega

/-- **`leavesGo d w h dg acc`**: within `leavesGoM`. -/
theorem leavesGo_le {w : ℕ} (hw : w < 2 ^ 32) :
    ∀ h, h < 64 → ∀ dg acc, leavesGo.c0.price d w h dg acc ≤ leavesGoM w h
  | 0, _, dg, acc => by
    have := leafOfD_le hpre hw dg
    have := op_eq0_le_word (a := 0) (by decide)
    rw [leavesGo.c0.price_eq, leavesGoM]
    simp only [Nat.rec_zero]
    words_omega
  | h + 1, hh, dg, acc => by
    have := hpre dg 64
    have := op_eq0_le_word (a := h + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := h + 1) (b := 1) (by omega) (by decide)
    rw [leavesGo.c0.price_eq, leavesGoM]
    simp only [Nat.lt_add_one, ↓reduceIte]
    have hp : 2 ^ (h + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    cases preimageInN d dg 64 with
    | none =>
      have := op_le_word (o := .add) (a := h) (b := 1) (by omega) (by decide) (by decide)
      have := op_shl1_le_word (h := h + 1) (by omega)
      have := replicate_le (0 : K) w (by omega)
      have := replicate_le (List.replicate w (0 : K)) (2 ^ (h + 1)) hp
      have := append_le acc (List.replicate (2 ^ (h + 1)) (List.replicate w (0 : K)))
      rw [List.length_replicate] at this
      have := le_max_right (call 1 + splitNodeM + opt + 2 * call 5 + 2 * leavesGoM w h)
        (pow2 + loop (2 ^ (h + 1)) 0 + loop w 0 + nth (2 ^ (h + 1)))
      simp only []
      unfold nth at *
      rw [loop_succ] at *
      words_omega
    | some x =>
      have := bytesDigest_le x
      have := bytesDigest_le (x.drop 32)
      have := drop_le 32 x (by decide)
      simp only []
      generalize splitNode x = p
      obtain ⟨l, r⟩ := p
      have := leavesGo_le hw h (by omega) r acc
      have := leavesGo_le hw h (by omega) l (leavesGo d w h r acc)
      simp only []
      clear hp
      unfold splitNodeM at *
      generalize leavesGoM w h = M at *
      generalize 2 ^ (h + 1) = P at *
      simp only [nth, loop_eq, word_eq, Nat.zero_add] at *
      refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left (le_max_left _ _) _) _)
      clear hpre
      have := words_link_atoms
      omega

/-- **`leavesD d x`**: the leaves within `leavesGoM`, the array. -/
theorem leavesD_le (x : Digest256 × ℕ × ℕ) (hh : x.2.1 < 64)
    (hw : x.2.2 < 2 ^ 32) :
    leavesD.c0.price d x ≤ leavesGoM x.2.2 x.2.1 + 25 * 2 ^ x.2.1 + 242 := by
  have := leavesGo_le hpre hw x.2.1 hh x.1 []
  rw [leavesD.c0.price_eq, leavesGo_length, List.length_nil, Nat.add_zero]
  words_omega

end Leaves

/-! ## A root's columns -/

/-- `leafAt lv h w v`: the index, the zero leaf, the entry. -/
theorem leafAt_le (lv : Array (List K)) {h w v : ℕ} (hh : h < 64) (hw : w < 2 ^ 32)
    (hv : v < 2 ^ 64) : leafAt.c0.price lv h w v ≤ 439 * w + 404 := by
  have hp : 2 ^ h < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hh
  have := op_shl1_le_word hh
  have := op_le_word (o := .modulo) hv hp (by decide)
  have := replicate_le (0 : K) w (by omega)
  rw [leafAt.c0.price_eq]
  words_omega

/-- `extRow l`: a round per pair. -/
theorem extRow_le : ∀ l : List K,
    LeanVM.Protocol.Verifier.extRow.c0.price l ≤ loop l.length 0
  | [] => by rw [LeanVM.Protocol.Verifier.extRow.c0.price_eq]; words_omega
  | [_] => by rw [LeanVM.Protocol.Verifier.extRow.c0.price_eq]; simp only []; words_omega
  | a :: b :: l => by
    have := extRow_le l
    rw [LeanVM.Protocol.Verifier.extRow.c0.price_eq]
    simp only [List.length_cons, show l.length < l.length + 1 + 1 by omega, ↓reduceIte]
    words_omega

theorem extRow_length_le : ∀ l : List K, (Verifier.extRow l).length ≤ l.length
  | [] => le_rfl
  | [_] => by simp [Verifier.extRow]
  | a :: b :: l => by
    have := extRow_length_le l
    simp only [Verifier.extRow, List.length_cons]
    omega

/-- `lanesOf i row`: reversed and lifted, or paired. -/
theorem lanesOf_le {i : ℕ} (hi : i < 2 ^ 64) (row : List K) :
    LeanVM.Protocol.Whir.Sound.lanesOf.c0.price i row ≤ 878 * row.length + 684 := by
  have := op_eq0_le_word hi
  rw [LeanVM.Protocol.Whir.Sound.lanesOf.c0.price_eq]
  split
  · have := reverseAux_le row []
    have := map_le ofK (fun a ↦ LeanVM.Protocol.Whir.Sound.lanesOf.c0.lam0.price a + capture 0)
      (c := 0) row.reverse fun y _ ↦ by
        rw [LeanVM.Protocol.Whir.Sound.lanesOf.c0.lam0.price_eq]; words_omega
    rw [List.length_reverse] at this
    words_omega
  · have := extRow_le row
    words_omega

theorem lanesOf_length_le (i : ℕ) (row : List K) :
    (Whir.Sound.lanesOf i row).length ≤ row.length := by
  unfold Whir.Sound.lanesOf
  split
  · simp
  · exact extRow_length_le row

/-- **`laneRows n i lv h w`**: `n` columns of rows of `w` words. -/
theorem laneRows_le {n i h w : ℕ} (lv : Array (List K)) (hn : n < 2 ^ 64) (hi : i < 2 ^ 64)
    (hh : h < 64) (hw : w < 2 ^ 32) (hrow : ∀ v, (leafAt lv h w v).length = w) :
    AS.laneRows.c0.price n i lv h w ≤ n * (1342 * w + 1674) + 445 := by
  have hl := ofFnFrom_zero_le (n := n) (fun v ↦ AS.laneRow i lv h w ↑v)
    (fun v ↦ AS.laneRows.c0.lam0.price n i lv h w v + capture 5) (c := 1342 * w + 1210) hn
    fun v ↦ by
      have := leafAt_le lv hh hw (v := v) (by omega)
      have := lanesOf_le hi (leafAt lv h w v)
      have := lanesOf_length_le i (leafAt lv h w v)
      rw [hrow] at *
      rw [AS.laneRows.c0.lam0.price_eq]
      words_omega
  have hn' : (LeanVM.Cost.Rewrite.ofFnFrom (fun v : Fin n ↦ AS.laneRow i lv h w ↑v) 0).length =
      n := by
    rw [LeanVM.Cost.Rewrite.ofFnFrom_eq _ n 0 (Nat.sub_zero n)]; simp
  rw [AS.laneRows.c0.price_eq, hn']
  rw [loop_eq] at hl
  have := words_link_atoms
  have e : n * (1342 * w + 1674) = n * (1342 * w + 1210 + 439) + 25 * n := by ring
  rw [arrOfList_eq]
  omega

/-! ## The levels' shapes -/

open LeanVM.Protocol.Whir.AffineCombiner (foldTable) in
/-- The fold table's literal: `2496` cells of `ctor 2` (`lvCM`'s). -/
theorem foldTable_price_le :
    LeanVM.Protocol.Whir.AffineCombiner.foldTable.c0.price ≤ 4 * 2496 * ctor 2 := by
  decide +kernel

open LeanVM.Protocol.Whir.AffineCombiner (foldTable) in
/-- The fold table's levels are below `64` in `κ` and `R`. -/
theorem foldTable_small_check : (foldTable.all fun t ↦ t.all fun r ↦ r.all fun lv ↦
    decide (lv.1 < 64) && decide (lv.2.1 < 64)) = true := by
  decide

open LeanVM.Protocol.Whir.AffineCombiner (foldTable) in
theorem levelsOf_getD_small (μ R i : ℕ) :
    ((Whir.Params.levelsOf μ R).getD i Whir.Params.junkLv).1 < 64 ∧
      ((Whir.Params.levelsOf μ R).getD i Whir.Params.junkLv).2.1 < 64 := by
  have hc := foldTable_small_check
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [List.getD_eq_getElem?_getD]
  cases hg : (Whir.Params.levelsOf μ R)[i]? with
  | none => simp [Whir.Params.junkLv]
  | some lv =>
    have hl := List.mem_of_getElem? hg
    unfold Whir.Params.levelsOf at hl
    rw [List.getD_eq_getElem?_getD] at hl
    cases hr : (foldTable.getD (R - 1) [])[μ - 16]? with
    | none => rw [hr] at hl; simp at hl
    | some r =>
      rw [hr, Option.getD_some] at hl
      have hr' := List.mem_of_getElem? hr
      rw [List.getD_eq_getElem?_getD] at hr'
      cases ht : foldTable[R - 1]? with
      | none => rw [ht] at hr'; simp at hr'
      | some t =>
        rw [ht, Option.getD_some] at hr'
        exact hc t (List.mem_of_getElem? ht) r hr' lv hl

/-- **`lvC μ R i`**: the fold table built, three walks, the tests (`lvCM`'s `455177`). -/
theorem lvC_price_le {μ R i : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30) (hR : 1 ≤ R ∧ R ≤ 4) (hi : i ≤ 63) :
    LeanVM.Protocol.Whir.Sound.lvC.c0.price μ R i ≤ 455177 := by
  have hf := foldTable_price_le
  have h1 := getD_le LeanVM.Protocol.Whir.AffineCombiner.foldTable (i := R - 1) (by omega) []
  have h2 := getD_le (LeanVM.Protocol.Whir.AffineCombiner.foldTable.getD (R - 1) [])
    (i := μ - 16) (by omega) []
  have h3 := getD_le (Whir.Params.levelsOf μ R) (i := i) (by omega) Whir.Params.junkLv
  have := nth_mono (show R - 1 ≤ 3 by omega)
  have := nth_mono (show μ - 16 ≤ 14 by omega)
  have := nth_mono hi
  have := op_le_word (o := .truncatedSubtract) (a := R) (b := 1) (by omega) (by decide)
    (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := μ) (b := 16) (by omega) (by decide)
    (by decide)
  obtain ⟨hk, hr⟩ := levelsOf_getD_small μ R i
  rw [LeanVM.Protocol.Whir.Sound.lvC.c0.price_eq, Whir.Params.levelsOf.c0.price_eq,
    Whir.Params.junkLv.c0.price_eq]
  generalize (Whir.Params.levelsOf μ R).getD i Whir.Params.junkLv = lv at hk hr ⊢
  have := op_le_word (o := .add) (a := lv.1) (b := lv.2.1) (by omega) (by omega) (by decide)
  have := op_lt_le_word (a := 64) (b := lv.1 + lv.2.1) (by omega)
  have := op_lt_le_word (a := lv.2.1) (b := 1) (by decide)
  split_ifs <;> words_omega

/-! ## The words -/

/-- Level `i`'s log-size, `κ + R` (`lvC`). -/
abbrev lvN (μ R i : ℕ) : ℕ := (Whir.Sound.lvC μ R i).1 + (Whir.Sound.lvC μ R i).2.1

/-- The words' price on roots of shapes `(h, w)` from root `i`: per root its `2^h` leaves of `w`
words, its `2^(κ + R)` columns, `2^20`. -/
def wordsCostM (μ R : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 54
  | i, (h, w) :: ss => 2 ^ h * (55143 * w + 3093835) + 2 ^ lvN μ R i * (1342 * w + 1674) +
      2 ^ 20 + wordsCostM μ R (i + 1) ss

/-- The shapes the price bounds need: at most `64` roots, heights and levels below `64`, widths
at most `64`. -/
def shapesOK (μ R : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | i, (h, w) :: ss => decide (i ≤ 63) && decide (h < 64) && decide (w ≤ 64) &&
      decide (lvN μ R i < 64) && shapesOK μ R (i + 1) ss

section Words

variable {d : LeanVM.Ram.Dict} (hpre : ∀ dg len, preimageInDC.price d dg len ≤ preimageInM len)
include hpre

/-- **`wordArrD d μ R i x`**: the leaves, level `i`'s shape twice, the columns. -/
theorem wordArrD_le {μ R i : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30)
    (hR : 1 ≤ R ∧ R ≤ 4) (hi : i ≤ 63) (x : Digest256 × ℕ × ℕ) (hh : x.2.1 < 64)
    (hw : x.2.2 < 2 ^ 32) (hN : lvN μ R i < 64) :
    wordArrD.c0.price d μ R i x ≤ 2 ^ x.2.1 * (55143 * x.2.2 + 3093835) +
      2 ^ lvN μ R i * (1342 * x.2.2 + 1674) + 911488 := by
  have hl := leavesD_le hpre x hh hw
  have hg := (leavesGoM_le x.2.2 x.2.1).trans' (Nat.le_add_right _ (nodeM x.2.2))
  have hu := Nat.mul_le_mul_left (2 ^ x.2.1) (leafUnitM_le x.2.2)
  have hc := lvC_price_le hμ hR hi
  have hn : 2 ^ lvN μ R i < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hN
  have hr := laneRows_le (n := 2 ^ lvN μ R i) (i := i) (leavesD d x) hn (by omega) hh hw
    (leafAt_leavesD_length d x)
  have hN' := hN
  unfold lvN at hN'
  have := op_le_word (o := .add) (a := (Whir.Sound.lvC μ R i).1)
    (b := (Whir.Sound.lvC μ R i).2.1) (by omega) (by omega) (by decide)
  have := op_shl1_le_word hN
  rw [wordArrD.c0.price_eq]
  have e : 2 ^ x.2.1 * (55143 * x.2.2 + 3093835) = 2 ^ x.2.1 * (x.2.2 * 55143 + 3093810) +
    25 * 2 ^ x.2.1 := by ring
  have := words_link_atoms
  simp only [lvN] at *
  omega

/-- **`wordsGoD d μ R i roots`**: within `wordsCostM` of the roots' shapes. -/
theorem wordsGoD_le_cost {μ R : ℕ} (hμ : 16 ≤ μ ∧ μ ≤ 30)
    (hR : 1 ≤ R ∧ R ≤ 4) : ∀ (i : ℕ) (roots : List (Digest256 × ℕ × ℕ)),
      shapesOK μ R i (roots.map Prod.snd) = true →
      wordsGoDC.price d μ R i roots ≤ wordsCostM μ R i (roots.map Prod.snd)
  | i, [], _ => by rw [wordsGoDC.price_eq]; simp only [List.map_nil, wordsCostM]; words_omega
  | i, x :: xs, hok => by
    obtain ⟨g, h, w⟩ := x
    simp only [List.map_cons, shapesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hi, hh⟩, hw⟩, hN⟩, hok⟩ := hok
    have ih := wordsGoD_le_cost hμ hR (i + 1) xs hok
    have := wordArrD_le hpre hμ hR hi (g, h, w) hh (by simp only; omega) hN
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide) (by decide)
    rw [wordsGoDC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, List.map_cons, wordsCostM] at *
    words_omega

end Words

/-! ## The roots' longest lookup -/

/-- **`capOf roots`**, widths below `2^32`. -/
theorem capOf_price_le : ∀ roots : List (Digest256 × ℕ × ℕ), (∀ x ∈ roots, x.2.2 < 2 ^ 32) →
    AS.capOf.c0.price roots ≤ 320 * roots.length + 54
  | [], _ => by rw [AS.capOf.c0.price_eq]; words_omega
  | x :: xs, hw => by
    have ih := capOf_price_le xs fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)
    have hx := hw x List.mem_cons_self
    have := op_le_word (o := .multiply) (a := 8) (b := x.2.2) (by decide) (by omega) (by decide)
    have := op_lt_le_word (a := AS.capOf xs) (b := 8 * x.2.2) (by omega)
    rw [AS.capOf.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    split <;> words_omega

/-- `capOf roots`: the longest lookup, at most `8·w` for widths at most `w` (and `64`). -/
theorem capOf_le {w : ℕ} : ∀ roots : List (Digest256 × ℕ × ℕ), (∀ x ∈ roots, x.2.2 ≤ w) →
    AS.capOf roots ≤ max 64 (8 * w)
  | [], _ => le_max_left _ _
  | x :: xs, hw => by
    have := capOf_le xs fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)
    have := hw x List.mem_cons_self
    simp only [AS.capOf]
    omega

/-! ## The body's commitments -/

section Commits

open LeanVM.Protocol.EndToEnd.Sound

/-- The skeletons' operations. -/
local notation "SkOp" => LeanVM.Protocol.EndToEnd.Sound.Op

theorem commitShapes_append : ∀ a b : List SkOp,
    commitShapes (a ++ b) = commitShapes a ++ commitShapes b
  | [], _ => rfl
  | o :: a, b => by cases o <;> simp [commitShapes, commitShapes_append a b]

theorem commitShapes_replicate {o : SkOp} (ho : ∀ h w, o ≠ .commit h w) :
    ∀ n, commitShapes (List.replicate n o) = []
  | 0 => rfl
  | n + 1 => by
    cases o <;> first | exact absurd rfl (ho _ _) |
      simp [List.replicate_succ, commitShapes, commitShapes_replicate ho n]

theorem commitShapes_flatMap {α : Type} (f : α → List SkOp) (hf : ∀ x, commitShapes (f x) = []) :
    ∀ l : List α, commitShapes (l.flatMap f) = []
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, commitShapes_append, hf, commitShapes_flatMap f hf l]; rfl

theorem commitShapes_skGrind (b : ℕ) : commitShapes (skGrind b) = [] := by
  unfold skGrind; split <;> rfl

theorem commitShapes_skSum (c : ℕ) (eqs : List Bool) : commitShapes (skSum c eqs) = [] := by
  refine commitShapes_flatMap _ (fun b ↦ ?_) eqs
  cases b <;> simp [skRound, commitShapes_append, commitShapes_replicate, commitShapes_skGrind,
    commitShapes]

/-- The skeletons without a commitment. -/
theorem commitShapes_skGkrLayers : ∀ n L, commitShapes (skGkrLayers n L) = []
  | 0, _ => rfl
  | 1, L => by
    simp [skGkrLayers, skGkrStep, commitShapes_append, commitShapes_skGrind,
      commitShapes_skSum, commitShapes]
  | n + 2, L => by
    have h1 := commitShapes_skGkrLayers (n + 1)
    have h0 := commitShapes_skGkrLayers n
    unfold skGkrLayers
    split <;> simp [skGkrStep, commitShapes_append, commitShapes_skGrind, commitShapes_skSum,
      commitShapes, h1, h0]

theorem commitShapes_front (lay : Fast.LayoutLite) :
    commitShapes (skOod lay.stackLog ++
      (skBus (AS.pushDepthL lay.logMemory lay.logBytecode lay.tableLogHeights) ++
        AS.skTablePhaseL lay.tableLogHeights ++ [.sample] ++
        skKeccak (kLen lay.tableLogHeights)) ++ skRing ++ [.sample]) = [] := by
  have ht : ∀ k, commitShapes (AS.skTablesL k) = [] := fun k ↦
    commitShapes_flatMap _ (fun _ ↦ commitShapes_replicate (by simp) _) _
  have hl : ∀ P, commitShapes (skLayer P) = [] := fun P ↦ by
    simp [skLayer, commitShapes_append, commitShapes_replicate, commitShapes_skGrind,
      commitShapes_skSum, commitShapes]
  simp [skOod, skBus, skBytecodeShare, AS.skTablePhaseL, skKeccak, skOpen, skRing,
    commitShapes_append, commitShapes_replicate, commitShapes_skGrind, commitShapes_skSum,
    commitShapes_skGkrLayers, commitShapes_flatMap _ (fun _ ↦ hl _), ht, commitShapes]

/-- **The body's commitments are the stack's and the WHIR levels'**, functions of `(μ, ρ)`. -/
theorem commitShapes_skBodyL (lay : Fast.LayoutLite) (ρ : ℕ) :
    commitShapes (AS.skBodyL lay ρ) =
      commitShapes (skCommitStack lay.stackLog ρ ++ skWhir lay.stackLog ρ) := by
  have h := commitShapes_front lay
  simp only [commitShapes_append, List.append_eq_nil_iff] at h
  unfold AS.skBodyL
  simp only [commitShapes_append, h]
  simp

end Commits

theorem shapesOK_spec {μ R : ℕ} : ∀ (i : ℕ) (ss : List (ℕ × ℕ)), shapesOK μ R i ss = true →
    (ss = [] ∨ i + ss.length ≤ 64) ∧ ∀ p ∈ ss, p.2 ≤ 64
  | i, [], _ => ⟨.inl rfl, by simp⟩
  | i, (h, w) :: ss, hok => by
    simp only [shapesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hi, -⟩, hw⟩, -⟩, hok⟩ := hok
    obtain ⟨h1, h2⟩ := shapesOK_spec (i + 1) ss hok
    refine ⟨.inr ?_, ?_⟩
    · rcases h1 with rfl | h1 <;> simp only [List.length_cons, List.length_nil] <;> omega
    rintro p (_ | ⟨_, hp⟩)
    · exact hw
    · exact h2 p hp

end

end LeanVM.Ram.Price.Ext
