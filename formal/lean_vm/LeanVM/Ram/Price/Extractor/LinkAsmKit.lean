module

public import LeanVM.Ram.Price.Extractor.AsmKit
public import LeanVM.Ram.Extractor.CompiledEntry

/-!
# Compiled prices within the models: the kit

The library's compiled functions (`ram_compile`'s `LeanVM.Ram.Auto.*`: `List.map`, `foldl`,
`Array.ofFn`'s `ofFnFrom`, …) within the models' loops (`Kit.lean`): a loop of `n` rounds whose
element's price, its closure's captured values included, is at most `c + capture cap` costs at
most `loop n c`. A primitive on numbers below `2^64` costs at most `word`, below `2^128` at most
`num` (`op_le_word`, `op_le_num`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto
open LeanVM.Cost (PrimitiveOperation)
open LeanVM.Machine (Op limbs)

@[expose] public section

/-! ## Primitives -/

theorem op_le_word {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (ho : o ≠ .shiftLeft := by decide) : op o a b ≤ word :=
  Price.op_le_word (opBody_le_word ha hb ho)

/-- A primitive on numbers below `2^128` with such results, but `%`: at most six limb
operations. -/
theorem op_le_num {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (hr : ∀ p : Op, p.eval a b < 2 ^ 128) (hor : (a ^^^ b) ^^^ (a &&& b) < 2 ^ 128)
    (ho : o ≠ .modulo := by decide) : op o a b ≤ num := by
  have h2 {x y : ℕ} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) (p : Op) (hp : p.eval x y < 2 ^ 128) :
      p.price x y ≤ 4 ∧ (p ≠ .mul → p ≠ .div → p ≠ .carrylessMultiply → p.price x y ≤ 2) := by
    have := limbs_le_two hx
    have := limbs_le_two hy
    have := limbs_le_two hp
    refine ⟨opPrice_le_four hx hy hp, fun h1 h2 h3 ↦ ?_⟩
    cases p <;> simp only [Op.price] at * <;> first | omega | exact absurd rfl ‹_›
  have hx : a ^^^ b < 2 ^ 128 := hr .xor
  have hn : a &&& b < 2 ^ 128 := hr .and
  unfold op num
  cases o <;> simp only [opBody]
  all_goals first
    | omega
    | exact absurd rfl ho
    | (have := (h2 ha hb .add (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .sub (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .and (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .xor (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .shiftLeft (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .shiftRight (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .lessThan (hr _)).2 nofun nofun nofun; omega)
    | (have := (h2 ha hb .mul (hr _)).1; omega)
    | (have := (h2 ha hb .div (hr _)).1; omega)
    | (have := (h2 ha hb .carrylessMultiply (hr _)).1; omega)
    | (have := (h2 ha hb .xor (hr _)).2 nofun nofun nofun
       have := (h2 ha hb .and (hr _)).2 nofun nofun nofun
       have := (h2 hx hn .xor hor).2 nofun nofun nofun
       omega)

/-! ## Loops -/

/-- The constants of a loop's round. -/
theorem kit_atoms : apply 1 = 63 ∧ apply 2 = 75 ∧ call 1 = 33 ∧ call 2 = 45 ∧ call 3 = 57 ∧
    ctor 1 = 25 ∧ ctor 2 = 37 ∧ fields 1 = 12 ∧ fields 2 = 24 ∧ case = 29 ∧ body = 25 ∧
    letIn = 12 ∧ word = 22 ∧ capture cap = 136 ∧ step = 439 ∧ stop = 249 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem loop_succ (n c : ℕ) : loop (n + 1) c = loop n c + (c + step) := by
  unfold loop; rw [Nat.succ_mul]; omega

theorem stop_le_loop (n c : ℕ) : stop ≤ loop n c := Nat.le_add_left _ _

/-- A comparison with a number below `2^64`. -/
theorem op_lt_le_word {a b : ℕ} (hb : b < 2 ^ 64) : op .lessThan a b ≤ word := by
  have : limbs b = 1 := limbs_eq_one hb
  simp only [op, opBody, Op.price, word]
  omega

/-- `x = 0`: one limb compared. -/
theorem op_eq0_le_word {a : ℕ} (ha : a < 2 ^ 64) : op .equal a 0 ≤ word :=
  op_le_word ha (by decide)

/-- `omega` with the atoms' values (`kit_atoms`). -/
macro "kit_omega" : tactic => `(tactic| (have := kit_atoms; omega))

/-- `List.map f l`, each element within `c` and a closure. -/
theorem map_le {α β : Type} (f : α → β) (pf : α → ℕ) {c : ℕ} :
    ∀ (l : List α), (∀ x ∈ l, pf x ≤ c + capture cap) →
      List.map.c0.price f pf l ≤ loop l.length c
  | [], _ => by rw [List.map.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, h => by
    have ih := map_le f pf l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.map.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `List.foldl f init l`, each round within `c` and a closure. -/
theorem foldl_le {α β : Type} (f : α → β → α) (pf : α → β → ℕ) {c : ℕ} :
    ∀ (init : α) (l : List β), (∀ a, ∀ x ∈ l, pf a x ≤ c + capture cap) →
      LeanVM.Ram.Library.listFoldl.price f pf init l ≤ loop l.length c
  | _, [], _ => by rw [LeanVM.Ram.Library.listFoldl.price_eq]; simp only [loop]; kit_omega
  | a, x :: l, h => by
    have ih := foldl_le f pf (f a x) l fun b y hy ↦ h b y (List.mem_cons_of_mem _ hy)
    have hx := h a x List.mem_cons_self
    rw [LeanVM.Ram.Library.listFoldl.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `List.foldr f init l`, each round within `c` and a closure. -/
theorem foldr_le {α β : Type} (f : α → β → β) (pf : α → β → ℕ) {c : ℕ} (init : β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ b, pf x b ≤ c + capture cap) →
      List.foldr.c0.price f pf init l ≤ loop l.length c
  | [], _ => by rw [List.foldr.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, h => by
    have ih := foldr_le f pf init l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self (List.foldr f init l)
    rw [List.foldr.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `Array.ofFn`'s loop from `i`, each entry within `c` and a closure. -/
theorem ofFnFrom_le {α : Type} {n : ℕ} (f : Fin n → α) (pf : Fin n → ℕ) {c : ℕ}
    (hn : n < 2 ^ 64) (h : ∀ j, pf j ≤ c + capture cap) :
    ∀ k i, n - i = k → LeanVM.Cost.Rewrite.ofFnFrom.c0.price f pf i ≤ loop k c
  | 0, i, hk => by
    have := op_lt_le_word (a := i) hn
    rw [LeanVM.Cost.Rewrite.ofFnFrom.c0.price_eq, dite_eq_right_of_eq_false (by simp; omega)]
    simp only [loop]
    kit_omega
  | k + 1, i, hk => by
    have ih := ofFnFrom_le f pf hn h k (i + 1) (by omega)
    have := op_lt_le_word (a := i) hn
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    rw [LeanVM.Cost.Rewrite.ofFnFrom.c0.price_eq, dite_eq_left_of_eq_true (by simp; omega),
      loop_succ]
    simp only [show n - (i + 1) < n - i by omega, ↓reduceIte]
    have := h ⟨i, by omega⟩
    kit_omega

/-- `Array.ofFn f`'s loop, `n` entries. -/
theorem ofFnFrom_zero_le {α : Type} {n : ℕ} (f : Fin n → α) (pf : Fin n → ℕ) {c : ℕ}
    (hn : n < 2 ^ 64) (h : ∀ j, pf j ≤ c + capture cap) :
    LeanVM.Cost.Rewrite.ofFnFrom.c0.price f pf 0 ≤ loop n c :=
  ofFnFrom_le f pf hn h n 0 (Nat.sub_zero n)

/-- `List.finRange`'s loop from `i`. -/
theorem finRangeFrom_le {n : ℕ} (hn : n < 2 ^ 64) :
    ∀ k i, n - i = k → LeanVM.Cost.Rewrite.finRangeFrom.c0.price n i ≤ loop k 0
  | 0, i, hk => by
    have := op_lt_le_word (a := i) hn
    rw [LeanVM.Cost.Rewrite.finRangeFrom.c0.price_eq, dite_eq_right_of_eq_false (by simp; omega)]
    simp only [loop]
    kit_omega
  | k + 1, i, hk => by
    have ih := finRangeFrom_le hn k (i + 1) (by omega)
    have := op_lt_le_word (a := i) hn
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    rw [LeanVM.Cost.Rewrite.finRangeFrom.c0.price_eq,
      dite_eq_left_of_eq_true (by simp; omega), loop_succ]
    simp only [show n - (i + 1) < n - i by omega, ↓reduceIte]
    kit_omega

/-- `List.range`'s loop, `n` rounds. -/
theorem rangeLoop_le : ∀ (n : ℕ) (acc : List ℕ), n < 2 ^ 64 →
    List.range.loop.c0.price n acc ≤ loop n 0
  | 0, acc, _ => by
    rw [List.range.loop.c0.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [Nat.rec_zero, loop]
    kit_omega
  | n + 1, acc, hn => by
    have ih := rangeLoop_le n (n :: acc) (by omega)
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.range.loop.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `List.replicate n a`. -/
theorem replicate_le {α : Type} (a : α) : ∀ n : ℕ, n < 2 ^ 64 →
    List.replicate.c0.price n a ≤ loop n 0
  | 0, _ => by
    rw [List.replicate.c0.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [Nat.rec_zero, loop]
    kit_omega
  | n + 1, hn => by
    have ih := replicate_le a n (by omega)
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.replicate.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.length`. -/
theorem length_le {α : Type} : ∀ l : List α, l.length < 2 ^ 64 →
    List.length.c0.price l ≤ loop l.length 0
  | [], _ => by rw [List.length.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, hl => by
    have ih := length_le l (by simp at hl; omega)
    have := op_le_word (o := .add) (a := l.length) (b := 1) (by simp at hl; omega) (by decide)
    rw [List.length.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.take n`. -/
theorem take_le {α : Type} : ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
    List.take.c0.price n l ≤ loop n 0
  | 0, l, _ => by
    rw [List.take.c0.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [Nat.rec_zero, loop]
    kit_omega
  | n + 1, l, hn => by
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.take.c0.price_eq]
    cases l with
    | nil => simp only [loop_succ]; kit_omega
    | cons x l =>
      have ih := take_le n l (by omega)
      simp only [Nat.lt_add_one, ↓reduceIte, loop_succ]
      kit_omega

/-- `l.drop n`. -/
theorem drop_le {α : Type} : ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
    List.drop.c0.price n l ≤ loop n 0
  | 0, l, _ => by
    rw [List.drop.c0.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [Nat.rec_zero, loop]
    kit_omega
  | n + 1, l, hn => by
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.drop.c0.price_eq]
    cases l with
    | nil => simp only [loop_succ]; kit_omega
    | cons x l =>
      have ih := drop_le n l (by omega)
      simp only [Nat.lt_add_one, ↓reduceIte, loop_succ]
      kit_omega

/-- `xs ++ ys`. -/
theorem append_le {α : Type} (ys : List α) : ∀ xs : List α,
    List.append.c0.price xs ys ≤ loop xs.length 0
  | [] => by rw [List.append.c0.price_eq]; simp only [loop]; kit_omega
  | x :: xs => by
    have ih := append_le ys xs
    rw [List.append.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.reverseAux acc`. -/
theorem reverseAux_le {α : Type} : ∀ (l acc : List α),
    List.reverseAux.c0.price l acc ≤ loop l.length 0
  | [], _ => by rw [List.reverseAux.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, acc => by
    have ih := reverseAux_le l (x :: acc)
    rw [List.reverseAux.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.flatten`: a round per list and per element. -/
theorem flatten_le {α : Type} : ∀ l : List (List α),
    List.flatten.c0.price l ≤ loop l.flatten.length 0 + loop l.length stop
  | [] => by rw [List.flatten.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l => by
    have ih := flatten_le l
    have := append_le l.flatten x
    rw [List.flatten.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, List.flatten_cons,
      List.length_append, loop] at ih this ⊢
    rw [Nat.add_mul, Nat.succ_mul]
    kit_omega

/-- `List.get?Internal l i`: a walk of at most `i + 1` cells. -/
theorem getInternal_le {α : Type} : ∀ (l : List α) (i : ℕ), i < 2 ^ 64 →
    List.get?Internal.c0.price l i ≤ loop i 0 + 2 * word
  | [], i, _ => by rw [List.get?Internal.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, 0, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [List.get?Internal.c0.price_eq]
    simp only [Nat.rec_zero, loop]
    kit_omega
  | x :: l, i + 1, hi => by
    have ih := getInternal_le l i (by omega)
    have := op_eq0_le_word hi
    have := op_le_word (o := .truncatedSubtract) hi (b := 1) (by decide)
    rw [List.get?Internal.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.getD i x`: a walk of at most `i + 1` cells (`nth`). -/
theorem getD_le {α : Type} (l : List α) {i : ℕ} (hi : i < 2 ^ 64) (x : α) :
    List.getD.c0.price l i x ≤ nth i := by
  have := getInternal_le l i hi
  rw [List.getD.c0.price_eq, nth, loop_succ]
  cases l[i]? <;> simp only [] <;> kit_omega

/-- `Option.map f a`. -/
theorem optionMap_le {α β : Type} (f : α → β) (pf : α → ℕ) {c : ℕ} (a : Option α)
    (h : ∀ x, pf x ≤ c) : Option.map.c0.price f pf a ≤ c + 2 * step := by
  rw [Option.map.c0.price_eq]
  cases a with
  | none => simp only []; kit_omega
  | some x => have := h x; simp only []; kit_omega

/-- `Option.bind a f`. -/
theorem optionBind_le {α β : Type} (a : Option α) (f : α → Option β) (pf : α → ℕ) {c : ℕ}
    (h : ∀ x, pf x ≤ c) : Option.bind.c0.price a f pf ≤ c + 2 * step := by
  rw [Option.bind.c0.price_eq]
  cases a with
  | none => simp only []; kit_omega
  | some x => have := h x; simp only []; kit_omega

/-- `l.all p`, each test within `c` and a closure. -/
theorem all_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pp x ≤ c + capture cap) → List.all.c0.price l p pp ≤ loop l.length c
  | [], _ => by rw [List.all.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, h => by
    have ih := all_le p pp l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.all.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    split <;> kit_omega

/-- `l.any p`, each test within `c` and a closure. -/
theorem any_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pp x ≤ c + capture cap) → List.any.c0.price l p pp ≤ loop l.length c
  | [], _ => by rw [List.any.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, h => by
    have ih := any_le p pp l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.any.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    split <;> kit_omega

/-- `l.filter p`, each test within `c` and a closure. -/
theorem filter_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pp x ≤ c + capture cap) →
      List.filter.c0.price p pp l ≤ loop l.length c
  | [], _ => by rw [List.filter.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, h => by
    have ih := filter_le p pp l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.filter.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    cases p x <;> simp only [] <;> kit_omega

/-- `l.elem a`, on numbers below `2^64`. -/
theorem elem_le {a : ℕ} (ha : a < 2 ^ 64) :
    ∀ l : List ℕ, (∀ x ∈ l, x < 2 ^ 64) → List.elem.c0.price a l ≤ loop l.length 0
  | [], _ => by rw [List.elem.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, h => by
    have ih := elem_le ha l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have := op_le_word (o := .equal) ha (h x List.mem_cons_self)
    rw [List.elem.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    cases a == x <;> simp only [] <;> kit_omega

/-- `List.findIdx`'s loop from index `i`, each test within `c` and a closure. -/
theorem findIdxGo_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ (l : List α) (i : ℕ), i + l.length < 2 ^ 64 → (∀ x ∈ l, pp x ≤ c + capture cap) →
      List.findIdx.go.c0.price p pp l i ≤ loop l.length c
  | [], _, _, _ => by rw [List.findIdx.go.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, i, hi, h => by
    simp only [List.length_cons] at hi
    have ih := findIdxGo_le p pp l (i + 1) (by omega) fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    rw [List.findIdx.go.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    split <;> kit_omega

/-- `List.findIdx?`'s loop from index `i`, each test within `c` and a closure. -/
theorem findIdxOptGo_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ (l : List α) (i : ℕ), i + l.length < 2 ^ 64 → (∀ x ∈ l, pp x ≤ c + capture cap) →
      List.findIdx?.go.c0.price p pp l i ≤ loop l.length c
  | [], _, _, _ => by rw [List.findIdx?.go.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, i, hi, h => by
    simp only [List.length_cons] at hi
    have ih := findIdxOptGo_le p pp l (i + 1) (by omega)
      fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    rw [List.findIdx?.go.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    split <;> kit_omega

/-- `List.zipWith f xs ys`, each element within `c` and a closure. -/
theorem zipWith_le {α β γ : Type} (f : α → β → γ) (pf : α → β → ℕ) {c : ℕ} :
    ∀ (xs : List α) (ys : List β), (∀ x y, pf x y ≤ c + capture cap) →
      LeanVM.Ram.Library.listZipWith.price f pf xs ys ≤ loop xs.length c
  | [], _, _ => by rw [LeanVM.Ram.Library.listZipWith.price_eq]; simp only [loop]; kit_omega
  | x :: xs, [], _ => by
    rw [LeanVM.Ram.Library.listZipWith.price_eq]; simp only [List.length_cons, loop]; kit_omega
  | x :: xs, y :: ys, h => by
    have ih := zipWith_le f pf xs ys h
    have hx := h x y
    rw [LeanVM.Ram.Library.listZipWith.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.zipIdx n`. -/
theorem zipIdx_le {α : Type} : ∀ (l : List α) (n : ℕ), n + l.length < 2 ^ 64 →
    List.zipIdx.c0.price l n ≤ loop l.length 0
  | [], n, _ => by rw [List.zipIdx.c0.price_eq [] n]; simp only [loop]; kit_omega
  | x :: l, n, hn => by
    simp only [List.length_cons] at hn
    have ih := zipIdx_le l (n + 1) (by omega)
    have := op_le_word (o := .add) (a := n) (b := 1) (by omega) (by decide)
    rw [List.zipIdx.c0.price_eq (x :: l) n]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `l.set n a`. -/
theorem set_le {α : Type} (a : α) : ∀ (l : List α) (n : ℕ), n < 2 ^ 64 →
    List.set.c0.price l n a ≤ loop l.length 0
  | [], _, _ => by rw [List.set.c0.price_eq]; simp only [loop]; kit_omega
  | x :: l, 0, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [List.set.c0.price_eq]
    simp only [Nat.rec_zero, List.length_cons, loop]
    kit_omega
  | x :: l, n + 1, hn => by
    have ih := set_le a l n (by omega)
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.set.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    kit_omega

/-- `List.mapM`'s loop in `Option`, each element within `c` and a closure, then the reversal. -/
theorem mapMLoop_le {α β : Type} (f : α → Option β) (pf : α → ℕ) {c : ℕ} :
    ∀ (l : List α) (acc : List β), (∀ x ∈ l, pf x ≤ c + capture cap) →
      List.mapM.loop.c0.price f pf l acc ≤ loop l.length c + loop (l.length + acc.length) 0
  | [], acc, _ => by
    have := reverseAux_le acc []
    rw [List.mapM.loop.c0.price_eq]
    simp only [List.length_nil, Nat.zero_add, loop] at this ⊢
    kit_omega
  | x :: l, acc, h => by
    have hx := h x List.mem_cons_self
    rw [List.mapM.loop.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ]
    cases f x with
    | none => simp only []; simp only [loop]; kit_omega
    | some v =>
      have ih := mapMLoop_le f pf l (v :: acc) fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
      simp only [List.length_cons, show l.length + (acc.length + 1) = l.length + 1 + acc.length
        by omega] at ih ⊢
      kit_omega

/-- `List.modifyHead f l`. -/
theorem modifyHead_le {α : Type} (f : α → α) (pf : α → ℕ) {c : ℕ} (l : List α)
    (h : ∀ x, pf x ≤ c) : List.modifyHead.c0.price f pf l ≤ c + 2 * step := by
  rw [List.modifyHead.c0.price_eq]
  cases l with
  | nil => simp only []; kit_omega
  | cons x l => have := h x; simp only []; kit_omega

/-- `List.modifyTailIdx`'s walk to index `n`, then `f` on the tail. -/
theorem modifyTailIdxGo_le {α : Type} (f : List α → List α) (pf : List α → ℕ) {c : ℕ}
    (h : ∀ x, pf x ≤ c) : ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
      List.modifyTailIdx.go.c0.price f pf n l ≤ loop n 0 + c + step
  | 0, l, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    have := h l
    rw [List.modifyTailIdx.go.c0.price_eq]
    simp only [Nat.rec_zero, loop]
    kit_omega
  | n + 1, l, hn => by
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.modifyTailIdx.go.c0.price_eq]
    cases l with
    | nil => simp only [loop_succ]; simp only [loop]; kit_omega
    | cons x l =>
      have ih := modifyTailIdxGo_le f pf h n l (by omega)
      simp only [Nat.lt_add_one, ↓reduceIte, loop_succ]
      kit_omega

/-! ## Skeletons -/

/-- The shapes `(height, width)` of a skeleton's commitments, in order: the roots its replay
appends. -/
def commitShapes : List LeanVM.Protocol.EndToEnd.Sound.Op → List (ℕ × ℕ)
  | [] => []
  | .commit h w :: sk => (h, w) :: commitShapes sk
  | _ :: sk => commitShapes sk

end

end LeanVM.Ram.Price.Ext
