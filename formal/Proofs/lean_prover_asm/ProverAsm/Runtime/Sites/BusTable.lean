module

public import ProverAsm.Runtime.Sites.Bus
public import ProverAsm.Model.Table.Rounds

/-!
# The table sumcheck model's dispatch sites are the bus sites' tasks

Each sequential task loop of the table sumcheck model (`ProverAsm.Model.Table`) is an instance of
the minimal task model of its site in `Sites/Bus.lean`, so the site's determinism lemma concludes
about the model's function:

- `expand` (`table_sumcheck.rs:214`): task `t` writes the state's vectors of its blocks in both
  halves (`expandLow`, `expandHigh`) and its blocks' message terms (`expandValue`); the model's
  accumulators are the tasks' values added in order (`expandAcc_eq_fold`), the message terms being
  additive (`expandBlock_add`). Every tiling writes the model's state and combines to the model's
  accumulators (`expand_site`).
- `fold_and_message` (`table_sumcheck.rs:295`): task `t` folds its blocks of the two lower quarters
  against the upper ones (`foldLow`, `foldHigh'`) and adds its blocks' terms of the next message
  (`foldValue'`); every tiling writes the model's folded state and combines to the model's
  accumulators (`fold_site`).
- the claims' `map_collect` (`table_sumcheck.rs:450`): every tiling writes each column's
  evaluation, the model's claims (`evals_site`).

The accumulators add lane by lane (`add3`, `add2`), a commutative operation with zero
(`commOp_add3`, `commOp_add2`): the values of `Prod8`'s `^`.
-/

namespace ProverAsm.Runtime

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Table

@[expose] public section

/-! ## The accumulators -/

/-- Three accumulators added lane by lane. -/
def add3 (a b : Vec8 × Vec8 × Vec8) : Vec8 × Vec8 × Vec8 :=
  (fun l ↦ a.1 l + b.1 l, fun l ↦ a.2.1 l + b.2.1 l, fun l ↦ a.2.2 l + b.2.2 l)

/-- Two accumulators added lane by lane. -/
def add2 (a b : Vec8 × Vec8) : Vec8 × Vec8 := (fun l ↦ a.1 l + b.1 l, fun l ↦ a.2 l + b.2 l)

theorem commOp_add3 : CommOp add3 (zero8, zero8, zero8) :=
  ⟨fun a b c ↦ by simp only [add3, add_assoc],
    fun a b ↦ by simp only [add3, add_comm],
    fun a ↦ by simp only [add3, zero8, zero_add]⟩

theorem commOp_add2 : CommOp add2 (zero8, zero8) :=
  ⟨fun a b c ↦ by simp only [add2, add_assoc],
    fun a b ↦ by simp only [add2, add_comm],
    fun a ↦ by simp only [add2, zero8, zero_add]⟩

section

variable {β : Type} {op : β → β → β} {e : β}

/-- A loop whose body adds a term to the accumulator adds the loop's terms. -/
theorem foldl_additive_op (h : CommOp op e) {α : Type} (F : α → β → β)
    (hF : ∀ b acc, F b acc = op acc (F b e)) :
    ∀ (L : List α) (acc : β),
      L.foldl (fun acc b ↦ F b acc) acc = op acc (L.foldl (fun acc b ↦ F b acc) e)
  | [], acc => by rw [List.foldl_nil, List.foldl_nil, h.comm, h.e_op]
  | b :: L, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldl_additive_op h F hF L, hF b acc,
      foldl_additive_op h F hF L (F b e), h.assoc]

/-- Tasks run in order, each adding its blocks' terms, add the tasks' values. -/
theorem foldl_tasks_fold (h : CommOp op e) (F : Nat → β → β)
    (hF : ∀ b acc, F b acc = op acc (F b e)) (ranges : Nat → List Nat) (n : Nat) :
    (List.range n).foldl (fun acc t ↦ (ranges t).foldl (fun acc b ↦ F b acc) acc) e =
      fold op e ((List.range n).map fun t ↦ (ranges t).foldl (fun acc b ↦ F b acc) e) := by
  rw [fold, List.foldl_map]
  exact congrArg (fun g ↦ (List.range n).foldl g e) (funext fun acc ↦ funext fun t ↦
    foldl_additive_op h F hF (ranges t) acc)

end

/-- The site's tasks are the model's: `⌈blocks · w / (per · w)⌉ = ⌈blocks / per⌉`. -/
theorem taskCount_site (blocks per w : Nat) (hp : 0 < per) (hw : 0 < w) :
    (blocks * w + per * w - 1) / (per * w) = taskCount blocks per := by
  unfold taskCount
  have hpw : w ≤ per * w := Nat.le_mul_of_pos_left w hp
  have hsub : (blocks + per - 1) * w = blocks * w + per * w - w := by
    rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul]
  have e1 : blocks * w + per * w - 1 = w * (blocks + per - 1) + (w - 1) := by
    rw [Nat.mul_comm w, hsub]; omega
  rw [e1, Nat.mul_comm per w, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hw,
    Nat.div_eq_of_lt (by omega : w - 1 < w), Nat.add_zero]

/-! ## `expand` -/

/-- `expand`'s accumulators: the tasks' blocks' terms, in order. -/
def expandAcc (s : Summand) (cols : List (Array K)) (eqr : Array E) (half : Nat) :
    Vec8 × Vec8 × Vec8 :=
  (List.range (taskCount (half / 8) taskBlocks)).foldl (fun acc t ↦
    (taskRange t (half / 8) taskBlocks).foldl (fun acc b ↦ expandBlock s cols eqr half b acc) acc)
    (zero8, zero8, zero8)

/-- `expand` from eight rows per half returns its accumulators reduced. -/
theorem expandLarge_snd (s : Summand) (cols : List (Array K)) (eqr : Array E) (half : Nat) :
    (expandLarge s cols eqr half).2 =
      (reduce (expandAcc s cols eqr half).1 + s.constant,
        reduce (expandAcc s cols eqr half).2.1 + s.constant, reduce (expandAcc s cols eqr half).2.2) :=
  rfl

theorem expandBlock_add (s : Summand) (cols : List (Array K)) (eqr : Array E) (half b : Nat)
    (acc : Vec8 × Vec8 × Vec8) :
    expandBlock s cols eqr half b acc = add3 acc (expandBlock s cols eqr half b (zero8, zero8, zero8)) := by
  simp only [expandBlock, add3, zero8, zero_add]

/-- Task `t`'s message terms. -/
def expandValue (s : Summand) (cols : List (Array K)) (eqr : Array E) (half t : Nat) :
    Vec8 × Vec8 × Vec8 :=
  (taskRange t (half / 8) taskBlocks).foldl (fun acc b ↦ expandBlock s cols eqr half b acc)
    (zero8, zero8, zero8)

theorem expandAcc_eq_fold (s : Summand) (cols : List (Array K)) (eqr : Array E) (half : Nat) :
    expandAcc s cols eqr half =
      fold add3 (zero8, zero8, zero8)
        ((List.range (taskCount (half / 8) taskBlocks)).map (expandValue s cols eqr half)) :=
  foldl_tasks_fold commOp_add3 _ (expandBlock_add s cols eqr half) _ _

/-- The vector a task writes at index `j` of the lower half. -/
def expandLow (s : Summand) (cols : List (Array K)) (j : Nat) (_ : Vec8) : Vec8 :=
  entries s (Model.Table.scratch s cols (8 * (j / s.width))) (j % s.width)

/-- The vector a task writes at index `j` of the upper half. -/
def expandHigh (s : Summand) (cols : List (Array K)) (half j : Nat) (_ : Vec8) : Vec8 :=
  entries s (Model.Table.scratch s cols (8 * (j / s.width) + half)) (j % s.width)

/-- **Every tiling of `expand`'s tasks writes the model's state and combines to the model's
accumulators**, from eight rows per half. -/
theorem expand_site (s : Summand) (cols : List (Array K)) (eqr : Array E) (half : Nat)
    {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((half / 8 * formWidth s.groups.length + 16 * formWidth s.groups.length - 1) /
      (16 * formWidth s.groups.length)) cs) (hr : Reorder cs π) (lo hi : Nat → Vec8) :
    let out := runClaims (pairEff (pairEff
      (loopEff (mapRange (chunkLo (16 * formWidth s.groups.length))
        (chunkHi (16 * formWidth s.groups.length) (half / 8 * formWidth s.groups.length))
        (expandLow s cols)))
      (loopEff (mapRange (chunkLo (16 * formWidth s.groups.length))
        (chunkHi (16 * formWidth s.groups.length) (half / 8 * formWidth s.groups.length))
        (expandHigh s cols half))))
      (reduceStateClaim add3 (expandValue s cols eqr half) (fun _ (x : Unit) ↦ x))) π
      ((lo, hi), fun _ ↦ ((), (zero8, zero8, zero8)))
    (∀ j < half / 8 * s.width, out.1.1 j = (expandLarge s cols eqr half).1 j ∧
      out.1.2 j = (expandLarge s cols eqr half).1 (half / 8 * s.width + j)) ∧
      combine add3 (zero8, zero8, zero8) T (fun k ↦ (out.2 k).2) = expandAcc s cols eqr half := by
  have hw : formWidth s.groups.length = s.width := rfl
  have hw0 : 0 < s.width := by unfold Summand.width; omega
  obtain ⟨h1, h2, h3⟩ := tableExpand_deterministic commOp_add3 s.groups.length (half / 8)
    (expandLow s cols) (expandHigh s cols half) (expandValue s cols eqr half) (fun _ (x : Unit) ↦ x)
    ht hr lo hi (fun _ ↦ ())
  refine ⟨fun j hj ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [h1, hw]
    simp only [hj, ite_true, expandLow, expandLarge]
  · rw [h2, hw]
    simp only [hj, ite_true, expandHigh, expandLarge,
      show ¬(half / 8 * s.width + j < half / 8 * s.width) by omega, ite_false]
    rw [show (half / 8 * s.width + j) / s.width = half / 8 + j / s.width by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw0, Nat.add_comm],
      show (half / 8 * s.width + j) % s.width = j % s.width by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right], Nat.add_sub_cancel_left]
  · rw [h3, hw, taskCount_site _ _ _ (by decide) hw0, expandAcc_eq_fold]
    rfl

/-! ## `fold_and_message` -/

/-- `fold_and_message`'s accumulators from sixteen rows per half. -/
def foldAcc (s : Summand) (state : State) (r : E) (half : Nat) (eqr : Array E) (atOne : Bool) :
    Vec8 × Vec8 :=
  (List.range (taskCount (half / 16) foldBlocks)).foldl (fun acc t ↦
    (taskRange t (half / 16) foldBlocks).foldl
      (fun acc k ↦ foldBlock s state r (half / 16) eqr atOne k acc) acc) (zero8, zero8)

theorem foldAndMessage_large (s : Summand) (state : State) (r : E) {half : Nat} (eqr : Array E)
    (atOne : Bool) (h : ¬half < 16) :
    (foldAndMessage s state r half eqr atOne).2 = finish (foldAcc s state r half eqr atOne) s.constant := by
  simp only [foldAndMessage, h, ↓reduceIte]
  rfl

theorem foldBlock_add (s : Summand) (state : State) (r : E) (blocks : Nat) (eqr : Array E)
    (atOne : Bool) (k : Nat) (acc : Vec8 × Vec8) :
    foldBlock s state r blocks eqr atOne k acc =
      add2 acc (foldBlock s state r blocks eqr atOne k (zero8, zero8)) := by
  simp only [foldBlock, blockMessage, add2, zero8, zero_add]

/-- Task `t`'s terms of the next message. -/
def foldTaskValue (s : Summand) (state : State) (r : E) (half : Nat) (eqr : Array E) (atOne : Bool)
    (t : Nat) : Vec8 × Vec8 :=
  (taskRange t (half / 16) foldBlocks).foldl
    (fun acc k ↦ foldBlock s state r (half / 16) eqr atOne k acc) (zero8, zero8)

theorem foldAcc_eq_fold (s : Summand) (state : State) (r : E) (half : Nat) (eqr : Array E)
    (atOne : Bool) :
    foldAcc s state r half eqr atOne =
      fold add2 (zero8, zero8)
        ((List.range (taskCount (half / 16) foldBlocks)).map (foldTaskValue s state r half eqr atOne)) :=
  foldl_tasks_fold commOp_add2 _ (foldBlock_add s state r (half / 16) eqr atOne) _ _

/-- A vector of a lower quarter folded against the same vector `off` further on: `x + (x + u)·r`. -/
def foldAt (state : State) (r : E) (off j : Nat) (x : Vec8) : Vec8 :=
  fun l ↦ x l + (x l + state (j + off) l) * r

/-- **Every tiling of `fold_and_message`'s tasks writes the model's folded state and combines to the
model's accumulators**, from sixteen rows per half: the first quarter is the state's vectors from
`0`, the second from `blocks · w`, each folded against the vector `2 · blocks · w` further on. -/
theorem fold_site (s : Summand) (state : State) (r : E) (half : Nat) (eqr : Array E) (atOne : Bool)
    (hh : ¬half < 16) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((half / 16 * formWidth s.groups.length + 32 * formWidth s.groups.length - 1) /
      (32 * formWidth s.groups.length)) cs) (hr : Reorder cs π) :
    let out := runClaims (pairEff (pairEff
      (loopEff (mapRange (chunkLo (32 * formWidth s.groups.length))
        (chunkHi (32 * formWidth s.groups.length) (half / 16 * formWidth s.groups.length))
        (foldAt state r (2 * (half / 16) * s.width))))
      (loopEff (mapRange (chunkLo (32 * formWidth s.groups.length))
        (chunkHi (32 * formWidth s.groups.length) (half / 16 * formWidth s.groups.length))
        (fun j ↦ foldAt state r (2 * (half / 16) * s.width) (half / 16 * s.width + j)))))
      (reduceStateClaim add2 (foldTaskValue s state r half eqr atOne) (fun _ (x : Unit) ↦ x))) π
      ((state, fun j ↦ state (half / 16 * s.width + j)), fun _ ↦ ((), (zero8, zero8)))
    (∀ j < half / 16 * s.width, out.1.1 j = (foldAndMessage s state r half eqr atOne).1 j ∧
      out.1.2 j = (foldAndMessage s state r half eqr atOne).1 (half / 16 * s.width + j)) ∧
      combine add2 (zero8, zero8) T (fun k ↦ (out.2 k).2) = foldAcc s state r half eqr atOne := by
  have hw : formWidth s.groups.length = s.width := rfl
  have hw0 : 0 < s.width := by unfold Summand.width; omega
  obtain ⟨h1, h2, h3⟩ := tableFold_deterministic commOp_add2 s.groups.length (half / 16)
    (foldAt state r (2 * (half / 16) * s.width))
    (fun j ↦ foldAt state r (2 * (half / 16) * s.width) (half / 16 * s.width + j))
    (foldTaskValue s state r half eqr atOne) ht hr state (fun j ↦ state (half / 16 * s.width + j))
  have hst : ∀ v, v < 2 * (half / 16) * s.width →
      (foldAndMessage s state r half eqr atOne).1 v =
        fun l ↦ state v l + (state v l + state (v + 2 * (half / 16) * s.width) l) * r := by
    intro v hv
    simp only [foldAndMessage, hh, ↓reduceIte, hv]
  refine ⟨fun j hj ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [h1, hw]
    simp only [hj, ite_true]
    rw [hst j (by rw [Nat.mul_assoc]; omega)]
    rfl
  · rw [h2, hw]
    simp only [hj, ite_true]
    rw [hst _ (by rw [Nat.mul_assoc, Nat.two_mul]; omega)]
    rfl
  · rw [h3, hw, taskCount_site _ _ _ (by decide) hw0, foldAcc_eq_fold]
    rfl

/-! ## The claims -/

/-- **Every tiling of the claims' `map_collect` writes each column's evaluation**, the model's
claims of the table. -/
theorem evals_site (chi : List E) (t : Table) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 t.cols.length cs) (hr : Reorder cs π) (v : Nat → E) {c : Nat}
    (hc : c < t.cols.length) :
    runClaims (loopEff (mapRange id (· + 1)
        (fun c _ ↦ mleK (t.cols.getD c #[]) (chi.take t.tau)))) π v c =
      (evalsOf chi t).getD c 0 := by
  rw [tableEvals_deterministic _ ht hr v]
  simp only [hc, ite_true, evalsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some]

end

end ProverAsm.Runtime
