/-
  LeanVM.Guest.CoreMode.ListTrie

  The trie `trieFrom` builds of a list from key `0`, built level by level instead: top down
  (`listTrie`), then breadth first (`bfsTrie`), which the generated checks evaluate.
-/

module

public import LeanVM.Guest.CoreMode.Heap

/-!
# A list's trie, level by level

`trieFrom l 0 .nil` stores `l`'s entries one by one, each by a walk from the root. `listTrie d l`
builds the same trie top down (`trieFrom_eq_listTrie`): key `0` at the root, key `j + 1` at key
`j / 2` of the left child for `j` even and of the right child for `j` odd, so each child is the
trie of the tail's entries at even or at odd positions (`alts`), `d` levels deep as `setF` drops
the keys below them.

`bfsTrie d l` builds it breadth first, a level of `w` keys at a time (`bfsTrie_eq`): for `j < w`
the subtree of key `w - 1 + j` is the trie of the entries at the positions `w - 1 + j`,
`2w - 1 + j`, `3w - 1 + j`, … (`everyW`), its root's children the subtrees of keys `2w - 1 + j`
and `3w - 1 + j` (`getD_bfs`). The kernel evaluates it
in fewer steps than `trieFrom` or `listTrie`, so a generated equation between a list's trie and
its literal (`resT_eq`, `fasT_eq`) is checked on `bfsTrie` (`trieFrom_of_bfsTrie`), and so are the
kernel's forms of the heap checks (`trieFrom_eq_bfsTrie`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Core

open LeanVM.Guest.Exec (Trie natSeq natSeq_eq)
open LeanVM.Guest.Check (setF)

@[expose] public section

variable {α : Type}

/-- The entries of `l` at even positions (`b`) or at odd ones (`!b`). -/
noncomputable def alts (l : List α) : Bool → List α :=
  List.rec (motive := fun _ ↦ Bool → List α) (fun _ ↦ [])
    (fun a _ ih b ↦ Bool.rec (ih true) (a :: ih false) b) l

/-- `l`'s trie from key `0`, `d` levels deep, built level by level. -/
noncomputable def listTrie (d : ℕ) : List α → Trie α :=
  Nat.rec (motive := fun _ ↦ List α → Trie α) (fun _ ↦ .nil)
    (fun _ go l ↦ List.casesOn (motive := fun _ ↦ Trie α) l .nil
      (fun a t ↦ .node (some a) (go (alts t true)) (go (alts t false)))) d

/-- `trieFrom` with the depth `d` given. -/
noncomputable def trieFromD (d : ℕ) : List α → ℕ → Trie α → Trie α
  | [], _, t => t
  | a :: l, i, t => (setF a d t i).seq fun t ↦ natSeq (i + 1) fun i ↦ trieFromD d l i t

theorem trieFromD_cons (d : ℕ) (a : α) (l : List α) (i : ℕ) (t : Trie α) :
    trieFromD d (a :: l) i t = trieFromD d l (i + 1) (setF a d t i) := by
  rw [trieFromD, Trie.seq_eq, natSeq_eq]

theorem trieFrom_eq_D (l : List α) (i : ℕ) (t : Trie α) :
    trieFrom l i t = trieFromD Exec.indexDepth l i t := by
  induction l generalizing i t with
  | nil => rfl
  | cons a l ih => rw [trieFrom, Trie.seq_eq, natSeq_eq, ih, trieFromD_cons]

theorem trieFromD_zero (l : List α) (i : ℕ) (t : Trie α) : trieFromD 0 l i t = t := by
  induction l generalizing i t with
  | nil => rfl
  | cons a l ih => rw [trieFromD_cons, ih]; rfl

/-- `setF` at key `i + 1` of a node: into the left child at `i / 2` for `i` even, else into the right one. -/
theorem setF_node_succ (a : α) (d : ℕ) (v : Option α) (L R : Trie α) (i : ℕ) :
    setF a (d + 1) (.node v L R) (i + 1) = Bool.rec (motive := fun _ ↦ Trie α) (.node v L (setF a d R (i / 2)))
      (.node v (setF a d L (i / 2)) R) (Nat.beq (i % 2) 0) := by
  show Bool.rec (motive := fun _ ↦ Trie α) ((setF a d R (Nat.div i 2)).seq fun r ↦ .node v L r)
    ((setF a d L (Nat.div i 2)).seq fun l ↦ .node v l R) (Nat.beq (Nat.mod i 2) 0) = _
  rw [Trie.seq_eq, Trie.seq_eq]
  rfl

/-- Storing keys `i + 1, i + 2, …` into a node: the left child takes the entries of odd keys, the
right one those of even keys. -/
theorem trieFromD_node (d : ℕ) (v : Option α) :
    ∀ (l : List α) (i : ℕ) (L R : Trie α), trieFromD (d + 1) l (i + 1) (.node v L R) =
      .node v (trieFromD d (alts l (decide (i % 2 = 0))) ((i + 1) / 2) L)
        (trieFromD d (alts l (!decide (i % 2 = 0))) (i / 2) R)
  | [], _, _, _ => rfl
  | a :: l, i, L, R => by
    rw [trieFromD_cons, setF_node_succ]
    by_cases h : i % 2 = 0
    · have hb : Nat.beq (i % 2) 0 = true := by rw [h]; rfl
      rw [hb, trieFromD_node d v l (i + 1), decide_eq_false (by omega : ¬ (i + 1) % 2 = 0), decide_eq_true h]
      show _ = Trie.node v (trieFromD d (a :: alts l false) _ L) (trieFromD d (alts l true) _ R)
      rw [trieFromD_cons, show (i + 1 + 1) / 2 = (i + 1) / 2 + 1 by omega,
        show i / 2 = (i + 1) / 2 by omega]
      rfl
    · have hb : Nat.beq (i % 2) 0 = false := by
        cases hc : Nat.beq (i % 2) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) h
      rw [hb, trieFromD_node d v l (i + 1), decide_eq_true (by omega : (i + 1) % 2 = 0), decide_eq_false h]
      show _ = Trie.node v (trieFromD d (alts l true) _ L) (trieFromD d (a :: alts l false) _ R)
      rw [trieFromD_cons, show (i + 1 + 1) / 2 = (i + 1) / 2 by omega,
        show (i + 1) / 2 = i / 2 + 1 by omega]
      rfl

theorem trieFromD_eq_listTrie : ∀ (d : ℕ) (l : List α), trieFromD d l 0 .nil = listTrie d l
  | 0, l => trieFromD_zero l 0 .nil
  | _ + 1, [] => rfl
  | d + 1, a :: l => by
    rw [trieFromD_cons]
    show trieFromD (d + 1) l (0 + 1) (.node (some a) .nil .nil) = _
    rw [trieFromD_node, trieFromD_eq_listTrie d, trieFromD_eq_listTrie d]
    rfl

/-- **`trieFrom`'s trie, level by level.** -/
theorem trieFrom_eq_listTrie (l : List α) : trieFrom l 0 .nil = listTrie Exec.indexDepth l := by
  rw [trieFrom_eq_D, trieFromD_eq_listTrie]


/-! ## Level by level, breadth first -/

/-- `l`'s first `w` entries and the rest, on the recursors. -/
noncomputable def splitR (w : ℕ) (l : List α) : List α × List α :=
  Nat.rec (motive := fun _ ↦ List α → List α × List α) (fun l ↦ ([], l))
    (fun _ r l ↦ List.casesOn (motive := fun _ ↦ List α × List α) l ([], [])
      (fun a t ↦ Prod.casesOn (motive := fun _ ↦ List α × List α) (r t) fun x y ↦ (a :: x, y))) w l

/-- The nodes of the values `vs`, the `j`-th with the `j`-th trees of `L` and `R` as children. -/
noncomputable def zipT (vs : List α) : List (Trie α) → List (Trie α) → List (Trie α) :=
  List.rec (motive := fun _ ↦ List (Trie α) → List (Trie α) → List (Trie α)) (fun _ _ ↦ [])
    (fun v _ r L R ↦ .node (some v) (L.headD .nil) (R.headD .nil) :: r L.tail R.tail) vs

/-- The tries of the `w` lists of `l`'s entries at the positions `j, j + w, j + 2w, …`, `j < w`,
`d` levels deep: the first `w` entries their roots, the rest the tries of `2w` such lists. -/
noncomputable def bfs (d : ℕ) : ℕ → List α → List (Trie α) :=
  Nat.rec (motive := fun _ ↦ ℕ → List α → List (Trie α)) (fun _ _ ↦ [])
    (fun _ r w l ↦ Prod.casesOn (motive := fun _ ↦ List (Trie α)) (splitR w l) fun x y ↦
      Prod.casesOn (motive := fun _ ↦ List (Trie α)) (splitR w (r (Nat.mul 2 w) y)) fun L R ↦ zipT x L R) d

/-- `l`'s entries at the positions `0, w, 2w, …`. -/
def everyW (w : ℕ) : List α → List α
  | [] => []
  | a :: t => a :: everyW w (t.drop (w - 1))
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem splitR_eq (w : ℕ) (l : List α) : splitR w l = (l.take w, l.drop w) := by
  induction w generalizing l with
  | zero => rfl
  | succ w ih =>
    cases l with
    | nil => rfl
    | cons a t =>
      show Prod.casesOn (motive := fun _ ↦ List α × List α) (splitR w t) (fun x y ↦ (a :: x, y)) = _
      rw [ih]; rfl

theorem getD_zipT (vs : List α) (L R : List (Trie α)) (j : ℕ) :
    (zipT vs L R).getD j .nil =
      (vs[j]?).elim .nil fun v ↦ .node (some v) (L.getD j .nil) (R.getD j .nil) := by
  induction vs generalizing L R j with
  | nil => rfl
  | cons v vs ih =>
    show (Trie.node (some v) (L.headD .nil) (R.headD .nil) :: zipT vs L.tail R.tail).getD j .nil = _
    cases j with
    | zero => cases L <;> cases R <;> rfl
    | succ j =>
      rw [List.getD_cons_succ, ih]
      cases L <;> cases R <;> simp

theorem everyW_nil (w : ℕ) : everyW w ([] : List α) = [] := by rw [everyW.eq_def]

theorem everyW_cons (w : ℕ) (a : α) (t : List α) : everyW w (a :: t) = a :: everyW w (t.drop (w - 1)) := by
  rw [everyW.eq_def]

theorem alts_everyW {w : ℕ} (hw : 0 < w) : ∀ (m : List α),
    alts (everyW w m) true = everyW (2 * w) m ∧ alts (everyW w m) false = everyW (2 * w) (m.drop w)
  | [] => by simp only [everyW_nil, List.drop_nil]; exact ⟨rfl, rfl⟩
  | a :: t => by
    have ih := alts_everyW hw (t.drop (w - 1))
    have e : (t.drop (w - 1)).drop w = t.drop (2 * w - 1) := by rw [List.drop_drop]; congr 1; omega
    have hd : (a :: t).drop w = t.drop (w - 1) := by
      cases w with
      | zero => omega
      | succ k => rfl
    rw [e] at ih
    rw [everyW_cons, everyW_cons, hd]
    exact ⟨congrArg (a :: ·) ih.2, ih.1⟩
termination_by m => m.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem everyW_one : ∀ l : List α, everyW 1 l = l
  | [] => everyW_nil 1
  | a :: t => by rw [everyW_cons, Nat.sub_self, List.drop_zero, everyW_one t]

theorem listTrie_nil (d : ℕ) : listTrie d ([] : List α) = .nil := by cases d <;> rfl

/-- **The breadth-first tries.** -/
theorem getD_bfs : ∀ (d w : ℕ) (l : List α) (j : ℕ), 0 < w → j < w →
    (bfs d w l).getD j .nil = listTrie d (everyW w (l.drop j))
  | 0, _, _, _, _, _ => rfl
  | d + 1, w, l, j, hw, hj => by
    show (Prod.casesOn (motive := fun _ ↦ List (Trie α)) (splitR w l) fun x y ↦
      Prod.casesOn (motive := fun _ ↦ List (Trie α)) (splitR w (bfs d (Nat.mul 2 w) y)) fun L R ↦
        zipT x L R).getD j .nil = _
    rw [splitR_eq]
    show (Prod.casesOn (motive := fun _ ↦ List (Trie α)) (splitR w (bfs d (2 * w) (l.drop w))) fun L R ↦
        zipT (l.take w) L R).getD j .nil = _
    rw [splitR_eq]
    show (zipT (l.take w) ((bfs d (2 * w) (l.drop w)).take w)
      ((bfs d (2 * w) (l.drop w)).drop w)).getD j .nil = _
    have hL : ((bfs d (2 * w) (l.drop w)).take w).getD j .nil = (bfs d (2 * w) (l.drop w)).getD j .nil := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]
    have hR : ((bfs d (2 * w) (l.drop w)).drop w).getD j .nil =
        (bfs d (2 * w) (l.drop w)).getD (w + j) .nil := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [getD_zipT, hL, hR, getD_bfs d (2 * w) _ j (by omega) (by omega),
      getD_bfs d (2 * w) _ (w + j) (by omega) (by omega)]
    simp only [List.getElem?_take, hj, ↓reduceIte]
    by_cases hl : j < l.length
    · have e1 : (l.drop w).drop j = (l.drop (j + 1)).drop (w - 1) := by
        simp only [List.drop_drop]; congr 1; omega
      have e2 : (l.drop w).drop (w + j) = ((l.drop (j + 1)).drop (w - 1)).drop w := by
        simp only [List.drop_drop]; congr 1; omega
      have h2 := alts_everyW hw ((l.drop (j + 1)).drop (w - 1))
      rw [List.getElem?_eq_getElem hl, List.drop_eq_getElem_cons hl, everyW_cons, e1, e2]
      show _ = Trie.node (some l[j]) (listTrie d (alts _ true)) (listTrie d (alts _ false))
      rw [h2.1, h2.2]
      rfl
    · have h0 : l[j]? = none := List.getElem?_eq_none (by omega)
      have h1 : l.drop j = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0, h1, everyW_nil, listTrie_nil]
      rfl

/-- `l`'s trie from key `0`, `d` levels deep, built breadth first. -/
noncomputable def bfsTrie (d : ℕ) (l : List α) : Trie α := (bfs d 1 l).headD .nil

theorem bfsTrie_eq (d : ℕ) (l : List α) : bfsTrie d l = listTrie d l := by
  have h := getD_bfs d 1 l 0 Nat.one_pos Nat.one_pos
  rw [List.drop_zero, everyW_one] at h
  rw [← h, bfsTrie]
  cases bfs d 1 l <;> rfl

/-- A list's trie from key `0` is `t` if `bfsTrie` builds `t`. -/
theorem trieFrom_of_bfsTrie {l : List α} {t : Trie α} (h : bfsTrie Exec.indexDepth l = t) :
    trieFrom l 0 .nil = t := by
  rw [trieFrom_eq_listTrie, ← bfsTrie_eq, h]

/-- A list's trie from key `0`, built breadth first: the form the kernel's checks evaluate (`heapOkK`
and `postOkK`). -/
theorem trieFrom_eq_bfsTrie (l : List α) : trieFrom l 0 .nil = bfsTrie Exec.indexDepth l :=
  trieFrom_of_bfsTrie rfl

end

end LeanVM.Guest.CoreMode
