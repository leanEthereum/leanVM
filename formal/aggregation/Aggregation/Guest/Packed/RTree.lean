/-
  Aggregation.Guest.Packed.RTree

  Long lane vectors as complete binary trees of chunks in order: a lane read in a few steps per
  level, the whole vector walked chunk by chunk.
-/

module

public import Aggregation.Guest.Packed.Lanes
public import Aggregation.Guest.ExecCore

/-!
# Range trees

A vector of lanes read at random (a function's code by offset, its frame cells by value) is cut
into chunks of `c` lanes of `w` bits, a few kilobits each, held by the leaves of a complete binary
tree in order: leaf `i` (from the left) holds lanes `[c·i, c·(i+1))`. `chunk t h i` reads leaf `i`
of a tree whose left subtree holds `h` leaves, halving `h` at each level, so a read costs one
comparison per level and one lane extraction (`get`). Unlike `PTree` (keys spread over the leaves by
their low bits), the leaves in order are the vector's chunks in order (`leaves`), so a test of the
whole vector against a list walks the leaves once (`chunk_leaves`: a read is the leaves' entry).
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- A complete binary tree of chunks. -/
inductive RTree where
  | leaf (v : ℕ)
  | node (l r : RTree)

namespace RTree

/-- Leaf `i` of a tree whose left subtree holds `h` leaves (`h` halved at each level). The halved `h` and the
index into the right subtree are evaluated before they are handed down (`Exec.natSeq`): left as terms, each
level's comparison would evaluate the chains of divisions and subtractions above it again. -/
noncomputable def chunk (t : RTree) : ℕ → ℕ → ℕ :=
  RTree.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun v _ _ ↦ v)
    (fun _ _ rl rr h i ↦ Exec.natSeq (Nat.div h 2) fun h' ↦
      Bool.rec (Exec.natSeq (Nat.sub i h) (rr h')) (rl h' i) (Nat.blt i h)) t

/-- Lane `i` of the vector of chunks of `c` lanes of `w` bits. -/
noncomputable def get (w c h : ℕ) (t : RTree) (i : ℕ) : ℕ := lane (chunk t h (Nat.div i c)) w (Nat.mod i c)

/-- The leaves in order. -/
def leaves : RTree → List ℕ
  | leaf v => [v]
  | node l r => leaves l ++ leaves r

/-- A complete tree of depth `d`. -/
def Complete : ℕ → RTree → Prop
  | 0, leaf _ => True
  | d + 1, node l r => Complete d l ∧ Complete d r
  | _, _ => False

theorem leaves_length : ∀ (d : ℕ) (t : RTree), Complete d t → (leaves t).length = 2 ^ d
  | 0, leaf _, _ => rfl
  | d + 1, node l r, ⟨hl, hr⟩ => by
    simp only [leaves, List.length_append, leaves_length d l hl, leaves_length d r hr, Nat.pow_succ]
    omega

theorem chunk_node (l r : RTree) (h i : ℕ) :
    chunk (node l r) h i = if i < h then chunk l (h / 2) i else chunk r (h / 2) (i - h) := by
  show Exec.natSeq (Nat.div h 2) (fun h' ↦ Bool.rec (motive := fun _ ↦ ℕ)
    (Exec.natSeq (Nat.sub i h) (chunk r h')) (chunk l h' i) (Nat.blt i h)) = _
  simp only [Exec.natSeq_eq]
  by_cases hi : i < h
  · rw [ite_eq_left hi, show Nat.blt i h = true from Nat.blt_eq.mpr hi]; rfl
  · have : Nat.blt i h = false := by rw [Bool.eq_false_iff]; intro hb; exact hi (Nat.blt_eq.mp hb)
    rw [ite_eq_right hi, this]; rfl

/-- **A read is the leaves' entry.** -/
theorem chunk_leaves : ∀ (d : ℕ) (t : RTree), Complete d t → ∀ i < 2 ^ d,
    chunk t (2 ^ d / 2) i = (leaves t).getD i 0
  | 0, leaf v, _, i, hi => by
    have : i = 0 := by omega
    subst this; rfl
  | d + 1, node l r, ⟨hl, hr⟩, i, hi => by
    have hh : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [Nat.pow_succ]; omega
    rw [chunk_node, hh]
    have hll := leaves_length d l hl
    by_cases hi' : i < 2 ^ d
    · rw [ite_eq_left hi', chunk_leaves d l hl i hi', leaves, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    · rw [ite_eq_right hi']
      have hlt : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
      rw [chunk_leaves d r hr _ hlt, leaves, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hll]

/-- **A read inside the tree is its leaf's, past it the last leaf's.** -/
theorem chunk_min : ∀ (d : ℕ) (t : RTree), Complete d t → ∀ i,
    chunk t (2 ^ d / 2) i = (leaves t).getD (min i (2 ^ d - 1)) 0
  | 0, leaf v, _, i => by simp [chunk, leaves]
  | d + 1, node l r, ⟨hl, hr⟩, i => by
    have hh : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [Nat.pow_succ]; omega
    have hll := leaves_length d l hl
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    have hpos := Nat.one_le_two_pow (n := d)
    rw [chunk_node, hh, chunk_min d l hl, chunk_min d r hr, leaves, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases hi : i < 2 ^ d
    · rw [ite_eq_left hi, show min i (2 ^ (d + 1) - 1) = min i (2 ^ d - 1) by omega,
        List.getElem?_append_left (by omega)]
    · rw [ite_eq_right hi, List.getElem?_append_right (by omega), hll,
        show min i (2 ^ (d + 1) - 1) - 2 ^ d = min (i - 2 ^ d) (2 ^ d - 1) by omega]

/-! ## A tree holding a list

A tree holds a list `l` of lanes (`Holds`) when it is complete (`treeOk`), its lanes are `l`'s then
`0`, and a leaf follows `l`'s last. Then every read is `l.getD i 0` (`get_of_holds`), past the tree
too, which reads the last leaf (`chunk_min`). `lanesOk` checks it in one pass over the leaves
(`holds_of_lanesOk`). -/

/-- A complete tree whose left subtree holds `h` leaves, halved at each level (`get`'s reading): a
leaf at `h = 0`, else `h` one or even and both subtrees so at `h / 2`. -/
noncomputable def treeOk : RTree → ℕ → Bool :=
  RTree.rec (motive := fun _ ↦ ℕ → Bool) (fun _ h ↦ Nat.beq h 0)
    (fun _ _ rl rr h ↦ Nat.blt 0 h && (Nat.beq h 1 || Nat.beq h (2 * Nat.div h 2)) && rl (Nat.div h 2) &&
      rr (Nat.div h 2))

/-- The lanes of `l` against the current leaf `x` (`k` lanes left in it) and the leaves `ls` after
it; past `l`, every lane `0` and a leaf after the current one. -/
noncomputable def lanesFrom (w c : ℕ) (l : List ℕ) : ℕ → ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → List ℕ → Bool)
    (fun x _ ls ↦ Nat.beq x 0 && !ls.isEmpty &&
      List.rec (motive := fun _ ↦ Bool) true (fun y _ r ↦ Nat.beq y 0 && r) ls)
    (fun v _ rest x k ls ↦
      Nat.rec (motive := fun _ ↦ Bool)
        (List.rec (motive := fun _ ↦ Bool) false
          (fun x' ls' _ ↦ Nat.beq (Nat.mod x' (Nat.pow 2 w)) v && rest (Nat.shiftRight x' w) (c - 1) ls') ls)
        (fun k _ ↦ Nat.beq (Nat.mod x (Nat.pow 2 w)) v && rest (Nat.shiftRight x w) k ls) k)
    l

/-- **The tree's lanes of `w` bits, in leaves of `c`, are `l`'s**, then `0`, a leaf after `l`'s last. -/
noncomputable def lanesOk (w c : ℕ) (t : RTree) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun x ls _ ↦ lanesFrom w c l x c ls) t.leaves

/-- Lane `i` of the vector whose chunks of `c` lanes of `w` bits are the leaves `Ls`. -/
def leafLane (w c : ℕ) (Ls : List ℕ) (i : ℕ) : ℕ := lane (Ls.getD (i / c) 0) w (i % c)

/-- **A tree holds the list `l`** of lanes of `w` bits in leaves of `c`: it is complete, its lanes
are `l`'s then `0`, and a leaf follows `l`'s last. -/
structure Holds (w c h : ℕ) (t : RTree) (l : List ℕ) : Prop where
  shape : treeOk t h = true
  lanes : ∀ i < c * t.leaves.length, leafLane w c t.leaves i = l.getD i 0
  room : l.length + c ≤ c * t.leaves.length

/-- The current leaf `x` (`k` lanes left) and the leaves `ls` after it are those of `Ls` from lane
`o`: `x`'s lanes are the next `k`, the last of leaf `m`, and `ls` the leaves after `m`. -/
def StreamAt (w c : ℕ) (Ls : List ℕ) (o x k : ℕ) (ls : List ℕ) : Prop :=
  (∀ j < k, lane x w j = leafLane w c Ls (o + j)) ∧
    ∃ m, m < Ls.length ∧ o + k = c * (m + 1) ∧ ls = Ls.drop (m + 1)

private theorem two_pow_half_inj : ∀ {a b : ℕ}, 2 ^ a / 2 = 2 ^ b / 2 → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide), show (2 : ℕ) ^ 0 / 2 = 0 from rfl] at h
    have := Nat.one_le_two_pow (n := b); omega
  | a + 1, 0, h => by
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide), show (2 : ℕ) ^ 0 / 2 = 0 from rfl] at h
    have := Nat.one_le_two_pow (n := a); omega
  | a + 1, b + 1, h => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_div_cancel _ (by decide), Nat.mul_div_cancel _ (by decide)] at h
    rw [Nat.pow_right_injective le_rfl h]

/-- **A tree `treeOk` accepts is complete**, its left subtree holding the leaves `get` halves. -/
theorem treeOk_complete : ∀ (t : RTree) (h : ℕ), treeOk t h = true → ∃ d, Complete d t ∧ h = 2 ^ d / 2
  | leaf _, h, H => by
    have H' : Nat.beq h 0 = true := H
    exact ⟨0, trivial, by rw [Nat.beq_eq] at H'; rw [H']; rfl⟩
  | node l r, h, H => by
    have H' : (Nat.blt 0 h && (Nat.beq h 1 || Nat.beq h (2 * Nat.div h 2)) && treeOk l (Nat.div h 2) &&
        treeOk r (Nat.div h 2)) = true := H
    rw [show Nat.div h 2 = h / 2 from rfl] at H'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at H'
    obtain ⟨⟨⟨h0, h1⟩, hl⟩, hr⟩ := H'
    obtain ⟨dl, cl, el⟩ := treeOk_complete l _ hl
    obtain ⟨dr, cr, er⟩ := treeOk_complete r _ hr
    obtain rfl := two_pow_half_inj (el.symm.trans er)
    refine ⟨dl + 1, ⟨cl, cr⟩, ?_⟩
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    cases dl with
    | zero => rw [show (2 : ℕ) ^ 0 / 2 = 0 from rfl] at el; simp only [pow_zero]; omega
    | succ e =>
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)] at el
      have := Nat.one_le_two_pow (n := e)
      rw [Nat.pow_succ]; omega

private theorem div_mod_of {c m j : ℕ} (hj : j < c) : (c * m + j) / c = m ∧ (c * m + j) % c = j := by
  have hc : 0 < c := by omega
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj]
  exact ⟨rfl, rfl⟩

private theorem getD_of_le {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

private theorem allZero_of {ls : List ℕ}
    (h : List.rec (motive := fun _ ↦ Bool) true (fun y _ r ↦ Nat.beq y 0 && r) ls = true) : ∀ y ∈ ls, y = 0 := by
  induction ls with
  | nil => simp
  | cons y ys ih =>
    have h' : (Nat.beq y 0 && List.rec (motive := fun _ ↦ Bool) true (fun y _ r ↦ Nat.beq y 0 && r) ys) = true := h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h'
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h'.1
    · exact ih h'.2 z hz

variable {w c : ℕ} {Ls : List ℕ}

theorem StreamAt.shift {o x k : ℕ} {ls : List ℕ} (h : StreamAt w c Ls o x (k + 1) ls) :
    StreamAt w c Ls (o + 1) (Nat.shiftRight x w) k ls := by
  obtain ⟨hx, m, hm, ho, hls⟩ := h
  refine ⟨fun j hj ↦ ?_, m, hm, by omega, hls⟩
  rw [show o + 1 + j = o + (j + 1) by omega, ← hx (j + 1) (by omega)]
  exact lane_shiftRight x w j

theorem StreamAt.next {o x x' : ℕ} {ls : List ℕ} (h : StreamAt w c Ls o x 0 (x' :: ls)) :
    StreamAt w c Ls o x' c ls := by
  obtain ⟨-, m, -, ho, hls⟩ := h
  have hlen : m + 1 < Ls.length := by
    have := congrArg List.length hls
    simp only [List.length_cons, List.length_drop] at this
    omega
  refine ⟨fun j hj ↦ ?_, m + 1, hlen, by rw [Nat.mul_succ c (m + 1)]; omega, ?_⟩
  · have hx' : Ls.getD (m + 1) 0 = x' := by
      have := congrArg (List.getD · 0 0) hls
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this.symm
    unfold leafLane
    rw [Nat.add_zero] at ho
    rw [ho, (div_mod_of hj).1, (div_mod_of hj).2, hx']
  · have := congrArg List.tail hls
    rw [List.tail_drop] at this
    exact this

/-- **The stream of lanes**: from a state `StreamAt`, `l`'s lanes are its entries, every lane past
it `0`, and a leaf follows its last. -/
theorem lanesFrom_spec (hc : 0 < c) : ∀ (l : List ℕ) (o x k : ℕ) (ls : List ℕ),
    lanesFrom w c l x k ls = true → StreamAt w c Ls o x k ls →
    (∀ i (hi : i < l.length), leafLane w c Ls (o + i) = l[i]) ∧
      (∀ i, o + l.length ≤ i → i < c * Ls.length → leafLane w c Ls i = 0) ∧ o + l.length + c ≤ c * Ls.length
  | [], o, x, k, ls, h, ⟨hx, m, hm, ho, hls⟩ => by
    have h' : (Nat.beq x 0 && !ls.isEmpty &&
        List.rec (motive := fun _ ↦ Bool) true (fun y _ r ↦ Nat.beq y 0 && r) ls) = true := h
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h'
    obtain ⟨⟨rfl, hne⟩, hz⟩ := h'
    have hz := allZero_of hz
    subst hls
    have hlen : m + 2 ≤ Ls.length := by
      by_contra hc'
      exact hne (List.drop_eq_nil_of_le (by omega))
    have hle := Nat.mul_le_mul_left c hlen
    have hs : c * (m + 2) = c * (m + 1) + c := Nat.mul_succ c (m + 1)
    refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i h1 h2 ↦ ?_, by simp only [List.length_nil]; omega⟩
    simp only [List.length_nil, Nat.add_zero] at h1
    by_cases hi : i < o + k
    · have := hx (i - o) (by omega)
      rw [lane_zero_left, Nat.add_sub_cancel' h1] at this
      exact this.symm
    · have hlt : i / c < Ls.length := (Nat.div_lt_iff_lt_mul hc).2 (by rw [Nat.mul_comm]; exact h2)
      have hq : m + 1 ≤ i / c := (Nat.le_div_iff_mul_le hc).2 (by rw [Nat.mul_comm]; omega)
      have hmem : Ls.getD (i / c) 0 ∈ Ls.drop (m + 1) := by
        rw [List.mem_iff_getElem?]
        refine ⟨i / c - (m + 1), ?_⟩
        rw [List.getElem?_drop, show m + 1 + (i / c - (m + 1)) = i / c by omega, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt]
        rfl
      unfold leafLane
      rw [hz _ hmem, lane_zero_left]
  | v :: l, o, x, k, ls, h, hA => by
    obtain ⟨x1, k1, ls1, hA1, h1⟩ : ∃ x1 k1 ls1, StreamAt w c Ls o x1 (k1 + 1) ls1 ∧
        (Nat.beq (Nat.mod x1 (Nat.pow 2 w)) v && lanesFrom w c l (Nat.shiftRight x1 w) k1 ls1) = true := by
      cases k with
      | zero =>
        cases ls with
        | nil => exact absurd h Bool.false_ne_true
        | cons x' ls' =>
          refine ⟨x', c - 1, ls', ?_, h⟩
          rw [Nat.sub_add_cancel hc]
          exact hA.next
      | succ k => exact ⟨x, k, ls, hA, h⟩
    simp only [Bool.and_eq_true, Nat.beq_eq] at h1
    obtain ⟨hv, hrest⟩ := h1
    obtain ⟨ih1, ih2, ih3⟩ := lanesFrom_spec hc l (o + 1) _ _ ls1 hrest hA1.shift
    simp only [List.length_cons] at ih2 ih3 ⊢
    refine ⟨fun i hi ↦ ?_, fun i h1 h2 ↦ ih2 i (by omega) h2, by omega⟩
    cases i with
    | zero =>
      have := hA1.1 0 (by omega)
      rw [Nat.add_zero, lane_zero_right] at this
      rw [Nat.add_zero, ← this]
      exact hv
    | succ i =>
      rw [show o + (i + 1) = o + 1 + i by omega]
      exact ih1 i (by simpa using hi)

/-- **`lanesOk` checks that a complete tree holds the list.** -/
theorem holds_of_lanesOk (hc : 0 < c) {h : ℕ} {t : RTree} {l : List ℕ} (ht : treeOk t h = true)
    (hl : lanesOk w c t l = true) : Holds w c h t l := by
  unfold lanesOk at hl
  cases hlv : t.leaves with
  | nil => rw [hlv] at hl; exact absurd hl Bool.false_ne_true
  | cons x0 ls0 =>
    rw [hlv] at hl
    have hA0 : StreamAt w c (x0 :: ls0) 0 x0 c ls0 := by
      refine ⟨fun j hj ↦ ?_, 0, by simp, by omega, rfl⟩
      have := div_mod_of (m := 0) hj
      rw [Nat.mul_zero, Nat.zero_add] at this
      unfold leafLane
      rw [Nat.zero_add, this.1, this.2]
      rfl
    obtain ⟨h1, h2, h3⟩ := lanesFrom_spec hc l 0 x0 c ls0 hl hA0
    rw [← hlv] at h1 h2 h3
    refine ⟨ht, fun i hi ↦ ?_, by simpa using h3⟩
    by_cases hil : i < l.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
      simpa using h1 i hil
    · rw [getD_of_le (by omega)]
      exact h2 i (by omega) hi

/-- **A read of a tree holding `l` is `l`'s entry**, `0` past it. -/
theorem get_of_holds (hc : 0 < c) {h : ℕ} {t : RTree} {l : List ℕ} (H : Holds w c h t l) (i : ℕ) :
    get w c h t i = l.getD i 0 := by
  obtain ⟨d, hcomp, hh⟩ := treeOk_complete _ _ H.shape
  have hlen := leaves_length d t hcomp
  have hB := H.lanes
  have hC := H.room
  rw [hlen] at hB hC
  have hpos := Nat.one_le_two_pow (n := d)
  show lane (chunk t h (i / c)) w (i % c) = _
  rw [hh, chunk_min d _ hcomp]
  by_cases hin : i < c * 2 ^ d
  · have hq : i / c < 2 ^ d := (Nat.div_lt_iff_lt_mul hc).2 (by rw [Nat.mul_comm]; exact hin)
    rw [show min (i / c) (2 ^ d - 1) = i / c by omega]
    exact hB i hin
  · have hq : 2 ^ d ≤ i / c := (Nat.le_div_iff_mul_le hc).2 (by rw [Nat.mul_comm]; omega)
    have hs : c * (2 ^ d - 1) + c = c * 2 ^ d := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    have hm : i % c < c := Nat.mod_lt _ hc
    rw [show min (i / c) (2 ^ d - 1) = 2 ^ d - 1 by omega, getD_of_le (l := l) (by omega)]
    have := hB (c * (2 ^ d - 1) + i % c) (by omega)
    unfold leafLane at this
    rw [(div_mod_of hm).1, (div_mod_of hm).2, getD_of_le (l := l) (by omega)] at this
    exact this

end RTree

end

end LeanVM.Guest.Packed
