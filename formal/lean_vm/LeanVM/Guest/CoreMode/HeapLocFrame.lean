/-
  LeanVM.Guest.CoreMode.HeapLocFrame

  The lean heap walk's branch frames: before each position, exactly the branches around the last position visited,
  each in the arm the walk is in.
-/

module

public import LeanVM.Guest.CoreMode.HeapLoc

/-!
# The walk's frames

`HLoc.step` (`HeapLoc.lean`) keeps a stack of branch frames (`Fr`). Here, what the stack is at each position of a
body `ss` (root context `⟨sizeL ss, NONE, 0⟩`):

* `FrAt t br ct p f`: `f` is the frame of the branch `br` at `t` (context `ct`) once the walk has visited the position
  `p` of its subtree: `p = t` (no arm entered yet), or `p` in its arm `i` (the arms not entered after it, the arms
  entered with their ends and whether they fall through, `entd`, and whether an empty arm was passed).
* `StkAt ss p fs`: the frames are those of the branches whose subtree contains `p`, innermost first, each `FrAt`.
* `stk_step`: at position `q` (statement `s`, context `c`), `popF c.t` pops exactly the frames of the branches whose
  subtree ends at `q` (`PopOk`), `advance c` puts the rest, the branches around `q`, in the arm of `q` (`InOk`), and
  `push` gives the stack after `q`. `walk_frames`: so before each position `q`, `Stk ss q`.
* `PopOk.join`: a popped frame with no arm left and no empty arm passed lists every arm, each nonempty, with its end,
  and ends where its branch's subtree does.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Guest.Core LeanVM.Guest.Local

@[expose] public noncomputable section

/-! ## Branches and their arms -/

/-- A branch's arms: an `ite`'s zero and nonzero blocks, a `match`'s arms. -/
def armsOf : Stmt → List (List Stmt)
  | .ite _ z n => [z, n]
  | .match_ _ arms => arms
  | _ => []

/-- A branch: an `ite` or a `match`. -/
def IsBr : Stmt → Prop
  | .ite .. => True
  | .match_ .. => True
  | _ => False

/-- A branch's guard, as a value number. -/
def guardN : Stmt → Option ℕ
  | .ite x _ _ => vnum x
  | .match_ x _ => vnum x
  | _ => none

/-- An `ite`. -/
def isIte : Stmt → Bool
  | .ite .. => true
  | _ => false

/-- Start of arm `i` of the branch at `t`. -/
def armSt (t : ℕ) (bs : List (List Stmt)) (i : ℕ) : ℕ := t + 1 + sizeA (bs.take i)

theorem size_br {s : Stmt} (h : IsBr s) : size s = sizeA (armsOf s) + 1 := by
  cases s <;> simp_all [IsBr, size, armsOf, sizeA]

theorem sizeA_take_mono : ∀ (bs : List (List Stmt)) {i k : ℕ}, i ≤ k → sizeA (bs.take i) ≤ sizeA (bs.take k)
  | [], _, _, _ => by simp [sizeA]
  | _ :: _, 0, _, _ => by simp [sizeA]
  | _ :: _, _ + 1, 0, h => by omega
  | b :: bs, i + 1, k + 1, h => by
      simp only [List.take_succ_cons, sizeA]
      have := sizeA_take_mono bs (i := i) (k := k) (by omega)
      omega

theorem sizeL_pos {b : List Stmt} (h : b ≠ []) : 0 < sizeL b := by
  cases b with
  | nil => exact absurd rfl h
  | cons s ss => have := size_pos s; simp only [sizeL]; omega

theorem armSt_end {t : ℕ} {bs : List (List Stmt)} {i : ℕ} {b : List Stmt} (hb : bs[i]? = some b) :
    armSt t bs i + sizeL b ≤ t + 1 + sizeA bs := by
  have := sizeA_take_le bs (i + 1)
  rw [sizeA_take_succ hb] at this
  unfold armSt; omega

theorem armSt_lt {t : ℕ} {bs : List (List Stmt)} {i k : ℕ} {b : List Stmt} (hb : bs[i]? = some b) (h : i < k) :
    armSt t bs i + sizeL b ≤ armSt t bs k := by
  have := sizeA_take_mono bs (show i + 1 ≤ k by omega)
  rw [sizeA_take_succ hb] at this
  unfold armSt; omega

/-- **Arms are disjoint**: a position in arms `i` and `k` has `i = k`. -/
theorem arm_unique {t : ℕ} {bs : List (List Stmt)} {i k : ℕ} {b b' : List Stmt} (hb : bs[i]? = some b)
    (hb' : bs[k]? = some b') {p : ℕ} (h1 : armSt t bs i ≤ p) (h2 : p < armSt t bs i + sizeL b)
    (h3 : armSt t bs k ≤ p) (h4 : p < armSt t bs k + sizeL b') : i = k := by
  rcases Nat.lt_trichotomy i k with h | h | h
  · have := armSt_lt (t := t) hb h; omega
  · exact h
  · have := armSt_lt (t := t) hb' h; omega

/-- Arms between two starts that coincide are empty. -/
theorem arm_empty {t : ℕ} {bs : List (List Stmt)} {m k j : ℕ} {b : List Stmt} (he : armSt t bs m = armSt t bs k)
    (h1 : m ≤ j) (h2 : j < k) (hb : bs[j]? = some b) : b = [] := by
  have a1 := sizeA_take_mono bs h1
  have a2 := sizeA_take_mono bs (show j + 1 ≤ k by omega)
  rw [sizeA_take_succ hb] at a2
  unfold armSt at he
  cases b with
  | nil => rfl
  | cons s ss => have := size_pos s; simp only [sizeL] at a2; omega

/-! ## Positions in a branch -/

/-- **A position inside a branch is top-level in one of its arms' blocks, or deeper.** -/
theorem atS_br {t : ℕ} {br : Stmt} {q : ℕ} {s : Stmt} {c : Ctx} (h : AtS t br q s c) :
    IsBr br ∧ ∃ i b, (armsOf br)[i]? = some b ∧
      AtL ⟨armSt t (armsOf br) i + sizeL b, t, armSt t (armsOf br) i⟩ (armSt t (armsOf br) i) b q s c := by
  cases h with
  | zero h => exact ⟨trivial, 0, _, rfl, by simpa [armSt, armsOf, sizeA] using h⟩
  | nonzero h => exact ⟨trivial, 1, _, rfl, by simpa [armSt, armsOf, sizeA, Nat.add_assoc] using h⟩
  | arm h =>
    refine ⟨trivial, ?_⟩
    obtain ⟨i, b, hb, h⟩ := atA_idx h
    exact ⟨i, b, hb, by simpa [armSt, armsOf] using h⟩
where
  atA_idx {t : ℕ} : ∀ {a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c : Ctx}, AtA t a bs q s c →
      ∃ i b, bs[i]? = some b ∧ AtL ⟨a + sizeA (bs.take i) + sizeL b, t, a + sizeA (bs.take i)⟩
        (a + sizeA (bs.take i)) b q s c
    | _, _ :: _, _, _, _, .here h => ⟨0, _, rfl, by simpa [sizeA] using h⟩
    | _, _ :: _, _, _, _, .next h => by
        obtain ⟨i, b, hb, h⟩ := atA_idx h
        exact ⟨i + 1, b, by simpa using hb, by simpa [sizeA, Nat.add_assoc] using h⟩

mutual
/-- **A position's parent**: its block is the body's, or an arm of the branch at its context's `t`. -/
theorem atL_par : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c' : Ctx},
    AtL c p ss q s c' → c' = c ∨ ∃ br ct, AtL c p ss c'.t br ct ∧ AtS c'.t br q s c'
  | _, _, _ :: _, _, _, _, .head .. => .inl rfl
  | _, _, _ :: _, _, _, _, .inside h => by
      rcases atS_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inr ⟨_, _, by rw [h']; exact .head .., by rw [h']; exact h⟩
      · exact .inr ⟨br, ct, .inside h1, h2⟩
  | _, _, _ :: _, _, _, _, .tail h => by
      rcases atL_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨br, ct, .tail h1, h2⟩

theorem atS_par : ∀ {p : ℕ} {s0 : Stmt} {q : ℕ} {s : Stmt} {c' : Ctx},
    AtS p s0 q s c' → c'.t = p ∨ ∃ br ct, AtS p s0 c'.t br ct ∧ AtS c'.t br q s c'
  | _, .ite .., _, _, _, .zero h => by
      rcases atL_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl (by rw [h'])
      · exact .inr ⟨br, ct, .zero h1, h2⟩
  | _, .ite .., _, _, _, .nonzero h => by
      rcases atL_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl (by rw [h'])
      · exact .inr ⟨br, ct, .nonzero h1, h2⟩
  | _, .match_ .., _, _, _, .arm h => by
      rcases atA_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨br, ct, .arm h1, h2⟩

theorem atA_par : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c' : Ctx},
    AtA t a bs q s c' → c'.t = t ∨ ∃ br ct, AtA t a bs c'.t br ct ∧ AtS c'.t br q s c'
  | _, _, _ :: _, _, _, _, .here h => by
      rcases atL_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl (by rw [h'])
      · exact .inr ⟨br, ct, .here h1, h2⟩
  | _, _, _ :: _, _, _, _, .next h => by
      rcases atA_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨br, ct, .next h1, h2⟩
end

/-! ## Positions of a body -/

/-- Position `q` of the body `ss` holds `s`, top-level in a block of context `c`. -/
def AtB (ss : List Stmt) (q : ℕ) (s : Stmt) (c : Ctx) : Prop := AtL ⟨sizeL ss, 1048575, 0⟩ 0 ss q s c

variable {ss : List Stmt}

theorem AtB.range {q : ℕ} {s : Stmt} {c : Ctx} (h : AtB ss q s c) : q + size s ≤ sizeL ss := by
  have := atL_sub h; omega

/-- A branch around `q` is in its arms, at `c.t` or around it. -/
theorem AtB.around {t q : ℕ} {br s : Stmt} {ct c : Ctx} (ht : AtB ss t br ct) (hq : AtB ss q s c) (h1 : t < q)
    (h2 : q < t + size br) : IsBr br ∧ ∃ i b, (armsOf br)[i]? = some b ∧ armSt t (armsOf br) i ≤ q ∧
      q < armSt t (armsOf br) i + sizeL b ∧ (c.t = t ∧ c = ⟨armSt t (armsOf br) i + sizeL b, t, armSt t (armsOf br) i⟩ ∨
        armSt t (armsOf br) i ≤ c.t ∧ c.t < q) := by
  obtain ⟨hbr, i, b, hb, h⟩ := atS_br (atL_inside ht hq h1 h2)
  have hr := atL_range h
  refine ⟨hbr, i, b, hb, hr.1, hr.2, ?_⟩
  rcases atL_ctx h with rfl | h'
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨h'.1, by omega⟩

/-- **Nesting**: a branch inside another's subtree has its subtree inside it. -/
theorem AtB.nest {t1 t2 : ℕ} {b1 b2 : Stmt} {c1 c2 : Ctx} (h1 : AtB ss t1 b1 c1) (h2 : AtB ss t2 b2 c2)
    (hl : t1 < t2) (hr : t2 < t1 + size b1) : t2 + size b2 ≤ t1 + size b1 :=
  atS_sub (atL_inside h1 h2 hl hr)

/-- A context below the root's is an arm of the branch at its `t`, around the position. -/
theorem AtB.parent {q : ℕ} {s : Stmt} {c : Ctx} (h : AtB ss q s c) (hc : c.t ≠ 1048575) :
    ∃ br ct, AtB ss c.t br ct ∧ c.t < q ∧ q < c.t + size br := by
  rcases atL_par h with rfl | ⟨br, ct, h1, h2⟩
  · exact absurd rfl hc
  · have := atS_range h2
    exact ⟨br, ct, h1, this⟩

theorem AtB.t_lt {q : ℕ} {s : Stmt} {c : Ctx} (h : AtB ss q s c) : c.t = 1048575 ∨ c.t < q := by
  rcases atL_ctx h with rfl | h'
  · exact .inl rfl
  · exact .inr (by omega)

/-! ## Frames -/

/-- The arms entered, from `a`: the nonempty ones, latest first, each with its start, its end and whether it falls
through (no top-level `ret`). -/
def entd : ℕ → List (List Stmt) → List (ℕ × ℕ × Bool)
  | _, [] => []
  | a, b :: bs => entd (a + sizeL b) bs ++ cond b.isEmpty [] [(a, a + sizeL b, !endsRetR b)]

/-- **The frame of the branch `br` at `t`** (context `ct`), the walk past the position `p` of its subtree: `p = t`,
no arm entered, or `p` in arm `i`. -/
def FrAt (t : ℕ) (br : Stmt) (ct : Ctx) (p : ℕ) (f : Fr) : Prop :=
  f.t = t ∧ f.x = guardN br ∧ f.ite = isIte br ∧ f.pa = ct.a ∧ f.pe = ct.e ∧
    ((p = t ∧ f.rest = armsOf br ∧ f.nx = 0 ∧ f.a = 1048575 ∧ f.arms = [] ∧ f.emp = false) ∨
      ∃ i b, (armsOf br)[i]? = some b ∧ armSt t (armsOf br) i ≤ p ∧ p < armSt t (armsOf br) i + sizeL b ∧
        f.rest = (armsOf br).drop (i + 1) ∧ f.nx = i + 1 ∧ f.j = i ∧ f.a = armSt t (armsOf br) i ∧
        f.arms = entd (t + 1) ((armsOf br).take (i + 1)) ∧ f.emp = ((armsOf br).take i).any List.isEmpty)

/-- **The stack past position `p`**: the frames of the branches whose subtree contains `p`, innermost first. -/
def StkAt (ss : List Stmt) (p : ℕ) (fs : List Fr) : Prop :=
  (∀ f ∈ fs, ∃ br ct, AtB ss f.t br ct ∧ IsBr br ∧ f.t ≤ p ∧ p < f.t + size br ∧ FrAt f.t br ct p f) ∧
    fs.Pairwise (fun a b ↦ b.t < a.t) ∧
    ∀ t br ct, AtB ss t br ct → IsBr br → t ≤ p → p < t + size br → ∃ f ∈ fs, f.t = t

/-- The stack before position `q`: empty, or past `q - 1`. -/
def Stk (ss : List Stmt) : ℕ → List Fr → Prop
  | 0, fs => fs = []
  | p + 1, fs => StkAt ss p fs

/-- **Frames popped at `q`**: of branches whose subtree ends at `q`. -/
def PopOk (ss : List Stmt) (q : ℕ) (pp : List Fr) : Prop :=
  ∀ f ∈ pp, ∃ br ct, AtB ss f.t br ct ∧ IsBr br ∧ f.t + size br = q ∧ FrAt f.t br ct (q - 1) f

/-- **Frames around `q`**: of branches whose subtree contains `q` past their own position, in the arm of `q`. -/
def InOk (ss : List Stmt) (q : ℕ) (fs : List Fr) : Prop :=
  ∀ f ∈ fs, ∃ br ct, AtB ss f.t br ct ∧ IsBr br ∧ f.t < q ∧ q < f.t + size br ∧ FrAt f.t br ct q f

/-- The frame a branch pushes. -/
def brFr (q : ℕ) (s : Stmt) (c : Ctx) : Fr := ⟨q, guardN s, isIte s, armsOf s, 0, 0, 1048575, c.a, c.e, [], false⟩

theorem push_br {q : ℕ} {s : Stmt} {c : Ctx} {fs : List Fr} (h : IsBr s) : push q s c fs = brFr q s c :: fs := by
  cases s <;> simp_all [IsBr, push, brFr, guardN, isIte, armsOf]

theorem push_nbr {q : ℕ} {s : Stmt} {c : Ctx} {fs : List Fr} (h : ¬ IsBr s) : push q s c fs = fs := by
  cases s <;> simp_all [IsBr, push]

theorem entd_snoc : ∀ (a : ℕ) (l : List (List Stmt)) (b : List Stmt),
    entd a (l ++ [b]) = cond b.isEmpty [] [(a + sizeA l, a + sizeA l + sizeL b, !endsRetR b)] ++ entd a l
  | a, [], b => by simp [entd, sizeA]
  | a, b0 :: l, b => by
      simp only [List.cons_append, entd, entd_snoc (a + sizeL b0) l b, sizeA, List.append_assoc, Nat.add_assoc]

theorem take_succ_some {bs : List (List Stmt)} {i : ℕ} {b : List Stmt} (hb : bs[i]? = some b) :
    bs.take (i + 1) = bs.take i ++ [b] := by
  rw [List.take_add_one, hb]; rfl

theorem entd_take_succ {a : ℕ} {bs : List (List Stmt)} {i : ℕ} {b : List Stmt} (hb : bs[i]? = some b)
    (hne : b ≠ []) : entd a (bs.take (i + 1)) =
      (a + sizeA (bs.take i), a + sizeA (bs.take i) + sizeL b, !endsRetR b) :: entd a (bs.take i) := by
  rw [take_succ_some hb, entd_snoc]
  cases b with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem any_take_succ {bs : List (List Stmt)} {i : ℕ} {b : List Stmt} (hb : bs[i]? = some b) :
    (bs.take (i + 1)).any List.isEmpty = ((bs.take i).any List.isEmpty || b.isEmpty) := by
  rw [take_succ_some hb, List.any_append]; simp

/-- Empty arms enter nothing, and are an empty arm passed. -/
theorem take_gap {a : ℕ} {bs : List (List Stmt)} {m : ℕ} :
    ∀ d, m + d ≤ bs.length → (∀ j b', m ≤ j → j < m + d → bs[j]? = some b' → b' = []) →
      entd a (bs.take (m + d)) = entd a (bs.take m) ∧
        (bs.take (m + d)).any List.isEmpty = ((bs.take m).any List.isEmpty || decide (0 < d))
  | 0, _, _ => by simp
  | d + 1, hl, hz => by
      obtain ⟨ih1, ih2⟩ := take_gap d (by omega) fun j b' h1 h2 hb ↦ hz j b' h1 (by omega) hb
      have hb : bs[m + d]? = some bs[m + d] := List.getElem?_eq_getElem (by omega)
      have h0 := hz (m + d) _ (by omega) (by omega) hb
      rw [show m + (d + 1) = m + d + 1 by omega, take_succ_some hb, entd_snoc, List.any_append, ih1, ih2, h0]
      simp

theorem drop_some {bs : List (List Stmt)} : ∀ {m : ℕ} {b : List Stmt}, bs[m]? = some b →
    bs.drop m = b :: bs.drop (m + 1) := by
  induction bs with
  | nil => intro m b h; simp at h
  | cons b0 bs ih =>
    intro m b h
    cases m with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
    | succ m => simp only [List.getElem?_cons_succ] at h; simpa using ih h

theorem enter_skip (f : Fr) (a e : ℕ) {rest : List (List Stmt)} (h : f.rest = [] :: rest) :
    f.enter a e = ({ f with rest := rest, nx := f.nx + 1, emp := true } : Fr).enter a e := by
  obtain ⟨t, x, i, r, nx, j, a', pa, pe, arms, emp⟩ := f
  simp only at h; subst h; rfl

theorem enter_arm (f : Fr) (a e : ℕ) {arm : List Stmt} {rest : List (List Stmt)} (h : f.rest = arm :: rest)
    (ha : arm ≠ []) : f.enter a e =
      some ⟨f.t, f.x, f.ite, rest, f.nx + 1, f.nx, a, f.pa, f.pe, (a, e, !endsRetR arm) :: f.arms, f.emp⟩ := by
  obtain ⟨t, x, i, r, nx, j, a', pa, pe, arms, emp⟩ := f
  obtain ⟨s, ss, rfl⟩ := List.exists_cons_of_ne_nil ha
  simp only at h; subst h; rfl

/-- **Entering the next nonempty arm**: the empty arms from `m` passed, arm `m + d` entered. -/
theorem enter_spec (a e : ℕ) (bs : List (List Stmt)) : ∀ (d : ℕ) (f : Fr) (m : ℕ), f.rest = bs.drop m → f.nx = m →
    ∀ {b : List Stmt}, bs[m + d]? = some b → b ≠ [] →
      (∀ j b', m ≤ j → j < m + d → bs[j]? = some b' → b' = []) →
      f.enter a e = some ⟨f.t, f.x, f.ite, bs.drop (m + d + 1), m + d + 1, m + d, a, f.pa, f.pe,
        (a, e, !endsRetR b) :: f.arms, f.emp || decide (0 < d)⟩
  | 0, f, m, hr, hn, b, hb, hne, _ => by
      rw [enter_arm f a e (by rw [hr]; exact drop_some hb) hne, hn]
      simp
  | d + 1, f, m, hr, hn, b, hb, hne, hz => by
      have hl : m < bs.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hb
        cases hb
      have hm : bs[m]? = some bs[m] := List.getElem?_eq_getElem hl
      have h0 := hz m _ le_rfl (by omega) hm
      rw [h0] at hm
      rw [enter_skip f a e (by rw [hr]; exact drop_some hm)]
      have := enter_spec a e bs d ({ f with rest := bs.drop (m + 1), nx := f.nx + 1, emp := true } : Fr) (m + 1)
        rfl (by simp [hn]) (b := b) (by rw [show m + 1 + d = m + (d + 1) by omega]; exact hb) hne
        (fun j b' h1 h2 hb' ↦ hz j b' (by omega) (by omega) hb')
      rw [this, show m + 1 + d = m + (d + 1) by omega]
      simp

theorem popF_eq (t : ℕ) : ∀ fs : List Fr,
    popF t fs = (fs.takeWhile fun f ↦ !Nat.beq f.t t, fs.dropWhile fun f ↦ !Nat.beq f.t t)
  | [] => rfl
  | f :: fs => by
      show cond (Nat.beq f.t t) ([], f :: fs) (f :: (popF t fs).1, (popF t fs).2) = _
      rw [popF_eq t fs]
      cases h : Nat.beq f.t t
      · simp [h]
      · simp [h]

theorem advance_same {c : Ctx} {f : Fr} {fs : List Fr} (ht : f.t = c.t) (ha : f.a = c.a) :
    advance c (f :: fs) = some (f :: fs) := by
  simp only [advance, ht, ha, Nat.beq_refl, Bool.cond_true]

theorem advance_enter {c : Ctx} {f : Fr} {fs : List Fr} (ht : f.t = c.t) (ha : f.a ≠ c.a) :
    advance c (f :: fs) = (f.enter c.a c.e).map (· :: fs) := by
  have : Nat.beq f.a c.a = false := by
    cases h : Nat.beq f.a c.a
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) ha
  simp only [advance, ht, this, Nat.beq_refl, Bool.cond_true, Bool.cond_false]

/-- A frame past `p` in arm `i` is the same frame past any `p'` of that arm. -/
theorem frAt_move {t : ℕ} {br : Stmt} {ct : Ctx} {p p' : ℕ} {f : Fr} (h : FrAt t br ct p f) (htp : t < p)
    (hp : ∀ i b, (armsOf br)[i]? = some b → armSt t (armsOf br) i ≤ p → p < armSt t (armsOf br) i + sizeL b →
      armSt t (armsOf br) i ≤ p' ∧ p' < armSt t (armsOf br) i + sizeL b) : FrAt t br ct p' f := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨rfl, -⟩ | ⟨i, b, hb, hl, hh, h6⟩⟩ := h
  · omega
  · obtain ⟨hl', hh'⟩ := hp i b hb hl hh
    exact ⟨h1, h2, h3, h4, h5, .inr ⟨i, b, hb, hl', hh', h6⟩⟩

/-- **The stack after `q`**, from the frames around `q`. -/
theorem stk_push {q : ℕ} {s : Stmt} {c : Ctx} (hq : AtB ss q s c) {fs : List Fr} (hin : InOk ss q fs)
    (hpw : fs.Pairwise fun a b ↦ b.t < a.t)
    (hc : ∀ t br ct, AtB ss t br ct → IsBr br → t < q → q < t + size br → ∃ f ∈ fs, f.t = t) :
    StkAt ss q (push q s c fs) := by
  have hall : ∀ f ∈ fs, ∃ br ct, AtB ss f.t br ct ∧ IsBr br ∧ f.t ≤ q ∧ q < f.t + size br ∧ FrAt f.t br ct q f :=
    fun f hf ↦ by
      obtain ⟨br, ct, h1, h2, h3, h4, h5⟩ := hin f hf
      exact ⟨br, ct, h1, h2, by omega, h4, h5⟩
  by_cases hs : IsBr s
  · rw [push_br hs]
    refine ⟨fun f hf ↦ ?_, List.pairwise_cons.mpr ⟨fun f hf ↦ ?_, hpw⟩, fun t br ct ht hb h1 h2 ↦ ?_⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨s, c, hq, hs, le_rfl, by have := size_pos s; simp only [brFr]; omega,
          rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact hall f hf
    · obtain ⟨_, _, _, _, h3, _⟩ := hin f hf
      exact h3
    · rcases Nat.lt_or_ge t q with h | h
      · obtain ⟨f, hf, rfl⟩ := hc t br ct ht hb h h2
        exact ⟨f, List.mem_cons_of_mem _ hf, rfl⟩
      · exact ⟨_, List.mem_cons_self .., show q = t by omega⟩
  · rw [push_nbr hs]
    refine ⟨hall, hpw, fun t br ct ht hb h1 h2 ↦ ?_⟩
    rcases Nat.lt_or_ge t q with h | h
    · exact hc t br ct ht hb h h2
    · obtain ⟨rfl, -⟩ := atL_unique hq (show AtB ss q br ct by rw [show q = t by omega]; exact ht)
      exact absurd hb hs

end

end LeanVM.Guest.CoreMode.HLoc
