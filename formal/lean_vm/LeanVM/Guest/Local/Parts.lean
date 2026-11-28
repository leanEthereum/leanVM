/-
  LeanVM.Guest.Local.Parts

  The local check's walk states are their blocks': the body's and each part's first state, and
  every state a step leaves.
-/

module

public import LeanVM.Guest.Local.Check

/-!
# The walk's states

The walk's state names the current block (`St.b`), its range and its context. The initial state
of the body (`bodyOk`) and of each part (`stAt`) name block `0` with the body's context, which the
walk trusts; every other state comes from `enter`, which reads the block's record and compares its
context. So, block `0`'s context being the body's (`hroot`), every state the walk steps from is
**its block's** (`LCert.Good`: the block is the layout's, the context and range its record's):
`enter_good`, `pop_good`, `step_good`, and a part's first state (`stAt_good`). Positions are
contiguous (`atL_exists`), so a walk that returns visits each.
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest.Core

@[expose] public section

/-- A walk state that is its block's: in the layout, its context, range and deadline the block's. -/
structure LCert.Good (D : LCert) (st : LCert.St) : Prop where
  blk : st.b < D.lay.nb
  ctx : (D.lay.blk st.b).ctx = st.c
  cs : st.cs = (D.lay.blk st.b).cs
  ce : st.ce = (D.lay.blk st.b).ce
  dl : st.dl = xDl (D.ext st.b)

end

public section

/-! ## Positions are contiguous -/

mutual
theorem atL_exists : ∀ (ss : List Stmt) (c : Ctx) (p q : ℕ), p ≤ q → q < p + sizeL ss →
    ∃ s c', AtL c p ss q s c'
  | [], _, p, q, _, h2 => by simp only [sizeL] at h2; omega
  | s :: ss, c, p, q, h1, h2 => by
    by_cases hq : q = p
    · subst hq; exact ⟨s, c, .head c q s ss⟩
    · by_cases hq2 : q < p + size s
      · obtain ⟨s', c', h⟩ := atS_exists s p q (by omega) hq2
        exact ⟨s', c', .inside h⟩
      · obtain ⟨s', c', h⟩ := atL_exists ss c (p + size s) q (by omega) (by simp only [sizeL] at h2; omega)
        exact ⟨s', c', .tail h⟩
theorem atS_exists : ∀ (s : Stmt) (p q : ℕ), p < q → q < p + size s → ∃ s' c', AtS p s q s' c'
  | .ite x z n, p, q, h1, h2 => by
    simp only [size] at h2
    by_cases hz : q < p + 1 + sizeL z
    · obtain ⟨s', c', h⟩ := atL_exists z ⟨p + 1 + sizeL z, p, p + 1⟩ (p + 1) q (by omega) hz
      exact ⟨s', c', .zero h⟩
    · obtain ⟨s', c', h⟩ := atL_exists n ⟨p + 1 + sizeL z + sizeL n, p, p + 1 + sizeL z⟩ (p + 1 + sizeL z) q
        (by omega) (by omega)
      exact ⟨s', c', .nonzero h⟩
  | .match_ x arms, p, q, h1, h2 => by
    simp only [size] at h2
    obtain ⟨s', c', h⟩ := atA_exists arms p (p + 1) q (by omega) (by omega)
    exact ⟨s', c', .arm h⟩
  | .atom _, p, q, h1, h2 => by simp only [size] at h2; omega
  | .call .., p, q, h1, h2 => by simp only [size] at h2; omega
  | .callIf .., p, q, h1, h2 => by simp only [size] at h2; omega
  | .dispatch .., p, q, h1, h2 => by simp only [size] at h2; omega
  | .ret _, p, q, h1, h2 => by simp only [size] at h2; omega
theorem atA_exists : ∀ (bs : List (List Stmt)) (t a q : ℕ), a ≤ q → q < a + sizeA bs →
    ∃ s c, AtA t a bs q s c
  | [], _, a, q, _, h2 => by simp only [sizeA] at h2; omega
  | b :: bs, t, a, q, h1, h2 => by
    by_cases hb : q < a + sizeL b
    · obtain ⟨s, c, h⟩ := atL_exists b ⟨a + sizeL b, t, a⟩ a q h1 hb
      exact ⟨s, c, .here h⟩
    · obtain ⟨s, c, h⟩ := atA_exists bs t (a + sizeL b) q (by omega) (by simp only [sizeA] at h2; omega)
      exact ⟨s, c, .next h⟩
end

theorem atL_append {c : Ctx} {l2 : List Stmt} {q : ℕ} {s' : Stmt} {c' : Ctx} :
    ∀ (l1 : List Stmt) {p : ℕ}, AtL c p (l1 ++ l2) q s' c' → AtL c p l1 q s' c' ∨ AtL c (p + sizeL l1) l2 q s' c'
  | [], p, h => .inr (by simpa [sizeL] using h)
  | s :: l1, p, h => by
    rw [List.cons_append] at h
    cases h with
    | head => exact .inl (.head ..)
    | inside h => exact .inl (.inside h)
    | tail h =>
      rcases atL_append l1 h with h | h
      · exact .inl (.tail h)
      · right
        have e : p + size s + sizeL l1 = p + sizeL (s :: l1) := by simp only [sizeL]; omega
        rwa [e] at h

/-- **Statements of one block are disjoint**: an earlier one ends by a later one's position. -/
theorem atL_disjoint {c : Ctx} {p : ℕ} {ss : List Stmt} {t q : ℕ} {s s' : Stmt} {d : Ctx}
    (ht : AtL c p ss t s d) (hq : AtL c p ss q s' d) (hd : d.a ≤ t) (htq : t < q) : t + size s ≤ q := by
  by_contra h
  obtain ⟨s2, d2, h2⟩ := atS_exists s t q htq (by omega)
  have he := (atL_unique (atL_lift ht h2) hq).2
  have := atS_ctx h2
  rw [he] at this
  omega

/-! ## Good states -/

section Good

variable {D : LCert}

theorem enter_good {st st' : LCert.St} (hst : D.Good st) {b : ℕ} {c : Ctx} {y q : ℕ}
    (h : D.enter st b c y q = some st') : D.Good st' ∧ st'.b = b ∧ st'.c = c := by
  obtain ⟨b0, cs0, ce0, ⟨e0, t0, a0⟩, dl0, lo0, ci, cr, ax, ak, ar⟩ := st
  obtain ⟨e, t, a⟩ := c
  simp only [LCert.enter, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, seqN_eq] at h
  split_ifs at h with h1 h2 h3
  · obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h1
    cases h
    exact ⟨hst, rfl, rfl⟩
  · obtain ⟨lo, -, h⟩ := bindO_eq_some h
    split_ifs at h
    cases h
    obtain ⟨⟨⟨hb, he⟩, ht⟩, ha⟩ := h3
    refine ⟨⟨hb, ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
    show Ctx.mk _ _ _ = _
    rw [he, ht, ha]

theorem pop_good {st st' : LCert.St} {y : ℕ} (hst : D.Good st) (h : LCert.pop st = some (y, st')) : D.Good st' := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, ax, ak, ar⟩ := st
  cases ak with
  | zero =>
    cases ar with
    | nil => cases h
    | cons x xs =>
      simp only [LCert.pop, seqN_eq] at h
      cases h; exact ⟨hst.1, hst.2, hst.3, hst.4, hst.5⟩
  | succ k =>
    simp only [LCert.pop, seqN_eq] at h
    cases h; exact ⟨hst.1, hst.2, hst.3, hst.4, hst.5⟩

theorem cross_good {st st' : LCert.St} {q : ℕ} (h : D.cross st q = some st') :
    st'.b = st.b ∧ st'.c = st.c ∧ st'.cs = st.cs ∧ st'.ce = st.ce ∧ st'.dl = st.dl := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, ax, ak, ar⟩ := st
  cases cr with
  | nil => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons r rs =>
    simp only [LCert.cross, Bool.cond_eq_ite, Nat.beq_eq, seqN_eq] at h
    split_ifs at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem enter_cross_good {st st2 : LCert.St} (hst : D.Good st) {b : ℕ} {c : Ctx} {y q : ℕ}
    (he : D.enter st b c y q = some st2) {st3 : LCert.St} (hc : D.cross st2 q = some st3) :
    D.Good st3 ∧ st3.c = c := by
  obtain ⟨hg, -, hcc⟩ := enter_good hst he
  obtain ⟨h1, h2, h3, h4, h5⟩ := cross_good hc
  exact ⟨⟨h1 ▸ hg.blk, by rw [h1, h2]; exact hg.ctx, by rw [h3, h1]; exact hg.cs, by rw [h4, h1]; exact hg.ce,
    by rw [h5, h1]; exact hg.dl⟩, h2.trans hcc⟩

/-- **A step keeps the state its block's.** -/
theorem step_good {F : Exec.Facts} {st st' : LCert.St} {q : ℕ} {s : Stmt} {c : Ctx} (hst : D.Good st)
    (h : D.step F st q s c = some st') : D.Good st' ∧ st'.c = c := by
  unfold LCert.step at h
  obtain ⟨⟨y, st1⟩, hp, h⟩ := bindO_eq_some h
  have h1 := pop_good hst hp
  cases s with
  | atom a =>
    simp only [Bool.cond_eq_ite] at h
    split_ifs at h with h0
    obtain ⟨st2, he, h⟩ := bindO_eq_some h
    obtain ⟨st3, hc, h⟩ := bindO_eq_some h
    cases hb : (D.atomOk F (AtomRec.ofNat y) st3.cs st3.lim a && D.lastOk st3 q st3.lo)
    · rw [hb] at h; cases h
    · rw [hb] at h; cases h; exact enter_cross_good h1 he hc
  | _ =>
    simp only [Bool.cond_eq_ite] at h
    split_ifs at h with h0
    obtain ⟨st2, he, h⟩ := bindO_eq_some h
    obtain ⟨st3, hc, h⟩ := bindO_eq_some h
    obtain ⟨lo, -, h⟩ := bindO_eq_some h
    cases h
    obtain ⟨hg, hcc⟩ := enter_cross_good h1 he hc
    exact ⟨⟨hg.1, hg.2, hg.3, hg.4, hg.5⟩, hcc⟩

end Good

/-! ## The walk's positions -/

section Root

variable {D : LCert} {F : Exec.Facts}

/-- Block `0`'s context is the body's. -/
@[expose] def RootOk (D : LCert) (n : ℕ) : Prop := 0 < D.lay.nb ∧ (D.lay.blk 0).ctx = ⟨n, 0, 0⟩

theorem option_rec_some {α : Type} {g : α → Bool} {o : Option α}
    (h : Option.rec (motive := fun _ ↦ Bool) false g o = true) : ∃ x, o = some x ∧ g x = true := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some x => exact ⟨x, rfl, h⟩

/-- A part's starting state is block `0`'s. -/
theorem stAt_good {n : ℕ} (hroot : RootOk D n) (p : ℕ) : D.Good (D.stAt ⟨n, 0, 0⟩ p) := by
  unfold LCert.stAt
  simp only [seqN_eq]
  generalize D.stmtS.drop (Nat.div p stmtC) = l
  cases l with
  | nil => exact ⟨hroot.1, hroot.2, rfl, rfl, rfl⟩
  | cons x xs =>
    cases Nat.beq (p % stmtC) 0
    · exact ⟨hroot.1, hroot.2, rfl, rfl, rfl⟩
    · exact ⟨hroot.1, hroot.2, rfl, rfl, rfl⟩

end Root

end

end LeanVM.Guest.Local
