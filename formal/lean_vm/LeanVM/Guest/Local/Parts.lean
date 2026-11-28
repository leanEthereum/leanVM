/-
  LeanVM.Guest.Local.Parts

  What the local check's walk of a body gives, from the whole body's fold or from parts of it
  checked separately: at every position, its step taken from a state that is its block's.
-/

module

public import LeanVM.Guest.Local.Check

/-!
# A body's walk, whole or in parts

The walk's state names the current block (`St.b`), its range and its context. The initial state
of the body (`bodyOk`) and of each part (`stAt`) name block `0` with the body's context, which the
walk trusts; every other state comes from `enter`, which reads the block's record and compares its
context. So, block `0`'s context being the body's (`hroot`), every state the walk steps from is
**its block's** (`LCert.Good`: the block is the layout's, the context and range its record's):
`enter_good`, `pop_good`, `step_good`.

`LCert.Steps D F c p ss` is what the soundness walk reads of the check: at each position of `ss`
(`AtL`), the step is taken from a good state. `steps_of_fold`: a fold that returns gives it, every
position being visited (`atL_exists`, positions are contiguous). `steps_of_bodyOk` for the whole
body, `steps_of_partOk` for a part from its starting state (`stAt_good`), and
`steps_of_parts` for parts covering the body (`partsCover`, decided: consecutive pieces
`(body.drop i).take (j - i)`, each starting at the position the last ended at; the parts' arm
ends `nb` need no check, an arm's end being checked where it is popped). A part's state at its
start is not the whole fold's (a different block may be current, a chunk of records split
differently), so the parts compose into the per-position facts, not into the fold's value.
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest.Core

@[expose] public section

/-- A walk state that is its block's: in the layout, its context and range the block's record's. -/
def LCert.Good (D : LCert) (st : LCert.St) : Prop :=
  st.b < D.lay.nb ∧ (D.lay.blk st.b).ctx = st.c ∧ st.cs = (D.lay.blk st.b).cs ∧ st.ce = (D.lay.blk st.b).ce

/-- **What the walk shows of a block's positions**: each one's step, from a good state. -/
def LCert.Steps (D : LCert) (F : Exec.Facts) (c : Ctx) (p : ℕ) (ss : List Stmt) : Prop :=
  ∀ q s c', AtL c p ss q s c' → ∃ st st', D.Good st ∧ D.step F st q s c' = some st'

/-- Parts `(i, j, p, pN, nb)` of a body: the top-level statements `[i, j)`, from position `p` to `pN`,
each starting where the last ended, from statement `i` and position `p` to statement `len`. -/
def partsCover : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → Bool
  | i, _, [], len => Nat.beq i len
  | i, p, t :: ts, len => Nat.beq t.1 i && Nat.ble i t.2.1 && Nat.beq t.2.2.1 p && partsCover t.2.1 t.2.2.2.1 ts len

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
    refine ⟨⟨hb, ?_, rfl, rfl⟩, rfl, rfl⟩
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
      cases h; exact hst
  | succ k =>
    simp only [LCert.pop, seqN_eq] at h
    cases h; exact hst

theorem cross_good {st st' : LCert.St} {q : ℕ} (h : D.cross st q = some st') :
    st'.b = st.b ∧ st'.c = st.c ∧ st'.cs = st.cs ∧ st'.ce = st.ce := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, ax, ak, ar⟩ := st
  cases cr with
  | nil => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons r rs =>
    simp only [LCert.cross, Bool.cond_eq_ite, Nat.beq_eq, seqN_eq] at h
    split_ifs at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem enter_cross_good {st st2 : LCert.St} (hst : D.Good st) {b : ℕ} {c : Ctx} {y q : ℕ}
    (he : D.enter st b c y q = some st2) {st3 : LCert.St} (hc : D.cross st2 q = some st3) :
    D.Good st3 ∧ st3.c = c := by
  obtain ⟨hg, -, hcc⟩ := enter_good hst he
  obtain ⟨h1, h2, h3, h4⟩ := cross_good hc
  exact ⟨⟨h1 ▸ hg.1, by rw [h1, h2]; exact hg.2.1, by rw [h3, h1]; exact hg.2.2.1, by rw [h4, h1]; exact hg.2.2.2⟩,
    h2.trans hcc⟩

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
    obtain ⟨b, cs, ce, c, dl, lo', ci, cr, ax, ak, ar⟩ := st3
    exact ⟨hg, hcc⟩

end Good

/-! ## The walk's positions -/

section Steps

variable {D : LCert} {F : Exec.Facts}

/-- **A fold that returns takes every position's step from a good state.** -/
theorem steps_of_fold {ss : List Stmt} {c : Ctx} {p : ℕ} {st : LCert.St} {es : List ℕ} {x : FoldR LCert.St}
    (hst : D.Good st) (h : foldL (D.step F) ss c p st es = some x) : D.Steps F c p ss := by
  obtain ⟨-, f, hf0, -, hf⟩ := foldL_spec ss h
  have hg : ∀ i, i ≤ sizeL ss → D.Good (f (p + i)) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.add_zero, hf0]; exact hst
    | succ i ih =>
      intro hi
      obtain ⟨s, c', hat⟩ := atL_exists ss c p (p + i) (by omega) (by omega)
      exact (step_good (ih (by omega)) (hf _ _ _ hat)).1
  intro q s c' hat
  have hr := atL_range hat
  refine ⟨f q, f (q + 1), ?_, hf q s c' hat⟩
  have := hg (q - p) (by omega)
  rwa [show p + (q - p) = q by omega] at this

/-- Block `0`'s context is the body's. -/
@[expose] def RootOk (D : LCert) (n : ℕ) : Prop := 0 < D.lay.nb ∧ (D.lay.blk 0).ctx = ⟨n, 0, 0⟩

theorem option_rec_some {α : Type} {g : α → Bool} {o : Option α}
    (h : Option.rec (motive := fun _ ↦ Bool) false g o = true) : ∃ x, o = some x ∧ g x = true := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some x => exact ⟨x, rfl, h⟩

/-- **The whole body's check.** -/
theorem steps_of_bodyOk {cf : Fn} (hroot : RootOk D (sizeL cf.body)) (h : D.bodyOk F cf = true) :
    D.Steps F ⟨sizeL cf.body, 0, 0⟩ 0 cf.body := by
  simp only [LCert.bodyOk, seqN_eq] at h
  obtain ⟨x, hx, -⟩ := option_rec_some h
  refine steps_of_fold ?_ hx
  exact ⟨hroot.1, hroot.2, rfl, rfl⟩

/-- A part's starting state is block `0`'s. -/
theorem stAt_good {n : ℕ} (hroot : RootOk D n) (p : ℕ) : D.Good (D.stAt ⟨n, 0, 0⟩ p) := by
  unfold LCert.stAt
  simp only [seqN_eq]
  generalize D.stmtS.drop (Nat.div p stmtC) = l
  cases l with
  | nil => exact ⟨hroot.1, hroot.2, rfl, rfl⟩
  | cons x xs =>
    cases Nat.beq (p % stmtC) 0
    · exact ⟨hroot.1, hroot.2, rfl, rfl⟩
    · exact ⟨hroot.1, hroot.2, rfl, rfl⟩

/-- **A part's check**: its positions' steps, and its end. -/
theorem steps_of_partOk {n : ℕ} (hroot : RootOk D n) {ss : List Stmt} {p pN nb : ℕ}
    (h : D.partOk F ss n p pN nb = true) : D.Steps F ⟨n, 0, 0⟩ p ss ∧ pN = p + sizeL ss := by
  simp only [LCert.partOk] at h
  obtain ⟨x, hf, hx⟩ := option_rec_some h
  have hx' : x.1 = pN := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ ▸ hx).1
  exact ⟨steps_of_fold (stAt_good hroot p) hf, by rw [← hx']; exact (foldL_spec ss hf).1⟩

theorem steps_append {c : Ctx} {p : ℕ} {l1 l2 : List Stmt} (h1 : D.Steps F c p l1)
    (h2 : D.Steps F c (p + sizeL l1) l2) : D.Steps F c p (l1 ++ l2) := by
  intro q s c' hat
  rcases atL_append l1 hat with h | h
  · exact h1 q s c' h
  · exact h2 q s c' h

/-- **Parts covering the body**: from statement `i` at position `p` on. -/
theorem steps_of_parts {body : List Stmt} {n : ℕ} (hroot : RootOk D n) :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i p : ℕ), partsCover i p ts body.length = true →
      (∀ t ∈ ts, D.partOk F ((body.drop t.1).take (t.2.1 - t.1)) n t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) →
      D.Steps F ⟨n, 0, 0⟩ p (body.drop i)
  | [], i, p, hc, _ => by
    simp only [partsCover, Nat.beq_eq] at hc
    subst hc
    rw [List.drop_length]
    intro q s c' hat
    nomatch hat
  | t :: ts, i, p, hc, hall => by
    obtain ⟨i', j, p', pN, nb⟩ := t
    simp only [partsCover, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
    obtain ⟨⟨⟨rfl, hij⟩, rfl⟩, hc⟩ := hc
    obtain ⟨hs, hpN⟩ := steps_of_partOk hroot (hall _ List.mem_cons_self)
    have ih := steps_of_parts hroot ts j pN hc (fun t ht ↦ hall t (List.mem_cons_of_mem _ ht))
    have e : body.drop i' = (body.drop i').take (j - i') ++ body.drop j := by
      conv_lhs => rw [← List.take_append_drop (j - i') (body.drop i')]
      rw [List.drop_drop]
      congr 2
      omega
    rw [e]
    exact steps_append hs (hpN ▸ ih)

/-- **The parts of a body, covering it from its start, give its positions' steps.** -/
theorem steps_of_cuts {cf : Fn} (hroot : RootOk D (sizeL cf.body)) {ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hc : partsCover 0 0 ts cf.body.length = true)
    (hall : ∀ t ∈ ts, D.partOk F ((cf.body.drop t.1).take (t.2.1 - t.1)) (sizeL cf.body) t.2.2.1 t.2.2.2.1
      t.2.2.2.2 = true) : D.Steps F ⟨sizeL cf.body, 0, 0⟩ 0 cf.body := by
  have := steps_of_parts hroot ts 0 0 hc hall
  rwa [List.drop_zero] at this

end Steps

end

end LeanVM.Guest.Local
