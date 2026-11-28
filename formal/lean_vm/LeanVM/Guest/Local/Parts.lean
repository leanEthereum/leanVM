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

/-- **A context holding a later position holds that position's context**: the context `d` of `q`
ends by the context `c0` of a position `q0 ≤ q` before `c0`'s end. -/
theorem atL_ctx_le {c : Ctx} {p : ℕ} {ss : List Stmt} (hca : c.a ≤ p) (hc : c.e = p + sizeL ss) {q0 q : ℕ}
    {s0 s : Stmt} {c0 d : Ctx} (h0 : AtL c p ss q0 s0 c0) (h : AtL c p ss q s d) (hq : q0 ≤ q) (hq' : q < c0.e) :
    d.e ≤ c0.e := by
  obtain ⟨l, hpos, he⟩ := atL_rest hca h0
  have hend : q0 + sizeL l = c0.e := he.elim (·.2) fun ⟨e1, e2⟩ ↦ by subst e1; rw [hc]; exact e2
  clear he h0
  revert hq hpos hend
  induction l generalizing q0 with
  | nil => intro hq _ hend; simp only [sizeL] at hend; omega
  | cons r l ih =>
    intro hq hpos hend
    have hr := hpos 0 (by simp)
    simp only [List.take_zero, sizeL, Nat.add_zero, List.getElem_cons_zero] at hr
    by_cases hin : q < q0 + size r
    · rcases Nat.eq_or_lt_of_le hq with rfl | hlt
      · rw [(atL_unique hr h).2]
      · obtain ⟨s', d', hS⟩ := atS_exists r q0 q hlt hin
        rw [← (atL_unique (atL_lift hr hS) h).2]
        have := atS_ctx hS
        simp only [sizeL] at hend
        omega
    · refine ih (q0 := q0 + size r) (by omega) (fun k hk ↦ ?_) (by simp only [sizeL] at hend; omega)
      have := hpos (k + 1) (by simpa using hk)
      rwa [List.take_succ_cons, sizeL, ← Nat.add_assoc, List.getElem_cons_succ] at this

/-! ## Good states -/

section Good

variable {D : LCert}

theorem enter_good {st st' : LCert.St} (hst : D.Good st) {b : ℕ} {c : Ctx} {y q : ℕ}
    (h : D.enter st b c y q = some st') : D.Good st' ∧ st'.b = b ∧ st'.c = c := by
  obtain ⟨b0, cs0, ce0, ⟨e0, t0, a0⟩, dl0, lo0, ci, cr, pb, tl, ax, ak, ar⟩ := st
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
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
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
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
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

/-- The state with the run at `lo`, the bounds `pb`, the tail position `tl`, keeps its block. -/
theorem set_eq (st : LCert.St) (lo : ℕ) (pb) (tl : ℕ) :
    (st.set lo pb tl).b = st.b ∧ (st.set lo pb tl).c = st.c ∧ (st.set lo pb tl).cs = st.cs ∧
      (st.set lo pb tl).ce = st.ce ∧ (st.set lo pb tl).dl = st.dl ∧ (st.set lo pb tl).lo = lo ∧
      (st.set lo pb tl).cr = st.cr ∧ (st.set lo pb tl).pb = pb ∧ (st.set lo pb tl).tl = tl ∧
      (st.set lo pb tl).ax = st.ax ∧ (st.set lo pb tl).ak = st.ak ∧ (st.set lo pb tl).ar = st.ar ∧
      (st.set lo pb tl).ci = st.ci := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem LCert.Good.set {st : LCert.St} (h : D.Good st) (lo : ℕ) (pb) (tl : ℕ) :
    D.Good (st.set lo pb tl) := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := set_eq st lo pb tl
  exact ⟨e1 ▸ h.blk, by rw [e1, e2]; exact h.ctx, by rw [e3, e1]; exact h.cs, by rw [e4, e1]; exact h.ce,
    by rw [e5, e1]; exact h.dl⟩

theorem guard_some {α : Type} {p : Bool} {x : Option α} {y : α} (h : (bif p then none else x) = some y) :
    p = false ∧ x = some y := by
  cases p
  · exact ⟨rfl, h⟩
  · cases h

theorem cond_some {α : Type} {p : Bool} {x : Option α} {y : α} (h : (bif p then x else none) = some y) :
    p = true ∧ x = some y := by
  cases p
  · cases h
  · exact ⟨rfl, h⟩

/-- **What a step does**: pops the record `y` of position `q`, the position due next (`St.tl`) none,
after `q`, or `q` with a `ret []` or a chained `match` there, then checks an atom (entering its
block, crossing a cut) or a control statement (likewise, then resuming at `lo`, the bounds and the
position due next set). -/
theorem step_spec {G : Check.Glob} {C : Check.Cert} {st st' : LCert.St} {q : ℕ} {s : Stmt} {c : Ctx}
    (h : D.step G C st q s c = some st') : ∃ y st1, LCert.pop st = some (y, st1) ∧
      ((st1.tl = 0 ∨ q < st1.tl) ∨ st1.tl = q ∧ (LCert.retNil s = true ∨ rCtl y = 1 ∧ sKind y = 7)) ∧
      ((∃ a st2, s = .atom a ∧ rCtl y = 0 ∧ D.enter st1 (AtomRec.ofNat y).blk c y q = some st2 ∧
          D.cross st2 q = some st' ∧
          D.atomOk C.facts (AtomRec.ofNat y) st'.cs (D.lim st') a = true ∧ D.lastOk st' q st'.lo = true) ∨
        (∃ st2 st3 lo, (∀ a, s ≠ .atom a) ∧ rCtl y = 1 ∧ LCert.kindOk (sKind y) s = true ∧
          D.enter st1 (sBlk y) c y q = some st2 ∧ D.cross st2 q = some st3 ∧ D.ctlOk G C st3 q y s = some lo ∧
          st' = st3.set lo (D.pbAfter G C st3 y s) (LCert.tlAfter y q s))) := by
  unfold LCert.step at h
  obtain ⟨⟨y, st1⟩, hp, h⟩ := bindO_eq_some h
  obtain ⟨hg, h⟩ := guard_some h
  refine ⟨y, st1, hp, ?_, ?_⟩
  · simp only [Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hg
    exact hg
  cases s with
  | atom a =>
    obtain ⟨h0, h⟩ := cond_some h
    obtain ⟨st2, he, h⟩ := bindO_eq_some h
    obtain ⟨st3, hc, h⟩ := bindO_eq_some h
    obtain ⟨hb, h⟩ := cond_some h
    cases h
    rw [Bool.and_eq_true] at hb
    exact .inl ⟨a, st2, rfl, Nat.eq_of_beq_eq_true h0, he, hc, hb.1, hb.2⟩
  | _ =>
    obtain ⟨h0, h⟩ := cond_some h
    rw [Bool.and_eq_true, Nat.beq_eq] at h0
    obtain ⟨st2, he, h⟩ := bindO_eq_some h
    obtain ⟨st3, hc, h⟩ := bindO_eq_some h
    obtain ⟨lo, hlo, h⟩ := bindO_eq_some h
    cases h
    exact .inr ⟨st2, st3, lo, fun _ ↦ Stmt.noConfusion, h0.1, h0.2, he, hc, hlo, rfl⟩

/-- **A step keeps the state its block's.** -/
theorem step_good {G : Check.Glob} {C : Check.Cert} {st st' : LCert.St} {q : ℕ} {s : Stmt} {c : Ctx}
    (hst : D.Good st) (h : D.step G C st q s c = some st') : D.Good st' ∧ st'.c = c := by
  obtain ⟨y, st1, hp, -, h⟩ := step_spec h
  have h1 := pop_good hst hp
  rcases h with ⟨a, st2, -, -, he, hc, -⟩ | ⟨st2, st3, lo, -, -, -, he, hc, -, rfl⟩
  · exact enter_cross_good h1 he hc
  · obtain ⟨hg, hcc⟩ := enter_cross_good h1 he hc
    exact ⟨hg.set _ _ _, (set_eq _ _ _ _).2.1.trans hcc⟩

end Good

/-! ## The walk's positions -/

section Root

variable {D : LCert}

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
