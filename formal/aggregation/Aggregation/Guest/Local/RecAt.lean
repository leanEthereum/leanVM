/-
  Aggregation.Guest.Local.RecAt

  The record the local check's walk pops at a position is the certificate's record of that
  position: the walk's facts, by position.
-/

module

public import Aggregation.Guest.Local.Parts

/-!
# Records by position

The walk pops one record of `LCert.stmtS` per position, in position order, from the body's start
(`bodyOk`) or a part's (`stAt`). So the record checked at position `q` is `recAt q`, slot
`q % stmtC` of chunk `q / stmtC`, whichever state the walk reached `q` in: a state is `Canon` at
`q` when the records it has left are those from `q` on (`pop_canon`, `stAt_canon`), and every
state of a walk that returns is canonical at its position.

**The walk by position** (`LCert.Walk`, `walks_of_fold`): at each position, the state its statement
is checked in (its block's, entered with the run at the record's `rFr`, a cut at the position
crossed, `Crossed`, the cuts after it left), the offset its check resumes at, and the next
position entered from there (`Next`, `EnterOk`: the same block, the next record's `rFr` that
offset; or another block, its offset `loIn`'s). A part's last position enters the next part's
first by `partOk`'s last check. `LCert.Chk`, what the transfers read, follows (`Walks.chks`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest.Core
open LeanVM.Guest.Packed (fld)

@[expose] public section

/-- The record of position `q`: of slot `q % stmtC` of chunk `q / stmtC`. -/
noncomputable def LCert.recAt (D : LCert) (q : ℕ) : ℕ := slotRec (fld (D.stmtS.getD (q / stmtC) 0) (stmtW * (q % stmtC)) stmtW)

/-- The records a state has left are those from position `q` on, or none. -/
def LCert.Canon (D : LCert) (st : LCert.St) (q : ℕ) : Prop :=
  (q % stmtC = 0 ∧ st.ak = 0 ∧ st.ar = D.stmtS.drop (q / stmtC)) ∨
    (q % stmtC ≠ 0 ∧ st.ak = stmtC - q % stmtC ∧ st.ax = D.stmtS.getD (q / stmtC) 0 >>> (stmtW * (q % stmtC)) ∧
      st.ar = D.stmtS.drop (q / stmtC + 1)) ∨
    (st.ak = 0 ∧ st.ar = [])

/-- **Position `q`'s check**, against its record, from a good state of its context (its block
entered and a cut at `q` passed): an atom's witnesses before the block's limit and the block's
exit after it, a control statement's check resuming at some offset, its record's kind its own. -/
def LCert.Chk (D : LCert) (G : Check.Glob) (C : Check.Cert) (q : ℕ) (c : Ctx) : Stmt → Prop
  | .atom a => ∃ st, D.Good st ∧ st.c = c ∧ st.b = (AtomRec.ofNat (D.recAt q)).blk ∧
      D.atomOk C.facts (AtomRec.ofNat (D.recAt q)) st.cs (D.lim st) a = true ∧ D.lastOk st q st.lo = true
  | s => ∃ st lo, D.Good st ∧ st.c = c ∧ st.b = sBlk (D.recAt q) ∧ D.ctlOk G C st q (D.recAt q) s = some lo ∧
      kindOk (sKind (D.recAt q)) s = true

/-- Every position's check, in the block `ss` at `p` of context `c`. -/
def LCert.Chks (D : LCert) (G : Check.Glob) (C : Check.Cert) (c : Ctx) (p : ℕ) (ss : List Stmt) : Prop :=
  ∀ q s c', AtL c p ss q s c' → D.Chk G C q c' s

/-- The cuts' positions strictly increase (`cutsSorted_of`). -/
def LCert.CutsSorted (D : LCert) : Prop := D.cuts.Pairwise (fun r r' ↦ r.1 < r'.1)

/-- The walk at block `b0` of context `c0`, the run at `lo0`, enters position `q` of context `c`
(its record `recAt q`, naming block `b`): `b` and `c` are `b0` and `c0`, and the record's `rFr` is
the run's offset; or `b` is another block, of context `c`, and the record's `rFr` its offset by
`loIn`. -/
def LCert.EnterOk (D : LCert) (b0 : ℕ) (c0 : Ctx) (lo0 q : ℕ) (c : Ctx) : Prop :=
  ∃ b, (b0 = b ∧ c0 = c ∧ rFr (D.recAt q) = lo0) ∨
    (¬ (b0 = b ∧ c0 = c) ∧ b < D.lay.nb ∧ (D.lay.blk b).ctx = c ∧
      D.loIn b (D.lay.blk b).cs c.a q (D.recAt q) = some (rFr (D.recAt q)))

/-- At position `q` the run goes from `lo0` to `lo`: straight on to the offset of the cut at `q`,
or, no cut there, nowhere. -/
def LCert.Crossed (D : LCert) (lo0 q lo : ℕ) : Prop :=
  ((q, lo) ∈ D.cuts ∧ D.straight lo0 lo = true) ∨ (lo = lo0 ∧ ∀ r ∈ D.cuts, r.1 ≠ q)

/-- The walk, left at block `b` of context `c` with the run at `lo` after position `q`, enters the
next position of the body in its context. -/
def LCert.Next (D : LCert) (body : List Stmt) (q b : ℕ) (c : Ctx) (lo : ℕ) : Prop :=
  ∀ s' c', AtL ⟨sizeL body, 0, 0⟩ 0 body (q + 1) s' c' → D.EnterOk b c lo (q + 1) c'

/-- Statement `s`'s check at position `q` in the state `st`, resuming at `lo`. -/
def LCert.StmtAt (D : LCert) (G : Check.Glob) (C : Check.Cert) (st : LCert.St) (q lo : ℕ) : Stmt → Prop
  | .atom a => st.b = (AtomRec.ofNat (D.recAt q)).blk ∧
      D.atomOk C.facts (AtomRec.ofNat (D.recAt q)) st.cs (D.lim st) a = true ∧ D.lastOk st q st.lo = true ∧ lo = st.lo ∧
      rCtl (D.recAt q) = 0
  | s => st.b = sBlk (D.recAt q) ∧ D.ctlOk G C st q (D.recAt q) s = some lo ∧ rCtl (D.recAt q) = 1 ∧
      kindOk (sKind (D.recAt q)) s = true

/-- A tail call at position `q` (a conditional call of record kind `6`) is followed by `ret []` or a
control statement of record kind `7`. -/
def LCert.TailNext (D : LCert) (body : List Stmt) (q : ℕ) (s : Stmt) : Prop :=
  ∀ v f args, s = .callIf v f args → sKind (D.recAt q) = 6 →
    ∀ s' c', AtL ⟨sizeL body, 0, 0⟩ 0 body (q + 1) s' c' →
      s' = .ret [] ∨ rCtl (D.recAt (q + 1)) = 1 ∧ sKind (D.recAt (q + 1)) = 7

/-- Every bound the walk keeps before position `q` (`St.pb`) is a callee's bound after a call
before `q`, on the call's cells, tagged with the end of the call's context. -/
def LCert.PbFrom (D : LCert) (G : Check.Glob) (C : Check.Cert) (body : List Stmt) (q : ℕ)
    (pb : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ x ∈ pb, ∃ q0 f args rets c0, AtL ⟨sizeL body, 0, 0⟩ 0 body q0 (.call f args rets) c0 ∧ q0 < q ∧
    x.1 = c0.e ∧ x.2 ∈ Check.postBnd ((args ++ rets).map D.cellAt) ((G.restrict C.callees).sig (sD (D.recAt q0))).post

/-- **Position `q`'s walk** in the body: the state its statement is checked in, its block's,
entered with the run at the record's `rFr`, a cut at `q` crossed, the cuts after `q` left; the
cuts passed and left all the cuts; the check resuming at `lo`; the next position entered from there; a tail
call followed by `ret []` or a chained `match`; the bounds kept those after earlier calls. -/
def LCert.Walk (D : LCert) (G : Check.Glob) (C : Check.Cert) (body : List Stmt) (q : ℕ) (c : Ctx) (s : Stmt) :
    Prop :=
  ∃ st lo, D.Good st ∧ st.c = c ∧ D.Crossed (rFr (D.recAt q)) q st.lo ∧ st.cr = D.cuts.filter (q < ·.1) ∧
    st.ci + st.cr.length = D.cuts.length ∧ D.StmtAt G C st q lo s ∧ D.Next body q st.b c lo ∧ D.TailNext body q s ∧
    D.PbFrom G C body q st.pb

/-- Every position's walk, in the block `ss` at `p` of context `c` of the body. -/
def LCert.Walks (D : LCert) (G : Check.Glob) (C : Check.Cert) (body : List Stmt) (c : Ctx) (p : ℕ)
    (ss : List Stmt) : Prop :=
  ∀ q s c', AtL c p ss q s c' → D.Walk G C body q c' s

end

public section

variable {D : LCert}

theorem getD_drop {l : List ℕ} {n x : ℕ} {xs : List ℕ} (h : l.drop n = x :: xs) :
    l.getD n 0 = x ∧ l.drop (n + 1) = xs := by
  refine ⟨?_, by rw [← List.drop_drop, h]; rfl⟩
  have := congrArg (·[0]?) h
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
  simp [List.getD_eq_getElem?_getD, this]

theorem succ_mod_zero {q : ℕ} (h : q % stmtC = 0) : (q + 1) % stmtC = 1 ∧ (q + 1) / stmtC = q / stmtC := by
  unfold stmtC at *; omega

theorem succ_mod_last {q : ℕ} (h : q % stmtC + 1 = stmtC) :
    (q + 1) % stmtC = 0 ∧ (q + 1) / stmtC = q / stmtC + 1 := by
  unfold stmtC at *; omega

theorem succ_mod_mid {q : ℕ} (h : q % stmtC + 1 ≠ stmtC) :
    (q + 1) % stmtC = q % stmtC + 1 ∧ (q + 1) / stmtC = q / stmtC := by
  unfold stmtC at *; omega

theorem mod_stmtC_lt (q : ℕ) : q % stmtC < stmtC := Nat.mod_lt _ (by unfold stmtC; omega)

theorem pop_canon {st st' : LCert.St} {y q : ℕ} (hc : D.Canon st q) (h : LCert.pop st = some (y, st')) :
    y = D.recAt q ∧ D.Canon st' (q + 1) ∧ st'.b = st.b ∧ st'.cs = st.cs ∧ st'.ce = st.ce ∧ st'.c = st.c := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
  rcases hc with ⟨hq, hk, hr⟩ | ⟨hq, hk, hx, hr⟩ | ⟨hk, hr⟩
  · simp only at hk hr
    subst hk hr
    cases hd : D.stmtS.drop (q / stmtC) with
    | nil => simp [LCert.pop, hd] at h
    | cons x xs =>
      simp only [LCert.pop, hd, seqN_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hg, hxs⟩ := getD_drop hd
      obtain ⟨h1, h2⟩ := succ_mod_zero hq
      refine ⟨by rw [LCert.recAt, hq, hg, Nat.mul_zero]; simp [fld], .inr (.inl ⟨by omega, by simp only; rw [h1], ?_, ?_⟩),
        rfl, rfl, rfl, rfl⟩
      · simp only; rw [h1, h2, hg]; rfl
      · simp only; rw [h2, hxs]
  · simp only at hk hx hr
    subst hk hx hr
    have hlt := mod_stmtC_lt q
    obtain ⟨k, hk⟩ : ∃ k, stmtC - q % stmtC = k + 1 := ⟨stmtC - q % stmtC - 1, by omega⟩
    rw [hk] at h
    simp only [LCert.pop, seqN_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hsh : D.stmtS.getD (q / stmtC) 0 >>> (stmtW * (q % stmtC)) >>> stmtW =
        D.stmtS.getD (q / stmtC) 0 >>> (stmtW * (q % stmtC + 1)) := by
      rw [← Nat.shiftRight_add, Nat.mul_succ]
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    by_cases hl : q % stmtC + 1 = stmtC
    · obtain ⟨h1, h2⟩ := succ_mod_last hl
      exact .inl ⟨h1, by simp only; omega, by simp only; rw [h2]⟩
    · obtain ⟨h1, h2⟩ := succ_mod_mid hl
      refine .inr (.inl ⟨by omega, by simp only; omega, ?_, by simp only; rw [h2]⟩)
      simp only
      rw [h1, h2, ← hsh]; rfl
  · simp only at hk hr
    subst hk hr
    simp [LCert.pop] at h

theorem enter_recs {st st' : LCert.St} {b : ℕ} {c : Ctx} {y q : ℕ} (h : D.enter st b c y q = some st') :
    st'.ax = st.ax ∧ st'.ak = st.ak ∧ st'.ar = st.ar ∧ st'.ci = st.ci := by
  obtain ⟨b0, cs0, ce0, ⟨e0, t0, a0⟩, dl0, lo0, ci, cr, pb, tl, ax, ak, ar⟩ := st
  obtain ⟨e, t, a⟩ := c
  simp only [LCert.enter, Bool.cond_eq_ite, seqN_eq] at h
  split_ifs at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨lo, -, h⟩ := bindO_eq_some h
    split_ifs at h
    cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem cross_recs {st st' : LCert.St} {q : ℕ} (h : D.cross st q = some st') :
    st'.ax = st.ax ∧ st'.ak = st.ak ∧ st'.ar = st.ar ∧ st'.ci + st'.cr.length = st.ci + st.cr.length := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
  cases cr with
  | nil => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons r rs =>
    simp only [LCert.cross, Bool.cond_eq_ite, Nat.beq_eq, seqN_eq] at h
    split_ifs at h
    · cases h; exact ⟨rfl, rfl, rfl, by simp only [List.length_cons]; omega⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem canon_of_recs {st st' : LCert.St} {q : ℕ} (h : D.Canon st q) (hx : st'.ax = st.ax)
    (hk : st'.ak = st.ak) (hr : st'.ar = st.ar) : D.Canon st' q := by
  unfold LCert.Canon at h ⊢
  rw [hx, hk, hr]; exact h

theorem stAt_canon (c : Ctx) (p : ℕ) : D.Canon (D.stAt c p) p := by
  unfold LCert.stAt
  simp only [seqN_eq, Core.dropR_eq]
  rw [show Nat.div p stmtC = p / stmtC from rfl, show Nat.mod p stmtC = p % stmtC from rfl]
  cases hd : D.stmtS.drop (p / stmtC) with
  | nil => exact .inr (.inr ⟨rfl, rfl⟩)
  | cons x xs =>
    obtain ⟨hg, hxs⟩ := getD_drop hd
    by_cases hj : p % stmtC = 0
    · rw [Layout.beq_t hj]
      exact .inl ⟨hj, rfl, hd.symm⟩
    · rw [Layout.beq_f hj]
      exact .inr (.inl ⟨hj, rfl, by rw [hg]; rfl, hxs.symm⟩)

theorem recAtP_eq (p : ℕ) : D.recAtP p = D.recAt p := by
  unfold LCert.recAtP LCert.recAt
  rw [Core.dropR_eq, show Nat.div p stmtC = p / stmtC from rfl, show Nat.mod p stmtC = p % stmtC from rfl]
  cases hd : D.stmtS.drop (p / stmtC) with
  | nil =>
    have : D.stmtS.getD (p / stmtC) 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by have := congrArg List.length hd; simp at this; omega)]
      rfl
    rw [this]
    show (0 : ℕ) = slotRec (Nat.mod (Nat.shiftRight 0 (stmtW * (p % stmtC))) (Nat.pow 2 stmtW))
    rw [show Nat.shiftRight 0 (stmtW * (p % stmtC)) = 0 from Nat.zero_shiftRight _]
    generalize Nat.pow 2 stmtW = m
    rw [show Nat.mod 0 m = 0 from Nat.zero_mod m, slotRec_zero]
  | cons x xs => rw [(getD_drop hd).1]; rfl

/-! ## The walk, position by position -/

theorem pop_eq {st st' : LCert.St} {y : ℕ} (h : LCert.pop st = some (y, st')) :
    st'.b = st.b ∧ st'.c = st.c ∧ st'.lo = st.lo ∧ st'.cr = st.cr ∧ st'.tl = st.tl ∧ st'.ci = st.ci := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
  cases ak with
  | zero =>
    cases ar with
    | nil => cases h
    | cons x xs => simp only [LCert.pop, seqN_eq] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k => simp only [LCert.pop, seqN_eq] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pop_pb {st st' : LCert.St} {y : ℕ} (h : LCert.pop st = some (y, st')) : st'.pb = st.pb := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
  cases ak with
  | zero =>
    cases ar with
    | nil => cases h
    | cons x xs => simp only [LCert.pop, seqN_eq] at h; cases h; rfl
  | succ k => simp only [LCert.pop, seqN_eq] at h; cases h; rfl

theorem enter_pb {st st' : LCert.St} {b : ℕ} {c : Ctx} {y q : ℕ} (h : D.enter st b c y q = some st') :
    st'.pb = st.pb := by
  obtain ⟨b0, cs0, ce0, ⟨e0, t0, a0⟩, dl0, lo0, ci, cr, pb, tl, ax, ak, ar⟩ := st
  obtain ⟨e, t, a⟩ := c
  simp only [LCert.enter, Bool.cond_eq_ite, seqN_eq] at h
  split_ifs at h
  · cases h; rfl
  · obtain ⟨lo, -, h⟩ := bindO_eq_some h
    split_ifs at h
    cases h; rfl

theorem cross_pb {st st' : LCert.St} {q : ℕ} (h : D.cross st q = some st') : st'.pb = st.pb := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
  cases cr with
  | nil => cases h; rfl
  | cons r rs =>
    simp only [LCert.cross, Bool.cond_eq_ite, Nat.beq_eq, seqN_eq] at h
    split_ifs at h <;> cases h <;> rfl

/-- **The bounds a step keeps**: those before it, and after a call its callee's. -/
theorem pbFrom_step {G : Check.Glob} {C : Check.Cert} {body : List Stmt} {q : ℕ} {s : Stmt} {c : Ctx}
    {st : LCert.St} (hat : AtL ⟨sizeL body, 0, 0⟩ 0 body q s c) (hc : st.c = c) (h : D.PbFrom G C body q st.pb) :
    D.PbFrom G C body (q + 1) (D.pbAfter G C st (D.recAt q) s) := by
  intro x hx
  cases s
  case call f args rets =>
    simp only [LCert.pbAfter, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩ | hx
    · exact ⟨q, f, args, rets, c, hat, Nat.lt_succ_self q, by rw [hc], hb⟩
    · obtain ⟨q0, f0, a0, r0, c0, h1, h2, h3, h4⟩ := h x hx
      exact ⟨q0, f0, a0, r0, c0, h1, by omega, h3, h4⟩
  all_goals
    obtain ⟨q0, f0, a0, r0, c0, h1, h2, h3, h4⟩ := h x hx
    exact ⟨q0, f0, a0, r0, c0, h1, by omega, h3, h4⟩

/-- **What `enter` accepts**: the same block and context, the record's `rFr` the run's offset; or
another block of the context, its offset `loIn`'s; either way the run then at `rFr`. -/
theorem enter_spec {st st' : LCert.St} {b : ℕ} {c : Ctx} {y q : ℕ} (h : D.enter st b c y q = some st') :
    ((st.b = b ∧ st.c = c ∧ rFr y = st.lo) ∨ (¬ (st.b = b ∧ st.c = c) ∧ b < D.lay.nb ∧ (D.lay.blk b).ctx = c ∧
      D.loIn b (D.lay.blk b).cs c.a q y = some (rFr y))) ∧ st'.lo = rFr y ∧ st'.cr = st.cr := by
  obtain ⟨b0, cs0, ce0, ⟨e0, t0, a0⟩, dl0, lo0, ci, cr, pb, tl, ax, ak, ar⟩ := st
  obtain ⟨e, t, a⟩ := c
  simp only [LCert.enter, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, seqN_eq] at h
  split_ifs at h with h1 h2 h3
  · obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h1
    cases h
    exact ⟨.inl ⟨rfl, rfl, h2⟩, h2.symm, rfl⟩
  · obtain ⟨lo, hlo, h⟩ := bindO_eq_some h
    split_ifs at h with h4
    cases h
    obtain ⟨⟨⟨hb, he⟩, ht⟩, ha⟩ := h3
    refine ⟨.inr ⟨fun ⟨hb', hc'⟩ ↦ h1 ?_, hb, ?_, by rw [h4]; exact hlo⟩, h4.symm, rfl⟩
    · cases hc'; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb'⟩
    · show Ctx.mk _ _ _ = _
      rw [he, ht, ha]

theorem enterOk_of_enter {st st' : LCert.St} {b q : ℕ} {c : Ctx} (h : D.enter st b c (D.recAt q) q = some st') :
    D.EnterOk st.b st.c st.lo q c :=
  ⟨b, (enter_spec h).1⟩

theorem filter_lt_eq (q : ℕ) (l : List (ℕ × ℕ)) :
    l.filter (q < ·.1) = (l.filter (q ≤ ·.1)).filter (q < ·.1) := by
  rw [List.filter_filter]
  congr 1
  funext r
  by_cases h : q < r.1
  · simp [h, h.le]
  · simp [h]

/-- **What `cross` does**, the cuts left those from `q` on: at a cut's position, the run goes
straight on to its offset; the cuts after `q` left. -/
theorem cross_spec (hs : D.CutsSorted) {st st' : LCert.St} {q : ℕ} (hcr : st.cr = D.cuts.filter (q ≤ ·.1))
    (h : D.cross st q = some st') : D.Crossed st.lo q st'.lo ∧ st'.cr = D.cuts.filter (q < ·.1) := by
  have hp : (D.cuts.filter (q ≤ ·.1)).Pairwise (fun r r' ↦ r.1 < r'.1) := hs.filter _
  have hle : ∀ r ∈ D.cuts, r.1 = q → r ∈ D.cuts.filter (q ≤ ·.1) := fun r hr hq ↦
    List.mem_filter.mpr ⟨hr, by simp [hq]⟩
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
  simp only at hcr ⊢
  rw [filter_lt_eq, ← hcr]
  rw [← hcr] at hp
  cases cr with
  | nil =>
    cases h
    refine ⟨.inr ⟨rfl, fun r hr hq ↦ ?_⟩, rfl⟩
    have := hle r hr hq
    rw [← hcr] at this
    exact List.not_mem_nil this
  | cons r rs =>
    have hrs := List.pairwise_cons.mp hp
    have hr : r ∈ D.cuts.filter (q ≤ ·.1) := hcr ▸ List.mem_cons_self
    have hqr : q ≤ r.1 := by simpa using (List.mem_filter.mp hr).2
    simp only [LCert.cross, Bool.cond_eq_ite, Nat.beq_eq, seqN_eq] at h
    split_ifs at h with h1 h2
    · cases h
      refine ⟨.inl ⟨?_, h2⟩, ?_⟩
      · have : (q, r.2) = r := Prod.ext h1.symm rfl
        rw [this]; exact (List.mem_filter.mp hr).1
      · rw [List.filter_cons_of_neg (by simp [h1]), List.filter_eq_self.mpr]
        intro x hx
        have := hrs.1 x hx
        simp only [decide_eq_true_eq]; omega
    · cases h
      refine ⟨.inr ⟨rfl, fun x hx hq ↦ ?_⟩, ?_⟩
      · have := hle x hx hq
        rw [← hcr] at this
        rcases List.mem_cons.mp this with rfl | hx'
        · exact h1 hq
        · have := hrs.1 x hx'; omega
      · refine (List.filter_eq_self.mpr fun x hx ↦ ?_).symm
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp only [decide_eq_true_eq]; omega
        · have := hrs.1 x hx'; simp only [decide_eq_true_eq]; omega

/-- A tail call's check: its block's context ends past the next position, its atoms' limit at most
past its anchor, the next cut not at the next position. -/
theorem ctlOk_tail {G : Check.Glob} {C : Check.Cert} {st : LCert.St} {q y lo : ℕ} {v : V} {f : FnId}
    {args : List V} (h : D.ctlOk G C st q y (.callIf v f args) = some lo) (h6 : sKind y = 6) :
    q + 2 = st.c.e ∧ D.lim st ≤ sAnchor y + 1 ∧ ∀ r, st.cr.head? = some r → r.1 ≠ q + 1 := by
  simp only [LCert.ctlOk, seqN_eq] at h
  split at h
  · obtain ⟨Bψ, -, h⟩ := bindO_eq_some h
    obtain ⟨h, -⟩ := cond_some h
    rw [h6] at h
    simp only [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    refine ⟨by omega, by omega, fun r hr heq ↦ ?_⟩
    cases hcr : st.cr with
    | nil => rw [hcr] at hr; cases hr
    | cons r' rs =>
      rw [hcr] at hr h
      obtain rfl := Option.some.inj hr
      simp [heq] at h
  · cases h

theorem retNil_eq {s : Stmt} (h : LCert.retNil s = true) : s = .ret [] := by
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | cases h

/-- **An atom's gate**: at position `q`, an atom `ok` accepts in a state of its record's block (the
cuts after `q` left) is checked against its witnesses (`atomAt`). `step`'s gate is `atomAt` itself;
a gate that accepts every atom leaves the atoms to a check of its own. -/
@[expose] def LCert.AtomGate (D : LCert) (C : Check.Cert) (ok : ℕ → LCert.St → Atom → Bool) (q : ℕ) (s : Stmt) : Prop :=
  ∀ a st, s = .atom a → D.Good st → st.cr = D.cuts.filter (q < ·.1) → st.b = (AtomRec.ofNat (D.recAt q)).blk →
    ok (D.recAt q) st a = true → D.atomAt C (D.recAt q) st a = true

theorem atomGate_atomAt {C : Check.Cert} {q : ℕ} {s : Stmt} : D.AtomGate C (D.atomAt C) q s :=
  fun _ _ _ _ _ _ h ↦ h

/-- What the walk keeps of its state before position `q`: its block's, canonical at `q`, the cuts
from `q` left, the cuts passed and left all the cuts. -/
structure LCert.Inv (D : LCert) (st : LCert.St) (q : ℕ) : Prop where
  good : D.Good st
  canon : D.Canon st q
  cr : st.cr = D.cuts.filter (q ≤ ·.1)
  ci : st.ci + st.cr.length = D.cuts.length

/-- **A step**, from a state the walk keeps at `q`: its statement's check in a state its block's
(entered, a cut at `q` crossed, the cuts after `q` left), and the state it leaves, kept at `q + 1`,
at that block and resume offset, a tail call's `ret []` due next; the position entered from the
state it started in, its tail flag none or due here. -/
theorem step_walk {G : Check.Glob} {C : Check.Cert} (hs : D.CutsSorted) {st st' : LCert.St} {q : ℕ} {s : Stmt}
    {c : Ctx} {ok : ℕ → LCert.St → Atom → Bool} (hI : D.Inv st q) (hA : D.AtomGate C ok q s)
    (h : D.stepA ok G C st q s c = some st') :
    (∃ st3 lo, D.Good st3 ∧ st3.c = c ∧ D.Crossed (rFr (D.recAt q)) q st3.lo ∧ st3.cr = D.cuts.filter (q < ·.1) ∧
      st3.ci + st3.cr.length = D.cuts.length ∧ D.StmtAt G C st3 q lo s ∧ st'.b = st3.b ∧ st'.lo = lo ∧
      st3.pb = st.pb ∧ st'.pb = D.pbAfter G C st3 (D.recAt q) s) ∧
    D.Inv st' (q + 1) ∧ st'.c = c ∧ D.EnterOk st.b st.c st.lo q c ∧
      ((st.tl = 0 ∨ q < st.tl) ∨ st.tl = q ∧ (s = .ret [] ∨ rCtl (D.recAt q) = 1 ∧ sKind (D.recAt q) = 7)) ∧
    (∀ v f args, s = .callIf v f args → sKind (D.recAt q) = 6 → st'.tl = q + 1) := by
  have hgd := step_good hI.good h
  obtain ⟨y, st1, hp, htl, h⟩ := step_spec h
  obtain ⟨rfl, hc1, -⟩ := pop_canon hI.canon hp
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pop_eq hp
  have hg1 := pop_good hI.good hp
  have htl' : (st.tl = 0 ∨ q < st.tl) ∨ st.tl = q ∧ (s = .ret [] ∨ rCtl (D.recAt q) = 1 ∧ sKind (D.recAt q) = 7) := by
    rw [← p5]; exact htl.imp_right fun h ↦ ⟨h.1, h.2.imp_left retNil_eq⟩
  have key : ∀ {b : ℕ} {st2 st3 : LCert.St}, D.enter st1 b c (D.recAt q) q = some st2 → D.cross st2 q = some st3 →
      D.Good st3 ∧ st3.c = c ∧ st3.b = b ∧ D.Crossed (rFr (D.recAt q)) q st3.lo ∧
        st3.cr = D.cuts.filter (q < ·.1) ∧ st3.ci + st3.cr.length = D.cuts.length ∧ D.EnterOk st.b st.c st.lo q c ∧
        D.Canon st3 (q + 1) := by
    intro b st2 st3 he hx
    obtain ⟨hg, hcc⟩ := enter_cross_good hg1 he hx
    obtain ⟨hk, hl, hr⟩ := enter_spec he
    obtain ⟨hx1, hx2⟩ := cross_spec hs (hr.trans (p4.trans hI.cr)) hx
    obtain ⟨h1, h2, h3, h7⟩ := enter_recs he
    obtain ⟨h4, h5, h6, h8⟩ := cross_recs hx
    refine ⟨hg, hcc, (cross_good hx).1.trans (enter_good hg1 he).2.1, hl ▸ hx1, hx2, ?_, ⟨b, ?_⟩,
      canon_of_recs hc1 (h4.trans h1) (h5.trans h2) (h6.trans h3)⟩
    · rw [h8, h7, hr, p6, p4]; exact hI.ci
    rw [← p1, ← p2, ← p3]
    rcases hk with h | h
    · exact .inl ⟨h.1, h.2.1, h.2.2⟩
    · exact .inr h
  have hcrq : D.cuts.filter (q < ·.1) = D.cuts.filter (q + 1 ≤ ·.1) := rfl
  rcases h with ⟨a, st2, rfl, h0, he, hx, hok, hlast⟩ | ⟨st2, st3, lo, hna, h0, hk, he, hx, hlo, rfl⟩
  · obtain ⟨hg, hcc, hbb, hX, hcr3, hci, hE, hcn⟩ := key he hx
    exact ⟨⟨st', st'.lo, hg, hcc, hX, hcr3, hci, ⟨hbb, hA a st' rfl hg hcr3 hbb hok, hlast, rfl, h0⟩, rfl, rfl,
        by rw [cross_pb hx, enter_pb he, pop_pb hp], rfl⟩,
      ⟨hg, hcn, hcr3.trans hcrq, hci⟩, hcc, hE, htl', fun _ _ _ h ↦ Stmt.noConfusion h⟩
  · obtain ⟨hg, hcc, hbb, hX, hcr3, hci, hE, hcn⟩ := key he hx
    obtain ⟨e1, -, -, -, -, e6, e7, e8, e9, e10, e11, e12, e13⟩ := set_eq st3 lo (D.pbAfter G C st3 (D.recAt q) s)
      (LCert.tlAfter (D.recAt q) q s)
    refine ⟨⟨st3, lo, hg, hcc, hX, hcr3, hci, ?_, e1, e6, by rw [cross_pb hx, enter_pb he, pop_pb hp], e8⟩,
      ⟨hgd.1, canon_of_recs hcn e10 e11 e12, (e7.trans hcr3).trans hcrq, by rw [e7, e13]; exact hci⟩, hgd.2, hE,
      htl', fun _ _ _ hs h6 ↦ by rw [e9, hs]; simp only [LCert.tlAfter, h6]; rfl⟩
    cases s with
    | atom a => exact absurd rfl (hna a)
    | _ => exact ⟨hbb, hlo, h0, hk⟩

/-- **A fold that returns, from a state the walk keeps at `p`, walks every position** of the body
(`hAt`: the fold's statements the body's), and the state it leaves entering the position after it
(`hend`), a tail call its last only before a chained `match` (`hlast`). -/
theorem walks_of_fold {G : Check.Glob} {C : Check.Cert} (hs : D.CutsSorted) {body ss : List Stmt} {c : Ctx}
    {p : ℕ} {st : LCert.St} {es : List ℕ} {x : FoldR LCert.St} {ok : ℕ → LCert.St → Atom → Bool}
    (hI : D.Inv st p) (hA : ∀ q s c', AtL c p ss q s c' → D.AtomGate C ok q s)
    (h : foldL (D.stepA ok G C) ss c p st es = some x)
    (hAt : ∀ q s c', AtL c p ss q s c' → AtL ⟨sizeL body, 0, 0⟩ 0 body q s c')
    (hend : ∀ s' c', AtL ⟨sizeL body, 0, 0⟩ 0 body (p + sizeL ss) s' c' →
      D.EnterOk x.2.1.b x.2.1.c x.2.1.lo (p + sizeL ss) c')
    (hlast : x.2.1.tl = 0 ∨ c.e = p + sizeL ss ∨ rCtl (D.recAt (p + sizeL ss)) = 1 ∧ sKind (D.recAt (p + sizeL ss)) = 7)
    (hpb : D.PbFrom G C body p st.pb) : D.Walks G C body c p ss := by
  obtain ⟨hx1, f, hf0, hf1, hf⟩ := foldL_spec ss h
  have hg : ∀ i, i ≤ sizeL ss → D.Inv (f (p + i)) (p + i) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.add_zero, hf0]; exact hI
    | succ i ih =>
      intro hi
      obtain ⟨s, c', hat⟩ := atL_exists c p ss (p + i) (by omega) (by omega)
      exact (step_walk hs (ih (by omega)) (hA _ _ _ hat) (hf _ _ _ hat)).2.1
  have hpos : ∀ q, p ≤ q → q ≤ p + sizeL ss → D.Inv (f q) q := fun q h1 h2 ↦ by
    have := hg (q - p) (by omega)
    rwa [show p + (q - p) = q by omega] at this
  have hpbs : ∀ i, i ≤ sizeL ss → D.PbFrom G C body (p + i) (f (p + i)).pb := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.add_zero, hf0]; exact hpb
    | succ i ih =>
      intro hi
      obtain ⟨s, c', hat⟩ := atL_exists c p ss (p + i) (by omega) (by omega)
      obtain ⟨⟨st3, -, -, h2, -, -, -, -, -, -, hp3, hp'⟩, -⟩ := step_walk hs (hg i (by omega)) (hA _ _ _ hat) (hf _ _ _ hat)
      rw [← Nat.add_assoc, hp']
      exact pbFrom_step (hAt _ _ _ hat) h2 (hp3 ▸ ih (by omega))
  intro q s c' hat
  have hr := atL_range hat
  obtain ⟨⟨st3, lo, h1, h2, h3, h4, h4', h5, hb, hl, hp3, -⟩, -, hc', -, -, htl⟩ :=
    step_walk hs (hpos q hr.1 (by omega)) (hA _ _ _ hat) (hf q s c' hat)
  have hpbq : D.PbFrom G C body q st3.pb := by
    have := hpbs (q - p) (by omega)
    rwa [show p + (q - p) = q by omega, ← hp3] at this
  refine ⟨st3, lo, h1, h2, h3, h4, h4', h5, fun s'' c'' hc'' ↦ ?_, fun v f' args hcall h6 s'' c'' hc'' ↦ ?_, hpbq⟩
  · rw [← hb, ← hl, ← hc']
    by_cases hq : q + 1 < p + sizeL ss
    · obtain ⟨s2, c2, hat2⟩ := atL_exists c p ss (q + 1) (by omega) hq
      obtain ⟨-, -, -, hE, -⟩ := step_walk hs (hpos (q + 1) (by omega) (by omega)) (hA _ _ _ hat2) (hf _ _ _ hat2)
      rw [(atL_unique (hAt _ _ _ hat2) hc'').2.symm]
      exact hE
    · have he : q + 1 = p + sizeL ss := by omega
      rw [he] at hc'' ⊢
      have := hend s'' c'' hc''
      rwa [← hf1, hx1] at this
  · have ht := htl v f' args hcall h6
    by_cases hq : q + 1 < p + sizeL ss
    swap
    · have he : q + 1 = p + sizeL ss := by omega
      rcases hlast with h0 | hce | h7
      · rw [← hf1, hx1, ← he, ht] at h0; omega
      · exfalso
        subst hcall
        obtain ⟨-, hok, -⟩ := h5
        have := (ctlOk_tail hok h6).1
        have := (atL_e hce hat).2
        rw [← h2] at this
        omega
      · rw [he]; exact .inr h7
    obtain ⟨s2, c2, hat2⟩ := atL_exists c p ss (q + 1) (by omega) hq
    obtain ⟨-, -, -, -, ht2, -⟩ := step_walk hs (hpos (q + 1) (by omega) (by omega)) (hA _ _ _ hat2) (hf _ _ _ hat2)
    rw [ht] at ht2
    obtain ⟨rfl, -⟩ := atL_unique (hAt _ _ _ hat2) hc''
    exact (ht2.resolve_left (by omega)).2

/-- A fold that returns enters its first position from its first state. -/
theorem enter_first {G : Check.Glob} {C : Check.Cert} (hs : D.CutsSorted) {ss : List Stmt} {c : Ctx} {p : ℕ}
    {st : LCert.St} {es : List ℕ} {x : FoldR LCert.St} {ok : ℕ → LCert.St → Atom → Bool} (hI : D.Inv st p)
    (h : foldL (D.stepA ok G C) ss c p st es = some x) {s : Stmt} {c' : Ctx}
    (hat : AtL c p ss p s c') (hA : D.AtomGate C ok p s) : D.EnterOk st.b st.c st.lo p c' := by
  obtain ⟨-, f, hf0, -, hf⟩ := foldL_spec ss h
  have := (step_walk hs (hf0 ▸ hI) hA (hf p s c' hat)).2.2.2.1
  rwa [hf0] at this

theorem chk_of_walk {G : Check.Glob} {C : Check.Cert} {body : List Stmt} {q : ℕ} {c : Ctx} {s : Stmt}
    (h : D.Walk G C body q c s) : D.Chk G C q c s := by
  obtain ⟨st, lo, hg, hc, -, -, -, hs, -⟩ := h
  cases s with
  | atom a => exact ⟨st, hg, hc, hs.1, hs.2.1, hs.2.2.1⟩
  | _ => exact ⟨st, lo, hg, hc, hs.1, hs.2.1, hs.2.2.2⟩

/-- **The whole body's walk, by position.** -/
theorem walks_of_bodyOk {G : Check.Glob} {C : Check.Cert} {cf : Fn} (hs : D.CutsSorted)
    (hroot : RootOk D (sizeL cf.body)) (h : D.bodyOk G C cf = true) :
    D.Walks G C cf.body ⟨sizeL cf.body, 0, 0⟩ 0 cf.body := by
  simp only [LCert.bodyOk, seqN_eq, sizeLR_eq] at h
  obtain ⟨x, hx, -⟩ := option_rec_some h
  obtain ⟨h1, h2⟩ := hroot
  refine walks_of_fold (ok := D.atomAt C) hs ⟨?_, ?_, ?_, by simp⟩ (fun _ _ _ _ ↦ atomGate_atomAt) hx
    (fun _ _ _ hat ↦ hat)
    (fun _ c' hat ↦ absurd (atL_range hat).2 (by omega)) (.inr (by simp)) (fun _ hx ↦ by simp at hx)
  · exact ⟨h1, h2, rfl, rfl, rfl⟩
  · refine .inl ⟨Nat.zero_mod _, rfl, ?_⟩
    show D.stmtS = D.stmtS.drop (0 / stmtC)
    rw [Nat.zero_div, List.drop_zero]
  · exact (List.filter_eq_self.mpr fun r _ ↦ by simp).symm

/-- **The whole body's first position** is entered from block `0` at offset `0`. -/
theorem enter_first_of_bodyOk {G : Check.Glob} {C : Check.Cert} {cf : Fn} (hs : D.CutsSorted)
    (hroot : RootOk D (sizeL cf.body)) (h : D.bodyOk G C cf = true) {s : Stmt} {c : Ctx}
    (hat : AtL ⟨sizeL cf.body, 0, 0⟩ 0 cf.body 0 s c) : D.EnterOk 0 ⟨sizeL cf.body, 0, 0⟩ 0 0 c := by
  simp only [LCert.bodyOk, seqN_eq, sizeLR_eq] at h
  obtain ⟨x, hx, -⟩ := option_rec_some h
  obtain ⟨h1, h2⟩ := hroot
  refine enter_first (ok := D.atomAt C) hs ⟨?_, ?_, ?_, by simp⟩ hx hat atomGate_atomAt
  · exact ⟨h1, h2, rfl, rfl, rfl⟩
  · refine .inl ⟨Nat.zero_mod _, rfl, ?_⟩
    show D.stmtS = D.stmtS.drop (0 / stmtC)
    rw [Nat.zero_div, List.drop_zero]
  · exact (List.filter_eq_self.mpr fun r _ ↦ by simp).symm

theorem dropWhile_eq_filter (p : ℕ) : ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun r r' ↦ r.1 < r'.1) →
    l.dropWhile (fun r ↦ Nat.blt r.1 p) = l.filter (p ≤ ·.1)
  | [], _ => rfl
  | r :: rs, hs => by
    have hrs := List.pairwise_cons.mp hs
    have ih := dropWhile_eq_filter p rs hrs.2
    by_cases hr : r.1 < p
    · rw [List.dropWhile_cons_of_pos (by simpa using hr), List.filter_cons_of_neg (by simp; omega)]
      exact ih
    · rw [List.dropWhile_cons_of_neg (by simpa using hr), List.filter_cons_of_pos (by simp; omega),
        List.filter_eq_self.mpr fun x hx ↦ by have := hrs.1 x hx; simp; omega]

theorem stAt_cr (hs : D.CutsSorted) (c : Ctx) (p : ℕ) : (D.stAt c p).cr = D.cuts.filter (p ≤ ·.1) := by
  rw [← dropWhile_eq_filter p _ hs]
  unfold LCert.stAt
  simp only [seqN_eq]
  generalize Core.dropR D.stmtS (Nat.div p stmtC) = l
  cases l with
  | nil => rfl
  | cons x xs => cases Nat.beq (p % stmtC) 0 <;> rfl

theorem stAt_pb (c : Ctx) (p : ℕ) : (D.stAt c p).pb = [] := by
  unfold LCert.stAt
  simp only [seqN_eq]
  generalize Core.dropR D.stmtS (Nat.div p stmtC) = l
  cases l with
  | nil => rfl
  | cons x xs => cases Nat.beq (p % stmtC) 0 <;> rfl

theorem stAt_ci (hs : D.CutsSorted) (c : Ctx) (p : ℕ) :
    (D.stAt c p).ci + (D.stAt c p).cr.length = D.cuts.length := by
  have h1 : (D.stAt c p).ci = D.cuts.countP (fun r ↦ Nat.blt r.1 p) := by
    unfold LCert.stAt
    simp only [seqN_eq]
    generalize Core.dropR D.stmtS (Nat.div p stmtC) = l
    cases l with
    | nil => rfl
    | cons x xs => cases Nat.beq (p % stmtC) 0 <;> rfl
  rw [stAt_cr hs, h1]
  clear h1
  induction D.cuts with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 < p
    · simp [h, Nat.blt_eq]; omega
    · simp [Nat.le_of_not_lt h, h, Nat.blt_eq]; omega

theorem stAt_inv {n : ℕ} (hs : D.CutsSorted) (hroot : RootOk D n) (p : ℕ) : D.Inv (D.stAt ⟨n, 0, 0⟩ p) p :=
  ⟨stAt_good hroot p, stAt_canon _ p, stAt_cr hs _ p, stAt_ci hs _ p⟩

/-- **A part's walk, by position**, and its end: the top-level statements `[i, j)` of the body. -/
theorem walks_of_partOk {G : Check.Glob} {C : Check.Cert} {body : List Stmt} (hs : D.CutsSorted)
    (hroot : RootOk D (sizeL body)) {ok : ℕ → LCert.St → Atom → Bool}
    (hA : ∀ q s c', AtL ⟨sizeL body, 0, 0⟩ 0 body q s c' → D.AtomGate C ok q s) {i j p pN nb : ℕ}
    (hp : p = sizeL (body.take i)) (hij : i ≤ j) (h : D.partOkA ok G C ((body.drop i).take (j - i)) p pN nb = true) :
    D.Walks G C body ⟨sizeL body, 0, 0⟩ p ((body.drop i).take (j - i)) ∧
      pN = p + sizeL ((body.drop i).take (j - i)) := by
  have hn : (D.lay.blk 0).se = sizeL body := congrArg Ctx.e hroot.2
  simp only [LCert.partOkA, seqN_eq, hn] at h
  obtain ⟨x, hf, hx⟩ := option_rec_some h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hx
  obtain ⟨⟨hx1, hx0⟩, hx2⟩ := hx
  have hpN : pN = p + sizeL ((body.drop i).take (j - i)) := by rw [← hx1, (foldL_spec _ hf).1]
  have hj : pN = sizeL (body.take j) := by rw [hpN, hp, take_split body hij, sizeL_append]
  have lift : ∀ {q s c'}, AtL ⟨sizeL body, 0, 0⟩ p ((body.drop i).take (j - i)) q s c' →
      AtL ⟨sizeL body, 0, 0⟩ 0 body q s c' := by
    intro q s c' hat
    have h1 : AtL ⟨sizeL body, 0, 0⟩ (0 + sizeL (body.take i)) (body.drop i) q s c' := by
      rw [Nat.zero_add, ← hp, ← List.take_append_drop (j - i) (body.drop i)]
      exact atL_appL hat
    have h2 := atL_appR (body.take i) h1
    rwa [List.take_append_drop] at h2
  refine ⟨walks_of_fold hs (stAt_inv hs hroot p) (fun q s c' hat ↦ hA q s c' (lift hat)) hf
    (fun _ _ _ hat ↦ lift hat) (fun s' c' hat' ↦ ?_) ?_ (by rw [stAt_pb]; exact fun _ hx ↦ by simp at hx), hpN⟩
  swap
  · rw [hx0, ← hpN]
    unfold LCert.tlAt
    rw [seqN_eq, recAtP_eq]
    cases h7 : (Nat.beq (rCtl (D.recAt pN)) 1 && Nat.beq (sKind (D.recAt pN)) 7)
    · exact .inl rfl
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h7
      exact .inr (.inr h7)
  rw [← hpN] at hat' ⊢
  have hlt : pN < sizeL body := by have := (atL_range hat').2; omega
  have hjl : j < body.length := by
    by_contra hc
    rw [List.take_of_length_le (by omega)] at hj
    omega
  have h0 := atL_take body ⟨sizeL body, 0, 0⟩ 0 j hjl
  rw [Nat.zero_add, ← hj] at h0
  rw [(atL_unique hat' h0).2]
  rw [Layout.beq_f (by omega), Bool.cond_false, Option.isSome_iff_exists] at hx2
  obtain ⟨st', he⟩ := hx2
  rw [recAtP_eq] at he
  exact enterOk_of_enter he

theorem stAt_zero (hY : D.lay.ok = true) (c : Ctx) : (D.stAt c 0).b = 0 ∧ (D.stAt c 0).c = c ∧ (D.stAt c 0).lo = 0 := by
  have h0 : (D.lay.blk 0).cs = 0 := (Layout.root hY).2.2.1
  unfold LCert.stAt
  simp only [seqN_eq, Nat.beq_refl, Bool.cond_true, h0]
  generalize Core.dropR D.stmtS (Nat.div 0 stmtC) = l
  cases l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs => cases Nat.beq (0 % stmtC) 0 <;> exact ⟨rfl, rfl, rfl⟩

/-- **Parts covering the body from its start** enter its first position from block `0` at
offset `0`. -/
theorem enter_first_of_parts {G : Check.Glob} {C : Check.Cert} {body : List Stmt} (hY : D.lay.ok = true) (hs : D.CutsSorted)
    (hroot : RootOk D (sizeL body)) {ok : ℕ → LCert.St → Atom → Bool} {s : Stmt} {c : Ctx}
    (hat : AtL ⟨sizeL body, 0, 0⟩ 0 body 0 s c) (hA : D.AtomGate C ok 0 s) :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)), partsCover 0 0 ts body.length = true →
      (∀ t ∈ ts, D.partOkA ok G C ((body.drop t.1).take (t.2.1 - t.1)) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) →
      D.EnterOk 0 ⟨sizeL body, 0, 0⟩ 0 0 c
  | [], hc, _ => by
    simp only [partsCover, Nat.beq_eq] at hc
    have h0 : body = [] := List.length_eq_zero_iff.mp hc.symm
    subst h0
    exact absurd (atL_range hat).2 (by simp [sizeL])
  | t :: ts, hc, hall => by
    obtain ⟨i', j, p', pN, nb⟩ := t
    simp only [partsCover, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
    obtain ⟨⟨⟨rfl, -⟩, rfl⟩, hc⟩ := hc
    have h := hall _ List.mem_cons_self
    have hn : (D.lay.blk 0).se = sizeL body := congrArg Ctx.e hroot.2
    simp only [LCert.partOkA, seqN_eq, hn] at h
    obtain ⟨x, hf, hx⟩ := option_rec_some h
    by_cases hj : j = 0
    · subst hj
      have hpN : pN = 0 := by
        rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at hx
        rw [← hx.1.1, (foldL_spec _ hf).1]
        simp [sizeL]
      subst hpN
      exact enter_first_of_parts hY hs hroot hat hA ts hc fun t ht ↦ hall t (List.mem_cons_of_mem _ ht)
    · obtain ⟨b0, c0, l0⟩ := stAt_zero (D := D) hY ⟨sizeL body, 0, 0⟩
      have hat' : AtL ⟨sizeL body, 0, 0⟩ 0 ((body.drop 0).take (j - 0)) 0 s c := by
        cases body with
        | nil => simp [sizeL] at hat; exact absurd (atL_range hat).2 (by simp [sizeL])
        | cons s0 body' =>
          cases j with
          | zero => exact absurd rfl hj
          | succ j =>
            cases hat with
            | head => exact .head ..
            | inside h => exact absurd (atS_range h).1 (Nat.lt_irrefl _)
            | tail h => have := atL_range h; have := size_pos s0; omega
      have := enter_first hs (stAt_inv hs hroot 0) hf hat' hA
      rwa [b0, c0, l0] at this

theorem Walks.chks {G : Check.Glob} {C : Check.Cert} {body : List Stmt} {c : Ctx} {p : ℕ} {ss : List Stmt}
    (h : D.Walks G C body c p ss) : D.Chks G C c p ss := fun q s c' hat ↦ chk_of_walk (h q s c' hat)

theorem walks_append {G : Check.Glob} {C : Check.Cert} {body : List Stmt} {c : Ctx} {p : ℕ} {l1 l2 : List Stmt}
    (h1 : D.Walks G C body c p l1) (h2 : D.Walks G C body c (p + sizeL l1) l2) : D.Walks G C body c p (l1 ++ l2) :=
  fun q s c' hat ↦ (atL_append l1 hat).elim (h1 q s c') (h2 q s c')

/-- **Parts covering the body, by position**: from statement `i` at position `p` on. -/
theorem walks_of_parts {G : Check.Glob} {C : Check.Cert} {body : List Stmt} (hs : D.CutsSorted) (hroot : RootOk D (sizeL body))
    {ok : ℕ → LCert.St → Atom → Bool} (hA : ∀ q s c', AtL ⟨sizeL body, 0, 0⟩ 0 body q s c' → D.AtomGate C ok q s) :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i p : ℕ), p = sizeL (body.take i) → partsCover i p ts body.length = true →
      (∀ t ∈ ts, D.partOkA ok G C ((body.drop t.1).take (t.2.1 - t.1)) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) →
      D.Walks G C body ⟨sizeL body, 0, 0⟩ p (body.drop i)
  | [], i, p, _, hc, _ => by
    simp only [partsCover, Nat.beq_eq] at hc
    subst hc
    rw [List.drop_length]
    intro q s c' hat
    nomatch hat
  | t :: ts, i, p, hp, hc, hall => by
    obtain ⟨i', j, p', pN, nb⟩ := t
    simp only [partsCover, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
    obtain ⟨⟨⟨rfl, hij⟩, rfl⟩, hc⟩ := hc
    obtain ⟨hw, hpN⟩ := walks_of_partOk (i := i') (j := j) (pN := pN) (nb := nb) hs hroot hA hp hij
      (hall _ List.mem_cons_self)
    have hpN' : pN = sizeL (body.take j) := by rw [hpN, hp, take_split body hij, sizeL_append]
    have ih := walks_of_parts hs hroot hA ts j pN hpN' hc (fun t ht ↦ hall t (List.mem_cons_of_mem _ ht))
    have e : (body.drop i').drop (j - i') = body.drop j := by rw [List.drop_drop]; congr 1; omega
    rw [← List.take_append_drop (j - i') (body.drop i'), e]
    exact walks_append hw (hpN ▸ ih)

end

end LeanVM.Guest.Local
