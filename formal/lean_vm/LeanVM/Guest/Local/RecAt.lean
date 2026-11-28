/-
  LeanVM.Guest.Local.RecAt

  The record the local check's walk pops at a position is the certificate's record of that
  position: the walk's facts, by position.
-/

module

public import LeanVM.Guest.Local.Parts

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

@[expose] public section

/-- The record of position `q`: slot `q % stmtC` of chunk `q / stmtC`. -/
noncomputable def LCert.recAt (D : LCert) (q : ℕ) : ℕ := fld (D.stmtS.getD (q / stmtC) 0) (stmtW * (q % stmtC)) stmtW

/-- The records a state has left are those from position `q` on, or none. -/
def LCert.Canon (D : LCert) (st : LCert.St) (q : ℕ) : Prop :=
  (q % stmtC = 0 ∧ st.ak = 0 ∧ st.ar = D.stmtS.drop (q / stmtC)) ∨
    (q % stmtC ≠ 0 ∧ st.ak = stmtC - q % stmtC ∧ st.ax = D.stmtS.getD (q / stmtC) 0 >>> (stmtW * (q % stmtC)) ∧
      st.ar = D.stmtS.drop (q / stmtC + 1)) ∨
    (st.ak = 0 ∧ st.ar = [])

/-- **Position `q`'s check**, against its record, from a good state of its context (its block
entered and a cut at `q` passed): an atom's witnesses before the block's limit and the block's
exit after it, a control statement's check resuming at some offset. -/
def LCert.Chk (D : LCert) (F : Exec.Facts) (q : ℕ) (c : Ctx) : Stmt → Prop
  | .atom a => ∃ st, D.Good st ∧ st.c = c ∧ st.b = (AtomRec.ofNat (D.recAt q)).blk ∧
      D.atomOk F (AtomRec.ofNat (D.recAt q)) st.cs st.lim a = true ∧ D.lastOk st q st.lo = true
  | s => ∃ st lo, D.Good st ∧ st.c = c ∧ st.b = sBlk (D.recAt q) ∧ D.ctlOk st q (D.recAt q) s = some lo

/-- Every position's check, in the block `ss` at `p` of context `c`. -/
def LCert.Chks (D : LCert) (F : Exec.Facts) (c : Ctx) (p : ℕ) (ss : List Stmt) : Prop :=
  ∀ q s c', AtL c p ss q s c' → D.Chk F q c' s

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
next position in the context `At` gives it. -/
def LCert.Next (D : LCert) (At : ℕ → Ctx → Prop) (q b : ℕ) (c : Ctx) (lo : ℕ) : Prop :=
  ∀ c', At (q + 1) c' → D.EnterOk b c lo (q + 1) c'

/-- Statement `s`'s check at position `q` in the state `st`, resuming at `lo`. -/
def LCert.StmtAt (D : LCert) (F : Exec.Facts) (st : LCert.St) (q lo : ℕ) : Stmt → Prop
  | .atom a => st.b = (AtomRec.ofNat (D.recAt q)).blk ∧
      D.atomOk F (AtomRec.ofNat (D.recAt q)) st.cs st.lim a = true ∧ D.lastOk st q st.lo = true ∧ lo = st.lo ∧
      rCtl (D.recAt q) = 0
  | s => st.b = sBlk (D.recAt q) ∧ D.ctlOk st q (D.recAt q) s = some lo ∧ rCtl (D.recAt q) = 1 ∧
      kindOk (sKind (D.recAt q)) s = true

/-- **Position `q`'s walk**: the state its statement is checked in, its block's, entered with the
run at the record's `rFr`, a cut at `q` crossed, the cuts after `q` left; the check resuming at
`lo`; and the next position entered from there (in the context `At` gives it). -/
def LCert.Walk (D : LCert) (F : Exec.Facts) (At : ℕ → Ctx → Prop) (q : ℕ) (c : Ctx) (s : Stmt) : Prop :=
  ∃ st lo, D.Good st ∧ st.c = c ∧ D.Crossed (rFr (D.recAt q)) q st.lo ∧ st.cr = D.cuts.filter (q < ·.1) ∧
    D.StmtAt F st q lo s ∧ D.Next At q st.b c lo

/-- Every position's walk, in the block `ss` at `p` of context `c`. -/
def LCert.Walks (D : LCert) (F : Exec.Facts) (At : ℕ → Ctx → Prop) (c : Ctx) (p : ℕ) (ss : List Stmt) : Prop :=
  ∀ q s c', AtL c p ss q s c' → D.Walk F At q c' s

/-- The contexts of a body's positions. -/
def bodyAt (body : List Stmt) (q : ℕ) (c : Ctx) : Prop := ∃ s, AtL ⟨sizeL body, 0, 0⟩ 0 body q s c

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
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, ax, ak, ar⟩ := st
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
    st'.ax = st.ax ∧ st'.ak = st.ak ∧ st'.ar = st.ar := by
  obtain ⟨b0, cs0, ce0, ⟨e0, t0, a0⟩, dl0, lo0, ci, cr, ax, ak, ar⟩ := st
  obtain ⟨e, t, a⟩ := c
  simp only [LCert.enter, Bool.cond_eq_ite, seqN_eq] at h
  split_ifs at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨lo, -, h⟩ := bindO_eq_some h
    split_ifs at h
    cases h; exact ⟨rfl, rfl, rfl⟩

theorem cross_recs {st st' : LCert.St} {q : ℕ} (h : D.cross st q = some st') :
    st'.ax = st.ax ∧ st'.ak = st.ak ∧ st'.ar = st.ar := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, ax, ak, ar⟩ := st
  cases cr with
  | nil => cases h; exact ⟨rfl, rfl, rfl⟩
  | cons r rs =>
    simp only [LCert.cross, Bool.cond_eq_ite, Nat.beq_eq, seqN_eq] at h
    split_ifs at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem canon_of_recs {st st' : LCert.St} {q : ℕ} (h : D.Canon st q) (hx : st'.ax = st.ax)
    (hk : st'.ak = st.ak) (hr : st'.ar = st.ar) : D.Canon st' q := by
  unfold LCert.Canon at h ⊢
  rw [hx, hk, hr]; exact h

/-- **A step from a canonical state** checks the position's record and leaves a canonical state. -/
theorem step_chk {F : Exec.Facts} {st st' : LCert.St} {q : ℕ} {s : Stmt} {c : Ctx} (hst : D.Good st)
    (hc : D.Canon st q) (h : D.step F st q s c = some st') : D.Chk F q c s ∧ D.Canon st' (q + 1) := by
  unfold LCert.step at h
  obtain ⟨⟨x, st1⟩, hp, h⟩ := bindO_eq_some h
  obtain ⟨rfl, hc1, -⟩ := pop_canon hc hp
  have hg1 := pop_good hst hp
  have key : ∀ {b : ℕ} {st2 st3 : LCert.St}, D.enter st1 b c (D.recAt q) q = some st2 → D.cross st2 q = some st3 →
      D.Good st3 ∧ st3.c = c ∧ st3.b = b ∧ D.Canon st3 (q + 1) := by
    intro b st2 st3 he hx
    obtain ⟨hg, hcc⟩ := enter_cross_good hg1 he hx
    obtain ⟨h1, h2, h3⟩ := enter_recs he
    obtain ⟨h4, h5, h6⟩ := cross_recs hx
    exact ⟨hg, hcc, (cross_good hx).1.trans (enter_good hg1 he).2.1,
      canon_of_recs hc1 (h4.trans h1) (h5.trans h2) (h6.trans h3)⟩
  cases s with
  | atom a =>
    dsimp only at h
    cases hr : Nat.beq (rCtl (D.recAt q)) 0
    · rw [hr] at h; cases h
    rw [hr] at h
    obtain ⟨st2, he, h⟩ := bindO_eq_some h
    obtain ⟨st3, hx, h⟩ := bindO_eq_some h
    obtain ⟨hg, hcc, hbb, hcn⟩ := key he hx
    cases hb : (D.atomOk F (AtomRec.ofNat (D.recAt q)) st3.cs st3.lim a && D.lastOk st3 q st3.lo)
    · rw [hb] at h; cases h
    · rw [hb] at h; cases h
      rw [Bool.and_eq_true] at hb
      exact ⟨⟨st', hg, hcc, hbb, hb.1, hb.2⟩, hcn⟩
  | _ =>
    dsimp only at h
    simp only [Bool.cond_eq_ite] at h
    split_ifs at h
    obtain ⟨st2, he, h⟩ := bindO_eq_some h
    obtain ⟨st3, hx, h⟩ := bindO_eq_some h
    obtain ⟨lo, hlo, h⟩ := bindO_eq_some h
    cases h
    obtain ⟨hg, hcc, hbb, hcn⟩ := key he hx
    refine ⟨⟨st3, lo, hg, hcc, hbb, hlo⟩, ?_⟩
    obtain ⟨b, cs, ce, c, dl, lo', ci, cr, ax, ak, ar⟩ := st3
    exact hcn

theorem stAt_canon (c : Ctx) (p : ℕ) : D.Canon (D.stAt c p) p := by
  unfold LCert.stAt
  simp only [seqN_eq]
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
  rw [show Nat.div p stmtC = p / stmtC from rfl, show Nat.mod p stmtC = p % stmtC from rfl]
  cases hd : D.stmtS.drop (p / stmtC) with
  | nil =>
    have : D.stmtS.getD (p / stmtC) 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by have := congrArg List.length hd; simp at this; omega)]
      rfl
    rw [this]
    show (0 : ℕ) = Nat.mod (Nat.shiftRight 0 (stmtW * (p % stmtC))) (Nat.pow 2 stmtW)
    rw [show Nat.shiftRight 0 (stmtW * (p % stmtC)) = 0 from Nat.zero_shiftRight _]
    generalize Nat.pow 2 stmtW = m
    exact (Nat.zero_mod m).symm
  | cons x xs => rw [(getD_drop hd).1]; rfl

/-! ## The walk, position by position -/

theorem pop_eq {st st' : LCert.St} {y : ℕ} (h : LCert.pop st = some (y, st')) :
    st'.b = st.b ∧ st'.c = st.c ∧ st'.lo = st.lo ∧ st'.cr = st.cr := by
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, ax, ak, ar⟩ := st
  cases ak with
  | zero =>
    cases ar with
    | nil => cases h
    | cons x xs => simp only [LCert.pop, seqN_eq] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k => simp only [LCert.pop, seqN_eq] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **What `enter` accepts**: the same block and context, the record's `rFr` the run's offset; or
another block of the context, its offset `loIn`'s; either way the run then at `rFr`. -/
theorem enter_spec {st st' : LCert.St} {b : ℕ} {c : Ctx} {y q : ℕ} (h : D.enter st b c y q = some st') :
    ((st.b = b ∧ st.c = c ∧ rFr y = st.lo) ∨ (¬ (st.b = b ∧ st.c = c) ∧ b < D.lay.nb ∧ (D.lay.blk b).ctx = c ∧
      D.loIn b (D.lay.blk b).cs c.a q y = some (rFr y))) ∧ st'.lo = rFr y ∧ st'.cr = st.cr := by
  obtain ⟨b0, cs0, ce0, ⟨e0, t0, a0⟩, dl0, lo0, ci, cr, ax, ak, ar⟩ := st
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
  obtain ⟨b, cs, ce, c, dl, lo, ci, cr, ax, ak, ar⟩ := st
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

/-- **A step**, from a canonical state its block's with the cuts from `q` left: its statement's
check in a state its block's (entered, a cut at `q` crossed, the cuts after `q` left), and the
state it leaves, at that block and resume offset; the position entered from the state it started in. -/
theorem step_walk {F : Exec.Facts} (hs : D.CutsSorted) {st st' : LCert.St} {q : ℕ} {s : Stmt} {c : Ctx}
    (hst : D.Good st) (hc : D.Canon st q) (hcr : st.cr = D.cuts.filter (q ≤ ·.1)) (h : D.step F st q s c = some st') :
    (∃ st3 lo, D.Good st3 ∧ st3.c = c ∧ D.Crossed (rFr (D.recAt q)) q st3.lo ∧ st3.cr = D.cuts.filter (q < ·.1) ∧
      D.StmtAt F st3 q lo s ∧ st'.b = st3.b ∧ st'.lo = lo) ∧
    D.Good st' ∧ st'.c = c ∧ D.Canon st' (q + 1) ∧ st'.cr = D.cuts.filter (q < ·.1) ∧ D.EnterOk st.b st.c st.lo q c := by
  have hcn := (step_chk hst hc h).2
  have hgd := step_good hst h
  unfold LCert.step at h
  obtain ⟨⟨x, st1⟩, hp, h⟩ := bindO_eq_some h
  obtain ⟨rfl, -⟩ := pop_canon hc hp
  obtain ⟨p1, p2, p3, p4⟩ := pop_eq hp
  have hg1 := pop_good hst hp
  have key : ∀ {b : ℕ} {st2 st3 : LCert.St}, D.enter st1 b c (D.recAt q) q = some st2 → D.cross st2 q = some st3 →
      D.Good st3 ∧ st3.c = c ∧ st3.b = b ∧ D.Crossed (rFr (D.recAt q)) q st3.lo ∧
        st3.cr = D.cuts.filter (q < ·.1) ∧ D.EnterOk st.b st.c st.lo q c := by
    intro b st2 st3 he hx
    obtain ⟨hg, hcc⟩ := enter_cross_good hg1 he hx
    obtain ⟨hk, hl, hr⟩ := enter_spec he
    obtain ⟨hx1, hx2⟩ := cross_spec hs (hr.trans (p4.trans hcr)) hx
    refine ⟨hg, hcc, (cross_good hx).1.trans (enter_good hg1 he).2.1, hl ▸ hx1, hx2, b, ?_⟩
    rw [← p1, ← p2, ← p3]
    rcases hk with h | h
    · exact .inl ⟨h.1, h.2.1, h.2.2⟩
    · exact .inr h
  cases s with
  | atom a =>
    dsimp only at h
    cases hr : Nat.beq (rCtl (D.recAt q)) 0
    · rw [hr] at h; cases h
    rw [hr] at h
    obtain ⟨st2, he, h⟩ := bindO_eq_some h
    obtain ⟨st3, hx, h⟩ := bindO_eq_some h
    obtain ⟨hg, hcc, hbb, hX, hcr3, hE⟩ := key he hx
    cases hb : (D.atomOk F (AtomRec.ofNat (D.recAt q)) st3.cs st3.lim a && D.lastOk st3 q st3.lo)
    · rw [hb] at h; cases h
    · rw [hb] at h; cases h
      rw [Bool.and_eq_true] at hb
      exact ⟨⟨st', st'.lo, hg, hcc, hX, hcr3, ⟨hbb, hb.1, hb.2, rfl, Nat.eq_of_beq_eq_true hr⟩, rfl, rfl⟩, hg, hcc,
        hcn, hcr3, hE⟩
  | _ =>
    dsimp only at h
    simp only [Bool.cond_eq_ite] at h
    split_ifs at h with h0
    simp only [Bool.and_eq_true, Nat.beq_eq] at h0
    obtain ⟨st2, he, h⟩ := bindO_eq_some h
    obtain ⟨st3, hx, h⟩ := bindO_eq_some h
    obtain ⟨lo, hlo, h⟩ := bindO_eq_some h
    cases h
    obtain ⟨hg, hcc, hbb, hX, hcr3, hE⟩ := key he hx
    obtain ⟨b, cs, ce, c', dl, lo', ci, cr, ax, ak, ar⟩ := st3
    exact ⟨⟨_, lo, hg, hcc, hX, hcr3, ⟨hbb, hlo, h0⟩, rfl, rfl⟩, hgd.1, hgd.2, hcn, hcr3, hE⟩

/-- **A fold that returns, from a canonical state its block's with the cuts from `p` left, walks
every position**, the contexts `At` gives the positions its own (`hAt`), and the state it leaves
entering the position after it (`hend`). -/
theorem walks_of_fold {F : Exec.Facts} (hs : D.CutsSorted) {At : ℕ → Ctx → Prop} {ss : List Stmt} {c : Ctx}
    {p : ℕ} {st : LCert.St} {es : List ℕ} {x : FoldR LCert.St} (hst : D.Good st) (hc : D.Canon st p)
    (hcr : st.cr = D.cuts.filter (p ≤ ·.1)) (h : foldL (D.step F) ss c p st es = some x)
    (hAt : ∀ q s c' c'', AtL c p ss q s c' → At q c'' → c'' = c')
    (hend : ∀ c', At (p + sizeL ss) c' → D.EnterOk x.2.1.b x.2.1.c x.2.1.lo (p + sizeL ss) c') :
    D.Walks F At c p ss := by
  obtain ⟨hx1, f, hf0, hf1, hf⟩ := foldL_spec ss h
  have hg : ∀ i, i ≤ sizeL ss → D.Good (f (p + i)) ∧ D.Canon (f (p + i)) (p + i) ∧
      (f (p + i)).cr = D.cuts.filter (p + i ≤ ·.1) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.add_zero, hf0]; exact ⟨hst, hc, hcr⟩
    | succ i ih =>
      intro hi
      obtain ⟨s, c', hat⟩ := atL_exists ss c p (p + i) (by omega) (by omega)
      obtain ⟨hgi, hci, hcri⟩ := ih (by omega)
      obtain ⟨-, hg', -, hc', hcr', -⟩ := step_walk hs hgi hci hcri (hf _ _ _ hat)
      refine ⟨hg', hc', ?_⟩
      rw [show p + (i + 1) = p + i + 1 from rfl, hcr']
      congr 1
  have hpos : ∀ q, p ≤ q → q ≤ p + sizeL ss → D.Good (f q) ∧ D.Canon (f q) q ∧
      (f q).cr = D.cuts.filter (q ≤ ·.1) := fun q h1 h2 ↦ by
    have := hg (q - p) (by omega)
    rwa [show p + (q - p) = q by omega] at this
  intro q s c' hat
  have hr := atL_range hat
  obtain ⟨hgq, hcq, hcrq⟩ := hpos q hr.1 (by omega)
  obtain ⟨⟨st3, lo, h1, h2, h3, h4, h5, hb, hl⟩, -, hc', -, -, -⟩ := step_walk hs hgq hcq hcrq (hf q s c' hat)
  refine ⟨st3, lo, h1, h2, h3, h4, h5, fun c'' hc'' ↦ ?_⟩
  rw [← hb, ← hl, ← hc']
  by_cases hq : q + 1 < p + sizeL ss
  · obtain ⟨s2, c2, hat2⟩ := atL_exists ss c p (q + 1) (by omega) hq
    obtain ⟨hg2, hc2, hcr2⟩ := hpos (q + 1) (by omega) (by omega)
    obtain ⟨-, -, -, -, -, hE⟩ := step_walk hs hg2 hc2 hcr2 (hf _ _ _ hat2)
    rw [hAt _ _ _ _ hat2 hc'']
    exact hE
  · have he : q + 1 = p + sizeL ss := by omega
    rw [he] at hc'' ⊢
    have := hend c'' hc''
    rwa [← hf1, hx1] at this

/-- A fold that returns enters its first position from its first state. -/
theorem enter_first {F : Exec.Facts} (hs : D.CutsSorted) {ss : List Stmt} {c : Ctx} {p : ℕ} {st : LCert.St}
    {es : List ℕ} {x : FoldR LCert.St} (hst : D.Good st) (hc : D.Canon st p) (hcr : st.cr = D.cuts.filter (p ≤ ·.1))
    (h : foldL (D.step F) ss c p st es = some x) {s : Stmt} {c' : Ctx} (hat : AtL c p ss p s c') :
    D.EnterOk st.b st.c st.lo p c' := by
  obtain ⟨-, f, hf0, -, hf⟩ := foldL_spec ss h
  have := (step_walk hs (hf0 ▸ hst) (hf0 ▸ hc) (hf0 ▸ hcr) (hf p s c' hat)).2.2.2.2.2
  rwa [hf0] at this

theorem chk_of_walk {F : Exec.Facts} {At : ℕ → Ctx → Prop} {q : ℕ} {c : Ctx} {s : Stmt} (h : D.Walk F At q c s) :
    D.Chk F q c s := by
  obtain ⟨st, lo, hg, hc, -, -, hs, -⟩ := h
  cases s with
  | atom a => exact ⟨st, hg, hc, hs.1, hs.2.1, hs.2.2.1⟩
  | _ => exact ⟨st, lo, hg, hc, hs.1, hs.2.1⟩

/-- Positions of a body hold one context each. -/
theorem bodyAt_eq {body : List Stmt} {q : ℕ} {s : Stmt} {c c' : Ctx} (h : AtL ⟨sizeL body, 0, 0⟩ 0 body q s c)
    (h' : bodyAt body q c') : c' = c := by
  obtain ⟨s', h'⟩ := h'
  exact (atL_unique h' h).2

/-- **The whole body's walk, by position.** -/
theorem walks_of_bodyOk {F : Exec.Facts} {cf : Fn} (hs : D.CutsSorted) (hroot : RootOk D (sizeL cf.body))
    (h : D.bodyOk F cf = true) : D.Walks F (bodyAt cf.body) ⟨sizeL cf.body, 0, 0⟩ 0 cf.body := by
  simp only [LCert.bodyOk, seqN_eq] at h
  obtain ⟨x, hx, -⟩ := option_rec_some h
  obtain ⟨h1, h2⟩ := hroot
  refine walks_of_fold hs ?_ ?_ ?_ hx (fun q s c' c'' hat h ↦ bodyAt_eq hat h)
    fun c' ⟨s, hat⟩ ↦ absurd (atL_range hat).2 (by omega)
  · exact ⟨h1, h2, rfl, rfl, rfl⟩
  · refine .inl ⟨Nat.zero_mod _, rfl, ?_⟩
    show D.stmtS = D.stmtS.drop (0 / stmtC)
    rw [Nat.zero_div, List.drop_zero]
  · exact (List.filter_eq_self.mpr fun r _ ↦ by simp).symm

/-- **The whole body's first position** is entered from block `0` at offset `0`. -/
theorem enter_first_of_bodyOk {F : Exec.Facts} {cf : Fn} (hs : D.CutsSorted) (hroot : RootOk D (sizeL cf.body))
    (h : D.bodyOk F cf = true) {s : Stmt} {c : Ctx} (hat : AtL ⟨sizeL cf.body, 0, 0⟩ 0 cf.body 0 s c) :
    D.EnterOk 0 ⟨sizeL cf.body, 0, 0⟩ 0 0 c := by
  simp only [LCert.bodyOk, seqN_eq] at h
  obtain ⟨x, hx, -⟩ := option_rec_some h
  obtain ⟨h1, h2⟩ := hroot
  refine enter_first hs ?_ ?_ ?_ hx hat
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
  generalize D.stmtS.drop (Nat.div p stmtC) = l
  cases l with
  | nil => rfl
  | cons x xs => cases Nat.beq (p % stmtC) 0 <;> rfl

/-- **A part's walk, by position**, and its end: the top-level statements `[i, j)` of the body. -/
theorem walks_of_partOk {F : Exec.Facts} {body : List Stmt} (hs : D.CutsSorted) (hroot : RootOk D (sizeL body))
    {i j p pN nb : ℕ} (hp : p = sizeL (body.take i)) (hij : i ≤ j)
    (h : D.partOk F ((body.drop i).take (j - i)) p pN nb = true) :
    D.Walks F (bodyAt body) ⟨sizeL body, 0, 0⟩ p ((body.drop i).take (j - i)) ∧
      pN = p + sizeL ((body.drop i).take (j - i)) := by
  have hn : (D.lay.blk 0).se = sizeL body := congrArg Ctx.e hroot.2
  simp only [LCert.partOk, seqN_eq, hn] at h
  obtain ⟨x, hf, hx⟩ := option_rec_some h
  rw [Bool.and_eq_true, Nat.beq_eq] at hx
  have hpN : pN = p + sizeL ((body.drop i).take (j - i)) := by rw [← hx.1, (foldL_spec _ hf).1]
  have hj : pN = sizeL (body.take j) := by rw [hpN, hp, take_split body hij, sizeL_append]
  have lift : ∀ {q s c'}, AtL ⟨sizeL body, 0, 0⟩ p ((body.drop i).take (j - i)) q s c' →
      AtL ⟨sizeL body, 0, 0⟩ 0 body q s c' := by
    intro q s c' hat
    have h1 : AtL ⟨sizeL body, 0, 0⟩ (0 + sizeL (body.take i)) (body.drop i) q s c' := by
      rw [Nat.zero_add, ← hp, ← List.take_append_drop (j - i) (body.drop i)]
      exact atL_appL hat
    have h2 := atL_appR (body.take i) h1
    rwa [List.take_append_drop] at h2
  refine ⟨walks_of_fold hs (stAt_good hroot p) (stAt_canon _ p) (stAt_cr hs _ p) hf
    (fun q s c' c'' hat h ↦ bodyAt_eq (lift hat) h) fun c' hc' ↦ ?_, hpN⟩
  rw [← hpN] at hc' ⊢
  obtain ⟨s', hat'⟩ := hc'
  have hlt : pN < sizeL body := by have := (atL_range hat').2; omega
  have hjl : j < body.length := by
    by_contra hc
    rw [List.take_of_length_le (by omega)] at hj
    omega
  have h0 := atL_take body ⟨sizeL body, 0, 0⟩ 0 j hjl
  rw [Nat.zero_add, ← hj] at h0
  rw [(atL_unique hat' h0).2]
  have hx2 := hx.2
  rw [Layout.beq_f (by omega), Bool.cond_false, Option.isSome_iff_exists] at hx2
  obtain ⟨st', he⟩ := hx2
  rw [recAtP_eq] at he
  exact enterOk_of_enter he

theorem stAt_zero (hY : D.lay.ok = true) (c : Ctx) : (D.stAt c 0).b = 0 ∧ (D.stAt c 0).c = c ∧ (D.stAt c 0).lo = 0 := by
  have h0 : (D.lay.blk 0).cs = 0 := (Layout.root hY).2.2.1
  unfold LCert.stAt
  simp only [seqN_eq, Nat.beq_refl, Bool.cond_true, h0]
  generalize D.stmtS.drop (Nat.div 0 stmtC) = l
  cases l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs => cases Nat.beq (0 % stmtC) 0 <;> exact ⟨rfl, rfl, rfl⟩

/-- **Parts covering the body from its start** enter its first position from block `0` at
offset `0`. -/
theorem enter_first_of_parts {F : Exec.Facts} {body : List Stmt} (hY : D.lay.ok = true) (hs : D.CutsSorted)
    (hroot : RootOk D (sizeL body)) {s : Stmt} {c : Ctx} (hat : AtL ⟨sizeL body, 0, 0⟩ 0 body 0 s c) :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)), partsCover 0 0 ts body.length = true →
      (∀ t ∈ ts, D.partOk F ((body.drop t.1).take (t.2.1 - t.1)) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) →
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
    simp only [LCert.partOk, seqN_eq, hn] at h
    obtain ⟨x, hf, hx⟩ := option_rec_some h
    by_cases hj : j = 0
    · subst hj
      have hpN : pN = 0 := by
        rw [Bool.and_eq_true, Nat.beq_eq] at hx
        rw [← hx.1, (foldL_spec _ hf).1]
        simp [sizeL]
      subst hpN
      exact enter_first_of_parts hY hs hroot hat ts hc fun t ht ↦ hall t (List.mem_cons_of_mem _ ht)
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
      have := enter_first hs (stAt_good hroot 0) (stAt_canon _ 0) (stAt_cr hs _ 0) hf hat'
      rwa [b0, c0, l0] at this

theorem Walks.chks {F : Exec.Facts} {At : ℕ → Ctx → Prop} {c : Ctx} {p : ℕ} {ss : List Stmt}
    (h : D.Walks F At c p ss) : D.Chks F c p ss := fun q s c' hat ↦ chk_of_walk (h q s c' hat)

theorem walks_append {F : Exec.Facts} {At : ℕ → Ctx → Prop} {c : Ctx} {p : ℕ} {l1 l2 : List Stmt}
    (h1 : D.Walks F At c p l1) (h2 : D.Walks F At c (p + sizeL l1) l2) : D.Walks F At c p (l1 ++ l2) :=
  fun q s c' hat ↦ (atL_append l1 hat).elim (h1 q s c') (h2 q s c')

/-- **Parts covering the body, by position**: from statement `i` at position `p` on. -/
theorem walks_of_parts {F : Exec.Facts} {body : List Stmt} (hs : D.CutsSorted) (hroot : RootOk D (sizeL body)) :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i p : ℕ), p = sizeL (body.take i) → partsCover i p ts body.length = true →
      (∀ t ∈ ts, D.partOk F ((body.drop t.1).take (t.2.1 - t.1)) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) →
      D.Walks F (bodyAt body) ⟨sizeL body, 0, 0⟩ p (body.drop i)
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
    obtain ⟨hw, hpN⟩ := walks_of_partOk (i := i') (j := j) (pN := pN) (nb := nb) hs hroot hp hij
      (hall _ List.mem_cons_self)
    have hpN' : pN = sizeL (body.take j) := by rw [hpN, hp, take_split body hij, sizeL_append]
    have ih := walks_of_parts hs hroot ts j pN hpN' hc (fun t ht ↦ hall t (List.mem_cons_of_mem _ ht))
    have e : (body.drop i').drop (j - i') = body.drop j := by rw [List.drop_drop]; congr 1; omega
    rw [← List.take_append_drop (j - i') (body.drop i'), e]
    exact walks_append hw (hpN ▸ ih)

end

end LeanVM.Guest.Local
