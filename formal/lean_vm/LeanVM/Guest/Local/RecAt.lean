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
state of a walk that returns is canonical at its position (`chks_of_fold`). `Chks` restates
`LCert.Steps` with the record named: at each position, the statement's check against `recAt q`
from a good state of its context.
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

/-- **A fold that returns from a canonical state checks every position against its record.** -/
theorem chks_of_fold {F : Exec.Facts} {ss : List Stmt} {c : Ctx} {p : ℕ} {st : LCert.St} {es : List ℕ}
    {x : FoldR LCert.St} (hst : D.Good st) (hc : D.Canon st p) (h : foldL (D.step F) ss c p st es = some x) :
    D.Chks F c p ss := by
  obtain ⟨-, f, hf0, -, hf⟩ := foldL_spec ss h
  have hg : ∀ i, i ≤ sizeL ss → D.Good (f (p + i)) ∧ D.Canon (f (p + i)) (p + i) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.add_zero, hf0]; exact ⟨hst, hc⟩
    | succ i ih =>
      intro hi
      obtain ⟨s, c', hat⟩ := atL_exists ss c p (p + i) (by omega) (by omega)
      have hs := hf _ _ _ hat
      obtain ⟨hgi, hci⟩ := ih (by omega)
      exact ⟨(step_good hgi hs).1, (step_chk hgi hci hs).2⟩
  intro q s c' hat
  have hr := atL_range hat
  obtain ⟨hgq, hcq⟩ := hg (q - p) (by omega)
  rw [show p + (q - p) = q by omega] at hgq hcq
  exact (step_chk hgq hcq (hf q s c' hat)).1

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

/-- **The whole body's check, by position.** -/
theorem chks_of_bodyOk {F : Exec.Facts} {cf : Fn} (hroot : RootOk D (sizeL cf.body)) (h : D.bodyOk F cf = true) :
    D.Chks F ⟨sizeL cf.body, 0, 0⟩ 0 cf.body := by
  simp only [LCert.bodyOk, seqN_eq] at h
  obtain ⟨x, hx, -⟩ := option_rec_some h
  obtain ⟨h1, h2⟩ := hroot
  refine chks_of_fold ?_ ?_ hx
  · exact ⟨h1, h2, rfl, rfl⟩
  · refine .inl ⟨Nat.zero_mod _, rfl, ?_⟩
    show D.stmtS = D.stmtS.drop (0 / stmtC)
    rw [Nat.zero_div, List.drop_zero]

/-- **A part's check, by position**, and its end. -/
theorem chks_of_partOk {F : Exec.Facts} {n : ℕ} (hroot : RootOk D n) {ss : List Stmt} {p pN nb : ℕ}
    (h : D.partOk F ss p pN nb = true) : D.Chks F ⟨n, 0, 0⟩ p ss ∧ pN = p + sizeL ss := by
  have hn : (D.lay.blk 0).se = n := congrArg Ctx.e hroot.2
  simp only [LCert.partOk, seqN_eq, hn] at h
  obtain ⟨x, hf, hx⟩ := option_rec_some h
  have hx' : x.1 = pN := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ ▸ hx).1
  exact ⟨chks_of_fold (stAt_good hroot p) (stAt_canon _ p) hf, by rw [← hx']; exact (foldL_spec ss hf).1⟩

theorem chks_append {F : Exec.Facts} {c : Ctx} {p : ℕ} {l1 l2 : List Stmt} (h1 : D.Chks F c p l1)
    (h2 : D.Chks F c (p + sizeL l1) l2) : D.Chks F c p (l1 ++ l2) := fun q s c' hat ↦
  (atL_append l1 hat).elim (h1 q s c') (h2 q s c')

/-- **Parts covering the body, by position**: from statement `i` at position `p` on. -/
theorem chks_of_parts {F : Exec.Facts} {body : List Stmt} {n : ℕ} (hroot : RootOk D n) :
    ∀ (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i p : ℕ), partsCover i p ts body.length = true →
      (∀ t ∈ ts, D.partOk F ((body.drop t.1).take (t.2.1 - t.1)) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) →
      D.Chks F ⟨n, 0, 0⟩ p (body.drop i)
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
    obtain ⟨hs, hpN⟩ := chks_of_partOk hroot (hall _ List.mem_cons_self)
    have ih := chks_of_parts hroot ts j pN hc (fun t ht ↦ hall t (List.mem_cons_of_mem _ ht))
    have e : (body.drop i').drop (j - i') = body.drop j := by rw [List.drop_drop]; congr 1; omega
    rw [← List.take_append_drop (j - i') (body.drop i'), e]
    exact chks_append hs (hpN ▸ ih)

end

end LeanVM.Guest.Local
