/-
  LeanVM.Guest.Local.Ahead

  The offsets the local run predicates are relative to, read off the certificate, and the run
  ahead of each position, from the local walk.
-/

module

public import LeanVM.Guest.Local.RunSound

/-!
# The run ahead, from the walk

`LCert.spots` reads off the certificate the offsets the run predicates are relative to: segment
`i` ends at cut `i + 1`'s offset, an arm lands at its join (`xJn`), and a block's atoms rest
before the walk's limit (`St.lim`: the next cut's offset in the body, the block's deadline `xDl`
in an arm).

From the walk by position (`LCert.Walk`), the run is ahead (`Ahead`) wherever the walk enters a
block's statements (`ahead_walk`): it enters a position with the run at the record's `rFr`,
crosses a cut there straight on (`Crossed`), and goes straight on to a control statement's
anchor (`ctlOk`), or, past an atom, to the next position of its block (`Next`, the next record's
`rFr` the offset the atom leaves the run at) or out of the block.
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

/-- The offsets the run predicates are relative to, from the certificate. -/
noncomputable def LCert.spots (D : LCert) (body : List Stmt) : Spots where
  body := body
  m := D.cuts.length
  cutPos j := (D.cuts.getD (j - 1) (0, xDl (D.ext 0))).2
  jn b := xJn (D.ext b)
  al i b := if b = 0 then (D.cuts.getD i (0, xDl (D.ext 0))).2 else xDl (D.ext b)

/-- `ss` is the rest of a block of context `c` from its position `q`. -/
def RestAt (body : List Stmt) (c : Ctx) (q : ℕ) (ss : List Stmt) : Prop :=
  ∀ k (hk : k < ss.length), AtL (bodyCtx body) 0 body (q + sizeL (ss.take k)) ss[k] c

end

public section

variable {D : LCert} {f : CompiledFunction} {cf : Fn} {C : Cert}

theorem RestAt.head {body : List Stmt} {c : Ctx} {q : ℕ} {s : Stmt} {ss : List Stmt} (h : RestAt body c q (s :: ss)) :
    AtL (bodyCtx body) 0 body q s c := by
  have := h 0 (Nat.succ_pos _)
  rwa [List.take_zero, sizeL, Nat.add_zero, List.getElem_cons_zero] at this

theorem RestAt.tail {body : List Stmt} {c : Ctx} {q : ℕ} {s : Stmt} {ss : List Stmt} (h : RestAt body c q (s :: ss)) :
    RestAt body c (q + size s) ss := fun k hk ↦ by
  have := h (k + 1) (by simpa using hk)
  rwa [List.take_succ_cons, sizeL, ← Nat.add_assoc, List.getElem_cons_succ] at this

/-- **From a place ahead, a place before it on a straight stretch is ahead.** -/
theorem ahead_mono {P : Spots} {i b q : ℕ} {ss : List Stmt} {o o' : ℕ} (ho : o ≤ o') (hs : Straight D o o')
    (h : Ahead D P i b q ss o') : Ahead D P i b q ss o := by
  unfold Ahead at h ⊢
  cases hf : firstCtl q ss with
  | some q' => rw [hf] at h; exact ⟨ho.trans h.1, hs.trans h.2⟩
  | none =>
    rw [hf] at h
    unfold Exit at h ⊢
    split_ifs at h ⊢
    · exact ⟨h.1, ho.trans h.2.1, hs.trans h.2.2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨w, y, k, h1, h2, h3, h4⟩
      · exact .inl ⟨ho.trans h1, hs.trans h2⟩
      · exact .inr ⟨w, y, k, ho.trans h1, hs.trans h2, h3, h4⟩

/-- A control statement other than a `match` goes straight on to its anchor. -/
theorem ctlOk_straight {st : LCert.St} {q y lo : ℕ} {s : Stmt} (hs : ∀ v arms, s ≠ .match_ v arms)
    (h : D.ctlOk st q y s = some lo) : D.straight st.lo (sAnchor y) = true := by
  cases hst : D.straight st.lo (sAnchor y)
  · exfalso
    cases s with
    | match_ v arms => exact hs v arms rfl
    | _ => simp [LCert.ctlOk, hst, LCert.okThen] at h
  · rfl

theorem ahead_ctl {P : Spots} {i b q o : ℕ} {s : Stmt} {ss : List Stmt} (hs : ∀ a, s ≠ .atom a)
    (h : o ≤ D.anchorAt q ∧ Straight D o (D.anchorAt q)) : Ahead D P i b q (s :: ss) o := by
  cases s with
  | atom a => exact absurd rfl (hs a)
  | _ => exact h

section Walk

variable (hP : LocalPass D f cf C)
include hP

theorem straight_le {o t : ℕ} (h : D.straight o t = true) (ho : o ≤ D.lay.n) : t ≤ D.lay.n := by
  simp only [LCert.straight, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  rcases h with rfl | ⟨⟨-, hon⟩, htn⟩
  · exact ho
  · have := (na_bound hP.spine (D.lay.n - o) o (by omega) hon).2
    omega

/-- **Crossing position `q`**: straight on, inside the code if from it. -/
theorem crossed_spec {o q lo : ℕ} (h : D.Crossed o q lo) : o ≤ lo ∧ Straight D o lo ∧ (o ≤ D.lay.n → lo ≤ D.lay.n) := by
  rcases h with ⟨-, h⟩ | ⟨rfl, -⟩
  · exact ⟨(straight_spec hP.spine h).1, (straight_spec hP.spine h).2, straight_le hP h⟩
  · exact ⟨le_rfl, fun y h1 h2 ↦ absurd h2 (by omega), id⟩

/-- Blocks of one context holding a position are one. -/
theorem blk_unique {b b' q : ℕ} {c : Ctx} (hb : b < D.lay.nb) (hb' : b' < D.lay.nb) (hc : (D.lay.blk b).ctx = c)
    (hc' : (D.lay.blk b').ctx = c) (hq : c.a ≤ q) (hq' : q < c.e) : b = b' := by
  refine hP.inj b b' hb hb' (hc.trans hc'.symm) ?_
  have := congrArg Ctx.a hc
  have := congrArg Ctx.e hc
  simp only [Block.ctx] at *
  omega

/-- Entering the next position of the same block: its record's `rFr` is the run's offset. -/
theorem enterOk_same {b p lo : ℕ} {c : Ctx} (hb : b < D.lay.nb) (hbc : (D.lay.blk b).ctx = c) (hp : c.a ≤ p)
    (hp' : p < c.e) (h : D.EnterOk b c lo p c) : rFr (D.recAt p) = lo := by
  obtain ⟨b', h | ⟨hne, hb', hc', -⟩⟩ := h
  · exact h.2.2
  · exact absurd ⟨blk_unique hP hb hb' hbc hc' hp hp', rfl⟩ hne

omit hP in
/-- Entering a block's first position from another context: its record's `rFr` is the start of a
block of that context. -/
theorem enterOk_first {b0 p lo0 : ℕ} {c0 c : Ctx} (hne : c0 ≠ c) (hp : c.a = p) (h : D.EnterOk b0 c0 lo0 p c) :
    ∃ b, b < D.lay.nb ∧ (D.lay.blk b).ctx = c ∧ rFr (D.recAt p) = (D.lay.blk b).cs := by
  obtain ⟨b, h | ⟨-, hb, hc, hl⟩⟩ := h
  · exact absurd h.2.1 hne
  · refine ⟨b, hb, hc, ?_⟩
    unfold LCert.loIn at hl
    rw [hp, Layout.beq_t rfl, Bool.cond_true] at hl
    exact (Option.some.inj hl).symm

/-- **The run ahead along a block's statements**: from the offset the walk is at in position `q`
(past a cut there), straight on to the next control statement's anchor (a `match`'s by `hmatch`),
or, only atoms left, out of the block (`hend`, past its last atom). -/
theorem ahead_walk {i b E : ℕ} {c : Ctx} (hb : b < D.lay.nb) (hbc : (D.lay.blk b).ctx = c)
    (hend : ∀ q a (st : LCert.St), AtL (bodyCtx cf.body) 0 cf.body q (.atom a) c → q + 1 = E → D.Good st → st.c = c →
      D.StmtAt C.facts st q st.lo (.atom a) → D.Next (bodyAt cf.body) q st.b c st.lo → st.lo ≤ D.lay.n →
      Exit D (D.spots cf.body) i b st.lo)
    (hmatch : ∀ q v arms (st : LCert.St), AtL (bodyCtx cf.body) 0 cf.body q (.match_ v arms) c → D.Good st →
      st.c = c → D.straight st.lo (D.anchorAt q) = true) :
    ∀ (ss : List Stmt) (s : Stmt) (q : ℕ) (st : LCert.St) (lo : ℕ), RestAt cf.body c q (s :: ss) →
      q + sizeL (s :: ss) = E → D.Good st → st.c = c → D.StmtAt C.facts st q lo s →
      D.Next (bodyAt cf.body) q st.b c lo → st.lo ≤ D.lay.n → Ahead D (D.spots cf.body) i b q (s :: ss) st.lo := by
  intro ss
  induction ss with
  | nil =>
    intro s q st lo hR hE hg hc hs hn hl
    cases s with
    | atom a =>
      have hlo : lo = st.lo := hs.2.2.2.1
      subst hlo
      exact hend q a st hR.head (by simpa [sizeL, size] using hE) hg hc hs hn hl
    | match_ v arms => exact ahead_ctl (by simp) (straight_spec hP.spine (hmatch q v arms st hR.head hg hc))
    | _ => exact ahead_ctl (by simp) (straight_spec hP.spine (ctlOk_straight (by simp) hs.2.1))
  | cons s2 ss ih =>
    intro s q st lo hR hE hg hc hs hn hl
    cases s with
    | atom a =>
      have hlo : lo = st.lo := hs.2.2.2.1
      subst hlo
      show Ahead _ _ i b (q + 1) (s2 :: ss) st.lo
      have hR2 : RestAt cf.body c (q + 1) (s2 :: ss) := by simpa [size] using hR.tail
      have hat2 := hR2.head
      obtain ⟨hq1, hq2⟩ := at_in hat2
      have hsb : st.b = b := blk_unique hP hg.blk hb (hg.ctx.trans hc) hbc (by have := at_in hR.head; omega)
        (by have := at_in hR.head; omega)
      have hr : rFr (D.recAt (q + 1)) = st.lo := enterOk_same hP hb hbc hq1 hq2 (hsb ▸ hn c ⟨s2, hat2⟩)
      obtain ⟨st2, lo2, hg2, hc2, hX2, -, hs2, hn2⟩ := hP.walks _ _ _ hat2
      rw [hr] at hX2
      obtain ⟨h1, h2, h3⟩ := crossed_spec hP hX2
      exact ahead_mono h1 h2 (ih s2 (q + 1) st2 lo2 hR2 (by simp only [sizeL, size] at hE ⊢; omega) hg2 hc2 hs2
        hn2 (h3 hl))
    | match_ v arms => exact ahead_ctl (by simp) (straight_spec hP.spine (hmatch q v arms st hR.head hg hc))
    | _ => exact ahead_ctl (by simp) (straight_spec hP.spine (ctlOk_straight (by simp) hs.2.1))

end Walk

end

end LeanVM.Guest.Local
