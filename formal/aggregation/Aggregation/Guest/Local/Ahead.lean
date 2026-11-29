/-
  Aggregation.Guest.Local.Ahead

  The offsets the local run predicates are relative to, read off the certificate, and the run
  ahead of each position, from the local walk.
-/

module

public import Aggregation.Guest.Local.RunSound

/-!
# The run ahead, from the walk

`LCert.spots` reads off the certificate the offsets the run predicates are relative to: segment
`i` ends at cut `i + 1`'s offset, an arm lands at its join (`xJn`), and a block's atoms rest
before the walk's limit (`LCert.lim`: the next cut's offset in the body, the block's deadline `xDl`
in an arm).

From the walk by position (`LCert.Walk`), the run is ahead (`Ahead`) wherever the walk enters a
block's statements (`ahead_walk`): it enters a position with the run at the record's `rFr`,
crosses a cut there straight on (`Crossed`), and goes straight on to a control statement's
anchor (`ctlOk`), or, past an atom, to the next position of its block (`Next`, the next record's
`rFr` the offset the atom leaves the run at) or out of the block.
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
open LeanVM.Guest.Packed (fld)

@[expose] public section

/-- The offset the body's atoms before cut `r` rest before (`LCert.lim`): its offset, or, at a
chained `match` (offset `done`), the first arm's start of the `match` it chains from. -/
noncomputable def LCert.cutLim (D : LCert) (r : ℕ × ℕ) : ℕ :=
  bif Nat.beq r.2 done then (D.lay.blk (sArm0 (D.recAtP (sPrev (D.recAtP r.1))))).cs else r.2

/-- The offsets the run predicates are relative to, from the certificate. -/
noncomputable def LCert.spots (D : LCert) (body : List Stmt) : Spots where
  body := body
  m := D.cuts.length
  cutPos j := (D.cuts.getD (j - 1) (0, xDl (D.ext 0))).2
  jn b := xJn (D.ext b)
  al i b := if b = 0 then (D.cuts[i]?).elim (xDl (D.ext 0)) D.cutLim else xDl (D.ext b)

/-- The zero arm of the `ite` at `q`, by its record. -/
noncomputable def LCert.armZ (D : LCert) (q : ℕ) : ℕ := sArm0 (D.recAt q)

/-- The nonzero arm of the `ite` at `q`: the block after the zero arm's subtree. -/
noncomputable def LCert.armN (D : LCert) (q : ℕ) : ℕ := (D.lay.blk (D.armZ q)).hi

/-- The contexts of the arms of statement `s` at position `t`. -/
def armsOf (t : ℕ) : Stmt → List Ctx
  | .ite _ z n => [⟨t + 1 + sizeL z, t, t + 1⟩, ⟨t + 1 + sizeL z + sizeL n, t, t + 1 + sizeL z⟩]
  | .match_ _ arms => armCtxs t (t + 1) arms
  | _ => []

/-- An arm with statements that may return makes its `match`'s block one that may. -/
def MrUp (D : LCert) (body : List Stmt) : Prop :=
  ∀ t v arms d b, AtL (bodyCtx body) 0 body t (.match_ v arms) d → b < D.lay.nb →
    (D.lay.blk b).ctx ∈ armCtxs t (t + 1) arms → (D.lay.blk b).sa < (D.lay.blk b).se → xMr (D.ext b) = 1 →
    ∃ b' < D.lay.nb, (D.lay.blk b').ctx = d ∧ (D.lay.blk b').sa < (D.lay.blk b').se ∧ xMr (D.ext b') = 1

/-- **What the walk's proofs read of a function's `match`es** (`LocalPass.matchFacts`): a block
with statements of an arm leaves by its exit, its atoms resting before where it lands; a `match`
ends at its record's `a`; an arm that may return makes the `match`'s block one that may. -/
structure MatchFacts (D : LCert) (body : List Stmt) : Prop where
  exit : ∀ i t v arms d b, AtL (bodyCtx body) 0 body t (.match_ v arms) d → b < D.lay.nb →
    (D.lay.blk b).ctx ∈ armCtxs t (t + 1) arms → (D.lay.blk b).sa < (D.lay.blk b).se →
    ∀ o, o ≤ D.lay.n → D.exitAt (xXt (D.ext b)) o = true → Exit D (D.spots body) i b o
  qe : ∀ t v arms d, AtL (bodyCtx body) 0 body t (.match_ v arms) d → sA (D.recAt t) = t + size (.match_ v arms)
  join : ∀ t v arms d b, AtL (bodyCtx body) 0 body t (.match_ v arms) d → b < D.lay.nb →
    (D.lay.blk b).ctx ∈ armCtxs t (t + 1) arms → (D.lay.blk b).sa < (D.lay.blk b).se → xDl (D.ext b) ≤ xJn (D.ext b)
  mr : MrUp D body

/-- A block of a context holding a position holds statements. -/
theorem sa_lt_se {D : LCert} {b q : ℕ} {c : Ctx} (h : (D.lay.blk b).ctx = c) (h1 : c.a ≤ q) (h2 : q < c.e) :
    (D.lay.blk b).sa < (D.lay.blk b).se := by
  have := congrArg Ctx.a h
  have := congrArg Ctx.e h
  simp only [Block.ctx] at *
  omega

/-- `ss` is the rest of a block of context `c` from its position `q`. -/
def RestAt (body : List Stmt) (c : Ctx) (q : ℕ) (ss : List Stmt) : Prop :=
  ∀ k (hk : k < ss.length), AtL (bodyCtx body) 0 body (q + sizeL (ss.take k)) ss[k] c

end

public section

variable {D : LCert} {G : Glob} {f : CompiledFunction} {cf : Fn} {C : Cert}

/-- A block's start fits its field, so is at most `done`. -/
theorem blk_cs_le_done {b : ℕ} : (D.lay.blk b).cs ≤ done := by
  have h : ∀ x, fld x 32 20 ≤ done := fun x ↦
    show Nat.mod (Nat.shiftRight x 32) (Nat.pow 2 20) ≤ 2 ^ 20 - 1 from Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))
  exact h _

/-- A cut's atom limit is at most its offset. -/
theorem cutLim_le (r : ℕ × ℕ) : D.cutLim r ≤ r.2 := by
  unfold LCert.cutLim
  by_cases h : r.2 = done
  · rw [Layout.beq_t h, Bool.cond_true, h]; exact blk_cs_le_done
  · rw [Layout.beq_f h, Bool.cond_false]

/-- **The body's atoms rest before where its segment ends.** -/
theorem al_le_land {body : List Stmt} (i : ℕ) : (D.spots body).al i 0 ≤ (D.spots body).land i 0 := by
  simp only [Spots.land, LCert.spots, ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
  cases D.cuts[i]? with
  | none => exact le_rfl
  | some r => exact cutLim_le r

mutual
/-- **A position's context** is its block's own, or an arm's of a statement of the block. -/
theorem atL_ctxArm : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {d : Ctx},
    AtL c p ss q s d → d = c ∨ ∃ t s' d', AtL c p ss t s' d' ∧ d ∈ armsOf t s'
  | _, _, _, _, _, _, .head .. => .inl rfl
  | _, _, _, _, _, _, .inside h => by
    rcases atS_ctxArm h with h | ⟨t, s', d', h1, h2⟩
    · exact .inr ⟨_, _, _, .head .., h⟩
    · exact .inr ⟨t, s', d', .inside h1, h2⟩
  | _, _, _, _, _, _, .tail h => by
    rcases atL_ctxArm h with h | ⟨t, s', d', h1, h2⟩
    · exact .inl h
    · exact .inr ⟨t, s', d', .tail h1, h2⟩

theorem atS_ctxArm : ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s' : Stmt} {d : Ctx},
    AtS p s q s' d → d ∈ armsOf p s ∨ ∃ t s'' d', AtS p s t s'' d' ∧ d ∈ armsOf t s''
  | _, .ite .., _, _, _, .zero h => by
    rcases atL_ctxArm h with rfl | ⟨t, s', d', h1, h2⟩
    · exact .inl (by simp [armsOf])
    · exact .inr ⟨t, s', d', .zero h1, h2⟩
  | _, .ite .., _, _, _, .nonzero h => by
    rcases atL_ctxArm h with rfl | ⟨t, s', d', h1, h2⟩
    · exact .inl (by simp [armsOf])
    · exact .inr ⟨t, s', d', .nonzero h1, h2⟩
  | _, .match_ .., _, _, _, .arm h => by
    rcases atA_ctxArm h with h | ⟨t, s', d', h1, h2⟩
    · exact .inl h
    · exact .inr ⟨t, s', d', .arm h1, h2⟩

theorem atA_ctxArm : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {d : Ctx},
    AtA t a bs q s d → d ∈ armCtxs t a bs ∨ ∃ t' s' d', AtA t a bs t' s' d' ∧ d ∈ armsOf t' s'
  | _, _, _ :: _, _, _, _, .here h => by
    rcases atL_ctxArm h with rfl | ⟨t', s', d', h1, h2⟩
    · exact .inl List.mem_cons_self
    · exact .inr ⟨t', s', d', .here h1, h2⟩
  | _, _, _ :: _, _, _, _, .next h => by
    rcases atA_ctxArm h with h | ⟨t', s', d', h1, h2⟩
    · exact .inl (List.mem_cons_of_mem _ h)
    · exact .inr ⟨t', s', d', .next h1, h2⟩
end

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
  | some q' => rw [hf] at h; exact ⟨h.1, ho.trans h.2.1, hs.trans h.2.2⟩
  | none =>
    rw [hf] at h
    unfold Exit at h ⊢
    split_ifs at h ⊢
    · exact ⟨h.1, h.2.1, ho.trans h.2.2.1, hs.trans h.2.2.2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨w, n0, n1, n2, h1, h2, h3, h4⟩
      · exact .inl ⟨ho.trans h1, hs.trans h2⟩
      · exact .inr ⟨w, n0, n1, n2, ho.trans h1, hs.trans h2, h3, h4⟩

/-- A control statement other than a `match` goes straight on to its anchor. -/
theorem ctlOk_straight {G : Glob} {C : Cert} {st : LCert.St} {q y lo : ℕ} {s : Stmt}
    (hs : ∀ v arms, s ≠ .match_ v arms) (h : D.ctlOk G C st q y s = some lo) : D.straight st.lo (sAnchor y) = true := by
  cases hst : D.straight st.lo (sAnchor y)
  · exfalso
    cases s with
    | match_ v arms => exact hs v arms rfl
    | call f args rets =>
      simp only [LCert.ctlOk, seqN_eq] at h
      split at h
      · obtain ⟨_, -, h⟩ := bindO_eq_some h
        obtain ⟨_, -, h⟩ := bindO_eq_some h
        simp [hst, LCert.okThen] at h
      · cases h
    | callIf c f args =>
      simp only [LCert.ctlOk, seqN_eq] at h
      split at h
      · obtain ⟨_, -, h⟩ := bindO_eq_some h
        simp [hst, LCert.okThen] at h
      · cases h
    | dispatch v fs args rets =>
      simp only [LCert.ctlOk, seqN_eq] at h
      split at h
      · obtain ⟨_, -, h⟩ := bindO_eq_some h
        obtain ⟨_, -, h⟩ := bindO_eq_some h
        obtain ⟨_, -, h⟩ := bindO_eq_some h
        simp [hst, LCert.okThen] at h
      · cases h
    | _ => simp [LCert.ctlOk, hst, LCert.okThen] at h
  · rfl

/-- A chained `match` (record kind `7`) is checked with the run nowhere. -/
theorem ctlOk_chained_lo {G : Glob} {C : Cert} {st : LCert.St} {q y lo : ℕ} {v : V} {arms : List (List Stmt)}
    (h : D.ctlOk G C st q y (.match_ v arms) = some lo) (h7 : sKind y = 7) : st.lo = done := by
  simp only [LCert.ctlOk, seqN_eq] at h
  obtain ⟨-, h⟩ := guard_some h
  rw [Layout.beq_t h7, Bool.cond_true] at h
  obtain ⟨h, -⟩ := okThen_some h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h.1.1.1.1.1.1.2

/-- A `match` goes straight on to its anchor, from a run inside the code (a chained one is checked
with the run nowhere). -/
theorem ctlOk_match_straight {G : Glob} {C : Cert} {st : LCert.St} {q y lo : ℕ} {v : V} {arms : List (List Stmt)}
    (h : D.ctlOk G C st q y (.match_ v arms) = some lo) (hl : st.lo ≤ D.lay.n) (hnd : D.lay.n < done) :
    D.straight st.lo (sAnchor y) = true := by
  by_cases h7 : sKind y = 7
  · have := ctlOk_chained_lo h h7; omega
  simp only [LCert.ctlOk, seqN_eq] at h
  obtain ⟨-, h⟩ := guard_some h
  rw [Layout.beq_f h7, Bool.cond_false] at h
  split at h
  · obtain ⟨_, -, h⟩ := bindO_eq_some h
    obtain ⟨_, -, h⟩ := bindO_eq_some h
    obtain ⟨h, -⟩ := okThen_some h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1
  · cases h

theorem ahead_ctl {P : Spots} {i b q o : ℕ} {s : Stmt} {ss : List Stmt} (hs : ∀ a, s ≠ .atom a)
    (hk : sKind (D.recAt q) ≠ 7) (h : o ≤ D.anchorAt q ∧ Straight D o (D.anchorAt q)) :
    Ahead D P i b q (s :: ss) o := by
  cases s with
  | atom a => exact absurd rfl (hs a)
  | _ => exact ⟨hk, h⟩

/-- A control statement's record kind other than a `match`'s is not a chained `match`'s. -/
theorem kindOk_ne_chained {k : ℕ} {s : Stmt} (h : LCert.kindOk k s = true) (hs : ∀ v arms, s ≠ .match_ v arms) : k ≠ 7 := by
  rintro rfl
  cases s with
  | match_ v arms => exact hs v arms rfl
  | _ => simp [LCert.kindOk] at h

/-- A checked control statement other than a `match` is not a chained `match`. -/
theorem chk_ne_chained {G : Glob} {C : Cert} {q : ℕ} {c : Ctx} {s : Stmt} (h : D.Chk G C q c s)
    (ha : ∀ a, s ≠ .atom a) (hm : ∀ v arms, s ≠ .match_ v arms) : sKind (D.recAt q) ≠ 7 := by
  cases s with
  | atom a => exact absurd rfl (ha a)
  | match_ v arms => exact absurd rfl (hm v arms)
  | _ => obtain ⟨-, -, -, -, -, -, hk⟩ := h; exact kindOk_ne_chained hk (by simp)

/-- **What `loIn` accepts past a block's first position**: a branch record before `q`, of the block,
an `ite` whose nonzero arm ends at `q` (the run at that arm's end) or a `match` with a block of its
ending at `q` (the run at the match's record `b`). -/
theorem loIn_spec {b cs a q y lo : ℕ} (h : D.loIn b cs a q y = some lo) (ha : a ≠ q) :
    (D.lay.blk (rArm y)).br < q ∧ rCtl (D.recAt (D.lay.blk (rArm y)).br) = 1 ∧
      sBlk (D.recAt (D.lay.blk (rArm y)).br) = b ∧
      ((sKind (D.recAt (D.lay.blk (rArm y)).br) = 1 ∧ (D.lay.blk (D.armN (D.lay.blk (rArm y)).br)).se = q ∧
          lo = (D.lay.blk (D.armN (D.lay.blk (rArm y)).br)).ce) ∨
        ((sKind (D.recAt (D.lay.blk (rArm y)).br) = 2 ∨ sKind (D.recAt (D.lay.blk (rArm y)).br) = 7) ∧
          (D.lay.blk (rArm y)).se = q ∧ sA (D.recAt (D.lay.blk (rArm y)).br) = q ∧
          lo = sB (D.recAt (D.lay.blk (rArm y)).br))) := by
  unfold LCert.loIn at h
  rw [Layout.beq_f ha, Bool.cond_false, seqN_eq, seqN_eq, recAtP_eq] at h
  generalize hr : rArm y = r at h ⊢
  generalize ht : (D.lay.blk r).br = t at h ⊢
  cases hc : (Nat.blt 0 r && Nat.blt r D.lay.nb && Nat.beq (D.lay.blk r).par b && Nat.blt t q &&
      Nat.beq (rCtl (D.recAt t)) 1 && Nat.beq (sBlk (D.recAt t)) b)
  · rw [hc, Bool.cond_false] at h; cases h
  rw [hc, Bool.cond_true] at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
  refine ⟨hc.1.1.2, hc.1.2, hc.2, ?_⟩
  by_cases hk : sKind (D.recAt t) = 1
  · rw [Layout.beq_t hk, Bool.cond_true] at h
    dsimp only at h
    cases hN : Nat.beq (D.lay.blk (D.lay.blk (sArm0 (D.recAt t))).hi).se q
    · rw [hN, Bool.cond_false] at h; cases h
    · rw [hN, Bool.cond_true] at h
      exact .inl ⟨hk, Nat.eq_of_beq_eq_true hN, (Option.some.inj h).symm⟩
  · rw [Layout.beq_f hk, Bool.cond_false] at h
    cases hM : ((Nat.beq (sKind (D.recAt t)) 2 || Nat.beq (sKind (D.recAt t)) 7) && Nat.beq (D.lay.blk r).se q &&
        Nat.beq (sA (D.recAt t)) q)
    · rw [hM, Bool.cond_false] at h; cases h
    · rw [hM, Bool.cond_true] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hM
      exact .inr ⟨hM.1.1, hM.1.2, hM.2, (Option.some.inj h).symm⟩

section Walk

variable (hP : LocalPass D G f cf C)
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

/-- **At a control statement the walk checked**, from where it entered it, inside the code, the run
goes straight on to its anchor, not a chained `match`'s. -/
theorem ahead_stmt {P : Spots} {i b q lo : ℕ} {st : LCert.St} {s : Stmt} {ss : List Stmt}
    (hs : D.StmtAt G C st q lo s) (hsa : ∀ a, s ≠ .atom a) (hl : st.lo ≤ D.lay.n) (hnd : D.lay.n < done) :
    Ahead D P i b q (s :: ss) st.lo := by
  cases s with
  | atom a => exact absurd rfl (hsa a)
  | match_ v arms =>
    refine ahead_ctl hsa (fun h7 ↦ ?_) (straight_spec hP.spine (ctlOk_match_straight hs.2.1 hl hnd))
    have := ctlOk_chained_lo hs.2.1 h7
    omega
  | _ => exact ahead_ctl hsa (kindOk_ne_chained hs.2.2.2 (by simp)) (straight_spec hP.spine (ctlOk_straight (by simp) hs.2.1))

/-- **The run ahead along a block's statements**: from the offset the walk is at in position `q`
(past a cut there), straight on to the next control statement's anchor,
or, only atoms left, out of the block (`hend`, past its last atom). -/
theorem ahead_walk {i b E : ℕ} {c : Ctx} (hb : b < D.lay.nb) (hbc : (D.lay.blk b).ctx = c)
    (hend : ∀ q a (st : LCert.St), AtL (bodyCtx cf.body) 0 cf.body q (.atom a) c → q + 1 = E → D.Good st → st.c = c →
      D.StmtAt G C st q st.lo (.atom a) → D.Next cf.body q st.b c st.lo → st.lo ≤ D.lay.n →
      Exit D (D.spots cf.body) i b st.lo)
    (hnd : D.lay.n < done) :
    ∀ (ss : List Stmt) (s : Stmt) (q : ℕ) (st : LCert.St) (lo : ℕ), RestAt cf.body c q (s :: ss) →
      q + sizeL (s :: ss) = E → D.Good st → st.c = c → D.StmtAt G C st q lo s →
      D.Next cf.body q st.b c lo → st.lo ≤ D.lay.n → Ahead D (D.spots cf.body) i b q (s :: ss) st.lo := by
  intro ss
  induction ss with
  | nil =>
    intro s q st lo hR hE hg hc hs hn hl
    cases s with
    | atom a =>
      have hlo : lo = st.lo := hs.2.2.2.1
      subst hlo
      exact hend q a st hR.head (by simpa [sizeL, size] using hE) hg hc hs hn hl
    | _ => exact ahead_stmt hP hs (by simp) hl hnd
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
      have hr : rFr (D.recAt (q + 1)) = st.lo := enterOk_same hP hb hbc hq1 hq2 (hsb ▸ hn s2 c hat2)
      obtain ⟨st2, lo2, hg2, hc2, hX2, -, -, hs2, hn2, -⟩ := hP.walks _ _ _ hat2
      rw [hr] at hX2
      obtain ⟨h1, h2, h3⟩ := crossed_spec hP hX2
      exact ahead_mono h1 h2 (ih s2 (q + 1) st2 lo2 hR2 (by simp only [sizeL, size] at hE ⊢; omega) hg2 hc2 hs2
        hn2 (h3 hl))
    | _ => exact ahead_stmt hP hs (by simp) hl hnd

end Walk

/-! ## An `ite` -/

/-- **What an `ite`'s check at `q` says** (`LCert.ctlOk`), resuming at `lo`: its arms `armZ`,
`armN`, their records against the statement's, their exits and joins. -/
structure IteChk (D : LCert) (st : LCert.St) (q : ℕ) (z n : List Stmt) (lo : ℕ) : Prop where
  res : lo = (D.lay.blk (D.armN q)).ce
  zb : D.armZ q < D.lay.nb
  nb : D.armN q < D.lay.nb
  zpar : (D.lay.blk (D.armZ q)).par = st.b
  npar : (D.lay.blk (D.armN q)).par = st.b
  zbr : (D.lay.blk (D.armZ q)).br = q
  nbr : (D.lay.blk (D.armN q)).br = q
  zsa : (D.lay.blk (D.armZ q)).sa = q + 1
  nsa : (D.lay.blk (D.armN q)).sa = (D.lay.blk (D.armZ q)).se
  zcs : (D.lay.blk (D.armZ q)).cs = D.anchorAt q + 1
  ncs : (D.lay.blk (D.armN q)).cs = (D.lay.blk (D.armZ q)).ce
  zx : (sA (D.recAt q) = 0 ∧ (D.lay.blk (D.armN q)).ce = st.ce ∧ (D.lay.blk (D.armN q)).se = st.c.e ∧
      xXt (D.ext (D.armZ q)) = done) ∨
    (sA (D.recAt q) ≠ 0 ∧ sA (D.recAt q) = (D.lay.blk (D.armZ q)).ce ∧ xXt (D.ext (D.armZ q)) = sA (D.recAt q) - 1 ∧
      D.goesTo (D.recAt q) (sA (D.recAt q) - 1) (D.armZ q) (D.lay.blk (D.armN q)).ce 2 = true)
  nx : xXt (D.ext (D.armN q)) = (D.lay.blk (D.armN q)).ce ∨ xXt (D.ext (D.armN q)) = done
  zjn : xJn (D.ext (D.armZ q)) = (D.lay.blk (D.armN q)).ce
  njn : xJn (D.ext (D.armN q)) = (D.lay.blk (D.armN q)).ce
  zemp : z = [] → (D.lay.blk (D.armZ q)).se = (D.lay.blk (D.armZ q)).sa ∧
    D.exitAt (xXt (D.ext (D.armZ q))) (D.lay.blk (D.armZ q)).cs = true
  zne : z ≠ [] → (D.lay.blk (D.armZ q)).sa < (D.lay.blk (D.armZ q)).se
  nemp : n = [] → (D.lay.blk (D.armN q)).se = (D.lay.blk (D.armN q)).sa ∧
    D.exitAt (xXt (D.ext (D.armN q))) (D.lay.blk (D.armN q)).cs = true
  nne : n ≠ [] → (D.lay.blk (D.armN q)).sa < (D.lay.blk (D.armN q)).se
  last : (D.lay.blk (D.armN q)).se = st.c.e → D.exitAt (xXt (D.ext st.b)) (D.lay.blk (D.armN q)).ce = true
  mr : xMr (D.ext (D.armZ q)) = 1 ∨ xMr (D.ext (D.armN q)) = 1 →
    xMr (D.ext st.b) = 1 ∧ (D.lay.blk (D.armN q)).ce = st.ce ∧ (D.lay.blk (D.armN q)).se = st.c.e
  anchor : (D.anchorJump (D.anchorAt q) st.b).isSome = true

theorem cond_isEmpty {α : Type} {l : List α} {a b : Bool} (h : (bif l.isEmpty then a else b) = true) :
    (l = [] → a = true) ∧ (l ≠ [] → b = true) := by
  cases l with
  | nil => exact ⟨fun _ ↦ h, (absurd rfl ·)⟩
  | cons x xs => exact ⟨(nomatch ·), fun _ ↦ h⟩

theorem ite_chk {G : Glob} {C : Cert} {st : LCert.St} {q lo : ℕ} {v : V} {z n : List Stmt}
    (h : D.ctlOk G C st q (D.recAt q) (.ite v z n) = some lo) : IteChk D st q z n lo := by
  simp only [LCert.ctlOk, seqN_eq] at h
  obtain ⟨h, hlo⟩ := okThen_some h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, -⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩,
    h17⟩, h18⟩, h19⟩, h20⟩ := h
  obtain ⟨hz1, hz2⟩ := cond_isEmpty h17
  obtain ⟨hn1, hn2⟩ := cond_isEmpty h18
  refine ⟨hlo.symm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_, h15, h16,
    fun e ↦ by have := hz1 e; simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact this,
    fun e ↦ by have := hz2 e; simp only [Nat.blt_eq] at this; exact this,
    fun e ↦ by have := hn1 e; simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact this,
    fun e ↦ by have := hn2 e; simp only [Nat.blt_eq] at this; exact this, fun e ↦ ?_, fun e ↦ ?_, ?_⟩
  · by_cases h0 : sA (D.recAt q) = 0
    · rw [Layout.beq_t h0, Bool.cond_true] at h13
      simp only [Bool.and_eq_true, Nat.beq_eq] at h13
      exact .inl ⟨h0, h13.1.1.2, h13.1.2, h13.2⟩
    · rw [Layout.beq_f h0, Bool.cond_false] at h13
      simp only [Bool.and_eq_true, Nat.beq_eq] at h13
      exact .inr ⟨h0, h13.1.1, h13.1.2, h13.2⟩
  · exact h14
  · have h19' : (bif Nat.beq (D.lay.blk (D.armN q)).se st.c.e then
        D.exitAt (xXt (D.ext st.b)) (D.lay.blk (D.armN q)).ce else true) = true := h19
    rwa [Layout.beq_t e, Bool.cond_true] at h19'
  · have h20' : (bif Nat.beq (xMr (D.ext (D.armZ q))) 1 || Nat.beq (xMr (D.ext (D.armN q))) 1 then
        Nat.beq (xMr (D.ext st.b)) 1 && Nat.beq (D.lay.blk (D.armN q)).ce st.ce &&
          Nat.beq (D.lay.blk (D.armN q)).se st.c.e else true) = true := h20
    rw [show (Nat.beq (xMr (D.ext (D.armZ q))) 1 || Nat.beq (xMr (D.ext (D.armN q))) 1) = true by
      simpa only [Bool.or_eq_true, Nat.beq_eq] using e, Bool.cond_true] at h20'
    simpa only [Bool.and_eq_true, Nat.beq_eq, and_assoc] using h20'
  · show (D.anchorJump (sAnchor (D.recAt q)) st.b).isSome = true
    cases hj : D.anchorJump (sAnchor (D.recAt q)) st.b with
    | none => rw [hj] at h12; exact absurd h12 Bool.false_ne_true
    | some _ => rfl

section Ite

variable (hP : LocalPass D G f cf C)
include hP

/-- **An `ite`'s arms' contexts**: its arms' blocks are the blocks of its arms' positions. -/
theorem ite_ctx {st : LCert.St} {q lo : ℕ} {v : V} {z n : List Stmt} {c : Ctx}
    (hat : AtL (bodyCtx cf.body) 0 cf.body q (.ite v z n) c) (hI : IteChk D st q z n lo) :
    (D.lay.blk (D.armZ q)).ctx = ⟨q + 1 + sizeL z, q, q + 1⟩ ∧
      (D.lay.blk (D.armN q)).ctx = ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ := by
  -- a nonempty arm's first position is walked in a block of the arm's context, the arm's by `sa_inj`
  have arm : ∀ (b p : ℕ) (l : List Stmt) (cl : Ctx), b < D.lay.nb → (D.lay.blk b).sa = p →
      (D.lay.blk b).sa < (D.lay.blk b).se → cl.a = p → sizeL l + p = cl.e → l ≠ [] →
      (∀ s0 l', l = s0 :: l' → AtL (bodyCtx cf.body) 0 cf.body p s0 cl) → (D.lay.blk b).ctx = cl := by
    intro b p l cl hb hsa hne ha he hl hpos
    obtain ⟨s0, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    obtain ⟨st1, -, hg1, hc1, -⟩ := hP.walks _ _ _ (hpos s0 l' rfl)
    have hctx := hg1.ctx.trans hc1
    have hsz : 0 < sizeL (s0 :: l') := by simp only [sizeL]; have := size_pos s0; omega
    have h1 := congrArg Ctx.a hctx
    have h2 := congrArg Ctx.e hctx
    simp only [Block.ctx] at h1 h2
    rw [sa_inj hP.ctx hb hg1.blk (by omega) hne (by omega)]
    exact hctx
  constructor
  · by_cases hz : z = []
    · subst hz
      obtain ⟨he, -⟩ := hI.zemp rfl
      show Ctx.mk _ _ _ = _
      rw [he, hI.zbr, hI.zsa]; simp [sizeL]
    · exact arm _ (q + 1) z ⟨q + 1 + sizeL z, q, q + 1⟩ hI.zb hI.zsa (hI.zne hz) rfl (by simp only; omega) hz
        fun s0 l' e ↦ atL_lift hat (.zero (by rw [e]; exact AtL.head _ _ s0 l'))
  · have hz : (D.lay.blk (D.armZ q)).se = q + 1 + sizeL z := by
      by_cases hz : z = []
      · subst hz; rw [(hI.zemp rfl).1, hI.zsa]; simp [sizeL]
      · have := arm _ (q + 1) z ⟨q + 1 + sizeL z, q, q + 1⟩ hI.zb hI.zsa (hI.zne hz) rfl (by simp only; omega) hz
          fun s0 l' e ↦ atL_lift hat (.zero (by rw [e]; exact AtL.head _ _ s0 l'))
        exact congrArg Ctx.e this
    by_cases hn : n = []
    · subst hn
      obtain ⟨he, -⟩ := hI.nemp rfl
      show Ctx.mk _ _ _ = _
      rw [he, hI.nbr, hI.nsa, hz]; simp [sizeL]
    · exact arm _ (q + 1 + sizeL z) n ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ hI.nb (hI.nsa.trans hz)
        (hI.nne hn) rfl (by simp only; omega) hn fun s0 l' e ↦ atL_lift hat (.nonzero (by rw [e]; exact AtL.head _ _ s0 l'))

/-- A block's range is inside the code's. -/
theorem blk_le_n {b : ℕ} (hb : b < D.lay.nb) : (D.lay.blk b).cs ≤ (D.lay.blk b).ce ∧ (D.lay.blk b).ce ≤ D.lay.n := by
  have hY := hP.lay
  have h := Layout.anc_range hY b 0 (Layout.nb_pos hY) (Layout.anc_root hY hb) hb
  rw [(Layout.root hY).2.2.2] at h
  rcases Nat.eq_zero_or_pos b with rfl | h0
  · rw [(Layout.root hY).2.2.1]; exact ⟨Nat.zero_le _, h.2⟩
  · exact ⟨(Layout.blk_par hY hb h0).2.2.2.2.1, h.2⟩

/-- A block other than the body's starts after position `0`, or is the body's. -/
theorem blk_ne_zero {b : ℕ} (h : 0 < (D.lay.blk b).sa) : b ≠ 0 := by
  rintro rfl
  have := congrArg Ctx.a hP.root.2
  simp only [Block.ctx] at this
  omega

/-- **The zero arm's exit**: its exit jump over the nonzero arm to the join, the arm not returning. -/
theorem ite_exitZ {st : LCert.St} {q lo i o : ℕ} {z n : List Stmt} (hI : IteChk D st q z n lo)
    (hnd : D.lay.n < done) (ho : o ≤ D.lay.n) (hx : D.exitAt (xXt (D.ext (D.armZ q))) o = true) :
    Exit D (D.spots cf.body) i (D.armZ q) o := by
  have hz0 : D.armZ q ≠ 0 := blk_ne_zero hP (by rw [hI.zsa]; omega)
  have hn0 : D.armN q ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) (Layout.self_lt_hi hP.lay hI.zb))
  unfold Exit
  simp only [hz0, ↓reduceIte]
  simp only [LCert.exitAt, Bool.or_eq_true, Nat.beq_eq] at hx
  have hs := hx.resolve_left (by omega)
  rcases hI.zx with ⟨-, -, -, he⟩ | ⟨h0, hsz, he, hg⟩
  · rw [he] at hs
    have := straight_le hP hs ho
    unfold done at hnd this; omega
  · rw [he] at hs
    obtain ⟨h1, h2⟩ := straight_spec hP.spine hs
    have hN := blk_le_n hP hI.nb
    refine .inr ⟨_, _, _, _, h1, h2, by simp only [LCert.spots]; rw [hI.zjn]; exact hg, ?_⟩
    simp only [LCert.spots]
    rw [hI.zjn]
    have hncs := hI.ncs
    refine ⟨by have := hN.1; omega, fun y r h3 h4 hr ↦ ?_⟩
    have hin : D.lay.InRange (D.armN q) y := ⟨by omega, h4⟩
    have hs' := Layout.run_sub hP.lay hr hin hI.nb
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · have := a.1; omega
    · have := a.2; omega

/-- **The nonzero arm's exit**: straight on to the join, the arm not returning. -/
theorem ite_exitN {st : LCert.St} {q lo i o : ℕ} {z n : List Stmt} (hI : IteChk D st q z n lo)
    (hnd : D.lay.n < done) (ho : o ≤ D.lay.n) (hx : D.exitAt (xXt (D.ext (D.armN q))) o = true) :
    Exit D (D.spots cf.body) i (D.armN q) o := by
  have hn0 : D.armN q ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) (Layout.self_lt_hi hP.lay hI.zb))
  unfold Exit
  simp only [hn0, ↓reduceIte]
  simp only [LCert.exitAt, Bool.or_eq_true, Nat.beq_eq] at hx
  have hs := hx.resolve_left (by omega)
  rcases hI.nx with he | he
  · rw [he] at hs
    obtain ⟨h1, h2⟩ := straight_spec hP.spine hs
    exact .inl ⟨by simp only [LCert.spots]; rw [hI.njn]; exact h1, by simp only [LCert.spots]; rw [hI.njn]; exact h2⟩
  · rw [he] at hs
    have := straight_le hP hs ho
    unfold done at hnd this; omega

/-- **The run ahead in an arm**, from its block's start: the arm `l` at position `p` of context
`cl`, walked in block `b` (its first position entered at the block's start, `hfirst`), whose exit
`hex` gives, an empty arm's exit from its start (`hempty`). -/
theorem arm_ahead {i b p : ℕ} {l : List Stmt} {cl : Ctx} (hb : b < D.lay.nb) (hbc : (D.lay.blk b).ctx = cl)
    (hce : cl.e = p + sizeL l)
    (hpos : ∀ k (hk : k < l.length), AtL (bodyCtx cf.body) 0 cf.body (p + sizeL (l.take k)) l[k] cl)
    (hfirst : l ≠ [] → rFr (D.recAt p) = (D.lay.blk b).cs)
    (hex : ∀ o, o ≤ D.lay.n → D.exitAt (xXt (D.ext b)) o = true → Exit D (D.spots cf.body) i b o)
    (hempty : l = [] → D.exitAt (xXt (D.ext b)) (D.lay.blk b).cs = true)
    (hnd : D.lay.n < done) :
    Ahead D (D.spots cf.body) i b p l (D.lay.blk b).cs := by
  have hcs := (blk_le_n hP hb)
  cases l with
  | nil => exact hex _ (by omega) (hempty rfl)
  | cons s0 l' =>
    have hR : RestAt cf.body cl p (s0 :: l') := hpos
    obtain ⟨st, lo, hg, hc, hX, -, -, hs, hn, -⟩ := hP.walks _ _ _ hR.head
    rw [hfirst (List.cons_ne_nil _ _)] at hX
    obtain ⟨h1, h2, h3⟩ := crossed_spec hP hX
    refine ahead_mono h1 h2 (ahead_walk hP hb hbc (E := cl.e) (fun q a st' hat hq hg' hc' hs' hn' hl' ↦ ?_) hnd
      l' s0 p st lo hR (by rw [hce]) hg hc hs hn (h3 (by omega)))
    have hsb : st'.b = b := by
      obtain ⟨hq1, hq2⟩ := at_in hat
      exact blk_unique hP hg'.blk hb (hg'.ctx.trans hc') hbc hq1 hq2
    have hlast := hs'.2.2.1
    unfold LCert.lastOk at hlast
    rw [hc', ← hq, Layout.beq_t (rfl : q + 1 = q + 1), Bool.cond_true, hsb] at hlast
    exact hex _ hl' hlast

/-- **A block's first position**, after another: its record's `rFr` is the start of a block of its
context, entered from the position before (`Next`). -/
theorem first_enter {p : ℕ} {s : Stmt} {cl : Ctx} (hat : AtL (bodyCtx cf.body) 0 cf.body p s cl) (hp : cl.a = p)
    (h0 : 0 < p) : ∃ b, b < D.lay.nb ∧ (D.lay.blk b).ctx = cl ∧ rFr (D.recAt p) = (D.lay.blk b).cs := by
  have hr := atL_range hat
  obtain ⟨s', c', hat'⟩ := atL_exists (bodyCtx cf.body) 0 cf.body (p - 1) (Nat.zero_le _) (by omega)
  obtain ⟨st, lo, -, -, -, -, -, -, hn, -⟩ := hP.walks _ _ _ hat'
  have hne : c' ≠ cl := fun e ↦ by have := (at_in hat').1; rw [e] at this; omega
  have := hn s cl (by rwa [show p - 1 + 1 = p by omega])
  rw [show p - 1 + 1 = p by omega] at this
  exact enterOk_first hne hp this

/-- **The run ahead in an `ite`'s zero arm**, from its start. -/
theorem ite_aheadZ {st : LCert.St} {q lo i : ℕ} {v : V} {z n : List Stmt} {c : Ctx}
    (hat : AtL (bodyCtx cf.body) 0 cf.body q (.ite v z n) c) (hI : IteChk D st q z n lo) (hnd : D.lay.n < done) :
    Ahead D (D.spots cf.body) i (D.armZ q) (q + 1) z (D.lay.blk (D.armZ q)).cs := by
  have hctx := (ite_ctx hP hat hI).1
  have hpos : ∀ k (hk : k < z.length), AtL (bodyCtx cf.body) 0 cf.body (q + 1 + sizeL (z.take k)) z[k]
      ⟨q + 1 + sizeL z, q, q + 1⟩ := fun k hk ↦ atL_lift hat (.zero (atL_take z _ (q + 1) k hk))
  refine arm_ahead hP hI.zb hctx rfl hpos (fun hz ↦ ?_) (fun o ho hx ↦ ite_exitZ hP hI hnd ho hx)
    (fun hz ↦ (hI.zemp hz).2) hnd
  obtain ⟨s0, z', rfl⟩ := List.exists_cons_of_ne_nil hz
  have h0 := hpos 0 (by simp)
  simp only [List.take_zero, sizeL, Nat.add_zero, List.getElem_cons_zero] at h0
  obtain ⟨b, hb, hbc, hr⟩ := first_enter hP h0 rfl (by omega)
  have hsz : 0 < sizeL (s0 :: z') := by simp only [sizeL]; have := size_pos s0; omega
  rw [hr, blk_unique hP hb hI.zb hbc hctx (le_refl _) (show q + 1 < q + 1 + sizeL (s0 :: z') by omega)]

/-- **The run ahead in an `ite`'s nonzero arm**, from its start. -/
theorem ite_aheadN {st : LCert.St} {q lo i : ℕ} {v : V} {z n : List Stmt} {c : Ctx}
    (hat : AtL (bodyCtx cf.body) 0 cf.body q (.ite v z n) c) (hI : IteChk D st q z n lo) (hnd : D.lay.n < done) :
    Ahead D (D.spots cf.body) i (D.armN q) (q + 1 + sizeL z) n (D.lay.blk (D.armN q)).cs := by
  have hctx := (ite_ctx hP hat hI).2
  have hpos : ∀ k (hk : k < n.length), AtL (bodyCtx cf.body) 0 cf.body (q + 1 + sizeL z + sizeL (n.take k)) n[k]
      ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ := fun k hk ↦ atL_lift hat (.nonzero (atL_take n _ _ k hk))
  refine arm_ahead hP hI.nb hctx rfl hpos (fun hn ↦ ?_) (fun o ho hx ↦ ite_exitN hP hI hnd ho hx)
    (fun hn ↦ (hI.nemp hn).2) hnd
  obtain ⟨s0, n', rfl⟩ := List.exists_cons_of_ne_nil hn
  have h0 := hpos 0 (by simp)
  simp only [List.take_zero, sizeL, Nat.add_zero, List.getElem_cons_zero] at h0
  obtain ⟨b, hb, hbc, hr⟩ := first_enter hP h0 rfl (by omega)
  have hsz : 0 < sizeL (s0 :: n') := by simp only [sizeL]; have := size_pos s0; omega
  rw [hr, blk_unique hP hb hI.nb hbc hctx (le_refl _)
    (show q + 1 + sizeL z < q + 1 + sizeL z + sizeL (s0 :: n') by omega)]

/-- **A block's exit**: every block with statements but the body's is an arm, of an `ite` (its
exits `ite_exitZ`, `ite_exitN`) or of a `match` (`MatchFacts.exit`). -/
theorem block_exit {i b q : ℕ} {s : Stmt} (hnd : D.lay.n < done) (MF : MatchFacts D cf.body) (hb : b < D.lay.nb)
    (hb0 : b ≠ 0) (hat : AtL (bodyCtx cf.body) 0 cf.body q s (D.lay.blk b).ctx) :
    ∀ o, o ≤ D.lay.n → D.exitAt (xXt (D.ext b)) o = true → Exit D (D.spots cf.body) i b o := by
  obtain ⟨hq1, hq2⟩ := at_in hat
  rcases atL_ctxArm hat with h | ⟨t, s', d', h1, h2⟩
  · exact absurd (blk_unique hP hb (Layout.nb_pos hP.lay) rfl (hP.root.2.trans h.symm) hq1 hq2) hb0
  · cases s' with
    | ite v z n =>
      obtain ⟨st, lo, -, -, -, -, -, hs, -⟩ := hP.walks _ _ _ h1
      have hI := ite_chk hs.2.1
      obtain ⟨hz, hn⟩ := ite_ctx hP h1 hI
      simp only [armsOf, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2
      · rw [blk_unique hP hb hI.zb h2 hz (h2 ▸ hq1) (h2 ▸ hq2)]
        exact fun o ho hx ↦ ite_exitZ hP hI hnd ho hx
      · rw [blk_unique hP hb hI.nb h2 hn (h2 ▸ hq1) (h2 ▸ hq2)]
        exact fun o ho hx ↦ ite_exitN hP hI hnd ho hx
    | match_ v arms => exact MF.exit i t v arms d' b h1 hb h2 (sa_lt_se rfl hq1 hq2)
    | _ => simp [armsOf] at h2

/-- **Past a branch statement with arm positions**, the next position of its block is entered from
its last arm position by `loIn`, whose branch record is the statement's: the run at an `ite`'s
nonzero arm's end, or at a `match`'s join (its record's `b`); a branch record of another statement
of the block ends elsewhere (`hqe` for a `match`'s). -/
theorem branch_next {q : ℕ} {s s' : Stmt} {c : Ctx} (hat : AtL (bodyCtx cf.body) 0 cf.body q s c)
    (hat' : AtL (bodyCtx cf.body) 0 cf.body (q + size s) s' c) (h1 : 1 < size s)
    (hqe : ∀ t v' arms d, AtL (bodyCtx cf.body) 0 cf.body t (.match_ v' arms) d →
      sA (D.recAt t) = t + size (.match_ v' arms)) :
    rFr (D.recAt (q + size s)) =
      if sKind (D.recAt q) = 1 then (D.lay.blk (D.armN q)).ce else sB (D.recAt q) := by
  have hcq := at_in hat
  have hcq' := at_in hat'
  -- the last arm position, in a context inside the statement
  obtain ⟨s0, c0, hS⟩ := atS_exists q s (q + size s - 1) (by omega) (by omega)
  have hat0 := atL_lift hat hS
  have hc0 := atS_ctx hS
  obtain ⟨st0, lo0, -, -, -, -, -, -, hn0, -⟩ := hP.walks _ _ _ hat0
  have hE := hn0 s' c (by rwa [Nat.sub_add_cancel (by omega)])
  rw [Nat.sub_add_cancel (by omega)] at hE
  obtain ⟨b', hE | ⟨-, hb', hbc', hl⟩⟩ := hE
  · exact absurd (congrArg Ctx.a hE.2.1) (by omega)
  obtain ⟨htq, hctl, hsb, hkind⟩ := loIn_spec hl (by omega)
  generalize ht : (D.lay.blk (rArm (D.recAt (q + size s)))).br = t at htq hctl hsb hkind
  -- the branch record's position is a control statement of the block
  obtain ⟨s2, c2, hat2⟩ := atL_exists (bodyCtx cf.body) 0 cf.body t (Nat.zero_le _)
    (by have := (atL_range hat').2; omega)
  obtain ⟨st2, lo2, hg2, hc2, -, -, -, hs2, -⟩ := hP.walks _ _ _ hat2
  have hctx2 : c2 = c := by
    cases s2 with
    | atom a => exact absurd (hs2.2.2.2.2.symm.trans hctl) (by decide)
    | _ => rw [← hc2, ← hg2.ctx, hs2.1, hsb, hbc']
  rw [hctx2] at hat2
  have ht2 := at_in hat2
  -- `t` is `q`: both statements of the block end at the same position
  have same : ∀ m, t + m = q + size s → t + m ≤ t + size s2 → t = q := by
    intro m hm hle
    rcases Nat.lt_trichotomy t q with h | rfl | h
    · have := atL_disjoint hat2 hat ht2.1 h; omega
    · rfl
    · have := atL_disjoint hat hat2 hcq.1 h; omega
  rcases hkind with ⟨hk1, hse, hlo⟩ | ⟨hk2, -, hsA, hlo⟩
  · cases s2 with
    | ite v2 z2 n2 =>
      have hI2 := ite_chk hs2.2.1
      have := congrArg Ctx.e (ite_ctx hP hat2 hI2).2
      simp only [Block.ctx] at this
      obtain rfl := same (1 + sizeL z2 + sizeL n2) (by rw [← hse, this]; omega) (by simp only [size]; omega)
      simp only [hk1, ↓reduceIte]; exact hlo
    | atom a => exact absurd (hs2.2.2.2.2.symm.trans hctl) (by decide)
    | _ => have := hs2.2.2.2; rw [hk1] at this; simp [LCert.kindOk] at this
  · cases s2 with
    | match_ v2 arms =>
      obtain rfl := same (size (.match_ v2 arms)) (by rw [← hqe t v2 arms c hat2, hsA]) le_rfl
      have : sKind (D.recAt t) ≠ 1 := by rcases hk2 with hk2 | hk2 <;> rw [hk2] <;> decide
      simp only [this, ↓reduceIte]; exact hlo
    | atom a => exact absurd (hs2.2.2.2.2.symm.trans hctl) (by decide)
    | _ => have := hs2.2.2.2; rcases hk2 with hk2 | hk2 <;> rw [hk2] at this <;> simp [LCert.kindOk] at this

/-- **Past an `ite`**, the next position of its block is entered with the run at the join (the
nonzero arm's end): from the `ite` itself when its arms are empty, else from its last arm position
(`branch_next`). -/
theorem ite_resume {st : LCert.St} {q lo : ℕ} {v : V} {z n : List Stmt} {c : Ctx} {s' : Stmt}
    (hat : AtL (bodyCtx cf.body) 0 cf.body q (.ite v z n) c) (hg : D.Good st) (hsc : st.c = c)
    (hI : IteChk D st q z n lo) (hk : sKind (D.recAt q) = 1) (hn : D.Next cf.body q st.b c lo)
    (hat' : AtL (bodyCtx cf.body) 0 cf.body (q + size (.ite v z n)) s' c)
    (hqe : ∀ t v' arms d, AtL (bodyCtx cf.body) 0 cf.body t (.match_ v' arms) d →
      sA (D.recAt t) = t + size (.match_ v' arms)) :
    rFr (D.recAt (q + size (.ite v z n))) = (D.lay.blk (D.armN q)).ce := by
  have hcq' := at_in hat'
  have hsz : size (.ite v z n) = sizeL z + sizeL n + 1 := rfl
  by_cases h0 : sizeL z + sizeL n = 0
  · rw [hsz, h0, Nat.zero_add] at hat' hcq' ⊢
    rw [← hI.res]
    exact enterOk_same hP hg.blk (hg.ctx.trans hsc) hcq'.1 hcq'.2 (hn s' c hat')
  · rw [branch_next hP hat hat' (by omega) hqe]; simp only [hk, ↓reduceIte]

end Ite

/-! ## The body's segments -/

theorem sizeL_take_mono {l : List Stmt} {a b : ℕ} (h : a ≤ b) : sizeL (l.take a) ≤ sizeL (l.take b) := by
  rw [take_split l h, sizeL_append]; omega

theorem filter_eq_drop {α : Type} {p : α → Bool} : ∀ (l : List α) (i : ℕ),
    (∀ k (hk : k < l.length), p l[k] = true ↔ i ≤ k) → l.filter p = l.drop i
  | [], _, _ => by simp
  | a :: l, i, h => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact List.filter_eq_self.mpr fun x hx ↦ by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact (h k hk).mpr (Nat.zero_le _)
    · have ha : p a = false := by
        have := h 0 (by simp)
        simp only [List.getElem_cons_zero] at this
        cases hp : p a
        · rfl
        · exact absurd (this.mp hp) (by omega)
      rw [List.filter_cons_of_neg (by simp [ha]), filter_eq_drop l (i - 1) fun k hk ↦ by
        have := h (k + 1) (by simpa using hk)
        simp only [List.getElem_cons_succ] at this
        rw [this]; omega]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rfl

/-- **The cuts' positions strictly increase**, so a cut position names one cut. -/
theorem cut_unique (hs : D.CutsSorted) {r r' : ℕ × ℕ} (h : r ∈ D.cuts) (h' : r' ∈ D.cuts) (he : r.1 = r'.1) :
    r = r' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h'
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have := List.pairwise_iff_getElem.mp hs i j hi hj hij; omega
  · rfl
  · have := List.pairwise_iff_getElem.mp hs j i hj hi hij; omega

/-- The last top-level statement of a body that `endsRet` is a `ret`. -/
theorem endsRet_last : ∀ {ss : List Stmt}, endsRet ss = true → ∃ vs, ss.getLast? = some (.ret vs)
  | [], h => absurd h (by decide)
  | [s], h => by
    cases s with
    | ret vs => exact ⟨vs, rfl⟩
    | _ => exact absurd h (by simp [endsRet])
  | s :: s' :: ss, h => by
    have : endsRet (s' :: ss) = true := h
    obtain ⟨vs, hv⟩ := endsRet_last this
    exact ⟨vs, by rw [List.getLast?_cons_cons]; exact hv⟩

section Seg

variable (hP : LocalPass D G f cf C)
include hP

theorem starts_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ C.cuts.length) : (C.cutAt a).start ≤ (C.cutAt b).start := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have := (cutsOk_spec hP.cuts).2.1 (a + d) (by omega)
    have := ih (by omega)
    rw [← Nat.add_assoc]; omega

/-- **The cuts after a position of segment `i`** are the cuts from `i`. -/
theorem cuts_after {i q : ℕ} (hi : i ≤ C.cuts.length) (h1 : sizeL (cf.body.take (C.cutAt i).start) ≤ q)
    (h2 : i < C.cuts.length → q < sizeL (cf.body.take (C.cutAt (i + 1)).start)) :
    D.cuts.filter (q < ·.1) = D.cuts.drop i := by
  obtain ⟨hl, -, -, hpos⟩ := cutsOk_spec hP.cuts
  refine filter_eq_drop _ _ fun k hk ↦ ?_
  rw [decide_eq_true_iff, hpos k hk]
  constructor
  · intro h
    by_contra hki
    have := sizeL_take_mono (l := cf.body) (starts_mono hP (show k + 1 ≤ i by omega) hi)
    omega
  · intro hik
    have := h2 (by omega)
    have := sizeL_take_mono (l := cf.body) (starts_mono hP (show i + 1 ≤ k + 1 by omega) (by omega))
    omega

/-- **The walk's cut index** in segment `i` is `i`. -/
theorem ci_eq {st : LCert.St} {i q : ℕ} (hcr : st.cr = D.cuts.filter (q < ·.1))
    (hci : st.ci + st.cr.length = D.cuts.length) (hi : i ≤ C.cuts.length)
    (h1 : sizeL (cf.body.take (C.cutAt i).start) ≤ q)
    (h2 : i < C.cuts.length → q < sizeL (cf.body.take (C.cutAt (i + 1)).start)) : st.ci = i := by
  rw [hcr, cuts_after hP hi h1 h2, List.length_drop] at hci
  have := (cutsOk_spec hP.cuts).1
  omega

/-- **The walk's atom limit** in segment `i`: the spots' `al`. -/
theorem lim_eq {st : LCert.St} {i q : ℕ} (hg : D.Good st) (hcr : st.cr = D.cuts.filter (q < ·.1))
    (hi : i ≤ C.cuts.length) (h1 : sizeL (cf.body.take (C.cutAt i).start) ≤ q)
    (h2 : i < C.cuts.length → q < sizeL (cf.body.take (C.cutAt (i + 1)).start)) :
    D.lim st = (D.spots cf.body).al i st.b := by
  unfold LCert.lim
  rw [hcr, cuts_after hP hi h1 h2, hg.dl]
  simp only [LCert.spots]
  by_cases hb : st.b = 0
  · rw [Layout.beq_t hb, Bool.cond_true, hb]
    simp only [↓reduceIte]
    cases hd : D.cuts.drop i with
    | nil =>
      have : D.cuts.length ≤ i := by have := congrArg List.length hd; simp at this; omega
      rw [List.getElem?_eq_none this]
      rfl
    | cons r rs =>
      have h0 : D.cuts[i]? = some r := by
        have := congrArg (·[0]?) hd
        simpa [List.getElem?_drop] using this
      rw [h0]
      rfl
  · rw [Layout.beq_f hb, Bool.cond_false]
    simp only [hb, ↓reduceIte]

/-- **At a cut's position**, the walk crosses to the cut's offset, straight on from the record's `rFr`. -/
theorem cut_cross {k : ℕ} (hk : k < D.cuts.length) {st : LCert.St} (hX : D.Crossed (rFr (D.recAt D.cuts[k].1)) D.cuts[k].1 st.lo) :
    st.lo = D.cuts[k].2 ∧ D.straight (rFr (D.recAt D.cuts[k].1)) D.cuts[k].2 = true := by
  rcases hX with ⟨hm, hs⟩ | ⟨-, hno⟩
  · have := cut_unique hP.sorted hm (List.getElem_mem hk) rfl
    rw [← this]; exact ⟨rfl, hs⟩
  · exact absurd rfl (hno _ (List.getElem_mem hk))

end Seg

section Segs

variable (hP : LocalPass D G f cf C)
include hP

omit hP in
/-- Segment `i`'s statements, at their positions in the body. -/
theorem seg_rest (i : ℕ) : RestAt cf.body (bodyCtx cf.body) (sizeL (cf.body.take (C.cutAt i).start))
    (segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i) :=
  fun k hk ↦ atL_seg (atL_take _ _ _ k hk)

/-- Segment `i` ends at its end. -/
theorem seg_end {i : ℕ} :
    sizeL (cf.body.take (C.cutAt i).start) + sizeL (segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i) =
      segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i := by
  unfold segOf segEnd
  split_ifs with h
  · rw [← sizeL_append, ← take_split cf.body (starts_mono hP (Nat.le_succ i) (by omega))]
  · rw [← sizeL_append, List.take_append_drop]

/-- **The body's last top-level statement is a `ret`** (`headerOk`'s `endsRet`). -/
theorem last_is_ret {q : ℕ} {s : Stmt} (hat : AtL (bodyCtx cf.body) 0 cf.body q s (bodyCtx cf.body))
    (hq : q + size s = sizeL cf.body) : ∃ vs, s = .ret vs := by
  obtain ⟨vs, hv⟩ := endsRet_last (Bool.and_eq_true _ _ ▸ hP.header).2
  have hne : cf.body ≠ [] := fun h ↦ by rw [h] at hv; cases hv
  have hl1 : cf.body.length - 1 < cf.body.length := by
    have := List.length_pos_of_ne_nil hne; omega
  have hget : cf.body[cf.body.length - 1] = .ret vs := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl1] at hv
    exact Option.some.inj hv
  have hat' := atL_take cf.body (bodyCtx cf.body) 0 _ hl1
  rw [hget, Nat.zero_add] at hat'
  have hend : sizeL (cf.body.take (cf.body.length - 1)) + 1 = sizeL cf.body := by
    have hd : cf.body.drop (cf.body.length - 1) = [.ret vs] := by
      rw [List.drop_eq_getElem_cons hl1, hget, List.drop_eq_nil_of_le (by omega)]
    conv_rhs => rw [← List.take_append_drop (cf.body.length - 1) cf.body, sizeL_append, hd]
    simp only [sizeL, size, Nat.add_zero]
  have hs := size_pos s
  have heq : q = sizeL (cf.body.take (cf.body.length - 1)) := by
    rcases Nat.lt_trichotomy q (sizeL (cf.body.take (cf.body.length - 1))) with h | h | h
    · have := atL_disjoint hat hat' (by simp [bodyCtx]) h; omega
    · exact h
    · have := atL_disjoint hat' hat (by simp [bodyCtx]) h; simp only [size] at this; omega
  rw [← heq] at hat'
  exact ⟨vs, (atL_unique hat hat').1⟩

/-- **A segment's run leaves at the next cut**: past its last atom, the walk enters the cut's
position at the run's offset and crosses to the cut's straight on; the last segment ends in a
`ret`, never past an atom. -/
theorem seg_hend (hnd : D.lay.n < done) {i : ℕ} :
    ∀ q a (st : LCert.St), AtL (bodyCtx cf.body) 0 cf.body q (.atom a) (bodyCtx cf.body) →
      q + 1 = segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i → D.Good st → st.c = bodyCtx cf.body →
      D.StmtAt G C st q st.lo (.atom a) → D.Next cf.body q st.b (bodyCtx cf.body) st.lo →
      st.lo ≤ D.lay.n → Exit D (D.spots cf.body) i 0 st.lo := by
  intro q a st hat hq hg hc hs hn hl
  obtain ⟨hlen, -, hlt, hpos⟩ := cutsOk_spec hP.cuts
  have hq1 := at_in hat
  have hb0 : st.b = 0 := blk_unique hP hg.blk (Layout.nb_pos hP.lay) (hg.ctx.trans hc) hP.root.2 hq1.1 hq1.2
  by_cases him : i < C.cuts.length
  · simp only [segEnd, him, ↓reduceIte] at hq
    have hk : i < D.cuts.length := by omega
    have hcut : D.cuts[i].1 = q + 1 := by rw [hpos i hk, hq]
    have hat' := atL_take cf.body (bodyCtx cf.body) 0 _ (hlt i him)
    rw [Nat.zero_add, ← hq] at hat'
    have hr : rFr (D.recAt (q + 1)) = st.lo := by
      have := hn _ _ hat'
      rw [hb0] at this
      exact enterOk_same hP (Layout.nb_pos hP.lay) hP.root.2 (Nat.zero_le _) (at_in hat').2 this
    obtain ⟨st', -, -, -, hX, -⟩ := hP.walks _ _ _ hat'
    rw [← hcut] at hX hr
    obtain ⟨-, hs'⟩ := cut_cross hP hk hX
    rw [hr] at hs'
    obtain ⟨h1, h2⟩ := straight_spec hP.spine hs'
    unfold Exit
    have hcp : (D.spots cf.body).cutPos (i + 1) = D.cuts[i].2 := by
      simp only [LCert.spots, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    simp only [↓reduceIte, hcp]
    exact ⟨hk, fun hd ↦ by have := straight_le hP hs' hl; unfold done at hnd hd; omega, h1, h2⟩
  · -- the last segment ends the body, in a `ret`
    simp only [segEnd, him, ↓reduceIte] at hq
    obtain ⟨vs, h⟩ := last_is_ret hP hat (by simp only [size]; omega)
    cases h

/-- **The run ahead at the body's start**: the walk enters position `0` at offset `0`. -/
theorem start_ahead
    (hnd : D.lay.n < done) :
    Ahead D (D.spots cf.body) 0 0 0 (segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length 0) 0 := by
  have hR := seg_rest (cf := cf) (C := C) 0
  have hE := seg_end hP (i := 0)
  have h0 : sizeL (cf.body.take (C.cutAt 0).start) = 0 := by simp [Cert.cutAt, sizeL]
  rw [h0] at hR hE
  cases hseg : segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length 0 with
  | nil =>
    -- the body holds statements, the first segment its first ones
    exfalso
    obtain ⟨vs, hv⟩ := endsRet_last (Bool.and_eq_true _ _ ▸ hP.header).2
    obtain ⟨-, hlt, -, -⟩ := cutsOk_spec hP.cuts
    unfold segOf at hseg
    split_ifs at hseg with hm
    · have := hlt 0 hm
      simp only [Cert.cutAt, Nat.sub_zero, List.drop_zero, List.take_eq_nil_iff] at hseg this
      rcases hseg with h | h
      · omega
      · rw [h] at hv; cases hv
    · simp only [Cert.cutAt, List.drop_zero] at hseg
      rw [hseg] at hv; cases hv
  | cons s ss =>
    rw [hseg] at hR hE
    have hat := hR.head
    have hq := at_in hat
    have hr : rFr (D.recAt 0) = 0 :=
      enterOk_same hP (Layout.nb_pos hP.lay) hP.root.2 hq.1 hq.2 (hP.start _ _ hat)
    obtain ⟨st, lo, hg, hc, hX, -, -, hs, hn, -⟩ := hP.walks _ _ _ hat
    rw [hr] at hX
    obtain ⟨h1, h2, h3⟩ := crossed_spec hP hX
    exact ahead_mono h1 h2 (ahead_walk hP (Layout.nb_pos hP.lay) hP.root.2 (seg_hend hP hnd) hnd
      ss s 0 st lo hR hE hg hc hs hn (h3 (Nat.zero_le _)))

/-- **The segment after a cut holds statements.** -/
theorem segOf_succ_ne {i : ℕ} (hi : i < C.cuts.length) :
    segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length (i + 1) ≠ [] := by
  obtain ⟨-, hlt, hle, -⟩ := cutsOk_spec hP.cuts
  intro hseg
  have h1 := hle i hi
  unfold segOf at hseg
  split_ifs at hseg with hm
  · have := hlt (i + 1) hm
    simp only [List.take_eq_nil_iff, List.drop_eq_nil_iff] at hseg
    omega
  · simp only [List.drop_eq_nil_iff] at hseg
    omega

/-- **The run ahead at a cut**: the walk crosses to the cut's offset at its position. -/
theorem hand_ahead
    (hnd : D.lay.n < done)
    {i : ℕ} (hi : i < C.cuts.length) (hd : (D.spots cf.body).cutPos (i + 1) ≠ done) :
    Ahead D (D.spots cf.body) (i + 1) 0 (sizeL (cf.body.take (C.cutAt (i + 1)).start))
      (segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length (i + 1)) ((D.spots cf.body).cutPos (i + 1)) := by
  obtain ⟨hlen, hlt, hle, hpos⟩ := cutsOk_spec hP.cuts
  have hk : i < D.cuts.length := by omega
  have hR := seg_rest (cf := cf) (C := C) (i + 1)
  have hE := seg_end hP (i := i + 1)
  have hcp : (D.spots cf.body).cutPos (i + 1) = D.cuts[i].2 := by
    simp only [LCert.spots, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [hcp]
  cases hseg : segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length (i + 1) with
  | nil => exact absurd hseg (segOf_succ_ne hP hi)
  | cons s ss =>
    rw [hseg] at hR hE
    have hat := hR.head
    obtain ⟨st, lo, hg, hc, hX, -, -, hs, hn, -⟩ := hP.walks _ _ _ hat
    rw [← hpos i hk] at hX
    obtain ⟨hlo, -⟩ := cut_cross hP hk hX
    rw [← hlo]
    exact ahead_walk hP (Layout.nb_pos hP.lay) hP.root.2 (seg_hend hP hnd) hnd ss s _ st lo hR hE hg hc
      hs hn (by rw [hlo]; exact (cuts_le_n hP.cuts _ (List.getElem_mem hk)).resolve_right (hcp ▸ hd))

end Segs

/-! ## Past an `ite` -/

section After

variable (hP : LocalPass D G f cf C)
include hP

theorem anc_of_par {p b : ℕ} (hb : b < D.lay.nb) (hb0 : b ≠ 0) (h : (D.lay.blk b).par = p) : D.lay.Anc p b := by
  have := Layout.blk_par hP.lay hb (Nat.pos_of_ne_zero hb0)
  rw [h] at this
  exact ⟨by omega, lt_of_lt_of_le this.2.1 this.2.2.1⟩

/-- **An arm block's run leaves by its exit** past its last atom. -/
theorem blk_hend {i b : ℕ} {c : Ctx} (hnd : D.lay.n < done) (MF : MatchFacts D cf.body) (hb : b < D.lay.nb)
    (hb0 : b ≠ 0) (hbc : (D.lay.blk b).ctx = c) :
    ∀ q a (st : LCert.St), AtL (bodyCtx cf.body) 0 cf.body q (.atom a) c → q + 1 = c.e → D.Good st → st.c = c →
      D.StmtAt G C st q st.lo (.atom a) → D.Next cf.body q st.b c st.lo → st.lo ≤ D.lay.n →
      Exit D (D.spots cf.body) i b st.lo := by
  intro q a st hat hq hg hc hs _ hl
  have hq' := at_in hat
  have hsb : st.b = b := blk_unique hP hg.blk hb (hg.ctx.trans hc) hbc hq'.1 hq'.2
  have hlast := hs.2.2.1
  unfold LCert.lastOk at hlast
  rw [hc, ← hq, Layout.beq_t (rfl : q + 1 = q + 1), Bool.cond_true, hsb] at hlast
  exact block_exit hP hnd MF hb hb0 (hbc ▸ hat) _ hl hlast

/-- **The run ahead past a statement** `s` at `q` other than a `ret`, from the offset `lo` the
next position of its block is entered at (`hr`) and its block left from when it ends the block
(`hx`): on in its block, or out of the block. -/
theorem resume_after {i : ℕ} (hnd : D.lay.n < done) (MF : MatchFacts D cf.body) {st : LCert.St} {q lo : ℕ}
    {s : Stmt} {rest : List Stmt} {c : Ctx} (hat : AtL (bodyCtx cf.body) 0 cf.body q s c) (hns : ∀ vs, s ≠ .ret vs)
    (hg : D.Good st) (hsc : st.c = c) (hlo : lo ≤ D.lay.n)
    (hr : ∀ s', AtL (bodyCtx cf.body) 0 cf.body (q + size s) s' c → rFr (D.recAt (q + size s)) = lo)
    (hx : q + size s = c.e → D.exitAt (xXt (D.ext st.b)) lo = true)
    (hrest : RestAt cf.body c (q + size s) rest)
    (hseg : st.b = 0 → q + size s + sizeL rest = segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i)
    (harm : st.b ≠ 0 → q + size s + sizeL rest = c.e) :
    Ahead D (D.spots cf.body) i st.b (q + size s) rest lo := by
  have hcB : st.b = 0 → c = bodyCtx cf.body := fun hb ↦ by rw [← hsc, ← hg.ctx, hb, hP.root.2]; rfl
  have hend : ∀ q' a (st' : LCert.St), AtL (bodyCtx cf.body) 0 cf.body q' (.atom a) c →
      q' + 1 = q + size s + sizeL rest → D.Good st' → st'.c = c → D.StmtAt G C st' q' st'.lo (.atom a) →
      D.Next cf.body q' st'.b c st'.lo → st'.lo ≤ D.lay.n → Exit D (D.spots cf.body) i st.b st'.lo := by
    intro q' a st' hat' hq' hg' hc' hs' hn' hl'
    by_cases hb : st.b = 0
    · obtain rfl := hcB hb
      rw [hb]
      exact seg_hend hP hnd q' a st' hat' (hq'.trans (hseg hb)) hg' hc' hs' hn' hl'
    · exact blk_hend hP hnd MF hg.blk hb (hg.ctx.trans hsc) q' a st' hat' (hq'.trans (harm hb)) hg' hc' hs' hn' hl'
  cases rest with
  | cons s' rest' =>
    have hat' := hrest.head
    obtain ⟨st2, lo2, hg2, hc2, hX2, -, -, hs2, hn2, -⟩ := hP.walks _ _ _ hat'
    rw [hr _ hat'] at hX2
    obtain ⟨h1, h2, h3⟩ := crossed_spec hP hX2
    exact ahead_mono h1 h2 (ahead_walk hP hg.blk (hg.ctx.trans hsc) hend hnd rest' s' _ st2 lo2 hrest rfl hg2 hc2 hs2 hn2
      (h3 hlo))
  | nil =>
    show Exit _ _ _ _ _
    by_cases hb : st.b = 0
    · obtain rfl := hcB hb
      have hE := hseg hb
      simp only [sizeL, Nat.add_zero] at hE
      by_cases him : i < C.cuts.length
      · obtain ⟨hlen, -, hlt, hpos⟩ := cutsOk_spec hP.cuts
        have hk' : i < D.cuts.length := by omega
        simp only [segEnd, him, ↓reduceIte] at hE
        have hat' := atL_take cf.body (bodyCtx cf.body) 0 _ (hlt i him)
        rw [Nat.zero_add, ← hE] at hat'
        have hr' := hr _ hat'
        obtain ⟨st2, -, -, -, hX2, -⟩ := hP.walks _ _ _ hat'
        have hcut : D.cuts[i].1 = q + size s := by rw [hpos i hk', hE]
        rw [← hcut] at hX2 hr'
        obtain ⟨-, hs'⟩ := cut_cross hP hk' hX2
        rw [hr'] at hs'
        obtain ⟨h1, h2⟩ := straight_spec hP.spine hs'
        have hcp : (D.spots cf.body).cutPos (i + 1) = D.cuts[i].2 := by
          simp only [LCert.spots, Nat.add_sub_cancel]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
        rw [hb]
        unfold Exit
        simp only [↓reduceIte, hcp]
        exact ⟨hk', fun hd ↦ by have := straight_le hP hs' hlo; unfold done at hnd hd; omega, h1, h2⟩
      · simp only [segEnd, him, ↓reduceIte] at hE
        obtain ⟨vs, h⟩ := last_is_ret hP hat hE
        exact absurd h (hns vs)
    · exact block_exit hP hnd MF hg.blk hb (by rw [hg.ctx, hsc]; exact hat) _ hlo
        (hx (by rw [← harm hb]; simp [sizeL]))

/-- **The run ahead past an `ite`**, from its join: on in its block, or out of the block. -/
theorem ite_after {i : ℕ} (hnd : D.lay.n < done) (MF : MatchFacts D cf.body) {st : LCert.St} {q lo : ℕ} {v : V}
    {z n rest : List Stmt} {c : Ctx} (hat : AtL (bodyCtx cf.body) 0 cf.body q (.ite v z n) c) (hg : D.Good st)
    (hsc : st.c = c) (hI : IteChk D st q z n lo) (hk : sKind (D.recAt q) = 1) (hn : D.Next cf.body q st.b c lo)
    (hrest : RestAt cf.body c (q + size (.ite v z n)) rest)
    (hseg : st.b = 0 → q + size (.ite v z n) + sizeL rest = segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i)
    (harm : st.b ≠ 0 → q + size (.ite v z n) + sizeL rest = c.e) :
    Ahead D (D.spots cf.body) i st.b (q + size (.ite v z n)) rest (D.lay.blk (D.armN q)).ce := by
  have hNse : (D.lay.blk (D.armN q)).se = q + size (.ite v z n) := by
    have := congrArg Ctx.e (ite_ctx hP hat hI).2
    simp only [Block.ctx] at this
    rw [this]; simp only [size]; omega
  exact resume_after hP hnd MF hat (fun _ ↦ Stmt.noConfusion) hg hsc (blk_le_n hP hI.nb).2
    (fun _ hat' ↦ ite_resume hP hat hg hsc hI hk hn hat' MF.qe) (fun h ↦ hI.last (by rw [hNse, h, hsc]))
    hrest hseg harm

/-- A dispatch's check: its block's exit from where it resumes, `lo`, an offset of the code. -/
theorem dispatch_resume {st : LCert.St} {q y lo : ℕ} {v : V} {fs : List FnId} {args rets : List V}
    (h : D.ctlOk G C st q y (.dispatch v fs args rets) = some lo) : D.lastOk st q lo = true ∧ lo ≤ D.lay.n := by
  simp only [LCert.ctlOk, seqN_eq] at h
  split at h
  · rename_i oc od q' hjx
    obtain ⟨lo', -, h⟩ := bindO_eq_some h
    obtain ⟨_, -, h⟩ := bindO_eq_some h
    obtain ⟨_, -, h⟩ := bindO_eq_some h
    obtain ⟨h, hlo⟩ := okThen_some h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨-, hstr⟩, hl⟩, -⟩, -⟩, -⟩, -⟩ := h
    subst hlo
    have hx := anchorJump_lt hjx
    obtain ⟨h1, h2⟩ := straight_spec hP.spine hstr
    refine ⟨hl, ?_⟩
    by_cases he : lo' = sAnchor y + 1
    · omega
    · have := (h2 (lo' - 1) (by omega) (by omega)).1
      omega
  · cases h

/-- A call's check: its block's exit from where it resumes, `lo`, an offset of the code. -/
theorem call_resume {st : LCert.St} {q y lo : ℕ} {f : FnId} {args rets : List V}
    (h : D.ctlOk G C st q y (.call f args rets) = some lo) : D.lastOk st q lo = true ∧ lo ≤ D.lay.n := by
  simp only [LCert.ctlOk, seqN_eq] at h
  split at h
  · rename_i oc od q' hjx
    obtain ⟨lo', -, h⟩ := bindO_eq_some h
    obtain ⟨_, -, h⟩ := bindO_eq_some h
    obtain ⟨h, hlo⟩ := okThen_some h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨-, hstr⟩, hl⟩, -⟩, -⟩, -⟩, -⟩ := h
    subst hlo
    have hx := anchorJump_lt hjx
    obtain ⟨h1, h2⟩ := straight_spec hP.spine hstr
    refine ⟨hl, ?_⟩
    by_cases he : lo' = sAnchor y + 1
    · omega
    · have := (h2 (lo' - 1) (by omega) (by omega)).1
      omega
  · cases h

omit hP in
/-- A conditional call's check: its block's exit from past its anchor when it ends the block, an
offset of the code. -/
theorem callIf_resume {st : LCert.St} {q y lo : ℕ} {v : V} {f : FnId} {args : List V}
    (h : D.ctlOk G C st q y (.callIf v f args) = some lo) :
    (q + 1 = st.c.e → D.lastOk st q (sAnchor y + 1) = true) ∧ sAnchor y + 1 ≤ D.lay.n := by
  have h' := h
  simp only [LCert.ctlOk, seqN_eq] at h
  split at h
  · rename_i oc od q' hjx
    obtain ⟨_, -, h⟩ := bindO_eq_some h
    obtain ⟨h, -⟩ := okThen_some h
    refine ⟨fun he ↦ ?_, anchorJump_lt hjx⟩
    simp only [Bool.and_eq_true] at h
    by_cases h6 : sKind y = 6
    · have := (ctlOk_tail h' h6).1; omega
    · rw [Layout.beq_f h6, Bool.cond_false] at h
      simp only [Bool.and_eq_true] at h
      exact h.2.1.1.1
  · cases h

/-- **The run ahead past a call or a conditional call** at `q`, from where it resumes, `lo`, the
block's exit checked from there when it ends the block (`lastOk`): on in its block, or out of it. -/
theorem call_after {i : ℕ} (hnd : D.lay.n < done) (MF : MatchFacts D cf.body) {st : LCert.St} {q lo : ℕ}
    {s : Stmt} {rest : List Stmt} {c : Ctx} (hat : AtL (bodyCtx cf.body) 0 cf.body q s c) (hs1 : size s = 1)
    (hns : ∀ vs, s ≠ .ret vs) (hg : D.Good st) (hsc : st.c = c) (hlo : lo ≤ D.lay.n)
    (hn : D.Next cf.body q st.b c lo) (hlast : D.lastOk st q lo = true)
    (hrest : RestAt cf.body c (q + size s) rest)
    (hseg : st.b = 0 → q + size s + sizeL rest = segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i)
    (harm : st.b ≠ 0 → q + size s + sizeL rest = c.e) :
    Ahead D (D.spots cf.body) i st.b (q + size s) rest lo := by
  refine resume_after hP hnd MF hat hns hg hsc hlo (fun s' hat' ↦ ?_) (fun h ↦ ?_) hrest hseg harm
  · have hq := at_in hat'
    rw [hs1] at hat' hq ⊢
    exact enterOk_same hP hg.blk (hg.ctx.trans hsc) hq.1 hq.2 (hn s' c hat')
  · unfold LCert.lastOk at hlast
    rw [hsc, ← hs1, h, Layout.beq_t rfl, Bool.cond_true] at hlast
    exact hlast

/-- **What an `ite`'s transfer needs beyond its check**, from the walk: `IteObl`, given that an arm
holding a `ret` leaves nothing of the block after the anchor (`hclear`, `ite_clear`). -/
theorem iteObl_of {i : ℕ} (hnd : D.lay.n < done) (MF : MatchFacts D cf.body) {q : ℕ} {v : V}
    {z n rest : List Stmt} {c : Ctx} (hat : AtL (bodyCtx cf.body) 0 cf.body q (.ite v z n) c)
    (hrest : RestAt cf.body c (q + size (.ite v z n)) rest)
    (hseg : sBlk (D.recAt q) = 0 →
      q + size (.ite v z n) + sizeL rest = segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i)
    (harm : sBlk (D.recAt q) ≠ 0 → q + size (.ite v z n) + sizeL rest = c.e)
    (hclear : RetIn (D.spots cf.body) ⟨q + 1 + sizeL z, q, q + 1⟩ ∨
        RetIn (D.spots cf.body) ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ →
      Clear D (D.spots cf.body) i (sBlk (D.recAt q)) (sAnchor (D.recAt q))) :
    IteObl D (D.spots cf.body) i c q z n rest := by
  obtain ⟨st, lo, hg, hsc, -, -, -, hs, hn, -⟩ := hP.walks _ _ _ hat
  have hI := ite_chk hs.2.1
  have hk : sKind (D.recAt q) = 1 := Nat.eq_of_beq_eq_true hs.2.2.2
  obtain ⟨hz, hn'⟩ := ite_ctx hP hat hI
  have hsb : st.b = sBlk (D.recAt q) := hs.1
  have hq := at_in hat
  have hsz : q + 1 + sizeL z + sizeL n = q + size (.ite v z n) := by simp only [size]; omega
  unfold IteObl
  refine ⟨hI.zb, hz, hn',
    ite_aheadZ hP hat hI hnd,
    ite_aheadN hP hat hI hnd, ?_, ?_⟩
  · rw [hsz, ← hsb]
    exact ite_after hP hnd MF hat hg hsc hI hk hn hrest (hsb ▸ hseg) (hsb ▸ harm)
  -- the blocks of the arms' contexts: the arms, or empty ones sharing their parent and join
  intro b' hb' hmem
  have share : ∀ bk, bk < D.lay.nb → (D.lay.blk bk).ctx = (D.lay.blk b').ctx → (D.lay.blk bk).par = st.b →
      xJn (D.ext bk) = (D.lay.blk (D.armN q)).ce → xJn (D.ext b') = (D.lay.blk (D.armN q)).ce ∧
        (D.lay.blk b').par = st.b := by
    intro bk hbk hc hpar hjn
    have hle : (D.lay.blk b').sa ≤ (D.lay.blk b').se := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> have h1 := congrArg Ctx.a h <;> have h2 := congrArg Ctx.e h <;>
        simp only [Block.ctx] at h1 h2 <;> omega
    rcases ctx_same hP.ctx hb' hbk hc.symm hle with rfl | ⟨-, h2, h3⟩
    · exact ⟨hjn, hpar⟩
    · exact ⟨h3.trans hjn, h2.trans hpar⟩
  have hb0' : b' ≠ 0 := fun h0 ↦ by
    have := congrArg Ctx.a hP.root.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [← h0] at this
    rcases hmem with h | h <;> rw [h] at this <;> simp only at this <;> omega
  have hzN := (blk_le_n hP hI.zb).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  obtain ⟨hjn, hpar⟩ : xJn (D.ext b') = (D.lay.blk (D.armN q)).ce ∧ (D.lay.blk b').par = st.b := by
    rcases hmem with h | h
    · exact share _ hI.zb (hz.trans h.symm) hI.zpar hI.zjn
    · exact share _ hI.nb (hn'.trans h.symm) hI.npar hI.njn
  refine ⟨hjn, hsb ▸ anc_of_par hP hb' hb0' hpar, fun hret ↦ ?_⟩
  obtain ⟨q'', vs, c'', h1, h2, hat''⟩ := hret
  have hend := atL_size_le (c := bodyCtx cf.body) (Nat.zero_add _).symm hat
  have hret' : RetIn (D.spots cf.body) ⟨q + 1 + sizeL z, q, q + 1⟩ ∨
      RetIn (D.spots cf.body) ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩ := by
    rcases hmem with h | h
    · exact .inl (by rw [← h]; exact ⟨q'', vs, c'', h1, h2, hat''⟩)
    · exact .inr (by rw [← h]; exact ⟨q'', vs, c'', h1, h2, hat''⟩)
  refine ⟨?_, hclear hret', q'', vs, c'', ?_, ?_, hat''⟩
  · rcases hmem with h | h
    · rw [blk_unique hP hb' hI.zb h hz (h ▸ h1) (h ▸ h2), hI.zcs]; unfold LCert.anchorAt; omega
    · rw [blk_unique hP hb' hI.nb h hn' (h ▸ h1) (h ▸ h2), hI.ncs]
      have := hI.zcs; unfold LCert.anchorAt at this; omega
  · rcases hmem with h | h <;> rw [h] at h1 <;> simp only at h1 <;> omega
  · rcases hmem with h | h <;> rw [h] at h2 <;> simp only [size] at h2 hend <;> omega

/-- **An arm's atoms rest before where it lands**: its deadline before its end, at most its join, the
`ite`'s nonzero arm's end (a `match`'s by `MatchFacts.join`). -/
theorem arm_join {b q : ℕ} {s : Stmt} (MF : MatchFacts D cf.body) (hb : b < D.lay.nb) (hb0 : b ≠ 0)
    (hat : AtL (bodyCtx cf.body) 0 cf.body q s (D.lay.blk b).ctx) : xDl (D.ext b) ≤ xJn (D.ext b) := by
  obtain ⟨hq1, hq2⟩ := at_in hat
  have hdl : xDl (D.ext b) ≤ (D.lay.blk b).ce := Nat.ble_eq.mp (Layout.allBelow_iff.mp hP.ext b hb)
  rcases atL_ctxArm hat with h | ⟨t, s', d', h1, h2⟩
  · exact absurd (blk_unique hP hb (Layout.nb_pos hP.lay) rfl (hP.root.2.trans h.symm) hq1 hq2) hb0
  · cases s' with
    | ite v z n =>
      obtain ⟨st, lo, -, -, -, -, -, hs, -⟩ := hP.walks _ _ _ h1
      have hI := ite_chk hs.2.1
      obtain ⟨hz, hn⟩ := ite_ctx hP h1 hI
      have hN := blk_le_n hP hI.nb
      simp only [armsOf, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2
      · rw [blk_unique hP hb hI.zb h2 hz (h2 ▸ hq1) (h2 ▸ hq2), hI.zjn]
        rw [blk_unique hP hb hI.zb h2 hz (h2 ▸ hq1) (h2 ▸ hq2), ← hI.ncs] at hdl
        omega
      · rw [blk_unique hP hb hI.nb h2 hn (h2 ▸ hq1) (h2 ▸ hq2), hI.njn]
        rwa [blk_unique hP hb hI.nb h2 hn (h2 ▸ hq1) (h2 ▸ hq2)] at hdl
    | match_ v arms => exact MF.join t v arms d' b h1 hb h2 (sa_lt_se rfl hq1 hq2)
    | _ => simp [armsOf] at h2

end After

section Ret

/-- A `ret`'s check: its block may return. -/
theorem ctlOk_ret_mr {st : LCert.St} {q y lo : ℕ} {vs : List V} (h : D.ctlOk G C st q y (.ret vs) = some lo) :
    xMr (D.ext st.b) = 1 := by
  simp only [LCert.ctlOk, seqN_eq] at h
  obtain ⟨h, -⟩ := okThen_some h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h.1.1.1.1.2

mutual
/-- **A block holding a `ret` may return**: the `ret`'s block may, and each arm that may makes its
statement's block one that may (`IteChk.mr`, `MrUp`), up to the block of the statements `ss` at
`p` of context `c` of the body. -/
theorem mr_of_retL (hP : LocalPass D G f cf C) (hmm : MrUp D cf.body) :
    ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c0 : Ctx},
    AtL c p ss q s c0 → (∃ vs, s = .ret vs) →
    (∀ q' s' c', AtL c p ss q' s' c' → AtL (bodyCtx cf.body) 0 cf.body q' s' c') →
    ∃ b < D.lay.nb, (D.lay.blk b).ctx = c ∧ (D.lay.blk b).sa < (D.lay.blk b).se ∧ xMr (D.ext b) = 1
  | _, _, _, _, _, _, .head .., ⟨vs, rfl⟩, hE => by
    have hat := hE _ _ _ (.head ..)
    obtain ⟨st, lo, hg, hsc, -, -, -, hs, -⟩ := hP.walks _ _ _ hat
    exact ⟨st.b, hg.blk, hg.ctx.trans hsc, sa_lt_se (hg.ctx.trans hsc) (at_in hat).1 (at_in hat).2,
      ctlOk_ret_mr hs.2.1⟩
  | _, _, _, _, _, _, .inside h, hr, hE =>
    mr_of_retS hP hmm h hr (fun _ _ _ h' ↦ hE _ _ _ (.inside h')) (hE _ _ _ (.head ..))
  | _, _, _, _, _, _, .tail h, hr, hE => mr_of_retL hP hmm h hr (fun _ _ _ h' ↦ hE _ _ _ (.tail h'))

theorem mr_of_retS (hP : LocalPass D G f cf C) (hmm : MrUp D cf.body) :
    ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s' : Stmt} {c0 d : Ctx},
    AtS p s q s' c0 → (∃ vs, s' = .ret vs) →
    (∀ q' s'' c', AtS p s q' s'' c' → AtL (bodyCtx cf.body) 0 cf.body q' s'' c') →
    AtL (bodyCtx cf.body) 0 cf.body p s d →
      ∃ b < D.lay.nb, (D.lay.blk b).ctx = d ∧ (D.lay.blk b).sa < (D.lay.blk b).se ∧ xMr (D.ext b) = 1
  | p, .ite v z n, q, _, _, _, .zero h, hr, hE, hat => by
    obtain ⟨bA, hbA, hcA, -, hmA⟩ := mr_of_retL hP hmm h hr (fun _ _ _ h' ↦ hE _ _ _ (.zero h'))
    obtain ⟨st, lo, hg, hsc, -, -, -, hs, -⟩ := hP.walks _ _ _ hat
    have hI := ite_chk hs.2.1
    have hq := atL_range h
    rw [blk_unique hP (q := q) hbA hI.zb hcA (ite_ctx hP hat hI).1 (by simp only; omega) (by simp only; omega)] at hmA
    exact ⟨st.b, hg.blk, hg.ctx.trans hsc, sa_lt_se (hg.ctx.trans hsc) (at_in hat).1 (at_in hat).2,
      (hI.mr (.inl hmA)).1⟩
  | p, .ite v z n, q, _, _, _, .nonzero h, hr, hE, hat => by
    obtain ⟨bA, hbA, hcA, -, hmA⟩ := mr_of_retL hP hmm h hr (fun _ _ _ h' ↦ hE _ _ _ (.nonzero h'))
    obtain ⟨st, lo, hg, hsc, -, -, -, hs, -⟩ := hP.walks _ _ _ hat
    have hI := ite_chk hs.2.1
    have hq := atL_range h
    rw [blk_unique hP (q := q) hbA hI.nb hcA (ite_ctx hP hat hI).2 (by simp only; omega) (by simp only; omega)] at hmA
    exact ⟨st.b, hg.blk, hg.ctx.trans hsc, sa_lt_se (hg.ctx.trans hsc) (at_in hat).1 (at_in hat).2,
      (hI.mr (.inr hmA)).1⟩
  | _, .match_ v arms, _, _, _, _, .arm h, hr, hE, hat => by
    obtain ⟨d', hd', -, -, bA, hbA, hcA, hne, hmA⟩ := mr_of_retA hP hmm h hr (fun _ _ _ h' ↦ hE _ _ _ (.arm h'))
    exact hmm _ v arms _ bA hat hbA (hcA ▸ hd') hne hmA

theorem mr_of_retA (hP : LocalPass D G f cf C) (hmm : MrUp D cf.body) :
    ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c0 : Ctx},
    AtA t a bs q s c0 → (∃ vs, s = .ret vs) →
    (∀ q' s' c', AtA t a bs q' s' c' → AtL (bodyCtx cf.body) 0 cf.body q' s' c') →
    ∃ d ∈ armCtxs t a bs, d.a ≤ q ∧ q < d.e ∧ ∃ b < D.lay.nb, (D.lay.blk b).ctx = d ∧
      (D.lay.blk b).sa < (D.lay.blk b).se ∧ xMr (D.ext b) = 1
  | _, _, _ :: _, _, _, _, .here h, hr, hE =>
    ⟨_, List.mem_cons_self, (atL_range h).1, (atL_range h).2,
      mr_of_retL hP hmm h hr (fun _ _ _ h' ↦ hE _ _ _ (.here h'))⟩
  | _, _, _ :: _, _, _, _, .next h, hr, hE => by
    obtain ⟨d, hd, hb⟩ := mr_of_retA hP hmm h hr (fun _ _ _ h' ↦ hE _ _ _ (.next h'))
    exact ⟨d, List.mem_cons_of_mem _ hd, hb⟩
end

variable (hP : LocalPass D G f cf C)
include hP

/-- **Below a block's atom limit, an offset of the code is before the block's end.** -/
theorem al_ce {i b w r : ℕ} (hb : b < D.lay.nb) (hr : D.lay.InRun r w) (hw : w < (D.spots cf.body).al i b) :
    w < (D.lay.blk b).ce := by
  by_cases h0 : b = 0
  · subst h0
    have := (Layout.run_range hP.lay hr).2
    have := (blk_le_n hP (Layout.run_facts hP.lay hr.1).2.2.1).2
    rw [(Layout.root hP.lay).2.2.2]
    omega
  · have hext : xDl (D.ext b) ≤ (D.lay.blk b).ce := Nat.ble_eq.mp (Layout.allBelow_iff.mp hP.ext b hb)
    simp only [LCert.spots, h0, ↓reduceIte] at hw
    omega

/-- **An `ite` arm holding a `ret` leaves nothing of the block after the anchor**: its arms may
return, so the `ite` ends its block, the arms ending at the block's end, and every offset after
the anchor up to the block's atom limit is in an arm, inside a block whose range does not hold the
block's start. -/
theorem ite_clear (hmm : MrUp D cf.body) {i q : ℕ} {v : V} {z n : List Stmt} {c : Ctx}
    (hat : AtL (bodyCtx cf.body) 0 cf.body q (.ite v z n) c)
    (hret : RetIn (D.spots cf.body) ⟨q + 1 + sizeL z, q, q + 1⟩ ∨
      RetIn (D.spots cf.body) ⟨q + 1 + sizeL z + sizeL n, q, q + 1 + sizeL z⟩) :
    Clear D (D.spots cf.body) i (sBlk (D.recAt q)) (sAnchor (D.recAt q)) := by
  obtain ⟨st, lo, hg, hsc, -, -, -, hs, -⟩ := hP.walks _ _ _ hat
  have hI := ite_chk hs.2.1
  obtain ⟨hz, hn⟩ := ite_ctx hP hat hI
  have hsz : size (.ite v z n) = 1 + sizeL z + sizeL n := by simp only [size]; omega
  -- a `ret` in an arm, the arm's block may return
  have arm : ∀ (b : ℕ) (d : Ctx) (l : List Stmt), b < D.lay.nb → (D.lay.blk b).ctx = d → d.e = d.a + sizeL l →
      (∀ q' s' c', AtL d d.a l q' s' c' → AtL (bodyCtx cf.body) 0 cf.body q' s' c') →
      (∀ q0 s0 c0, AtL (bodyCtx cf.body) 0 cf.body q0 s0 c0 → d.a ≤ q0 → q0 < d.e → AtL d d.a l q0 s0 c0) →
      RetIn (D.spots cf.body) d → xMr (D.ext b) = 1 := by
    intro b d l hb hcb hde hE hloc ⟨q0, vs, c0, h1, h2, h0⟩
    obtain ⟨bA, hbA, hcA, -, hmA⟩ := mr_of_retL hP hmm (hloc _ _ _ h0 h1 h2) ⟨vs, rfl⟩ hE
    rwa [blk_unique hP hbA hb hcA hcb h1 h2] at hmA
  have loc : ∀ q0 s0 c0, AtL (bodyCtx cf.body) 0 cf.body q0 s0 c0 → q < q0 → q0 < q + size (.ite v z n) →
      AtS q (.ite v z n) q0 s0 c0 := by
    intro q0 s0 c0 h0 h1 h2
    obtain ⟨s1, c1, hS⟩ := atS_exists q (.ite v z n) q0 h1 h2
    obtain ⟨rfl, rfl⟩ := atL_unique (atL_lift hat hS) h0
    exact hS
  have hmr : xMr (D.ext (D.armZ q)) = 1 ∨ xMr (D.ext (D.armN q)) = 1 := by
    rcases hret with h | h
    · refine .inl (arm _ _ z hI.zb hz rfl (fun _ _ _ h' ↦ atL_lift hat (.zero h')) ?_ h)
      intro q0 s0 c0 h0 h1 h2
      cases loc q0 s0 c0 h0 (by dsimp only at h1; omega) (by dsimp only at h2; omega) with
      | zero h' => exact h'
      | nonzero h' => have := atL_range h'; simp only at h2; omega
    · refine .inr (arm _ _ n hI.nb hn rfl (fun _ _ _ h' ↦ atL_lift hat (.nonzero h')) ?_ h)
      intro q0 s0 c0 h0 h1 h2
      cases loc q0 s0 c0 h0 (by dsimp only at h1; omega) (by dsimp only at h2; omega) with
      | zero h' => have := atL_range h'; simp only at h1; omega
      | nonzero h' => exact h'
  obtain ⟨-, hNce, -⟩ := hI.mr hmr
  -- the block's start is at or before the anchor, on its path
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hI.anchor
  have hxn := anchorJump_lt hj
  obtain ⟨-, rx, hrx, hrb⟩ := anchorJump_spec hP.lanes (by rw [← hP.lanes.1]; exact hxn) hj
  have hcsx := (Layout.run_range hP.lay hrx).1
  rw [hrb] at hcsx
  rw [← hs.1]
  intro w r hr hxw hwal hin
  have hal := al_ce hP hg.blk hr hwal
  have hZ := hI.zcs
  have hN := hI.ncs
  have hce := hg.ce
  unfold LCert.anchorAt at hZ hcsx
  have hin' := hin
  by_cases hwz : w < (D.lay.blk (D.armZ q)).ce
  · have := Layout.run_sub hP.lay hr ⟨by omega, hwz⟩ hI.zb
    exact absurd hin.1 (by omega)
  · have := Layout.run_sub hP.lay hr ⟨by omega, by omega⟩ hI.nb
    have := (blk_le_n hP hI.zb).1
    exact absurd hin.1 (by omega)

end Ret

end

end LeanVM.Guest.Local
