/-
  Guest.BytecodeLevel.CompletenessCerts.WalkedBody

  A body the completeness skeleton accepts is walked (`Walked`): from `skelOk` and the atom rows'
  checks.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.WalkedOf
public import Guest.BytecodeLevel.CompletenessCerts.SoundRow

/-!
# A walked body

`skelOk` folds the skeleton over the body's positions and closes the arms left at its end; by
`normL` that is a walk over the statement tree (`SkL`) from the entry state to an accepted end
(`SkelWalk`), also when a large body is checked in pieces (`skelPart`, each piece's end the next's
start: `walkFrom_piece`, `walkFrom_last`). The walk shows `Walked`'s facts (`WalkedOf.lean`) up to
its extents: past the body's positions no atom row, past its control cursor no control record,
past its blocks no chained read (`extentOk`). `rowsOk` checks each atom's row (`rowsOk_spec`), and
`rowsTo` a large body's by runs of top-level statements (`rowsFrom_step`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Packed

@[expose] public section

variable {X : SX}

/-! ## Positions -/

mutual
/-- A statement of a block of context `c` lies within its context, and a branch with its arms. -/
theorem atL_within : ∀ {c : Local.Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c' : Local.Ctx},
    Local.AtL c p ss q s c' → p + Local.sizeL ss ≤ c.e → c.a ≤ p → c'.a ≤ q ∧ q + Local.size s ≤ c'.e
  | _, _, s0 :: ss, _, _, _, .head .., he, ha => by simp only [Local.sizeL] at he; omega
  | _, p, s0 :: ss, _, _, _, .inside h, he, ha => atS_within h
  | _, p, s0 :: ss, _, _, _, .tail h, he, ha => by
      have := atL_within h (by simp only [Local.sizeL] at he; omega) (by have := Local.size_pos s0; omega)
      exact this

theorem atS_within : ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s' : Stmt} {c' : Local.Ctx},
    Local.AtS p s q s' c' → c'.a ≤ q ∧ q + Local.size s' ≤ c'.e
  | p, .ite _ z m, _, _, _, .zero h => atL_within h (by simp) le_rfl
  | p, .ite _ z m, _, _, _, .nonzero h => atL_within h (by simp) le_rfl
  | p, .match_ _ arms, _, _, _, .arm h => atA_within h

theorem atA_within : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c : Local.Ctx},
    Local.AtA t a bs q s c → c.a ≤ q ∧ q + Local.size s ≤ c.e
  | _, a, b :: bs, _, _, _, .here h => atL_within h (by simp) le_rfl
  | _, a, b :: bs, _, _, _, .next h => atA_within h
end

mutual
/-- Every position of a block holds a statement. -/
theorem atL_exists : ∀ (ss : List Stmt) (c : Local.Ctx) (p q : ℕ), p ≤ q → q < p + Local.sizeL ss →
    ∃ s c', Local.AtL c p ss q s c'
  | [], _, p, q, h1, h2 => by simp [Local.sizeL] at h2; omega
  | s :: ss, c, p, q, h1, h2 => by
    by_cases hq : q = p
    · exact ⟨s, c, hq ▸ .head c p s ss⟩
    · by_cases hs : q < p + Local.size s
      · obtain ⟨s', c', h⟩ := atS_exists s p q (by omega) hs
        exact ⟨s', c', .inside h⟩
      · obtain ⟨s', c', h⟩ := atL_exists ss c (p + Local.size s) q (by omega) (by simp only [Local.sizeL] at h2; omega)
        exact ⟨s', c', .tail h⟩

theorem atS_exists : ∀ (s : Stmt) (p q : ℕ), p < q → q < p + Local.size s → ∃ s' c', Local.AtS p s q s' c'
  | .ite x z m, p, q, h1, h2 => by
    simp only [Local.size] at h2
    by_cases hz : q < p + 1 + Local.sizeL z
    · obtain ⟨s', c', h⟩ := atL_exists z ⟨p + 1 + Local.sizeL z, p, p + 1⟩ (p + 1) q (by omega) hz
      exact ⟨s', c', .zero h⟩
    · obtain ⟨s', c', h⟩ := atL_exists m ⟨p + 1 + Local.sizeL z + Local.sizeL m, p, p + 1 + Local.sizeL z⟩
        (p + 1 + Local.sizeL z) q (by omega) (by omega)
      exact ⟨s', c', .nonzero h⟩
  | .match_ x arms, p, q, h1, h2 => by
    simp only [Local.size] at h2
    obtain ⟨s', c', h⟩ := atA_exists arms p (p + 1) q (by omega) (by omega)
    exact ⟨s', c', .arm h⟩
  | .atom _, p, q, h1, h2 => by simp [Local.size] at h2; omega
  | .call .., p, q, h1, h2 => by simp [Local.size] at h2; omega
  | .callIf .., p, q, h1, h2 => by simp [Local.size] at h2; omega
  | .dispatch .., p, q, h1, h2 => by simp [Local.size] at h2; omega
  | .ret _, p, q, h1, h2 => by simp [Local.size] at h2; omega

theorem atA_exists : ∀ (bs : List (List Stmt)) (t a q : ℕ), a ≤ q → q < a + Local.sizeA bs →
    ∃ s c, Local.AtA t a bs q s c
  | [], t, a, q, h1, h2 => by simp [Local.sizeA] at h2; omega
  | b :: bs, t, a, q, h1, h2 => by
    by_cases hb : q < a + Local.sizeL b
    · obtain ⟨s, c, h⟩ := atL_exists b ⟨a + Local.sizeL b, t, a⟩ a q h1 hb
      exact ⟨s, c, .here h⟩
    · obtain ⟨s, c, h⟩ := atA_exists bs t (a + Local.sizeL b) q (by omega) (by simp only [Local.sizeA] at h2; omega)
      exact ⟨s, c, .next h⟩
end

/-- A statement of a block past its first `a` statements' positions is one of the rest's. -/
theorem atL_drop {c : Local.Ctx} : ∀ {p : ℕ} {ss : List Stmt} (a : ℕ) {q : ℕ} {s : Stmt} {c' : Local.Ctx},
    Local.AtL c p ss q s c' → p + Local.sizeL (ss.take a) ≤ q →
      Local.AtL c (p + Local.sizeL (ss.take a)) (ss.drop a) q s c'
  | _, _, 0, _, _, _, h, _ => h
  | _, [], _ + 1, _, _, _, h, _ => nomatch h
  | p, s0 :: ss, a + 1, q, s, c', h, hq => by
    have e : p + Local.sizeL ((s0 :: ss).take (a + 1)) = p + Local.size s0 + Local.sizeL (ss.take a) := by
      simp only [List.take_succ_cons, Local.sizeL]; omega
    rw [e] at hq ⊢
    cases h with
    | head => have := Local.size_pos s0; omega
    | inside h => have := Local.atS_range h; omega
    | tail h => exact atL_drop a h hq

/-- A statement of a block before its first `m` statements' end is one of theirs. -/
theorem atL_take {c : Local.Ctx} : ∀ {p : ℕ} {ss : List Stmt} (m : ℕ) {q : ℕ} {s : Stmt} {c' : Local.Ctx},
    Local.AtL c p ss q s c' → q < p + Local.sizeL (ss.take m) → Local.AtL c p (ss.take m) q s c'
  | _, _, 0, _, _, _, h, hq => by have := (Local.atL_range h).1; simp [Local.sizeL] at hq; omega
  | _, [], _ + 1, _, _, _, h, _ => nomatch h
  | p, s0 :: ss, m + 1, q, s, c', h, hq => by
    simp only [List.take_succ_cons, Local.sizeL] at hq ⊢
    cases h with
    | head => exact .head ..
    | inside h => exact .inside h
    | tail h => exact .tail (atL_take m h (by omega))

theorem sizeL_append : ∀ (l1 l2 : List Stmt), Local.sizeL (l1 ++ l2) = Local.sizeL l1 + Local.sizeL l2
  | [], l2 => by simp [Local.sizeL]
  | s :: l1, l2 => by simp only [List.cons_append, Local.sizeL, sizeL_append l1 l2]; omega

theorem sizeA_take_getD : ∀ (bs : List (List Stmt)) (k : ℕ), k < bs.length →
    Local.sizeA (bs.take k) + Local.sizeL (bs.getD k []) ≤ Local.sizeA bs
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | b :: bs, 0, _ => by simp [Local.sizeA]
  | b :: bs, k + 1, h => by
    have := sizeA_take_getD bs k (by simpa using h)
    simp only [List.take_succ_cons, Local.sizeA, List.getD_cons_succ]; omega

/-- A branch's arm lies within the branch. -/
theorem armEnd_le {s : Stmt} {q k : ℕ} (hk : k < (armsOf s).length) :
    q + 1 ≤ armAt q (armsOf s) k ∧ armAt q (armsOf s) k + Local.sizeL ((armsOf s).getD k []) ≤ q + Local.size s := by
  unfold armAt
  cases s with
  | ite x z m =>
    simp only [armsOf, List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [armsOf, Local.sizeA, Local.size] <;> omega
  | match_ x arms =>
    have := sizeA_take_getD arms k hk
    simp only [armsOf, Local.size]; omega
  | _ => simp [armsOf] at hk

/-! ## The walk's frame: its block and its arms' ends -/

mutual
theorem skS_frame : ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {s : Stmt}, SkS X c p st s st' →
    st'.B = st.B ∧ ∃ m, st'.es = st.es.drop m
  | _, _, _, _, _, .atom h => ⟨(atomStep_eff h).1, 0, by rw [(atomStep_shape h).2]; rfl⟩
  | _, _, _, _, _, .ctl hs h => ⟨(leafCtl_eff hs h).1, 0, by rw [(leafCtl_shape hs h).2]; rfl⟩
  | _, _, st, _, _, .ite h ha => by
    obtain ⟨-, -, -, -, P, hP, hO⟩ := branch_eff h (by simp [LeafCtl]) (fun _ h ↦ Stmt.noConfusion h)
    obtain ⟨e, es, hes, -, -, -, -, hA⟩ := ite_shape h
    have hl := hO.left
    obtain ⟨h1, m, h2⟩ := skA_frame ha st.B st.stk (fun h ↦ nomatch h) fun b bs hb ↦
      ⟨P, hP, hO.par, by simp only [armsOf, List.length_cons, List.length_nil] at hl; cases hb; simp; omega⟩
    exact ⟨h1, m + 1, by rw [h2, hA, hes]; rfl⟩
  | _, _, st, _, _, .match_ (arms := arms) h ha => by
    obtain ⟨-, -, -, -, P, hP, hO⟩ := branch_eff h (by simp [LeafCtl]) (fun _ h ↦ Stmt.noConfusion h)
    obtain ⟨hlen, e, es, hes, -, -, -, -, hA⟩ := match_shape h
    have hl := hO.left
    obtain ⟨h1, m, h2⟩ := skA_frame ha st.B st.stk
      (fun h ↦ absurd h (List.ne_nil_of_length_pos hlen)) fun b bs hb ↦
        ⟨P, hP, hO.par, by subst hb; simp only [armsOf, List.length_cons] at hl; omega⟩
    exact ⟨h1, m + 1, by rw [h2, hA, hes]; rfl⟩

theorem skL_frame : ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {ss : List Stmt}, SkL X c p st ss st' →
    st'.B = st.B ∧ ∃ m, st'.es = st.es.drop m
  | _, _, _, _, _, .nil => ⟨rfl, 0, rfl⟩
  | _, _, _, _, _, .cons h1 h2 => by
    obtain ⟨b1, m1, e1⟩ := skS_frame h1
    obtain ⟨b2, m2, e2⟩ := skL_frame h2
    exact ⟨b2.trans b1, m1 + m2, by rw [e2, e1, List.drop_drop]⟩

theorem skA_frame : ∀ {t a : ℕ} {st st' : SkSt} {bs : List (List Stmt)}, SkA X t a st bs st' →
    ∀ (B0 : ℕ) (ps : List Pend), (bs = [] → st.B = B0) →
    (∀ b bs', bs = b :: bs' → ∃ P, st.stk = P :: ps ∧ P.par = B0 ∧ P.left = bs'.length) →
    st'.B = B0 ∧ ∃ m, st'.es = st.es.drop m
  | _, _, _, _, _, .nil => fun _ _ h0 _ ↦ ⟨h0 rfl, 0, rfl⟩
  | _, _, st, _, _, .cons (bs := bs) hL hZ _ hN hrest => fun B0 ps _ h1 ↦ by
    obtain ⟨P, hP, hpar, hl⟩ := h1 _ _ rfl
    obtain ⟨-, m1, e1⟩ := skL_frame hL
    rw [stkL hL, hP] at hZ
    obtain ⟨hPP, hps⟩ := List.cons.inj hZ
    subst hPP hps
    obtain ⟨-, -, hcl⟩ := closeArm_eff hN
    rcases closeArm_shape hN with ⟨hl0, -, he⟩ | ⟨hl0, e', es', hZe, -, -, -, -, he⟩
    · obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      cases hrest
      rcases hcl with ⟨-, hB, -, -⟩ | ⟨hl0', -⟩
      · exact ⟨by rw [hB, hpar], m1, by rw [he, e1]⟩
      · exact absurd hl0 hl0'
    · rcases hcl with ⟨hl0', -⟩ | ⟨-, -, -, P', hs', hpar', -, -, -, hl', -⟩
      · exact absurd hl0' hl0
      obtain ⟨hB, m2, e2⟩ := skA_frame hrest B0 ps (fun h ↦ by subst h; simp at hl; omega)
        fun b bs' hb ↦ ⟨P', hs', by rw [hpar', hpar], by subst hb; simp at hl; omega⟩
      have hes' : es' = st.es.drop (m1 + 1) := by rw [← List.tail_drop, ← e1, hZe]; rfl
      exact ⟨hB, m1 + 1 + m2, by rw [e2, he, hes', List.drop_drop]⟩
end

theorem skL_append {c : Local.Ctx} : ∀ {p : ℕ} {st st1 st2 : SkSt} {ss1 ss2 : List Stmt}, SkL X c p st ss1 st1 →
    SkL X c (p + Local.sizeL ss1) st1 ss2 st2 → SkL X c p st (ss1 ++ ss2) st2
  | _, _, _, _, [], _, .nil, h2 => by simpa [Local.sizeL] using h2
  | _, _, _, _, _ :: _, _, .cons h1 h1', h2 => .cons h1 (skL_append h1' (by rwa [Local.sizeL, ← Nat.add_assoc] at h2))

/-! ## The body's walk -/

/-- The skeleton's entry state, the arms' ends `ends`. -/
def skEntry (ends : List ℕ) : SkSt := ⟨0, 0, 0, false, false, [], 0, 1, ends, 0, 0, 0⟩

/-- A walk's accepted end, for a body of `n` positions: after the return, every arm closed and
every segment read, the tables' extents the walk's. -/
def SkEnd (X : SX) (n : ℕ) (st : SkSt) : Prop :=
  st.dead = true ∧ st.stk = [] ∧ st.es = [] ∧ st.si + 1 = X.D.T.nseg ∧ extentOk X.D n st.ci st.nb = true

/-- **The walk of the body's statements from the `a`-th**, at their position `p`, from `st` to an
accepted end. -/
def WalkFrom (X : SX) (body : List Stmt) (a p : ℕ) (st : SkSt) : Prop :=
  p = Local.sizeL (body.take a) ∧
    ∃ st', SkL X (bodyCtx (Local.sizeL body)) p st (body.drop a) st' ∧ SkEnd X (Local.sizeL body) st'

/-- **What the skeleton's check of a body gives**: its pins, the body's block, its walk from the
entry state. -/
structure SkelWalk (X : SX) (body : List Stmt) : Prop where
  pin : pinOk X = true
  blk : bodyOk X (Local.sizeL body) = true
  walk : ∃ ends, WalkFrom X body 0 0 (skEntry ends)

/-- The fold of `skelPart`/`skelOk` from `A`, its end closed to `f`: a walk to `f`, its ends those left. -/
theorem fold_walk {n p : ℕ} {ss : List Stmt} {A f : SkSt} {r : Local.FoldR SkSt}
    (hr : Local.foldL (skFold X n) ss ⟨n, 0, 0⟩ p A A.es = some r) (hf : closeTo X r.1 n r.2.1 = some f)
    (hA : A.stk = []) (hp : p + Local.sizeL ss ≤ n) :
    SkL X (bodyCtx n) p A ss f ∧ f.stk = [] ∧ f.es = r.2.2 := by
  obtain ⟨-, R0, -, hR0f, hL, hstk, hes⟩ := normL ss hr hf (.refl _) rfl (fun t ht ↦ by rw [hA] at ht; cases ht)
    (by simpa using hp)
  rw [hA] at hstk
  cases hR0f with
  | refl => exact ⟨hL, hstk, hes⟩
  | step hs => rw [hstk] at hs; cases hs

theorem skelWalk_of_skelOk {body : List Stmt} {ends : List ℕ} (h : skelOk X body ends = true) : SkelWalk X body := by
  unfold skelOk at h
  simp only [natSeq_eq, Local.sizeLR_eq, Bool.and_eq_true] at h
  obtain ⟨hpin, hbo, h⟩ := h
  refine ⟨hpin, hbo, ends, rfl, ?_⟩
  generalize hr : Local.foldL (skFold X (Local.sizeL body)) body _ 0 _ ends = r at h
  cases r with
  | none => exact absurd h Bool.false_ne_true
  | some r =>
    dsimp only at h
    have h1 : r.1 = Local.sizeL body := by rw [(Local.foldL_spec body hr).1, Nat.zero_add]
    generalize hf : closeTo X (Local.sizeL body) (Local.sizeL body) r.2.1 = f at h
    cases f with
    | none => exact absurd h Bool.false_ne_true
    | some f =>
      dsimp only at h
      simp only [Bool.and_eq_true, Nat.beq_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨⟨hd, hs⟩, hr2⟩, he⟩, hsi⟩, hx⟩ := h
      obtain ⟨hL, -, hes⟩ := fold_walk (A := skEntry ends) hr (by rw [h1]; exact hf) rfl (by omega)
      exact ⟨f, hL, hd, hs, he, hsi, hx⟩

/-- **A piece of the skeleton's check**: its statements walked from its start state to a state its
`out` accepts, every arm closed, its ends a suffix of the piece's. -/
theorem skelPart_walk {n : ℕ} {ss : List Stmt} {p si c ci : ℕ} {ch : Bool} {nb : ℕ} {es : List ℕ} {uq nm cn : ℕ}
    {out : ℕ → SkSt → List ℕ → Bool} (h : skelPart X n ss p si c ci ch nb es uq nm cn out = true)
    (hp : p + Local.sizeL ss ≤ n) :
    pinOk X = true ∧ bodyOk X n = true ∧ ∃ st', SkL X (bodyCtx n) p ⟨si, c, ci, ch, false, [], 0, nb, es, uq, nm, cn⟩ ss st' ∧
      st'.stk = [] ∧ (∃ m, st'.es = es.drop m) ∧ out (p + Local.sizeL ss) st' st'.es = true := by
  unfold skelPart at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hpin, hbo⟩, h⟩ := h
  refine ⟨hpin, hbo, ?_⟩
  generalize hr : Local.foldL (skFold X n) ss _ p _ es = r at h
  cases r with
  | none => exact absurd h Bool.false_ne_true
  | some r =>
    dsimp only at h
    generalize hf : closeTo X r.1 n r.2.1 = f at h
    cases f with
    | none => exact absurd h Bool.false_ne_true
    | some f =>
      dsimp only at h
      obtain ⟨hL, hs, hes⟩ := fold_walk hr hf rfl hp
      obtain ⟨-, m, hm⟩ := skL_frame hL
      rw [(Local.foldL_spec ss hr).1] at h
      exact ⟨f, hL, hs, ⟨m, hm⟩, by rw [hes]; exact h⟩

theorem sizeL_take_add (body : List Stmt) (a m : ℕ) :
    Local.sizeL (body.take (a + m)) = Local.sizeL (body.take a) + Local.sizeL ((body.drop a).take m) := by
  rw [List.take_add, sizeL_append]

theorem sizeL_take_le (body : List Stmt) (a : ℕ) : Local.sizeL (body.take a) ≤ Local.sizeL body := by
  conv_rhs => rw [← List.take_append_drop a body]
  rw [sizeL_append]; omega

theorem drop_eq_drop {E : List ℕ} {i j : ℕ} (h : E.length - i = E.length - j) : E.drop i = E.drop j := by
  rcases Nat.lt_or_ge i E.length with hi | hi
  · obtain rfl : i = j := by omega
    rfl
  · rw [List.drop_eq_nil_of_le hi, List.drop_eq_nil_of_le (by omega)]

/-- **The last piece**: from its start, the rest of the body walked to an accepted end. -/
theorem walkFrom_last {body : List Stmt} {n a p si c ci : ℕ} {ch : Bool} {nb : ℕ} {es : List ℕ} {uq nm cn : ℕ}
    (h : skelPart X n (body.drop a) p si c ci ch nb es uq nm cn (lastEnd X.D n) = true)
    (hn : Local.sizeL body = n) (hp : Local.sizeL (body.take a) = p) :
    WalkFrom X body a p ⟨si, c, ci, ch, false, [], 0, nb, es, uq, nm, cn⟩ := by
  subst hn hp
  have hs : Local.sizeL (body.take a) + Local.sizeL (body.drop a) = Local.sizeL body := by
    rw [← sizeL_append, List.take_append_drop]
  obtain ⟨-, -, st', hL, -, -, hout⟩ := skelPart_walk h hs.le
  simp only [lastEnd, Bool.and_eq_true, Nat.beq_eq, List.isEmpty_iff] at hout
  obtain ⟨⟨⟨⟨⟨hd, hs'⟩, he⟩, -⟩, hsi⟩, hx⟩ := hout
  exact ⟨rfl, st', hL, hd, hs', he, hsi, hx⟩

/-- **A piece before another**: from its start, the piece's statements walked to the next piece's
start (`partEnd`, its ends `E.drop k'` of length `ne`), then the next's walk. -/
theorem walkFrom_piece {body : List Stmt} {n a m p si c ci : ℕ} {ch : Bool} {nb : ℕ} {E : List ℕ} {k uq nm cn : ℕ}
    {p' si' c' ci' : ℕ} {ch' : Bool} {nb' ne k' uq' nm' cn' : ℕ}
    (h : skelPart X n ((body.drop a).take m) p si c ci ch nb (E.drop k) uq nm cn
      (partEnd p' si' c' ci' ch' nb' ne uq' nm' cn') = true)
    (hn : Local.sizeL body = n) (hp : Local.sizeL (body.take a) = p) (hne : E.length - k' = ne)
    (hw : WalkFrom X body (a + m) p' ⟨si', c', ci', ch', false, [], 0, nb', E.drop k', uq', nm', cn'⟩) :
    WalkFrom X body a p ⟨si, c, ci, ch, false, [], 0, nb, E.drop k, uq, nm, cn⟩ := by
  subst hn hp
  obtain ⟨hp', st'', hL', hend⟩ := hw
  have hpp : p' = Local.sizeL (body.take a) + Local.sizeL ((body.drop a).take m) := by rw [hp', sizeL_take_add]
  obtain ⟨-, -, st', hL, hs, ⟨m0, hm0⟩, hout⟩ := skelPart_walk h (by rw [← hpp, hp']; exact sizeL_take_le _ _)
  simp only [partEnd, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, List.isEmpty_iff, beq_iff_eq] at hout
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hd⟩, -⟩, hsi⟩, hc⟩, hci⟩, hch⟩, hnb⟩, hl1⟩, -⟩, huq⟩, hnm⟩, hcn⟩ := hout
  have hB : st'.B = 0 := (skL_frame hL).1
  have hes : st'.es = E.drop k' := by
    rw [hm0, List.drop_drop]; rw [hm0, List.drop_drop, List.length_drop] at hl1
    exact drop_eq_drop (by omega)
  have hst : st' = ⟨si', c', ci', ch', false, [], 0, nb', E.drop k', uq', nm', cn'⟩ := by
    rw [skSt_eta st', hsi, hc, hci, hch, hd, hs, hB, hnb, hes, huq, hnm, hcn]
  rw [hst] at hL
  refine ⟨rfl, st'', ?_, hend⟩
  have e : (body.drop a).take m ++ body.drop (a + m) = body.drop a := by
    rw [show body.drop (a + m) = (body.drop a).drop m by simp [List.drop_drop]]
    exact List.take_append_drop _ _
  rw [← e]
  exact skL_append hL (by rw [← hpp]; exact hL')

/-- **Where the next piece starts**: a piece's check pins the position its statements end at. -/
theorem at_next {body : List Stmt} {n a m p si c ci : ℕ} {ch : Bool} {nb : ℕ} {es : List ℕ} {uq nm cn : ℕ}
    {p' si' c' ci' : ℕ} {ch' : Bool} {nb' ne uq' nm' cn' a' : ℕ}
    (h : skelPart X n ((body.drop a).take m) p si c ci ch nb es uq nm cn
      (partEnd p' si' c' ci' ch' nb' ne uq' nm' cn') = true) (ha : a + m = a')
    (hn : Local.sizeL body = n) (hp : Local.sizeL (body.take a) = p) : Local.sizeL (body.take a') = p' := by
  subst hn hp ha
  obtain ⟨-, -, st, -, -, -, hout⟩ := skelPart_walk h (by rw [← sizeL_take_add]; exact sizeL_take_le _ _)
  simp only [partEnd, Bool.and_eq_true] at hout
  rw [sizeL_take_add]
  exact Nat.eq_of_beq_eq_true hout.1.1.1.1.1.1.1.1.1.1.1.1

/-- **A body walked in pieces**: the first piece's pins and the walk from the entry. -/
theorem skelWalk_of_pieces {body ss : List Stmt} {n si c ci : ℕ} {ch : Bool} {nb : ℕ} {es E : List ℕ} {uq nm cn : ℕ}
    {out : ℕ → SkSt → List ℕ → Bool} (h : skelPart X n ss 0 si c ci ch nb es uq nm cn out = true)
    (hn : Local.sizeL body = n) (hw : WalkFrom X body 0 0 (skEntry E)) : SkelWalk X body := by
  unfold skelPart at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, hn ▸ h.1.2, E, hw⟩

/-! ## What the walk shows -/

theorem atomRow_lt {D : CD} {n ci nb : ℕ} (h : extentOk D n ci nb = true) {q : ℕ} (hq : atomRow D q ≠ 0) : q < n := by
  simp only [extentOk, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩ := h
  by_contra hn
  apply hq
  have e : atomRow D q = bits (blk Local.atomW Local.atomB D.T.atoms (q / Local.atomB))
      (Local.atomW * (q % Local.atomB)) Local.atomW := by
    simp only [atomRow, gvB, natSeq_eq]; rfl
  rw [e, bits_eq]
  have hB : Local.atomB = 32 := rfl
  rcases Nat.lt_or_ge (n / Local.atomB) (q / Local.atomB) with hlt | hge
  · have hz : blk Local.atomW Local.atomB D.T.atoms (q / Local.atomB) = 0 :=
      ptBelow_sound h1 (show Nat.add (Nat.div n Local.atomB) 1 ≤ q / Local.atomB by
        show n / Local.atomB + 1 ≤ q / Local.atomB; omega)
    rw [hz]; simp
  · have e1 := Nat.div_add_mod q Local.atomB
    have e2 := Nat.div_add_mod n Local.atomB
    have hd : q / Local.atomB = n / Local.atomB := by rw [hB] at *; omega
    have hm : Local.atomW * (n % Local.atomB) ≤ Local.atomW * (q % Local.atomB) := by
      apply Nat.mul_le_mul_left; rw [hB] at *; omega
    have h2' : blk Local.atomW Local.atomB D.T.atoms (n / Local.atomB) / 2 ^ (Local.atomW * (n % Local.atomB)) = 0 := by
      rw [← Nat.shiftRight_eq_div_pow]; exact h2
    rw [hd, Nat.eq_zero_of_le_zero ((Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) hm) (by positivity)).trans
      h2'.le)]
    simp

/-- **The atom rows of positions `[a, b)` pass.** -/
theorem rowsOk_spec {n : ℕ} {ss : List Stmt} {p : ℕ} {es : List ℕ} {a b : ℕ} (h : rowsOk X n ss p es a b = true)
    {q : ℕ} {t : Core.Atom} {c : Local.Ctx} (hq : Local.AtL ⟨n, 0, 0⟩ p ss q (.atom t) c) (ha : a ≤ q) (hb : q < b) :
    atomRowOk X (atomRow X.D q) t = true := by
  unfold rowsOk at h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨-, f, -, -, hf⟩ := Local.foldL_spec ss hr
  have := hf q (.atom t) c hq
  simp only [rowStep, Nat.ble_eq_true_of_le ha, Nat.blt_eq.mpr hb, Bool.and_self, Bool.cond_true,
    atomRowOkF_eq] at this
  revert this
  cases atomRowOk X (atomRow X.D q) t <;> simp

/-- The atom rows of the body's positions `[lo, hi)` pass. -/
def RowsOn (X : SX) (body : List Stmt) (lo hi : ℕ) : Prop :=
  ∀ q t c, Local.AtL (bodyCtx (Local.sizeL body)) 0 body q (.atom t) c → lo ≤ q → q < hi →
    atomRowOk X (atomRow X.D q) t = true

theorem RowsOn.trans {body : List Stmt} {lo mid hi : ℕ} (h1 : RowsOn X body lo mid) (h2 : RowsOn X body mid hi) :
    RowsOn X body lo hi := fun q t c hq hl hh ↦
  if hm : q < mid then h1 q t c hq hl hm else h2 q t c hq (by omega) hh

/-- **A body's rows**, checked whole. -/
theorem rowsOn_all {body : List Stmt} {es : List ℕ}
    (h : rowsOk X (Local.sizeL body) body 0 es 0 (Local.sizeL body) = true) : RowsOn X body 0 (Local.sizeL body) :=
  fun _ _ _ hq hl hh ↦ rowsOk_spec h hq hl hh

/-- A body's rows, checked whole on its size by the recursors. -/
theorem rowsOn_allR {body : List Stmt} {es : List ℕ}
    (h : rowsOk X (Local.sizeLR body) body 0 es 0 (Local.sizeLR body) = true) : RowsOn X body 0 (Local.sizeL body) := by
  rw [Local.sizeLR_eq] at h; exact rowsOn_all h

/-- **A range of a piece's rows**, the piece's statements `m` from the `a`-th. -/
theorem rowsOn_piece {body : List Stmt} {n a m p p' : ℕ} {es : List ℕ} {lo hi : ℕ}
    (h : rowsOk X n ((body.drop a).take m) p es lo hi = true) (hn : Local.sizeL body = n)
    (hp : Local.sizeL (body.take a) = p) (hp' : Local.sizeL (body.take (a + m)) = p') (hlo : p ≤ lo) (hhi : hi ≤ p') :
    RowsOn X body lo hi := by
  intro q t c hq hl hh
  subst hn hp hp'
  rw [sizeL_take_add] at hhi
  have hd := atL_drop a hq (by omega)
  rw [Nat.zero_add] at hd
  exact rowsOk_spec h (atL_take m hd (by omega)) hl hh

/-- The atom rows of the body's positions from `p` to `N`, once its first `a` top-level statements are known to
end at `p`. -/
def RowsFrom (X : SX) (body : List Stmt) (N a p : ℕ) : Prop :=
  Local.sizeL (body.take a) = p → RowsOn X body p N

/-- **A run of top-level statements' rows**: the `m` from the `a`-th, from position `p`, end at `p'` and their
rows pass. -/
theorem rowsFrom_step {body : List Stmt} {n N a m a' p p' : ℕ} {es : List ℕ}
    (h : rowsTo X n ((body.drop a).take m) p es p' = true) (ha : a + m = a') (hn : Local.sizeL body = n)
    (hr : RowsFrom X body N a' p') : RowsFrom X body N a p := by
  intro hp
  unfold rowsTo at h
  cases hf : Local.foldL (rowStep X p p') ((body.drop a).take m) ⟨n, 0, 0⟩ p () es with
  | none => rw [hf] at h; cases h
  | some r =>
    rw [hf] at h
    have h1 : r.1 = p' := Nat.eq_of_beq_eq_true h
    have hs := (Local.foldL_spec _ hf).1
    have hp' : Local.sizeL (body.take (a + m)) = p' := by rw [sizeL_take_add, hp]; omega
    have hrows : rowsOk X n ((body.drop a).take m) p es p p' = true := by
      unfold rowsOk; rw [hf]; rfl
    subst ha
    exact (rowsOn_piece hrows hn hp hp' le_rfl le_rfl).trans (hr hp')

/-- The rows from the body's end. -/
theorem rowsFrom_end {body : List Stmt} {N a : ℕ} : RowsFrom X body N a N :=
  fun _ _ _ _ _ hl hh ↦ absurd hh (Nat.not_lt.mpr hl)

theorem chain0 (h : pinOk X = true) : gv wChain X.D.chain 0 = 0 := by
  simp only [pinOk, Bool.and_eq_true] at h
  have := h.1.1.2
  simpa [chainRowOk] using this

/-- **A body the skeleton walks is walked**, its atom rows passing. -/
theorem walked_of {body : List Stmt} (hS : SkelWalk X body)
    (hr : ∀ q a c, Local.AtL (bodyCtx (Local.sizeL body)) 0 body q (.atom a) c → atomRowOk X (atomRow X.D q) a = true) :
    Walked X body := by
  obtain ⟨hpin, hbo, ends, -, st', hL, -, -, -, -, hext⟩ := hS
  simp only [bodyOk, Bool.and_eq_true, Nat.beq_eq] at hbo
  obtain ⟨-, hctx0, -, -⟩ := blkOk_spec hbo.2
  have hN0 : NmOk X body (skEntry ends) := fun s hs ↦ by
    have : bitK 0 s = false := by
      show Nat.beq (Nat.land (0 >>> s) 1) 1 = false
      rw [Nat.zero_shiftRight]; rfl
    exact absurd hs (by rw [show (skEntry ends).nm = 0 from rfl, this]; exact Bool.false_ne_true)
  obtain ⟨-, -, hW⟩ := walkL body hL (by simp [skEntry]) (by show (X.D.L.blk 0).ctx = _; rw [hctx0]; rfl) hN0 fun q s c h ↦ h
  have hext' := hext
  simp only [extentOk, Bool.and_eq_true, Nat.beq_eq] at hext'
  obtain ⟨⟨⟨⟨-, hx3⟩, hx4⟩, -⟩, hx6⟩ := hext'
  have hnb1 : 1 ≤ st'.nb := hW.nb
  have hblk : ∀ b, 0 < b → b < X.D.L.nb → ArmOf X body (Local.AtL (bodyCtx (Local.sizeL body)) 0 body) b :=
    fun b h0 hb ↦ hW.blk b h0 (by rw [← hx6]; exact hb)
  refine ⟨⟨hctx0, by omega⟩, fun b h0 hb ↦ ?_, fun b h0 hb ↦ ?_, fun q s c hq ↦ ?_, fun q h0 ↦ ?_, fun i h0 ↦ ?_,
    fun b h0 ↦ ?_, hr⟩
  · -- nest
    obtain ⟨hpar, s, sb, hpos, hsB, -, harm, -, hctx, -⟩ := hblk b h0 hb
    rw [hsB] at hpos
    have hw := atL_within hpos (by simp [bodyCtx]) (by simp [bodyCtx])
    have hle := armEnd_le (q := (X.D.L.blk b).br) harm
    have ha := congrArg Local.Ctx.a hctx
    have he := congrArg Local.Ctx.e hctx
    simp only [Local.Block.ctx] at ha he hw
    exact ⟨hpar, by omega, by omega⟩
  · -- arm
    obtain ⟨-, s, sb, hpos, hsB, -, harm, hkind, hctx, -⟩ := hblk b h0 hb
    refine ⟨s, by rw [← hsB]; exact hpos, ?_⟩
    generalize (X.D.L.blk b).arm = k at harm hkind hctx ⊢
    generalize (X.D.L.blk b).br = q at hctx ⊢
    cases s with
    | ite x z m =>
      simp only [armsOf, List.length_cons, List.length_nil] at harm
      refine .inl ⟨x, z, m, rfl, ?_⟩
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact .inl ⟨hkind, by rw [hctx]; simp [armAt, armsOf, Local.sizeA]⟩
      · exact .inr ⟨hkind, by rw [hctx]; simp [armAt, armsOf, Local.sizeA]⟩
    | match_ x arms => exact .inr ⟨x, arms, rfl, hkind, harm, hctx⟩
    | _ => simp [armsOf] at harm
  · -- pos
    obtain ⟨st, hlt, ⟨hc, hN, hstep⟩, hsl⟩ := hW.pos q s c hq
    exact ⟨st, by rw [hx6]; exact hlt, hc, hN, hsl, hstep⟩
  · -- row
    have hq : q < Local.sizeL body := atomRow_lt hext h0
    obtain ⟨s, c, hs⟩ := atL_exists body (bodyCtx (Local.sizeL body)) 0 q (Nat.zero_le _) (by omega)
    obtain ⟨st, -, ⟨-, -, hstep⟩, -⟩ := hW.pos q s c hs
    rcases hstep with ⟨a, rfl, -⟩ | ⟨-, st'', h⟩
    · exact ⟨a, c, hs⟩
    · exact absurd (ctlStep_spec h).1 h0
  · -- ctl
    have hi : i < st'.ci := by
      by_contra hi; exact h0 (ptBelow_sound hx3 (by omega))
    obtain ⟨q, s, c, st, hq, hlt, ⟨hc, hN, hstep⟩, hsl, hna, hci⟩ := hW.ctl i (Nat.zero_le _) hi
    rcases hstep with ⟨a, rfl, -⟩ | ⟨-, st'', h⟩
    · exact absurd rfl (hna a)
    · exact ⟨q, s, c, st, hq, by rw [hx6]; exact hlt, hc, hN, hsl, hci, hna, st'', h⟩
  · -- chain
    have hb : b < X.D.L.nb := by
      rw [hx6]; by_contra hb; exact h0 (ptBelow_sound hx4 (by omega))
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · exact absurd (chain0 hpin) h0
      · exact h
    obtain ⟨hpar, s, sb, hpos, hsB, ⟨-, hN, hstep⟩, harm, -, hctx, hch⟩ := hblk b hb0 hb
    refine ⟨hb0, hb, ?_⟩
    cases s with
    | match_ x arms =>
      obtain ⟨ct, chn, hpre, hrow⟩ := hch
      rcases hstep with ⟨a, ha, -⟩ | ⟨-, st'', h⟩
      · cases ha
      · exact ⟨_, x, arms, _, sb, hpos, by omega, rfl, hN, ⟨st'', h⟩, harm, hsB.symm, hctx, ct, chn, hpre, hrow⟩
    | ite x z m =>
      have : gv wChain X.D.chain b = 0 := by simpa [ChainOf, chainRowOk] using hch
      exact absurd this h0
    | _ => simp [armsOf] at harm

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
