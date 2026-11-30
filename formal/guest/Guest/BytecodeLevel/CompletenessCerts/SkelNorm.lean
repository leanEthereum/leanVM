/-
  Guest.BytecodeLevel.CompletenessCerts.SkelNorm

  The skeleton's walk with its arms closed as each ends: a statement's walk, its arms' and their
  closing, as a relation over the statement tree.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.SkelSpec

/-!
# The walk, arms closed as they end

`skFold` closes an arm at the next position the walk visits; the proofs follow the statement
tree instead, closing each arm right after its block (`SkS`, `SkL`, `SkA`): a statement's step
from its state, a branch's arms each from the state its last one closed to, the next statement
from the state the branch's last arm closed to. `skL_of_fold`: a passing `Local.foldL` of the
skeleton is such a walk, from any state the fold's state closes to, its arms' ends those the
fold pops, to a state the fold's last state closes to.
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec

@[expose] public section

/-- A control statement without blocks. -/
def LeafCtl : Stmt → Prop
  | .call .. | .dispatch .. | .callIf .. | .ret _ => True
  | _ => False

mutual
/-- **The skeleton's walk of statement `s`** at position `p` of a block of context `c`, from `st`
to `st'`, its arms closed. -/
inductive SkS (X : SX) : Local.Ctx → ℕ → SkSt → Stmt → SkSt → Prop
  | atom {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {a : Core.Atom} : atomStep X st p a = some st' → SkS X c p st (.atom a) st'
  | ctl {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {s : Stmt} : LeafCtl s → ctlStep X st p s = some st' → SkS X c p st s st'
  | ite {c : Local.Ctx} {p : ℕ} {st A st' : SkSt} {x : V} {z m : List Stmt} :
      ctlStep X st p (.ite x z m) = some A → SkA X p (p + 1) A [z, m] st' → SkS X c p st (.ite x z m) st'
  | match_ {c : Local.Ctx} {p : ℕ} {st A st' : SkSt} {x : V} {arms : List (List Stmt)} :
      ctlStep X st p (.match_ x arms) = some A → SkA X p (p + 1) A arms st' → SkS X c p st (.match_ x arms) st'

/-- **The skeleton's walk of block `ss`** at position `p`, context `c`. -/
inductive SkL (X : SX) : Local.Ctx → ℕ → SkSt → List Stmt → SkSt → Prop
  | nil {c : Local.Ctx} {p : ℕ} {st : SkSt} : SkL X c p st [] st
  | cons {c : Local.Ctx} {p : ℕ} {st st1 st2 : SkSt} {s : Stmt} {ss : List Stmt} :
      SkS X c p st s st1 → SkL X c (p + Local.size s) st1 ss st2 → SkL X c p st (s :: ss) st2

/-- **The skeleton's walk of the arms `bs`** of the branch at `t`, from position `a`: each arm, then
its closing (`closeArm`, its pend on top, ending where the arm does). -/
inductive SkA (X : SX) : ℕ → ℕ → SkSt → List (List Stmt) → SkSt → Prop
  | nil {t a : ℕ} {st : SkSt} : SkA X t a st [] st
  | cons {t a : ℕ} {st Z st1 st2 : SkSt} {b : List Stmt} {bs : List (List Stmt)} {P : Pend} {ps : List Pend} :
      SkL X ⟨a + Local.sizeL b, t, a⟩ a st b Z → Z.stk = P :: ps → P.e = a + Local.sizeL b →
      closeArm X Z P ps = some st1 →
      SkA X t (a + Local.sizeL b) st1 bs st2 → SkA X t a st (b :: bs) st2
end

/-! ## The steps' stacks -/

section Shape

variable {X : SX} {st st' : SkSt} {q : ℕ}

theorem atomStep_shape {a : Core.Atom} (h : atomStep X st q a = some st') : st'.stk = st.stk ∧ st'.es = st.es := by
  obtain ⟨-, rfl⟩ := atomStep_spec h; exact ⟨rfl, rfl⟩

theorem leafCtl_shape {s : Stmt} (hs : LeafCtl s) (h : ctlStep X st q s = some st') :
    st'.stk = st.stk ∧ st'.es = st.es := by
  have h := (ctlStep_spec h).2
  cases s with
  | call f args rets => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call_spec h; exact ⟨rfl, rfl⟩
  | dispatch v fs args rets =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := dispatch_spec h; exact ⟨rfl, rfl⟩
  | callIf cv f args =>
    by_cases hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := tail_spec h hk; exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := callIf_spec h hk
      exact ⟨rfl, rfl⟩
  | ret vs => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := ret_spec h; exact ⟨rfl, rfl⟩
  | atom _ => simp [LeafCtl] at hs
  | ite _ _ _ => simp [LeafCtl] at hs
  | match_ _ _ => simp [LeafCtl] at hs

/-- **A branch's step opens its arms**: the first arm's pend on top, its end popped. -/
theorem ite_shape {x : V} {z m : List Stmt} (h : ctlStep X st q (.ite x z m) = some st') :
    ∃ e es, st.es = e :: es ∧ ∃ P, st'.stk = P :: st.stk ∧ P.e = e ∧ P.left = 1 ∧ st'.es = es := by
  obtain ⟨_, _, _, _, _, _, _, _, ho⟩ := ite_spec (ctlStep_spec h).2
  obtain ⟨e, es, he, _, _, _, rfl⟩ := openArms_spec ho
  exact ⟨e, es, he, _, rfl, rfl, rfl, rfl⟩

theorem match_shape {x : V} {arms : List (List Stmt)} (h : ctlStep X st q (.match_ x arms) = some st') :
    0 < arms.length ∧ ∃ e es, st.es = e :: es ∧ ∃ P, st'.stk = P :: st.stk ∧ P.e = e ∧ P.left = arms.length - 1 ∧
      st'.es = es := by
  obtain ⟨_, _, _, hl, _, _, _, h⟩ := match_spec (ctlStep_spec h).2
  refine ⟨hl, ?_⟩
  rcases h with ⟨_, _, _, _, ho⟩ | ⟨_, _, _, _, _, _, _, _, _, ho⟩
  · obtain ⟨e, es, he, _, _, _, rfl⟩ := openArms_spec ho
    exact ⟨e, es, he, _, rfl, rfl, rfl, rfl⟩
  · obtain ⟨e, es, he, _, _, _, rfl⟩ := openArms_spec ho
    exact ⟨e, es, he, _, rfl, rfl, rfl, rfl⟩

/-- **An arm closes**: the branch's next arm's pend on top, its end popped, or none left. -/
theorem closeArm_shape {P : Pend} {ps : List Pend} (h : closeArm X st P ps = some st') :
    (P.left = 0 ∧ st'.stk = ps ∧ st'.es = st.es) ∨
      (P.left ≠ 0 ∧ ∃ e es, st.es = e :: es ∧ ∃ P', st'.stk = P' :: ps ∧ P'.e = e ∧ P'.left = P.left - 1 ∧
        st'.es = es) := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := closeArmB_spec (closeArm_spec h)
  rcases h with ⟨hl, _, rfl⟩ | ⟨hl, _, _, rfl⟩ | ⟨hl, e, es, he, _, rfl⟩
  · exact .inl ⟨hl, rfl, rfl⟩
  · exact .inl ⟨hl, rfl, rfl⟩
  · exact .inr ⟨hl, e, es, he, _, rfl, rfl, rfl, rfl⟩

end Shape

/-! ## The fold's first steps -/

section First

variable {X : SX} {n : ℕ}

theorem foldS_first {s : Stmt} {c : Local.Ctx} {p : ℕ} {A : SkSt} {es : List ℕ} {r : Local.FoldR SkSt}
    (h : Local.foldS (skFold X n) s c p A es = some r) : ∃ g, closeTo X p n A = some g := by
  have key : ∀ {o : Option SkSt} {k : SkSt → Option (Local.FoldR SkSt)}, Local.bindO o k = some r →
      (∀ g, o = some g → ∃ g', closeTo X p n A = some g') → ∃ g, closeTo X p n A = some g := fun h hk ↦ by
    obtain ⟨g, hg, -⟩ := Local.bindO_eq_some h; exact hk g hg
  have hsk : ∀ s' g, skFold X n A p s' c = some g → ∃ g', closeTo X p n A = some g' := fun s' g hg ↦ by
    obtain ⟨g', hg', -⟩ := Local.bindO_eq_some hg; exact ⟨g', hg'⟩
  cases s with
  | ite x z m => exact key (k := fun st ↦ _) h (hsk _)
  | match_ x arms => exact key (k := fun st ↦ _) h (hsk _)
  | _ => exact key (k := fun st ↦ _) h (hsk _)

/-- A block's fold steps from its state, or has no position. -/
theorem foldL_first {ss : List Stmt} {c : Local.Ctx} {p : ℕ} {A : SkSt} {es : List ℕ} {r : Local.FoldR SkSt}
    (h : Local.foldL (skFold X n) ss c p A es = some r) : (ss = [] ∧ r = (p, A, es)) ∨ ∃ g, closeTo X p n A = some g := by
  cases ss with
  | nil => rw [Local.foldL_nil] at h; cases h; exact .inl ⟨rfl, rfl⟩
  | cons s ss =>
    rw [Local.foldL_cons] at h
    obtain ⟨r1, h1, -⟩ := Local.bindO_eq_some h
    exact .inr (foldS_first h1)

/-- Arms' folds step from their state, or have no position, leaving it. -/
theorem foldA_first : ∀ {bs : List (List Stmt)} {t a : ℕ} {A : SkSt} {es : List ℕ} {r : Local.FoldR SkSt},
    Local.foldA (skFold X n) bs t a A es = some r → (r.1 = a ∧ r.2.1 = A) ∨ ∃ g, closeTo X a n A = some g
  | [], t, a, A, es, r, h => by rw [Local.foldA_nil] at h; cases h; exact .inl ⟨rfl, rfl⟩
  | b :: bs, t, a, A, es, r, h => by
    rw [Local.foldA_cons] at h
    obtain ⟨r1, h1, h2⟩ := Local.bindO_eq_some h
    obtain ⟨e, es0, rfl, he, h1⟩ := Local.armRun_spec h1
    rcases foldL_first h1 with ⟨rfl, rfl⟩ | hg
    · rcases foldA_first h2 with ⟨h3, h4⟩ | hg
      · exact .inl ⟨h3, h4⟩
      · exact .inr hg
    · exact .inr hg

end First

/-! ## The fold is such a walk -/

section Norm

variable {X : SX} {n : ℕ}

/-- `st` is clean at `q` from the arm ends above `q`. -/
theorem clean_of_top {q : ℕ} {st : SkSt} {e : ℕ} (h : ∀ t ∈ st.stk.head?, e ≤ t.e) (hq : q < e) : Clean q st :=
  fun t ht ↦ by have := h t ht; omega

/-- The first closing step of a state whose top arm ends at or before `q`, toward a clean state. -/
theorem closes_top {q : ℕ} {Z f : SkSt} {P : Pend} {ps : List Pend} (hc : Closes X q Z f) (hf : Clean q f)
    (hs : Z.stk = P :: ps) (he : P.e ≤ q) : ∃ N, closeArm X Z P ps = some N ∧ Closes X q N f := by
  cases hc with
  | refl => have := hf P (by rw [hs]; rfl); omega
  | step hs' _ h1 hc' => rw [hs] at hs'; cases hs'; exact ⟨_, h1, hc'⟩

/-- The fold's step at `p`, from a state closing to a clean `A0`, is its step from `A0`. -/
theorem skFold_of_closes {p : ℕ} {A A0 g : SkSt} {s : Stmt} {c : Local.Ctx} (hA : Closes X p A A0)
    (hcl : Clean p A0) (h : skFold X n A p s c = some g) : skFold X n A0 p s c = some g := by
  unfold skFold at h ⊢
  obtain ⟨g', hg', h2⟩ := Local.bindO_eq_some h
  have := closeTo_closes hA hg'
  rw [closeTo_of_clean hcl] at this ⊢
  cases this
  exact h2

theorem skFold_atom {p : ℕ} {A0 g : SkSt} {a : Core.Atom} {c : Local.Ctx} (hcl : Clean p A0)
    (h : skFold X n A0 p (.atom a) c = some g) : atomStep X A0 p a = some g := by
  unfold skFold at h; rw [closeTo_of_clean hcl] at h; exact h

theorem skFold_ctl {p : ℕ} {A0 g : SkSt} {s : Stmt} {c : Local.Ctx} (hcl : Clean p A0) (hs : ∀ a, s ≠ .atom a)
    (h : skFold X n A0 p s c = some g) : ctlStep X A0 p s = some g := by
  unfold skFold at h; rw [closeTo_of_clean hcl] at h
  cases s with
  | atom a => exact absurd rfl (hs a)
  | _ => exact h

theorem bindO_eta {o : Option (Local.FoldR SkSt)} : Local.bindO o (fun r ↦ some (r.1, r.2.1, r.2.2)) = o := by
  cases o <;> rfl

/-- The end of a fold with no position: its state closes to `A0`, which closes to `f`. -/
theorem norm_nil {q : ℕ} {A A0 f : SkSt} (hf : closeTo X q n A = some f) (hA : Closes X q A A0) : Closes X q A0 f :=
  (closeTo_spec n (closeTo_closes hA hf)).1

/-- What the walk of a statement from a fold gives (`normS`). -/
def NormSc (X : SX) (n : ℕ) (s : Stmt) : Prop :=
  ∀ {c : Local.Ctx} {p : ℕ} {A A0 : SkSt} {es : List ℕ} {r : Local.FoldR SkSt} {f : SkSt},
    Local.foldS (skFold X n) s c p A es = some r → closeTo X r.1 n r.2.1 = some f → Closes X p A A0 →
    A0.es = es → (∀ t ∈ A0.stk.head?, c.e ≤ t.e) → p + Local.size s ≤ c.e →
    r.1 = p + Local.size s ∧ ∃ R0, Closes X r.1 r.2.1 R0 ∧ Closes X r.1 R0 f ∧ SkS X c p A0 s R0 ∧
      R0.stk = A0.stk ∧ R0.es = r.2.2

/-- What the walk of a block from a fold gives (`normL`). -/
def NormLc (X : SX) (n : ℕ) (ss : List Stmt) : Prop :=
  ∀ {c : Local.Ctx} {p : ℕ} {A A0 : SkSt} {es : List ℕ} {r : Local.FoldR SkSt} {f : SkSt},
    Local.foldL (skFold X n) ss c p A es = some r → closeTo X r.1 n r.2.1 = some f → Closes X p A A0 →
    A0.es = es → (∀ t ∈ A0.stk.head?, c.e ≤ t.e) → p + Local.sizeL ss ≤ c.e →
    r.1 = p + Local.sizeL ss ∧ ∃ R0, Closes X r.1 r.2.1 R0 ∧ Closes X r.1 R0 f ∧ SkL X c p A0 ss R0 ∧
      R0.stk = A0.stk ∧ R0.es = r.2.2

/-- What the walk of a branch's arms from a fold gives (`normA`): the first's pend on top, its end
popped, then each arm closed. -/
def NormAc (X : SX) (n : ℕ) (bs : List (List Stmt)) : Prop :=
  ∀ {t a : ℕ} {A A0 : SkSt} {es : List ℕ} {r : Local.FoldR SkSt} {f : SkSt} {ps0 : List Pend},
    Local.foldA (skFold X n) bs t a A es = some r → closeTo X r.1 n r.2.1 = some f → Closes X a A A0 →
    (bs = [] → A0.es = es ∧ A0.stk = ps0) →
    (∀ b bs', bs = b :: bs' → ∃ P, A0.stk = P :: ps0 ∧ P.e = a + Local.sizeL b ∧ P.left = bs'.length ∧
      es = P.e :: A0.es) →
    r.1 = a + Local.sizeA bs ∧ ∃ R0, Closes X r.1 r.2.1 R0 ∧ Closes X r.1 R0 f ∧ SkA X t a A0 bs R0 ∧
      R0.stk = ps0 ∧ R0.es = r.2.2

theorem normA_nil : NormAc X n [] := by
  unfold NormAc
  intro t a A A0 es r f ps0 h hf hA hnil _
  rw [Local.foldA_nil] at h; cases h
  obtain ⟨h1, h2⟩ := hnil rfl
  exact ⟨by simp [Local.sizeA], A0, hA, norm_nil hf hA, .nil, h2, h1⟩

theorem normA_cons {b : List Stmt} {bs : List (List Stmt)} (hb : NormLc X n b) (hbs : NormAc X n bs) :
    NormAc X n (b :: bs) := by
  unfold NormAc
  intro t a A A0 es r f ps0 h hf hA _ hcons
  obtain ⟨P, hstk, hPe, hPl, hes⟩ := hcons b bs rfl
  rw [Local.foldA_cons] at h
  obtain ⟨r1, hr1, h2⟩ := Local.bindO_eq_some h
  obtain ⟨e, es0, hee, he, hr1⟩ := Local.armRun_spec hr1
  rw [hes] at hee; cases hee
  -- the closing of the arm, at its end
  have hf1 : ∃ f1, closeTo X r1.1 n r1.2.1 = some f1 ∧ (r.1 = r1.1 ∧ r.2.1 = r1.2.1 → f1 = f) := by
    rcases foldA_first h2 with ⟨h3, h4⟩ | ⟨g, hg⟩
    · exact ⟨f, by rw [← h3, ← h4]; exact hf, fun _ ↦ rfl⟩
    · refine ⟨g, hg, fun ⟨h3, h4⟩ ↦ ?_⟩
      rw [h3, h4, hg] at hf; exact Option.some.inj hf
  obtain ⟨f1, hf1, hf1f⟩ := hf1
  obtain ⟨hr1e, Z, hZ1, hZ2, hZ3, hZ4, hZ5⟩ := hb hr1 hf1 hA rfl
    (fun t' ht' ↦ by rw [hstk] at ht'; cases ht'; exact le_rfl) (by rw [hPe])
  rw [hstk] at hZ4
  rw [hPe] at hZ3
  obtain ⟨N, hN, hNf⟩ := closes_top hZ2 (closeTo_spec n hf1).2 hZ4 (by omega)
  have hZN : Closes X r1.1 r1.2.1 N := hZ1.trans (.step hZ4 (by omega) hN (.refl _))
  rcases closeArm_shape hN with ⟨hl, hNs, hNe⟩ | ⟨hl, e', es', hZe, P', hNs, hP'e, hP'l, hNe⟩
  · -- the last arm
    rw [hPl] at hl
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hl
    rw [Local.foldA_nil] at h2; cases h2
    have := hf1f ⟨rfl, rfl⟩; subst this
    refine ⟨by simp only [Local.sizeA]; omega, N, hZN, hNf, .cons hZ3 hZ4 hPe hN .nil, hNs, by rw [hNe, hZ5]⟩
  · -- the next arm
    obtain ⟨b', bs', rfl⟩ : ∃ b' bs', bs = b' :: bs' := by
      cases bs with
      | nil => rw [hPl] at hl; exact absurd rfl hl
      | cons b' bs' => exact ⟨b', bs', rfl⟩
    have heb' : e' = r1.1 + Local.sizeL b' := by
      have h2' := h2
      rw [Local.foldA_cons] at h2'
      obtain ⟨r2, hr2, -⟩ := Local.bindO_eq_some h2'
      obtain ⟨e'', es'', hee, he'', hr2⟩ := Local.armRun_spec hr2
      rw [← hZ5, hZe] at hee; cases hee
      rw [← he'', (Local.foldL_spec b' hr2).1]
    obtain ⟨hr, R0, h1', h2', h3', h4', h5'⟩ := hbs h2 hf hZN (fun h ↦ nomatch h)
      (fun b'' bs'' hb ↦ by
        cases hb
        exact ⟨P', hNs, by rw [hP'e, heb'], by rw [hP'l, hPl]; simp, by rw [hP'e, hNe, ← hZ5, hZe]⟩)
    refine ⟨by rw [hr, hr1e]; simp only [Local.sizeA]; omega, R0, h1', h2', .cons hZ3 hZ4 hPe hN (by rw [← hr1e]; exact h3'),
      h4', h5'⟩

theorem normL_nil : NormLc X n [] := by
  unfold NormLc
  intro c p A A0 es r f h hf hA hes _ _
  rw [Local.foldL_nil] at h; cases h
  exact ⟨by simp [Local.sizeL], A0, hA, norm_nil hf hA, .nil, rfl, hes⟩

theorem normL_cons {s : Stmt} {ss : List Stmt} (hs : NormSc X n s) (hss : NormLc X n ss) : NormLc X n (s :: ss) := by
  unfold NormLc
  intro c p A A0 es r f h hf hA hes htop hsz
  rw [Local.foldL_cons] at h
  obtain ⟨r1, hr1, h2⟩ := Local.bindO_eq_some h
  have hf1 : ∃ f1, closeTo X r1.1 n r1.2.1 = some f1 := by
    rcases foldL_first h2 with ⟨-, rfl⟩ | hg
    · exact ⟨f, hf⟩
    · exact hg
  obtain ⟨f1, hf1⟩ := hf1
  obtain ⟨hr1e, R1, h1, h1f, h1s, h1k, h1e⟩ := hs hr1 hf1 hA hes htop
    (by simp only [Local.sizeL] at hsz; omega)
  obtain ⟨hr, R0, h1', h2', h3', h4', h5'⟩ := hss h2 hf h1 h1e (by rw [h1k]; exact htop)
    (by rw [hr1e]; simp only [Local.sizeL] at hsz; omega)
  refine ⟨by rw [hr, hr1e]; simp only [Local.sizeL]; omega, R0, h1', h2', .cons h1s (by rw [← hr1e]; exact h3'),
    h4'.trans h1k, h5'⟩

mutual
theorem normS : ∀ (s : Stmt) {c : Local.Ctx} {p : ℕ} {A A0 : SkSt} {es : List ℕ} {r : Local.FoldR SkSt} {f : SkSt},
    Local.foldS (skFold X n) s c p A es = some r → closeTo X r.1 n r.2.1 = some f → Closes X p A A0 →
    A0.es = es → (∀ t ∈ A0.stk.head?, c.e ≤ t.e) → p + Local.size s ≤ c.e →
    r.1 = p + Local.size s ∧ ∃ R0, Closes X r.1 r.2.1 R0 ∧ Closes X r.1 R0 f ∧ SkS X c p A0 s R0 ∧
      R0.stk = A0.stk ∧ R0.es = r.2.2
  | .ite x z m, c, p, A, A0, es, r, f, h, hf, hA, hes, htop, hsz => by
    have hz : NormLc X n z := @normL z
    have hm : NormLc X n m := @normL m
    have hcl : Clean p A0 := clean_of_top htop (by simp only [Local.size] at hsz; omega)
    rw [Local.foldS_ite] at h
    obtain ⟨A1, h1, h⟩ := Local.bindO_eq_some h
    have h1 := skFold_ctl hcl (fun _ h ↦ Stmt.noConfusion h) (skFold_of_closes hA hcl h1)
    obtain ⟨e, es1, hes1, P, hstk, hPe, hPl, hA1es⟩ := ite_shape h1
    have hA' : Local.foldA (skFold X n) [z, m] p (p + 1) A1 es = some r := by
      rw [Local.foldA_cons, Local.foldA_cons, Local.foldA_nil]
      simp only [Local.armsF, bindO_eta]
      exact h
    have hez : e = p + 1 + Local.sizeL z := by
      rw [Local.foldA_cons] at hA'
      obtain ⟨r1, hr1, -⟩ := Local.bindO_eq_some hA'
      obtain ⟨e', es0, hee, he', hr1⟩ := Local.armRun_spec hr1
      rw [← hes, hes1] at hee; cases hee
      rw [← he', (Local.foldL_spec z hr1).1]
    obtain ⟨hr, R0, h1', h2', h3', h4', h5'⟩ := normA_cons hz (normA_cons hm normA_nil) hA' hf (.refl _) (fun h ↦ nomatch h)
      (fun b bs hb ↦ by
        cases hb; exact ⟨P, hstk, by rw [hPe, hez], by rw [hPl]; rfl, by rw [hPe, hA1es, ← hes, hes1]⟩)
    refine ⟨by rw [hr]; simp only [Local.sizeA, Local.size]; omega, R0, h1', h2', .ite h1 h3', h4', h5'⟩
  | .match_ x arms, c, p, A, A0, es, r, f, h, hf, hA, hes, htop, hsz => by
    have hNA : NormAc X n arms := @normA arms
    have hcl : Clean p A0 := clean_of_top htop (by simp only [Local.size] at hsz; omega)
    rw [Local.foldS_match] at h
    obtain ⟨A1, h1, h⟩ := Local.bindO_eq_some h
    have h1 := skFold_ctl hcl (fun _ h ↦ Stmt.noConfusion h) (skFold_of_closes hA hcl h1)
    obtain ⟨hlen, e, es1, hes1, P, hstk, hPe, hPl, hA1es⟩ := match_shape h1
    obtain ⟨b0, bs0, rfl⟩ : ∃ b0 bs0, arms = b0 :: bs0 := by
      cases arms with
      | nil => simp at hlen
      | cons b0 bs0 => exact ⟨b0, bs0, rfl⟩
    have heb : e = p + 1 + Local.sizeL b0 := by
      have h' := h
      rw [Local.foldA_cons] at h'
      obtain ⟨r1, hr1, -⟩ := Local.bindO_eq_some h'
      obtain ⟨e', es0, hee, he', hr1⟩ := Local.armRun_spec hr1
      rw [← hes, hes1] at hee; cases hee
      rw [← he', (Local.foldL_spec b0 hr1).1]
    obtain ⟨hr, R0, h1', h2', h3', h4', h5'⟩ := hNA h hf (.refl _) (fun h ↦ nomatch h)
      (fun b bs hb ↦ by
        cases hb
        exact ⟨P, hstk, by rw [hPe, heb], by rw [hPl]; simp, by rw [hPe, hA1es, ← hes, hes1]⟩)
    refine ⟨by rw [hr]; simp only [Local.size]; omega, R0, h1', h2', .match_ h1 h3', h4', h5'⟩
  | .atom a, c, p, A, A0, es, r, f, h, hf, hA, hes, htop, hsz => by
    have hcl : Clean p A0 := clean_of_top htop (by simp only [Local.size] at hsz; omega)
    rw [Local.foldS_leaf _ _ (by simp) (by simp)] at h
    obtain ⟨g, h1, h⟩ := Local.bindO_eq_some h
    cases h
    have h1 := skFold_atom hcl (skFold_of_closes hA hcl h1)
    obtain ⟨hs1, hs2⟩ := atomStep_shape h1
    exact ⟨rfl, g, .refl _, (closeTo_spec n hf).1, .atom h1, hs1, hs2.trans hes⟩
  | .call f' args rets, c, p, A, A0, es, r, f, h, hf, hA, hes, htop, hsz => by
    have hcl : Clean p A0 := clean_of_top htop (by simp only [Local.size] at hsz; omega)
    rw [Local.foldS_leaf _ _ (by simp) (by simp)] at h
    obtain ⟨g, h1, h⟩ := Local.bindO_eq_some h
    cases h
    have h1 := skFold_ctl hcl (fun _ h ↦ Stmt.noConfusion h) (skFold_of_closes hA hcl h1)
    obtain ⟨hs1, hs2⟩ := leafCtl_shape (by simp [LeafCtl]) h1
    exact ⟨rfl, g, .refl _, (closeTo_spec n hf).1, .ctl (by simp [LeafCtl]) h1, hs1, hs2.trans hes⟩
  | .callIf cv f' args, c, p, A, A0, es, r, f, h, hf, hA, hes, htop, hsz => by
    have hcl : Clean p A0 := clean_of_top htop (by simp only [Local.size] at hsz; omega)
    rw [Local.foldS_leaf _ _ (by simp) (by simp)] at h
    obtain ⟨g, h1, h⟩ := Local.bindO_eq_some h
    cases h
    have h1 := skFold_ctl hcl (fun _ h ↦ Stmt.noConfusion h) (skFold_of_closes hA hcl h1)
    obtain ⟨hs1, hs2⟩ := leafCtl_shape (by simp [LeafCtl]) h1
    exact ⟨rfl, g, .refl _, (closeTo_spec n hf).1, .ctl (by simp [LeafCtl]) h1, hs1, hs2.trans hes⟩
  | .dispatch v fs args rets, c, p, A, A0, es, r, f, h, hf, hA, hes, htop, hsz => by
    have hcl : Clean p A0 := clean_of_top htop (by simp only [Local.size] at hsz; omega)
    rw [Local.foldS_leaf _ _ (by simp) (by simp)] at h
    obtain ⟨g, h1, h⟩ := Local.bindO_eq_some h
    cases h
    have h1 := skFold_ctl hcl (fun _ h ↦ Stmt.noConfusion h) (skFold_of_closes hA hcl h1)
    obtain ⟨hs1, hs2⟩ := leafCtl_shape (by simp [LeafCtl]) h1
    exact ⟨rfl, g, .refl _, (closeTo_spec n hf).1, .ctl (by simp [LeafCtl]) h1, hs1, hs2.trans hes⟩
  | .ret vs, c, p, A, A0, es, r, f, h, hf, hA, hes, htop, hsz => by
    have hcl : Clean p A0 := clean_of_top htop (by simp only [Local.size] at hsz; omega)
    rw [Local.foldS_leaf _ _ (by simp) (by simp)] at h
    obtain ⟨g, h1, h⟩ := Local.bindO_eq_some h
    cases h
    have h1 := skFold_ctl hcl (fun _ h ↦ Stmt.noConfusion h) (skFold_of_closes hA hcl h1)
    obtain ⟨hs1, hs2⟩ := leafCtl_shape (by simp [LeafCtl]) h1
    exact ⟨rfl, g, .refl _, (closeTo_spec n hf).1, .ctl (by simp [LeafCtl]) h1, hs1, hs2.trans hes⟩
termination_by structural s => s

theorem normA : ∀ (bs : List (List Stmt)), NormAc X n bs
  | [] => normA_nil
  | b :: bs => normA_cons (normL b) (normA bs)
termination_by structural bs => bs

theorem normL : ∀ (ss : List Stmt), NormLc X n ss
  | [] => normL_nil
  | s :: ss => normL_cons (@normS s) (normL ss)
termination_by structural ss => ss
end

end Norm

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
