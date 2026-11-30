/-
  Guest.BytecodeLevel.CompletenessCerts.Scope

  On a path that returns only at the end, every statement of a block the path enters runs, and a
  running statement's events are the path's: the facts a block can cite are on the path.
-/

module

public import Guest.Local.Pos
public import Guest.CoreLemmas

/-!
# What a block in scope gives

The local completeness check accepts a fact of a block `b` at an instruction of block `B` when
`b` encloses `B` (`b ≤ B < hi b`). On the path, that fact is made: `Local.Pos`'s dominance
(`runs_dom`) gives the statements of `b` before the current position; here the path returns only at
its end (no `ret` but the body's last, `Fine`), so it gives every statement of `b`, before or after
(**forward scope**, `runs_scope`): if a position `y` runs inside the range of a block (its context
`c'`, the arm's positions `[c'.a, c'.e)`), or the block is the body, each of its top-level
statements runs. A running statement's own events (an atom's, a call's) are the path's events
(`runs_ev`). `scope_body` and `scope_ev` state both for a function's body whose path returns.
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Local

@[expose] public section

/-- A block with no `ret` but, possibly, its last statement. -/
def Fine : List Stmt → Prop
  | [] => True
  | s :: t => (Stmt.noRet s = true ∨ ((∃ vs, s = .ret vs) ∧ t = [])) ∧ Fine t


variable {σ : Val}

theorem fine_of_noRet : ∀ {ss : List Stmt}, Stmt.noRetList ss = true → Fine ss
  | [], _ => trivial
  | s :: ss, h => by
    simp only [Stmt.noRetList, Bool.and_eq_true] at h
    exact ⟨.inl h.1, fine_of_noRet h.2⟩

/-- A body that returns only at its end (`lastOkC`'s split). -/
theorem fine_of_last : ∀ {A : List Stmt} {vs : List V}, Stmt.noRetList A = true → Fine (A ++ [.ret vs])
  | [], vs, _ => ⟨.inr ⟨⟨vs, rfl⟩, rfl⟩, trivial⟩
  | s :: A, vs, h => by
    simp only [Stmt.noRetList, Bool.and_eq_true] at h
    exact ⟨.inl h.1, fine_of_last h.2⟩

theorem seq_stuck {o k : Out} (h : o.seq k ≠ .stuck) : o ≠ .stuck := by
  rintro rfl; exact h rfl

theorem pre_stuck {o : Out} {es : List Ev} (h : o.pre es ≠ .stuck) : o ≠ .stuck := by
  rintro rfl; exact h rfl

theorem pre_fall {o : Out} {es : List Ev} (h : (∃ es', o = .fall es') ∨ o = .stuck) :
    (∃ es', o.pre es = .fall es') ∨ o.pre es = .stuck := by
  rcases h with ⟨es', rfl⟩ | rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem pick_fall {x : V} {a r : List V} : ∀ (gs : List FnId) (j : ℕ),
    (∃ es, pick σ x a r j gs = .fall es) ∨ pick σ x a r j gs = .stuck
  | [], _ => Or.inr rfl
  | g :: gs, j => by
    unfold pick
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact pick_fall gs (j + 1)

mutual
theorem walk1_fall : ∀ (s : Stmt), Stmt.noRet s = true → (∃ es, walk1 σ s = .fall es) ∨ walk1 σ s = .stuck
  | .atom _, _ => Or.inl ⟨_, rfl⟩
  | .ite c z n, h => by
      simp only [Stmt.noRet, Bool.and_eq_true] at h
      rw [walk1]
      split_ifs
      · exact pre_fall (walk_fall z h.1)
      · exact pre_fall (walk_fall n h.2)
  | .match_ x arms, h => by
      rw [walk1]
      exact walkArms_fall x arms 0 h
  | .call .., _ => Or.inl ⟨_, rfl⟩
  | .callIf .., _ => Or.inl ⟨_, rfl⟩
  | .dispatch x gs a r, _ => by rw [walk1]; exact pick_fall gs 0
  | .ret _, h => by simp [Stmt.noRet] at h

theorem walk_fall : ∀ (ss : List Stmt), Stmt.noRetList ss = true → (∃ es, walk σ ss = .fall es) ∨ walk σ ss = .stuck
  | [], _ => Or.inl ⟨[], rfl⟩
  | s :: ss, h => by
      simp only [Stmt.noRetList, Bool.and_eq_true] at h
      rw [walk]
      rcases walk1_fall s h.1 with ⟨es, h1⟩ | h1
      · rw [h1]
        exact pre_fall (walk_fall ss h.2)
      · rw [h1]
        exact Or.inr rfl

theorem walkArms_fall (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ), Stmt.noRetArms arms = true →
    (∃ es, walkArms σ x j arms = .fall es) ∨ walkArms σ x j arms = .stuck
  | [], _, _ => Or.inr rfl
  | a :: as, j, h => by
      simp only [Stmt.noRetArms, Bool.and_eq_true] at h
      unfold walkArms
      split_ifs
      · exact walk_fall a h.1
      · exact walkArms_fall x as (j + 1) h.2
end

theorem falls_of {s : Stmt} (hs : Stmt.noRet s = true) (h : walk1 σ s ≠ .stuck) : Falls (walk1 σ s) := by
  rcases walk1_fall s hs with ⟨es, he⟩ | he
  · exact ⟨es, he⟩
  · exact absurd he h

/-- Positions of a statement's arms start after it. -/
theorem atA_a : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c : Ctx}, AtA t a bs q s c → a ≤ c.a
  | _, _, _ :: _, _, _, _, .here h => by
      rcases atL_ctx h with rfl | h'
      · exact le_rfl
      · omega
  | _, _, _ :: _, _, _, _, .next h => by have := atA_a h; omega

/-! ## Forward scope -/

mutual
/-- **Forward scope**: in a block that falls through or returns at its end, a top-level statement of
the block, or of an arm a running position lies in, runs. -/
theorem scope_L : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c' : Ctx},
    AtL c p ss q s c' → c.a ≤ p → Fine ss → walk σ ss ≠ .stuck →
    (c' = c ∨ ∃ y, RunsL σ p ss y ∧ c'.a ≤ y ∧ y < c'.e) → RunsL σ p ss q
  | _, p, s :: ss, _, _, _, .head .., _, _, _, _ => .inl (runsS_self σ p s)
  | c, p, s :: ss, q, s', c', .inside h, hca, hf, hw, hy => by
      have hb := atS_ctx h
      rcases hy with rfl | ⟨y, hy, h1, h2⟩
      · omega
      · have hs : Stmt.noRet s = true := by
          rcases hf.1 with hs | ⟨⟨vs, rfl⟩, -⟩
          · exact hs
          · cases h
        have hw1 : walk1 σ s ≠ .stuck := seq_stuck (by rw [← walk]; exact hw)
        simp only [RunsL] at hy
        rcases hy with hy | ⟨-, hy⟩
        · exact .inl (scope_S h hs hw1 ⟨y, hy, h1, h2⟩)
        · have := runsL_range hy; omega
  | c, p, s :: ss, q, s', c', .tail h, hca, hf, hw, hy => by
      have hs : Stmt.noRet s = true := by
        rcases hf.1 with hs | ⟨-, rfl⟩
        · exact hs
        · cases h
      have hw1 : walk1 σ s ≠ .stuck := seq_stuck (by rw [← walk]; exact hw)
      obtain ⟨es, he⟩ := falls_of hs hw1
      have hw2 : walk σ ss ≠ .stuck := by
        rw [walk, he] at hw; exact pre_stuck hw
      refine .inr ⟨⟨es, he⟩, scope_L h (by omega) hf.2 hw2 ?_⟩
      rcases hy with rfl | ⟨y, hy, h1, h2⟩
      · exact .inl rfl
      · rcases atL_ctx h with hcc | h'
        · exact .inl hcc
        · right
          refine ⟨y, ?_, h1, h2⟩
          simp only [RunsL] at hy
          rcases hy with hy | ⟨-, hy⟩
          · have := runsS_range hy; omega
          · exact hy

theorem scope_S : ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s' : Stmt} {c' : Ctx},
    AtS p s q s' c' → Stmt.noRet s = true → walk1 σ s ≠ .stuck →
    (∃ y, RunsS σ p s y ∧ c'.a ≤ y ∧ y < c'.e) → RunsS σ p s q
  | p, .ite x z n, q, s', c', .zero h, hs, hw, ⟨y, hy, h1, h2⟩ => by
      simp only [Stmt.noRet, Bool.and_eq_true] at hs
      have hb := atL_ctx h
      have he := atL_e rfl h
      simp only [RunsS] at hy ⊢
      rcases hy with rfl | ⟨h0, hy⟩ | ⟨-, hy⟩
      · rcases hb with rfl | hb <;> (try simp only at h1) <;> omega
      · simp only [walk1, h0, ↓reduceIte] at hw
        exact .inr (.inl ⟨h0, scope_L h le_rfl (fine_of_noRet hs.1) (pre_stuck hw) (.inr ⟨y, hy, h1, h2⟩)⟩)
      · have := runsL_range hy
        rcases hb with rfl | hb <;> (try simp only at h2) <;> omega
  | p, .ite x z n, q, s', c', .nonzero h, hs, hw, ⟨y, hy, h1, h2⟩ => by
      simp only [Stmt.noRet, Bool.and_eq_true] at hs
      have hb := atL_ctx h
      simp only [RunsS] at hy ⊢
      rcases hy with rfl | ⟨-, hy⟩ | ⟨h0, hy⟩
      · rcases hb with rfl | hb <;> (try simp only at h1) <;> omega
      · have := runsL_range hy
        rcases hb with rfl | hb <;> (try simp only at h1) <;> omega
      · simp only [walk1, h0, ↓reduceIte] at hw
        exact .inr (.inr ⟨h0, scope_L h le_rfl (fine_of_noRet hs.2) (pre_stuck hw) (.inr ⟨y, hy, h1, h2⟩)⟩)
  | p, .match_ x arms, q, s', c', .arm h, hs, hw, ⟨y, hy, h1, h2⟩ => by
      simp only [Stmt.noRet] at hs
      have ha := atA_a h
      simp only [RunsS] at hy ⊢
      rcases hy with rfl | hy
      · omega
      · rw [walk1] at hw
        exact .inr (scope_A h hs hw ⟨y, hy, h1, h2⟩)

theorem scope_A : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c' : Ctx} {x : V} {j : ℕ},
    AtA t a bs q s c' → Stmt.noRetArms bs = true → walkArms σ x j bs ≠ .stuck →
    (∃ y, RunsA σ x j a bs y ∧ c'.a ≤ y ∧ y < c'.e) → RunsA σ x j a bs q
  | t, a, b :: bs, q, s, c', x, j, .here h, hs, hw, ⟨y, hy, h1, h2⟩ => by
      simp only [Stmt.noRetArms, Bool.and_eq_true] at hs
      have hb := atL_ctx h
      simp only [RunsA] at hy ⊢
      rcases hy with ⟨h0, hy⟩ | ⟨-, hy⟩
      · unfold walkArms at hw
        simp only [h0, ↓reduceIte] at hw
        exact .inl ⟨h0, scope_L h le_rfl (fine_of_noRet hs.1) hw (.inr ⟨y, hy, h1, h2⟩)⟩
      · have := runsA_range hy
        rcases hb with rfl | hb <;> (try simp only at h2) <;> omega
  | t, a, b :: bs, q, s, c', x, j, .next h, hs, hw, ⟨y, hy, h1, h2⟩ => by
      simp only [Stmt.noRetArms, Bool.and_eq_true] at hs
      have ha := atA_a h
      simp only [RunsA] at hy ⊢
      rcases hy with ⟨-, hy⟩ | ⟨h0, hy⟩
      · have := runsL_range hy; omega
      · unfold walkArms at hw
        simp only [h0, ↓reduceIte] at hw
        exact .inr ⟨h0, scope_A h hs.2 hw ⟨y, hy, h1, h2⟩⟩
end

/-! ## A running statement's events -/

theorem evs_seq_l {o k : Out} (h : o.seq k ≠ .stuck) {e : Ev} (he : e ∈ o.evs) : e ∈ (o.seq k).evs := by
  cases o with
  | fall es =>
    cases k with
    | fall es' => exact List.mem_append_left _ he
    | ret es' vs => exact List.mem_append_left _ he
    | stuck => exact absurd rfl h
  | ret es vs => exact he
  | stuck => exact absurd rfl h

theorem evs_pre_r {o : Out} {es : List Ev} (h : o.pre es ≠ .stuck) {e : Ev} (he : e ∈ o.evs) :
    e ∈ (o.pre es).evs := by
  cases o with
  | fall es' => exact List.mem_append_right _ he
  | ret es' vs => exact List.mem_append_right _ he
  | stuck => exact absurd rfl h

section Ev

variable {e : Ev}

mutual
/-- **A running statement's events are the path's**: `e` is made by the statement at `q` whenever
it does not get stuck. -/
theorem ev_L : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c' : Ctx},
    AtL c p ss q s c' → RunsL σ p ss q → walk σ ss ≠ .stuck →
    (walk1 σ s ≠ .stuck → e ∈ (walk1 σ s).evs) → e ∈ (walk σ ss).evs
  | _, p, s :: ss, _, _, _, .head .., _, hw, he => by
      rw [walk] at hw ⊢
      exact evs_seq_l hw (he (seq_stuck hw))
  | c, p, s :: ss, q, s', c', .inside h, hr, hw, he => by
      have := atS_range h
      rw [walk] at hw ⊢
      simp only [RunsL] at hr
      rcases hr with hr | ⟨-, hr⟩
      · exact evs_seq_l hw (ev_S h hr (seq_stuck hw) he)
      · have := runsL_range hr; omega
  | c, p, s :: ss, q, s', c', .tail h, hr, hw, he => by
      have := atL_range h
      simp only [RunsL] at hr
      rcases hr with hr | ⟨⟨es, hf⟩, hr⟩
      · have := runsS_range hr; omega
      · rw [walk, hf] at hw ⊢
        exact evs_pre_r hw (ev_L h hr (pre_stuck hw) he)

theorem ev_S : ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s' : Stmt} {c' : Ctx},
    AtS p s q s' c' → RunsS σ p s q → walk1 σ s ≠ .stuck →
    (walk1 σ s' ≠ .stuck → e ∈ (walk1 σ s').evs) → e ∈ (walk1 σ s).evs
  | p, .ite x z n, q, s', c', .zero h, hr, hw, he => by
      have := atL_range h
      simp only [RunsS] at hr
      rcases hr with rfl | ⟨h0, hr⟩ | ⟨-, hr⟩
      · omega
      · simp only [walk1, h0, ↓reduceIte] at hw ⊢
        exact evs_pre_r hw (ev_L h hr (pre_stuck hw) he)
      · have := runsL_range hr; omega
  | p, .ite x z n, q, s', c', .nonzero h, hr, hw, he => by
      have := atL_range h
      simp only [RunsS] at hr
      rcases hr with rfl | ⟨-, hr⟩ | ⟨h0, hr⟩
      · omega
      · have := runsL_range hr; omega
      · simp only [walk1, h0, ↓reduceIte] at hw ⊢
        exact evs_pre_r hw (ev_L h hr (pre_stuck hw) he)
  | p, .match_ x arms, q, s', c', .arm h, hr, hw, he => by
      have := atA_range h
      simp only [RunsS] at hr
      rcases hr with rfl | hr
      · omega
      · rw [walk1] at hw ⊢
        exact ev_A h hr hw he

theorem ev_A : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c' : Ctx} {x : V} {j : ℕ},
    AtA t a bs q s c' → RunsA σ x j a bs q → walkArms σ x j bs ≠ .stuck →
    (walk1 σ s ≠ .stuck → e ∈ (walk1 σ s).evs) → e ∈ (walkArms σ x j bs).evs
  | t, a, b :: bs, q, s, c', x, j, .here h, hr, hw, he => by
      have := atL_range h
      simp only [RunsA] at hr
      rcases hr with ⟨h0, hr⟩ | ⟨-, hr⟩
      · unfold walkArms at hw ⊢
        simp only [h0, ↓reduceIte] at hw ⊢
        exact ev_L h hr hw he
      · have := runsA_range hr; omega
  | t, a, b :: bs, q, s, c', x, j, .next h, hr, hw, he => by
      have := atA_range h
      simp only [RunsA] at hr
      rcases hr with ⟨-, hr⟩ | ⟨h0, hr⟩
      · have := runsL_range hr; omega
      · unfold walkArms at hw ⊢
        simp only [h0, ↓reduceIte] at hw ⊢
        exact ev_A h hr hw he
end

end Ev

/-! ## A function's body -/

variable {body : List Stmt} {es : List Ev} {vs : List V} {c : Ctx} {q : ℕ} {s : Stmt} {c' : Ctx}

/-- **Forward scope in a body**: on a path that returns, of a body that returns only at its end,
a top-level statement of the body, or of an arm a running position `y` lies in, runs. -/
theorem scope_body (hf : Fine body) (hw : walk σ body = .ret es vs) (hc : c.a = 0)
    (hq : AtL c 0 body q s c') {y : ℕ} (hy : RunsL σ 0 body y) (hin : c' = c ∨ (c'.a ≤ y ∧ y < c'.e)) :
    RunsL σ 0 body q :=
  scope_L hq (by omega) hf (by rw [hw]; exact Out.noConfusion) (hin.imp_right fun h ↦ ⟨y, hy, h⟩)

/-- **The events of a statement in scope are the path's.** -/
theorem scope_ev (hf : Fine body) (hw : walk σ body = .ret es vs) (hc : c.a = 0)
    (hq : AtL c 0 body q s c') {y : ℕ} (hy : RunsL σ 0 body y) (hin : c' = c ∨ (c'.a ≤ y ∧ y < c'.e))
    {e : Ev} (he : walk1 σ s ≠ .stuck → e ∈ (walk1 σ s).evs) : e ∈ es := by
  have := ev_L hq (scope_body hf hw hc hq hy hin) (by rw [hw]; exact Out.noConfusion) he
  rw [hw] at this
  exact this

/-- An atom in scope is an event of the path. -/
theorem scope_atom {a : Atom} (hf : Fine body) (hw : walk σ body = .ret es vs) (hc : c.a = 0)
    (hq : AtL c 0 body q (.atom a) c') {y : ℕ} (hy : RunsL σ 0 body y)
    (hin : c' = c ∨ (c'.a ≤ y ∧ y < c'.e)) : Ev.atom a ∈ es :=
  scope_ev hf hw hc hq hy hin fun _ ↦ List.mem_singleton_self _

/-- A call in scope is a call of the path. -/
theorem scope_call {f : FnId} {args rets : List V} (hf : Fine body) (hw : walk σ body = .ret es vs)
    (hc : c.a = 0) (hq : AtL c 0 body q (.call f args rets) c') {y : ℕ} (hy : RunsL σ 0 body y)
    (hin : c' = c ∨ (c'.a ≤ y ∧ y < c'.e)) : Ev.call f args rets ∈ es :=
  scope_ev hf hw hc hq hy hin fun _ ↦ List.mem_singleton_self _

end

end LeanVM.Guest.BytecodeLevel.CompletenessCerts
