/-
  LeanVM.Guest.B1.Common.PathArms

  The atoms on a node's path, each with the `match` arms enclosing it: the arm's guard holds and its
  spine is on the path.
-/

module

public import LeanVM.Guest.Bridge.Pair

/-!
# Atoms in arms

`ctxBlock P gs ss` checks `P gs' a` for every atom `a` of `ss` at any depth, `gs'` the arms
enclosing it (each `(x, j, arm)`: arm `j` of a `match` on `x`) before `gs`. `walk_ctx`: an atom on
the path satisfies `P gs' a` for arms whose guards hold (`σ x = g^j`) and whose spines
(`Bridge.spine`) are on the path. So a check of the body by the kernel tells, of an atom on the
path, which arm it was taken in and what else that arm ran.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- An enclosing arm: the `match`'s value, the arm's index, its block. -/
abbrev ArmCtx := V × ℕ × List Stmt

mutual
/-- `P` of every atom of a statement, with the arms enclosing it. -/
def ctxStmt (P : List ArmCtx → Atom → Bool) (gs : List ArmCtx) : Stmt → Bool
  | .atom a => P gs a
  | .ite _ z n => ctxBlock P gs z && ctxBlock P gs n
  | .match_ x arms => ctxArms P gs x 0 arms
  | .call .. => true
  | .callIf .. => true
  | .dispatch .. => true
  | .ret _ => true

/-- `P` of every atom of a block, with the arms enclosing it. -/
def ctxBlock (P : List ArmCtx → Atom → Bool) (gs : List ArmCtx) : List Stmt → Bool
  | [] => true
  | s :: ss => ctxStmt P gs s && ctxBlock P gs ss

/-- `P` of every atom of arms `j ..` of a `match` on `x`. -/
def ctxArms (P : List ArmCtx → Atom → Bool) (gs : List ArmCtx) (x : V) : ℕ → List (List Stmt) → Bool
  | _, [] => true
  | j, a :: as => ctxBlock P ((x, j, a) :: gs) a && ctxArms P gs x (j + 1) as
end

variable {σ : Val}

/-- An arm `g` was taken on the events `E`: its guard holds and its spine is among `E`. -/
def ArmTaken (σ : Val) (E : List Ev) (g : ArmCtx) : Prop :=
  σ g.1 = ofK (addressOfIndex g.2.1) ∧ ∀ b ∈ Bridge.spine g.2.2, Ev.atom b ∈ E

theorem ArmTaken.mono {E E' : List Ev} {g : ArmCtx} (h : ArmTaken σ E g) (hE : E ⊆ E') : ArmTaken σ E' g :=
  ⟨h.1, fun b hb ↦ hE (h.2 b hb)⟩

/-- An atom of a sequence's events is among its first part's, all of which are among the
sequence's, or among its second's likewise. -/
theorem mem_evs_seq {e : Ev} : ∀ {o k : Out}, e ∈ (o.seq k).evs →
    (e ∈ o.evs ∧ o.evs ⊆ (o.seq k).evs) ∨ (e ∈ k.evs ∧ k.evs ⊆ (o.seq k).evs)
  | .fall es, .fall es', h | .fall es, .ret es' _, h => by
    simp only [Out.seq, Out.pre, Out.evs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl ⟨h, fun _ h ↦ List.mem_append_left _ h⟩
    · exact .inr ⟨h, fun _ h ↦ List.mem_append_right _ h⟩
  | .fall _, .stuck, h => by simp [Out.seq, Out.pre, Out.evs] at h
  | .ret _ _, _, h => .inl ⟨h, fun _ h ↦ h⟩
  | .stuck, _, h => by simp [Out.seq, Out.evs] at h

theorem mem_evs_pre {e : Ev} {es : List Ev} : ∀ {o : Out}, e ∈ (o.pre es).evs →
    e ∈ es ∨ (e ∈ o.evs ∧ o.evs ⊆ (o.pre es).evs)
  | .fall _, h | .ret _ _, h => by
    simp only [Out.pre, Out.evs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h, fun _ h ↦ List.mem_append_right _ h⟩
  | .stuck, h => by simp [Out.pre, Out.evs] at h

/-- A `match` with events ran an arm whose guard holds. -/
theorem walkArms_taken (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ), (walkArms σ x j arms).evs ≠ [] →
    ∃ k a, arms[k]? = some a ∧ σ x = ofK (addressOfIndex (j + k)) ∧ walk σ a = walkArms σ x j arms
  | [], _, h => by simp [walkArms, Out.evs] at h
  | a :: as, j, h => by
    rw [walkArms] at h ⊢
    split at h
    · rename_i hx
      exact ⟨0, a, rfl, by simpa using hx, by simp only [hx, ↓reduceIte]⟩
    · rename_i hx
      obtain ⟨k, b, hb, hk, hw⟩ := walkArms_taken x as (j + 1) h
      exact ⟨k + 1, b, by simpa using hb, by rw [show j + (k + 1) = j + 1 + k by omega]; exact hk,
        by simp only [hx, ↓reduceIte]; exact hw⟩

/-- A block with events has its spine among them. -/
theorem spine_on_evs {ss : List Stmt} (h : (walk σ ss).evs ≠ []) :
    ∀ b ∈ Bridge.spine ss, Ev.atom b ∈ (walk σ ss).evs := by
  cases hw : walk σ ss with
  | fall es => exact Bridge.spine_on_fall ss hw
  | ret es vs => exact Bridge.spine_on_path ss hw
  | stuck => rw [hw] at h; simp [Out.evs] at h

/-- A `dispatch` sets up a call and no atom. -/
theorem pick_noAtom {x : V} {args rets : List V} {a : Atom} :
    ∀ (fs : List FnId) (j : ℕ), Ev.atom a ∉ (pick σ x args rets j fs).evs
  | [], _ => by simp [pick, Out.evs]
  | f :: fs, j => by
    unfold pick
    split
    · simp [Out.evs]
    · exact pick_noAtom fs (j + 1)


variable {P : List ArmCtx → Atom → Bool}

/-- The conclusion of `walk_ctx` on the events `E`: `P` holds of `a` in arms each enclosing, or taken on `E`. -/
def CtxOn (P : List ArmCtx → Atom → Bool) (σ : Val) (gs : List ArmCtx) (E : List Ev) (a : Atom) : Prop :=
  ∃ gs', P gs' a = true ∧ ∀ g ∈ gs', g ∈ gs ∨ ArmTaken σ E g

theorem CtxOn.mono {gs : List ArmCtx} {E E' : List Ev} {a : Atom} (h : CtxOn P σ gs E a) (hE : E ⊆ E') :
    CtxOn P σ gs E' a :=
  let ⟨gs', hp, hg⟩ := h
  ⟨gs', hp, fun g hg' ↦ (hg g hg').imp_right fun t ↦ t.mono hE⟩

mutual
/-- **An atom on the path satisfies `P` in its arms**, each enclosing one or taken. -/
theorem walk_ctx : ∀ (ss : List Stmt) (gs : List ArmCtx), ctxBlock P gs ss = true →
    ∀ a, Ev.atom a ∈ (walk σ ss).evs → CtxOn P σ gs (walk σ ss).evs a
  | [], _, _, a, ha => by simp [walk, Out.evs] at ha
  | s :: ss, gs, h, a, ha => by
    rw [ctxBlock, Bool.and_eq_true] at h
    rw [walk] at ha ⊢
    rcases mem_evs_seq ha with ⟨ha1, hs⟩ | ⟨ha2, hs⟩
    · exact (walk1_ctx s gs h.1 a ha1).mono hs
    · exact (walk_ctx ss gs h.2 a ha2).mono hs

/-- `walk_ctx` for a statement. -/
theorem walk1_ctx : ∀ (s : Stmt) (gs : List ArmCtx), ctxStmt P gs s = true →
    ∀ a, Ev.atom a ∈ (walk1 σ s).evs → CtxOn P σ gs (walk1 σ s).evs a
  | .atom b, gs, h, a, ha => by
    simp only [walk1, Out.evs, List.mem_singleton, Ev.atom.injEq] at ha
    subst ha
    exact ⟨gs, h, fun g hg ↦ .inl hg⟩
  | .ite c z n, gs, h, a, ha => by
    rw [ctxStmt, Bool.and_eq_true] at h
    rw [walk1] at ha ⊢
    rcases mem_evs_pre ha with ha | ⟨ha, hs⟩
    · simp at ha
    · split at ha
      · rename_i hc
        have := walk_ctx z gs h.1 a ha
        simp only [hc, ↓reduceIte] at hs ⊢
        exact this.mono hs
      · rename_i hc
        have := walk_ctx n gs h.2 a ha
        simp only [hc, ↓reduceIte] at hs ⊢
        exact this.mono hs
  | .match_ x arms, gs, h, a, ha => by
    rw [ctxStmt] at h
    rw [walk1] at ha ⊢
    exact walkArms_ctx x arms 0 gs h a ha
  | .call .., _, _, a, ha => by simp [walk1, Out.evs] at ha
  | .callIf c f args, _, _, a, ha => by
    simp only [walk1, Out.evs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha
    · cases ha
    · split at ha <;> cases ha
  | .dispatch x fs args rets, _, _, a, ha => by
    rw [walk1] at ha
    exact absurd ha (pick_noAtom fs 0)
  | .ret _, _, _, a, ha => by simp [walk1, Out.evs] at ha

/-- `walk_ctx` for the arms of a `match`. -/
theorem walkArms_ctx (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) (gs : List ArmCtx), ctxArms P gs x j arms = true →
    ∀ a, Ev.atom a ∈ (walkArms σ x j arms).evs → CtxOn P σ gs (walkArms σ x j arms).evs a
  | [], _, _, _, a, ha => by simp [walkArms, Out.evs] at ha
  | b :: bs, j, gs, h, a, ha => by
    rw [ctxArms, Bool.and_eq_true] at h
    rw [walkArms] at ha ⊢
    split at ha
    · rename_i hx
      simp only [hx, ↓reduceIte]
      have hne : (walk σ b).evs ≠ [] := fun h0 ↦ by rw [h0] at ha; simp at ha
      obtain ⟨gs', hp, hg⟩ := walk_ctx b ((x, j, b) :: gs) h.1 a ha
      refine ⟨gs', hp, fun g hg' ↦ ?_⟩
      rcases hg g hg' with hg'' | ht
      · rcases List.mem_cons.mp hg'' with rfl | hg''
        · exact .inr ⟨hx, spine_on_evs hne⟩
        · exact .inl hg''
      · exact .inr ht
    · rename_i hx
      simp only [hx, ↓reduceIte]
      exact walkArms_ctx x bs (j + 1) gs h.2 a ha
end


end
end LeanVM.Guest.B1
