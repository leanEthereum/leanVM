/-
  LeanVM.Compiler.Complete.RetempSteps

  Re-choosing the temporaries keeps every step of a run but the temporaries' values: so a run that
  is moded, whose heap hint runs are within the memory and whose dynamic `HeapBuf` sizes are powers
  of `g`, is so at every choice of its temporaries.
-/

module

public import LeanVM.Compiler.Complete.ExecSpec
public import LeanVM.Core.Memory.ModedCompose

/-!
# Steps of a re-chosen run

`StepAlike s' s`: the same instance, parameters, events before and event, the valuations agreeing
on the event's values. `steps_retemp`: in a program whose temporaries are fresh, the steps of a
re-chosen tree are alike, one by one, to the tree's. Alike steps are moded alike
(`moded_of_alike`), and have the same heap hint runs (`heapRunsIn_of_alike`) and dynamic sizes
(`dynBufsPow_of_alike`). `steps_of_allAt`: a property of the path events of every node holds at
every step.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-- **Two steps alike off the temporaries**: the same instance, parameters, events before and
event, the valuations agreeing on the event's values. -/
def StepAlike (s' s : Step) : Prop :=
  s'.id = s.id ∧ s'.params = s.params ∧ s'.pre = s.pre ∧ s'.ev = s.ev ∧
    ∀ v ∈ s.ev.uses, s'.σ v = s.σ v

theorem StepAlike.refl (s : Step) : StepAlike s s := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem StepAlike.symm {s' s : Step} (h : StepAlike s' s) : StepAlike s s' :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, fun v hv =>
    (h.2.2.2.2 v (by rw [h.2.2.2.1] at hv; exact hv)).symm⟩

theorem StepAlike.trans {s'' s' s : Step} (h1 : StepAlike s'' s') (h2 : StepAlike s' s) :
    StepAlike s'' s :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    fun v hv => (h1.2.2.2.2 v (by rw [h2.2.2.2.1]; exact hv)).trans (h2.2.2.2.2 v hv)⟩

/-! ## Lists of alike steps -/

theorem alike_refl : ∀ L : List Step, List.Forall₂ StepAlike L L
  | [] => .nil
  | s :: L => .cons (StepAlike.refl s) (alike_refl L)

theorem alike_refl2 : ∀ L : List (List Step), List.Forall₂ (List.Forall₂ StepAlike) L L
  | [] => .nil
  | l :: L => .cons (alike_refl l) (alike_refl2 L)

theorem alike_symm : ∀ {L' L : List Step}, List.Forall₂ StepAlike L' L → List.Forall₂ StepAlike L L'
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons h.symm (alike_symm t)

theorem alike_trans : ∀ {L'' L' L : List Step}, List.Forall₂ StepAlike L'' L' →
    List.Forall₂ StepAlike L' L → List.Forall₂ StepAlike L'' L
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h t, .cons h' t' => .cons (h.trans h') (alike_trans t t')

theorem alike_append : ∀ {A' A : List Step}, List.Forall₂ StepAlike A' A → ∀ {B' B : List Step},
    List.Forall₂ StepAlike B' B → List.Forall₂ StepAlike (A' ++ B') (A ++ B)
  | _, _, .nil, _, _, h2 => h2
  | _, _, .cons h t, _, _, h2 => .cons h (alike_append t h2)

theorem alike_take : ∀ (n : ℕ) {L' L : List Step}, List.Forall₂ StepAlike L' L →
    List.Forall₂ StepAlike (L'.take n) (L.take n)
  | 0, _, _, _ => by simp only [List.take_zero]; exact .nil
  | _ + 1, _, _, .nil => by simp only [List.take_nil]; exact .nil
  | n + 1, _, _, .cons h t => by simp only [List.take_succ_cons]; exact .cons h (alike_take n t)

theorem alike_exists : ∀ {L' L : List Step}, List.Forall₂ StepAlike L' L → ∀ {s : Step}, s ∈ L →
    ∃ s' ∈ L', StepAlike s' s
  | _, _, .nil, _, hs => absurd hs List.not_mem_nil
  | _, _, .cons h t, _, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨s', hs', h'⟩ := alike_exists t hs
      exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩

theorem alike_get : ∀ {L' L : List Step}, List.Forall₂ StepAlike L' L → ∀ (i : ℕ) {s' : Step},
    L'[i]? = some s' → ∃ s, L[i]? = some s ∧ StepAlike s' s
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h t, 0, _, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    exact ⟨_, rfl, h⟩
  | _, _, .cons _ t, i + 1, _, he => by
    simp only [List.getElem?_cons_succ] at he ⊢
    exact alike_get t i he

theorem headD_alike : ∀ {kss' kss : List (List Step)}, List.Forall₂ (List.Forall₂ StepAlike) kss' kss →
    List.Forall₂ StepAlike (kss'.headD []) (kss.headD [])
  | _, _, .nil => .nil
  | _, _, .cons h _ => h

theorem tail_alike : ∀ {kss' kss : List (List Step)}, List.Forall₂ (List.Forall₂ StepAlike) kss' kss →
    List.Forall₂ (List.Forall₂ StepAlike) kss'.tail kss.tail
  | _, _, .nil => .nil
  | _, _, .cons _ t => t

/-! ## The values a step's facts name -/

/-- A heap hint destination's pointer is a value the hint names. -/
theorem heapDest_uses {h : Hint} {p : V} {off len : ℕ} (hd : Memory.Hint.heapDest h = some (p, off, len)) :
    p ∈ hintUses h := by
  unfold Memory.Hint.heapDest at hd
  split at hd <;> simp_all [hintUses, destUses]

/-- A heap hint run's pointer is a value the hint names. -/
theorem hintHeapRun_uses {h : Hint} {p : V} {off len : ℕ} (hd : hintHeapRun h = some (p, off, len)) :
    p ∈ hintUses h := by
  unfold hintHeapRun at hd
  split at hd
  · simp_all [hintUses, destUses]
  · exact heapDest_uses hd

section Alike

variable {ss' ss : List Step}

theorem named_alike {s' s : Step} (h : StepAlike s' s) (v : V) : s'.Named v ↔ s.Named v := by
  unfold Step.Named
  rw [h.2.1, h.2.2.1]

theorem namedIn_alike (h : List.Forall₂ StepAlike ss' ss) {id : List ℕ} {params : List V} {v : V}
    (hn : NamedIn ss id params v) : NamedIn ss' id params v := by
  rcases hn with hn | ⟨s, hs, hid, hv⟩
  · exact Or.inl hn
  · obtain ⟨s', hs', ha⟩ := alike_exists h hs
    exact Or.inr ⟨s', hs', ha.1.trans hid, by rw [ha.2.2.2.1]; exact hv⟩

theorem cellAt_alike {s' s : Step} (h : StepAlike s' s) {p : V} (hp : p ∈ s.ev.uses) (off : ℕ) :
    LeanVM.Core.Memory.cellAt s'.σ p off = LeanVM.Core.Memory.cellAt s.σ p off := by
  unfold LeanVM.Core.Memory.cellAt
  rw [h.2.2.2.2 p hp]

theorem writes_alike {s' s : Step} (h : StepAlike s' s) {x : K} (hw : s.Writes x) : s'.Writes x := by
  have he := h.2.2.2.1
  unfold Step.Writes at hw ⊢
  rw [he]
  cases hs : s.ev with
  | atom a =>
    rw [hs] at hw
    cases a with
    | load d p off =>
      obtain ⟨hn, rfl⟩ := hw
      exact ⟨(named_alike h d).mpr hn,
        (cellAt_alike h (by rw [hs]; simp [Ev.uses, atomUses]) off).symm⟩
    | hint hh =>
      obtain ⟨p, off, len, hd, k, hk, rfl⟩ := hw
      exact ⟨p, off, len, hd, k, hk, (cellAt_alike h (by rw [hs]; exact heapDest_uses hd) _).symm⟩
    | _ => exact hw.elim
  | _ => rw [hs] at hw; exact hw.elim

theorem written_alike (h : List.Forall₂ StepAlike ss' ss) {x : K} (hw : Written ss x) : Written ss' x := by
  rcases hw with h0 | h1 | ⟨s, hs, hws⟩ | ⟨s, hs, p, run, k, hev, hk, hn, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · obtain ⟨s', hs', ha⟩ := alike_exists h hs
    exact Or.inr (Or.inr (Or.inl ⟨s', hs', writes_alike ha hws⟩))
  · obtain ⟨s', hs', ha⟩ := alike_exists h hs
    refine Or.inr (Or.inr (Or.inr ⟨s', hs', p, run, k, ha.2.2.2.1.trans hev, hk, ?_, ?_⟩))
    · rw [ha.1, ha.2.1]; exact namedIn_alike h hn
    · exact (cellAt_alike ha (by rw [hev]; simp [Ev.uses, atomUses]) k).symm

/-- **Alike steps are moded alike** after alike steps. -/
theorem stepModed_alike {s' s : Step} (h : StepAlike s' s) (hss : List.Forall₂ StepAlike ss' ss)
    (hm : s.Moded ss) : s'.Moded ss' where
  load d p off he hn := by
    have he' := h.2.2.2.1.symm.trans he
    rw [cellAt_alike h (by rw [he']; simp [Ev.uses, atomUses]) off]
    exact written_alike hss (hm.load d p off he' fun hn' => hn ((named_alike h d).mpr hn'))
  bits p off len nbits floor dst he k hk := by
    have he' := h.2.2.2.1.symm.trans he
    rw [cellAt_alike h (by rw [he']; simp [Ev.uses, atomUses, hintUses, destUses]) _]
    exact written_alike hss (hm.bits p off len nbits floor dst he' k hk)
  mulL d a b he hn := by
    have he' := h.2.2.2.1.symm.trans he
    rw [h.2.2.2.2 b (by rw [he']; simp [Ev.uses, atomUses])]
    exact hm.mulL d a b he' fun hn' => hn ((named_alike h a).mpr hn')
  mulR d a b he hn := by
    have he' := h.2.2.2.1.symm.trans he
    rw [h.2.2.2.2 a (by rw [he']; simp [Ev.uses, atomUses])]
    exact hm.mulR d a b he' fun hn' => hn ((named_alike h b).mpr hn')

end Alike

variable {P : Core.Program}

/-- **A tree whose steps are alike to a moded tree's is moded.** -/
theorem moded_of_alike {T' T : Tree} (h : List.Forall₂ StepAlike (T'.steps P []) (T.steps P []))
    (hm : T.Moded P) : T'.Moded P := by
  intro i s' hs'
  obtain ⟨s, hs, ha⟩ := alike_get h i hs'
  exact stepModed_alike ha (alike_take i h) (hm i s hs)

/-- **Alike steps have the same heap hint runs.** -/
theorem heapRunsIn_of_alike {T' T : Tree} {N : ℕ}
    (h : List.Forall₂ StepAlike (T'.steps P []) (T.steps P [])) (hr : HeapRunsIn P T N) :
    HeapRunsIn P T' N := by
  intro s' hs' hh he p off len hd
  obtain ⟨s, hs, ha⟩ := alike_exists (alike_symm h) hs'
  obtain ⟨b, hb, hle⟩ := hr s hs hh (ha.2.2.2.1.trans he) p off len hd
  refine ⟨b, ?_, hle⟩
  rw [← ha.2.2.2.2 p (by rw [he]; exact hintHeapRun_uses hd)]
  exact hb

/-- **Alike steps have the same dynamic `HeapBuf` sizes.** -/
theorem dynBufsPow_of_alike {T' T : Tree} (h : List.Forall₂ StepAlike (T'.steps P []) (T.steps P []))
    (hd : DynBufsPow P T) : DynBufsPow P T' := by
  intro s' hs' d sz he
  obtain ⟨s, hs, ha⟩ := alike_exists (alike_symm h) hs'
  obtain ⟨e, he1, he2⟩ := hd s hs d sz (ha.2.2.2.1.trans he)
  refine ⟨e, he1, ?_⟩
  rw [← ha.2.2.2.2 sz (by rw [he]; simp [Ev.uses, atomUses, hintUses])]
  exact he2

/-! ## The steps of a re-chosen tree -/

/-- A path event's values are values the body names. -/
theorem pathEvs_uses {fn : Fn} {σ : Val} {e : Ev} (he : e ∈ pathEvs σ fn.body) {v : V}
    (hv : v ∈ e.uses) : v ∈ Stmt.usesList fn.body := by
  have hw := walk_within (σ := σ) fn.body
  unfold pathEvs at he
  cases h : walk σ fn.body with
  | fall es => rw [h] at hw he; exact hw.1 e he v hv
  | ret es vs => rw [h] at hw he; exact hw.1 e he v hv
  | stuck => rw [h] at he; exact absurd he List.not_mem_nil

/-- Woven steps alike, from alike callees' steps and valuations agreeing on the events' values. -/
theorem weave_alike (id : List ℕ) (params : List V) {σ' σ : Val} :
    ∀ (es pre : List Ev) {kss' kss : List (List Step)}, List.Forall₂ (List.Forall₂ StepAlike) kss' kss →
      (∀ e ∈ es, ∀ v ∈ e.uses, σ' v = σ v) →
      List.Forall₂ StepAlike (weave id σ' params es pre kss') (weave id σ params es pre kss)
  | [], _, _, _, _, _ => by simp only [weave]; exact .nil
  | e :: es, pre, kss', kss, hk, hu => by
    have hs : StepAlike ⟨id, σ', params, pre, e⟩ ⟨id, σ, params, pre, e⟩ :=
      ⟨rfl, rfl, rfl, rfl, fun v hv => hu e List.mem_cons_self v hv⟩
    have hu' : ∀ e' ∈ es, ∀ v ∈ e'.uses, σ' v = σ v := fun e' he' => hu e' (List.mem_cons_of_mem _ he')
    simp only [weave]
    cases hc : e.call? with
    | some _ =>
      exact alike_append (headD_alike hk)
        (.cons hs (weave_alike id params es (pre ++ [e]) (tail_alike hk) hu'))
    | none => exact .cons hs (weave_alike id params es (pre ++ [e]) hk hu')

variable {fs : String → ℕ} {ν : ℕ → String → Val → V → E}

mutual
/-- **The steps of a re-chosen tree are alike to the tree's**, one by one. -/
theorem steps_retemp (hF : P.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ) (id : List ℕ),
    List.Forall₂ StepAlike ((t.retemp P fs ν pos).steps P id) (t.steps P id)
  | .node f σ bufs kids, pos, id => by
    rw [retemp_node]
    simp only [Tree.steps]
    cases hf : P.find? f with
    | none => exact .nil
    | some fn =>
      have hp : pathEvs (retempVal P ν pos.1 f σ) fn.body = pathEvs σ fn.body := by
        unfold pathEvs
        rw [walk_retemp hF hf]
      dsimp only
      rw [hp]
      exact weave_alike id fn.params _ [] (stepsKids_retempKids hF kids _ id 0)
        fun e he v hv => retempVal_uses hF hf (pathEvs_uses he hv)
  | .phantom .., pos, id => by rw [retemp_phantom]; exact alike_refl _

/-- `steps_retemp` for the callees. -/
theorem stepsKids_retempKids (hF : P.Fresh) : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (id : List ℕ)
    (c : ℕ), List.Forall₂ (List.Forall₂ StepAlike) (Tree.stepsKids P id c (Tree.retempKids P fs ν ps ks))
      (Tree.stepsKids P id c ks)
  | [], ps, id, c => by rw [retempKids_nil]; exact alike_refl2 _
  | k :: ks, [], id, c => by rw [Tree.retempKids]; exact alike_refl2 _
  | k :: ks, p :: ps, id, c => by
    rw [retempKids_cons]
    simp only [Tree.stepsKids]
    exact .cons (steps_retemp hF k p (id ++ [c])) (stepsKids_retempKids hF ks ps id (c + 1))
end

/-- **Two re-choices of a tree have alike steps.** -/
theorem steps_retemp2 (hF : P.Fresh) (t : Tree) (pos : ℕ × ℕ) (ν' : ℕ → String → Val → V → E) :
    List.Forall₂ StepAlike ((t.retemp P fs ν pos).steps P []) ((t.retemp P fs ν' pos).steps P []) :=
  alike_trans (steps_retemp hF t pos []) (alike_symm (steps_retemp hF t pos []))

/-! ## Every step from every node -/

theorem mem_weave {id : List ℕ} {σ : Val} {params : List V} :
    ∀ {es pre : List Ev} {kss : List (List Step)} {s : Step}, s ∈ weave id σ params es pre kss →
      (s.σ = σ ∧ s.ev ∈ es) ∨ ∃ l ∈ kss, s ∈ l
  | [], _, _, _, h => by simp [weave] at h
  | e :: es, pre, kss, s, h => by
    simp only [weave] at h
    cases hc : e.call? with
    | some _ =>
      simp only [hc, List.mem_append, List.mem_cons] at h
      rcases h with h | rfl | h
      · cases kss with
        | nil => simp at h
        | cons l kss => exact Or.inr ⟨l, List.mem_cons_self, h⟩
      · exact Or.inl ⟨rfl, List.mem_cons_self⟩
      · rcases mem_weave h with ⟨h1, h2⟩ | ⟨l, hl, hs⟩
        · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h2⟩
        · exact Or.inr ⟨l, List.mem_of_mem_tail hl, hs⟩
    | none =>
      simp only [hc, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl ⟨rfl, List.mem_cons_self⟩
      · rcases mem_weave h with ⟨h1, h2⟩ | ⟨l, hl, hs⟩
        · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h2⟩
        · exact Or.inr ⟨l, hl, hs⟩

section AllAt

variable {C : Type} {kid : C → Tree → ℕ → C} {p : C → Tree → Prop} {R : Val → Ev → Prop}

mutual
/-- **A property of every node's path events holds at every step.** -/
theorem steps_of_allAt
    (hR : ∀ c f σ bufs kids fn, p c (.node f σ bufs kids) → P.find? f = some fn →
      ∀ e ∈ pathEvs σ fn.body, R σ e) :
    ∀ (c : C) (t : Tree) (id : List ℕ), t.AllAt kid p c → ∀ s ∈ t.steps P id, R s.σ s.ev
  | c, .node f σ bufs kids, id, hA, s, hs => by
    simp only [Tree.AllAt] at hA
    simp only [Tree.steps] at hs
    cases hf : P.find? f with
    | none => simp [hf] at hs
    | some fn =>
      simp only [hf] at hs
      rcases mem_weave hs with ⟨h1, h2⟩ | ⟨l, hl, hsl⟩
      · rw [h1]; exact hR c f σ bufs kids fn hA.1 hf s.ev h2
      · exact stepsKids_of_allAt hR _ 0 kids id 0 hA.2 l hl s hsl
  | _, .phantom .., _, _, s, hs => by simp [Tree.steps] at hs

/-- `steps_of_allAt` for the callees. -/
theorem stepsKids_of_allAt
    (hR : ∀ c f σ bufs kids fn, p c (.node f σ bufs kids) → P.find? f = some fn →
      ∀ e ∈ pathEvs σ fn.body, R σ e) :
    ∀ (k : ℕ → C) (i : ℕ) (ks : List Tree) (id : List ℕ) (c0 : ℕ), Tree.AllKidsAt kid p k i ks →
      ∀ l ∈ Tree.stepsKids P id c0 ks, ∀ s ∈ l, R s.σ s.ev
  | _, _, [], _, _, _, l, hl, _, _ => by simp [Tree.stepsKids] at hl
  | k, i, t :: ts, id, c0, hA, l, hl, s, hs => by
    simp only [Tree.AllKidsAt] at hA
    simp only [Tree.stepsKids, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact steps_of_allAt hR (k i) t (id ++ [c0]) hA.1 s hs
    · exact stepsKids_of_allAt hR k (i + 1) ts id (c0 + 1) hA.2 l hl s hs
end

end AllAt

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.moded_of_alike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.moded_of_alike
