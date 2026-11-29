/-
  LeanVM.Compiler.StoresNamed

  The check that a function's loads not designated reads store a value named before them, on
  every path: the read designation a heap certificate is checked against.
-/

module

public import LeanVM.Compiler.Map
public import LeanVM.Core.Memory.ModedCompose

/-!
# Stores of named values

A heap certificate names some `load`s as reads (each with a witness that its cell is written
before it) and treats the others as stores. `Tree.Moded` asks a written cell of every load whose
value is not named before it (`NamedBy`), so a load the certificate treats as a store must have its
value named before it, on every path.

`storesNamedB isRead f`: one pass over the body keeping the values surely named (`VMap Unit`):
the parameters, then each statement's events' names (`stepN`); a branch's blocks start from the
state before it with its condition named and the pass goes on with that state; a `load d p off`
that `isRead d p off` does not designate a read needs `d` named. `storesNamedB_sound`: on a path
the body returns along, every load not designated a read has its value named before it.
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The check -/

/-- The values `vs` added. -/
def nameAll (N : VMap Unit) (vs : List V) : VMap Unit := vs.foldl (fun N v => N.insert v ()) N

/-- The values named once a statement's events ran. -/
def stepN (N : VMap Unit) : Stmt → VMap Unit
  | .atom a => nameAll N (atomNames a)
  | .ite c _ _ => N.insert c ()
  | .match_ .. => N
  | .call _ args rets => nameAll N (args ++ rets)
  | .callIf c _ args => nameAll (N.insert c ()) args
  | .dispatch _ _ args rets => nameAll N (args ++ rets)
  | .ret _ => N

mutual
/-- A statement's loads not designated reads store named values, `N` named before it. -/
def storesS (isRead : V → V → ℕ → Bool) (N : VMap Unit) : Stmt → Bool
  | .atom (.load d p off) => isRead d p off || N.contains d
  | .atom _ => true
  | .ite c z n => storesL isRead (N.insert c ()) z && storesL isRead (N.insert c ()) n
  | .match_ _ arms => storesArms isRead N arms
  | .call .. => true
  | .callIf .. => true
  | .dispatch .. => true
  | .ret _ => true

/-- A block's. -/
def storesL (isRead : V → V → ℕ → Bool) : VMap Unit → List Stmt → Bool
  | _, [] => true
  | N, s :: ss => storesS isRead N s && storesL isRead (stepN N s) ss

/-- Each arm's. -/
def storesArms (isRead : V → V → ℕ → Bool) (N : VMap Unit) : List (List Stmt) → Bool
  | [] => true
  | a :: as => storesL isRead N a && storesArms isRead N as
end

/-- **The check**: every `load` of `f` that `isRead` does not designate a read stores a value
named before it. -/
def storesNamedB (isRead : V → V → ℕ → Bool) (f : Fn) : Bool :=
  storesL isRead (nameAll {} f.params) f.body

/-! ## Soundness -/

theorem contains_insert (N : VMap Unit) (k v : V) :
    (N.insert k ()).contains v = true ↔ v = k ∨ N.contains v = true := by
  unfold KMap.contains
  rw [KMap.get?_insert]
  by_cases h : v = k <;> simp [h]

theorem contains_nameAll : ∀ (vs : List V) (N : VMap Unit) (v : V),
    (nameAll N vs).contains v = true ↔ v ∈ vs ∨ N.contains v = true
  | [], N, v => by simp [nameAll]
  | x :: xs, N, v => by
    have := contains_nameAll xs (N.insert x ()) v
    simp only [nameAll, List.foldl_cons] at this ⊢
    rw [this, contains_insert, List.mem_cons]
    tauto

theorem namedBy_append {params : List V} {pre : List Ev} {v : V} (h : NamedBy params pre v)
    (more : List Ev) : NamedBy params (pre ++ more) v :=
  h.imp_right fun ⟨e, he, hv⟩ => ⟨e, List.mem_append_left _ he, hv⟩

/-- Every value of `N` is named by the parameters or the events `pre`. -/
def NInv (N : VMap Unit) (params : List V) (pre : List Ev) : Prop :=
  ∀ v, N.contains v = true → NamedBy params pre v

theorem NInv.append {N : VMap Unit} {params : List V} {pre : List Ev} (h : NInv N params pre)
    (more : List Ev) : NInv N params (pre ++ more) := fun v hv => namedBy_append (h v hv) more

theorem NInv.nameAll {N : VMap Unit} {params : List V} {pre : List Ev} (h : NInv N params pre)
    {vs : List V} {es : List Ev} (hvs : ∀ v ∈ vs, ∃ e ∈ es, v ∈ e.names) :
    NInv (LeanVM.Compiler.nameAll N vs) params (pre ++ es) := by
  intro v hv
  rcases (contains_nameAll vs N v).mp hv with hv | hv
  · obtain ⟨e, he, hn⟩ := hvs v hv
    exact Or.inr ⟨e, List.mem_append_right _ he, hn⟩
  · exact namedBy_append (h v hv) es

theorem NInv.insert {N : VMap Unit} {params : List V} {pre : List Ev} (h : NInv N params pre)
    {c : V} {es : List Ev} (hc : ∃ e ∈ es, c ∈ e.names) : NInv (N.insert c ()) params (pre ++ es) := by
  intro v hv
  rcases (contains_insert N c v).mp hv with rfl | hv
  · obtain ⟨e, he, hn⟩ := hc
    exact Or.inr ⟨e, List.mem_append_right _ he, hn⟩
  · exact namedBy_append (h v hv) es

section Sound

variable {isRead : V → V → ℕ → Bool} {params : List V} {σ : Val}

/-- **Every load of `es` after `pre` not designated a read has its value named before it.** -/
def GoodEvs (isRead : V → V → ℕ → Bool) (params : List V) (pre es : List Ev) : Prop :=
  ∀ pre1 d p off rest, es = pre1 ++ .atom (.load d p off) :: rest → isRead d p off = false →
    NamedBy params (pre ++ pre1) d

theorem goodEvs_nil (pre : List Ev) : GoodEvs isRead params pre [] := fun pre1 _ _ _ _ h => by
  cases pre1 <;> cases h

theorem goodEvs_single {pre : List Ev} {e : Ev}
    (h : ∀ d p off, e = .atom (.load d p off) → isRead d p off = false → NamedBy params pre d) :
    GoodEvs isRead params pre [e] := fun pre1 d p off rest he hr => by
  rcases pre1 with _ | ⟨x, pre1⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    simpa using h d p off he.1 hr
  · simp only [List.cons_append, List.cons.injEq] at he
    cases pre1 <;> cases he.2

theorem goodEvs_append {pre es1 es2 : List Ev} (h1 : GoodEvs isRead params pre es1)
    (h2 : GoodEvs isRead params (pre ++ es1) es2) : GoodEvs isRead params pre (es1 ++ es2) := by
  intro pre1 d p off rest h hr
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2'⟩ | ⟨c', rfl, h1'⟩
  · simpa [List.append_assoc] using h2 a' d p off rest h2' hr
  · rcases c' with _ | ⟨x, c''⟩
    · simp only [List.nil_append] at h1'
      simpa using h2 [] d p off rest h1'.symm hr
    · simp only [List.cons_append, List.cons.injEq] at h1'
      obtain ⟨rfl, -⟩ := h1'
      exact h1 pre1 d p off c'' rfl hr

/-- The events of an outcome that does not get stuck. -/
def outEvs : Out → Option (List Ev)
  | .fall es => some es
  | .ret es _ => some es
  | .stuck => none

theorem outEvs_pre (es0 : List Ev) : ∀ o : Out, outEvs (o.pre es0) = (outEvs o).map (es0 ++ ·)
  | .fall _ => rfl
  | .ret _ _ => rfl
  | .stuck => rfl

theorem pick_evs {x : V} {args rets : List V} {es : List Ev} :
    ∀ (fs : List String) (j : ℕ), outEvs (pick σ x args rets j fs) = some es →
      ∃ f, pick σ x args rets j fs = .fall [.call f args rets]
  | [], _, h => by simp [pick, outEvs] at h
  | f :: fs, j, h => by
    unfold pick at h ⊢
    split_ifs at h ⊢ with hx
    · exact ⟨f, rfl⟩
    · exact pick_evs fs (j + 1) h

mutual
theorem walk1_stores : ∀ (s : Stmt) {N : VMap Unit} {pre es : List Ev}, storesS isRead N s = true →
    NInv N params pre → outEvs (walk1 σ s) = some es →
    GoodEvs isRead params pre es ∧ ∀ es', walk1 σ s = .fall es' → NInv (stepN N s) params (pre ++ es')
  | .atom a, N, pre, es, hs, hN, he => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodEvs_single fun d p off hd hr => ?_, fun es' h => ?_⟩
    · cases hd
      simp only [storesS, Bool.or_eq_true, hr, Bool.false_eq_true, false_or] at hs
      simpa using hN d hs
    · simp only [walk1, Out.fall.injEq] at h
      subst h
      exact hN.nameAll fun v hv => ⟨.atom a, List.mem_singleton_self _, hv⟩
  | .ite c z n, N, pre, es, hs, hN, he => by
    simp only [storesS, Bool.and_eq_true] at hs
    have hNc : NInv (N.insert c ()) params (pre ++ [.inK c]) :=
      hN.insert ⟨.inK c, List.mem_singleton_self _, List.mem_singleton_self _⟩
    have hb : ∀ es', outEvs (if σ c = 0 then walk σ z else walk σ n) = some es' →
        GoodEvs isRead params (pre ++ [.inK c]) es' := by
      intro es' h'
      by_cases h0 : σ c = 0
      · rw [ite_eq_left h0] at h'; exact walk_stores z hs.1 hNc h'
      · rw [ite_eq_right h0] at h'; exact walk_stores n hs.2 hNc h'
    rw [walk1, outEvs_pre] at he
    obtain ⟨es', h', rfl⟩ := Option.map_eq_some_iff.mp he
    refine ⟨goodEvs_append (goodEvs_single fun _ _ _ h _ => by cases h) (hb es' h'), fun es'' h => ?_⟩
    have : es'' = [.inK c] ++ es' := by
      rw [walk1] at h
      have := congrArg outEvs h
      rw [outEvs_pre, h'] at this
      simpa [outEvs] using this.symm
    subst this
    rw [← List.append_assoc]
    exact hNc.append es'
  | .match_ x arms, N, pre, es, hs, hN, he => by
    simp only [storesS] at hs
    rw [walk1] at he
    refine ⟨walkArms_stores x arms 0 hs hN he, fun es' _ => ?_⟩
    exact hN.append es'
  | .call f args rets, N, pre, es, _, hN, he => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodEvs_single (fun _ _ _ h _ => by cases h), fun es' h => ?_⟩
    simp only [walk1, Out.fall.injEq] at h
    subst h
    exact hN.nameAll fun v hv => ⟨.call f args rets, List.mem_singleton_self _, hv⟩
  | .callIf c f args, N, pre, es, _, hN, he => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    have hg : GoodEvs isRead params pre
        [.inK c, if σ c = 0 then .skip f args else .call f args []] := by
      have := goodEvs_append (isRead := isRead) (params := params) (pre := pre) (es1 := [.inK c])
        (goodEvs_single fun _ _ _ h _ => by cases h)
        (goodEvs_single (e := if σ c = 0 then .skip f args else .call f args []) fun _ _ _ h _ => by
          split_ifs at h)
      simpa using this
    refine ⟨hg, fun es' h => ?_⟩
    simp only [walk1, Out.fall.injEq] at h
    subst h
    have h1 := hN.insert (c := c) (es := [.inK c]) ⟨.inK c, List.mem_singleton_self _, List.mem_singleton_self _⟩
    have h2 := h1.nameAll (vs := args) (es := [if σ c = 0 then .skip f args else .call f args []])
      fun v hv => ⟨_, List.mem_singleton_self _, by split_ifs <;> simpa [Ev.names, Ev.uses] using hv⟩
    simpa [stepN] using h2
  | .dispatch x fs args rets, N, pre, es, _, hN, he => by
    rw [walk1] at he
    obtain ⟨f, hf⟩ := pick_evs fs 0 he
    rw [hf] at he
    simp only [outEvs, Option.some.injEq] at he
    subst he
    refine ⟨goodEvs_single (fun _ _ _ h _ => by cases h), fun es' h => ?_⟩
    rw [walk1, hf, Out.fall.injEq] at h
    subst h
    exact hN.nameAll fun v hv => ⟨.call f args rets, List.mem_singleton_self _, hv⟩
  | .ret vs, N, pre, es, _, _, he => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    exact ⟨goodEvs_nil pre, fun es' h => by simp [walk1] at h⟩

theorem walk_stores : ∀ (ss : List Stmt) {N : VMap Unit} {pre es : List Ev}, storesL isRead N ss = true →
    NInv N params pre → outEvs (walk σ ss) = some es → GoodEvs isRead params pre es
  | [], N, pre, es, _, _, he => by
    simp only [walk, outEvs, Option.some.injEq] at he
    subst he
    exact goodEvs_nil pre
  | s :: ss, N, pre, es, hs, hN, he => by
    simp only [storesL, Bool.and_eq_true] at hs
    rw [walk] at he
    cases h1 : walk1 σ s with
    | fall es1 =>
      rw [h1, Out.seq, outEvs_pre] at he
      obtain ⟨es2, h2, rfl⟩ := Option.map_eq_some_iff.mp he
      have hs1 := walk1_stores s hs.1 hN (by rw [h1]; rfl)
      exact goodEvs_append hs1.1 (walk_stores ss hs.2 (hs1.2 es1 h1) h2)
    | ret es1 vs =>
      rw [h1, Out.seq] at he
      exact (walk1_stores s hs.1 hN (by rw [h1]; exact he)).1
    | stuck =>
      rw [h1, Out.seq] at he
      simp [outEvs] at he

theorem walkArms_stores (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {N : VMap Unit} {pre es : List Ev},
    storesArms isRead N arms = true → NInv N params pre → outEvs (walkArms σ x j arms) = some es →
    GoodEvs isRead params pre es
  | [], _, N, pre, es, _, _, he => by simp [walkArms, outEvs] at he
  | a :: as, j, N, pre, es, hs, hN, he => by
    simp only [storesArms, Bool.and_eq_true] at hs
    rw [walkArms] at he
    split_ifs at he
    · exact walk_stores a hs.1 hN he
    · exact walkArms_stores x as (j + 1) hs.2 hN he
end

/-- **The check is sound**: on a path the body returns along, every `load` not designated a read
has its value named before it. -/
theorem storesNamedB_sound {f : Fn} (h : storesNamedB isRead f = true) {es : List Ev} {vs : List V}
    (hw : walk σ f.body = .ret es vs) :
    ∀ pre d p off rest, es = pre ++ .atom (.load d p off) :: rest → isRead d p off = false →
      NamedBy f.params pre d := by
  intro pre d p off rest he hr
  have h0 : NInv (nameAll {} f.params) f.params [] := fun v hv => by
    rcases (contains_nameAll f.params {} v).mp hv with hv | hv
    · exact Or.inl hv
    · simp [KMap.contains] at hv
  simpa using walk_stores f.body h h0 (by rw [hw]; rfl) pre d p off rest he hr

end Sound

end

end LeanVM.Compiler

/-- info: 'LeanVM.Compiler.storesNamedB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.storesNamedB_sound
