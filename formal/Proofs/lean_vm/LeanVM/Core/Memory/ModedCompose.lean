/-
  LeanVM.Core.Memory.ModedCompose

  A moded evaluation from per-instance heap facts: each instance's reads available before them,
  from what it is given at entry, its own writes and its callees' guarantees, composed over the
  tree.
-/

module

import Mathlib.Tactic.Set

public import LeanVM.Core.Memory.Moded

/-!
# Modedness composed over a tree

`Tree.Moded` (hypothesis (a) of the executor's completeness) is a property of the whole
evaluation in execution order: a load of a value not named before reads an address some earlier
step wrote, anywhere in the tree. A per-function check sees one instance only, so it is stated
against a **heap specification** (`HeapSpec`): for each subtree, the addresses it needs written
before it starts (`Pre`) and the addresses written by its end (`Post`).

An instance's **available addresses** before the events `pre` of its path (`Avail`): its own
`Pre`; each address an event of `pre` writes (`Ev.heapW`: a load's cell, a heap hint's run); the
cell `k` of a `frameAddr p run` of `pre` once `run[k]` is named (`NamedBy`); the `Post` of the
callee of each frame set up in `pre`.

`InstOk`: before each event of the path, a load of a value not named before reads an available
address, a `log2Ceil` over heap bits reads available ones, a product solved for a factor not
named before has the other factor nonzero, a callee's `Pre` is available at its call; its own
`Post` is available after its last event. `NodeOk` asks it of a node (its function found), and of a
phantom that its `Post` be within its `Pre` (it runs nothing).

`Tree.moded_of_nodeOk`: a tree every node of which is `NodeOk`, its root's `Pre` within `main`'s
header, is moded. Specifications carry a context `C` per node (`HeapSpec.kid`: callee `i`'s from its
caller's), for facts that depend on the position in the tree (a callee's ghost words, its
caller's), and `Tree.AllAt` asks `NodeOk` of every node at its context. By induction over the tree along `Tree.steps`' weave (`weave_ok`): whatever is
available before an event is written by the steps before it, the load's cell of a read because
the read is moded.
-/

namespace LeanVM.Core.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-! ## The interface -/

/-- **A heap specification**: for each subtree, the addresses it needs written before its first
step, and the addresses written by its last. -/
structure HeapSpec (C : Type) where
  Pre : C → Tree → K → Prop
  Post : Tree → K → Prop
  /-- The context of callee `i` of a node in a context. -/
  kid : C → Tree → ℕ → C

/-- Named by the parameters or by the events `pre` (`Step.Named` of a step after `pre`). -/
def NamedBy (params : List V) (pre : List Ev) (v : V) : Prop := v ∈ params ∨ ∃ e ∈ pre, v ∈ e.names

/-- **The heap addresses an event writes**, read or stored: a load's cell (a store writes it, a
read finds it written), each cell of a heap hint's destination. -/
def Ev.heapW (σ : Val) : Ev → K → Prop
  | .atom (.load _ p off), x => x = cellAt σ p off
  | .atom (.hint h), x => ∃ p off len, Hint.heapDest h = some (p, off, len) ∧ ∃ i < len, x = cellAt σ p (off + i)
  | _, _ => False

/-- **Available before the events `pre`** of the instance `t` (parameters `params`, valuation `σ`,
callees `kids`): its `Pre`, an event's write, a frame run's cell whose value is named, the `Post`
of the callee of a frame set up (the callee of the frame `i` set up is `kids[i]`). -/
def Avail {C : Type} (S : HeapSpec C) (pre0 : K → Prop) (params : List V) (σ : Val) (kids : List Tree) (pre : List Ev)
    (x : K) : Prop :=
  pre0 x ∨ (∃ e ∈ pre, e.heapW σ x) ∨
    (∃ p run i v, Ev.atom (.frameAddr p run) ∈ pre ∧ run[i]? = some v ∧ NamedBy params pre v ∧
      x = cellAt σ p i) ∨
    ∃ pre1 e c pre2 t', pre = pre1 ++ e :: pre2 ∧ e.call? = some c ∧
      kids[(calls pre1).length]? = some t' ∧ S.Post t' x

/-- **An instance's heap facts** along its path `es`. -/
structure InstOk {C : Type} (S : HeapSpec C) (pre0 post0 : K → Prop) (kidPre : ℕ → Tree → K → Prop) (params : List V) (σ : Val) (kids : List Tree)
    (es : List Ev) : Prop where
  load : ∀ pre d p off rest, es = pre ++ .atom (.load d p off) :: rest → ¬ NamedBy params pre d →
    Avail S pre0 params σ kids pre (cellAt σ p off)
  bits : ∀ pre p off len nbits floor dst rest,
    es = pre ++ .atom (.hint (.log2Ceil (.heap p off len) nbits floor dst)) :: rest →
    ∀ i < nbits, Avail S pre0 params σ kids pre (cellAt σ p (off + i))
  mulL : ∀ pre d a b rest, es = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy params pre a → σ b ≠ 0
  mulR : ∀ pre d a b rest, es = pre ++ .atom (.mul d a b) :: rest → ¬ NamedBy params pre b → σ a ≠ 0
  call : ∀ pre e c rest t', es = pre ++ e :: rest → e.call? = some c → kids[(calls pre).length]? = some t' →
    ∀ x, kidPre (calls pre).length t' x → Avail S pre0 params σ kids pre x
  post : ∀ x, post0 x → Avail S pre0 params σ kids es x

/-- **A node's heap facts** in the context `c`: its function found and its path's `InstOk`, its
own `Pre` and its callees' at their contexts; a phantom runs nothing, so its `Post` is within its
`Pre`. -/
def NodeOk (P : Core.Program) {C : Type} (S : HeapSpec C) : C → Tree → Prop
  | c, .node f σ bufs kids => ∃ fn, P.find? f = some fn ∧
      InstOk S (S.Pre c (.node f σ bufs kids)) (S.Post (.node f σ bufs kids)) (fun i t' => S.Pre (S.kid c (.node f σ bufs kids) i) t')
        fn.params σ kids (pathEvs σ fn.body)
  | c, .phantom f σ => ∀ x, S.Post (.phantom f σ) x → S.Pre c (.phantom f σ) x

mutual
/-- Every node of a tree satisfies `p` at its context: the root at `c`, callee `i` of a node at
`kid c node i`. -/
def Tree.AllAt {C : Type} (kid : C → Tree → ℕ → C) (p : C → Tree → Prop) : C → Tree → Prop
  | c, .node f σ bufs kids => p c (.node f σ bufs kids) ∧
      Tree.AllKidsAt kid p (kid c (.node f σ bufs kids)) 0 kids
  | c, .phantom f σ => p c (.phantom f σ)

/-- Every node of the trees `ts`, tree `j` at the context `k (i + j)`. -/
def Tree.AllKidsAt {C : Type} (kid : C → Tree → ℕ → C) (p : C → Tree → Prop) :
    (ℕ → C) → ℕ → List Tree → Prop
  | _, _, [] => True
  | k, i, t :: ts => Tree.AllAt kid p (k i) t ∧ Tree.AllKidsAt kid p k (i + 1) ts
end

mutual
/-- **Every node of a tree with its context**, in preorder: the root at `c`, callee `i` of a node at
`kid c node i`. -/
def Tree.nodesAt {C : Type} (kid : C → Tree → ℕ → C) : C → Tree → List (C × Tree)
  | c, .node f σ bufs kids => (c, .node f σ bufs kids) ::
      Tree.nodesKidsAt kid (kid c (.node f σ bufs kids)) 0 kids
  | c, .phantom f σ => [(c, .phantom f σ)]

/-- Every node of the trees `ts` with its context, tree `j` at `k (i + j)`. -/
def Tree.nodesKidsAt {C : Type} (kid : C → Tree → ℕ → C) : (ℕ → C) → ℕ → List Tree → List (C × Tree)
  | _, _, [] => []
  | k, i, t :: ts => Tree.nodesAt kid (k i) t ++ Tree.nodesKidsAt kid k (i + 1) ts
end

mutual
/-- **A property of every node with its context holds at every node** (`Tree.AllAt`). -/
theorem Tree.allAt_of_nodesAt {C : Type} {kid : C → Tree → ℕ → C} {p : C → Tree → Prop} :
    ∀ (c : C) (t : Tree), (∀ q ∈ t.nodesAt kid c, p q.1 q.2) → t.AllAt kid p c
  | c, .node f σ bufs kids, h => by
    simp only [Tree.nodesAt, List.mem_cons, forall_eq_or_imp] at h
    simp only [Tree.AllAt]
    exact ⟨h.1, Tree.allKidsAt_of_nodesKidsAt _ 0 kids h.2⟩
  | c, .phantom f σ, h => by
    simp only [Tree.AllAt]
    exact h (c, .phantom f σ) (by simp [Tree.nodesAt])

theorem Tree.allKidsAt_of_nodesKidsAt {C : Type} {kid : C → Tree → ℕ → C} {p : C → Tree → Prop} :
    ∀ (k : ℕ → C) (i : ℕ) (ts : List Tree), (∀ q ∈ Tree.nodesKidsAt kid k i ts, p q.1 q.2) →
      Tree.AllKidsAt kid p k i ts
  | _, _, [], _ => by simp [Tree.AllKidsAt]
  | k, i, t :: ts, h => by
    simp only [Tree.nodesKidsAt, List.mem_append] at h
    simp only [Tree.AllKidsAt]
    exact ⟨Tree.allAt_of_nodesAt (k i) t fun q hq => h q (Or.inl hq),
      Tree.allKidsAt_of_nodesKidsAt k (i + 1) ts fun q hq => h q (Or.inr hq)⟩
end

/-! ## Steps moded after a prefix -/

/-- Every step of `L` moded after `B` and the steps of `L` before it. -/
def ModedFrom (B L : List Step) : Prop :=
  ∀ (j : ℕ) (s : Step), L[j]? = some s → s.Moded (B ++ L.take j)

theorem modedFrom_nil (B : List Step) : ModedFrom B [] := by
  unfold ModedFrom; intro _ _ h; simp at h

theorem modedFrom_cons {B L : List Step} {s : Step} (h0 : s.Moded B) (h : ModedFrom (B ++ [s]) L) :
    ModedFrom B (s :: L) := by
  unfold ModedFrom at *
  intro j s' hj
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simpa using h0
  | succ j =>
    simp only [List.getElem?_cons_succ] at hj
    have := h j s' hj
    simpa [List.take_succ_cons, List.append_assoc] using this

theorem modedFrom_append {B L1 L2 : List Step} (h1 : ModedFrom B L1) (h2 : ModedFrom (B ++ L1) L2) :
    ModedFrom B (L1 ++ L2) := by
  unfold ModedFrom at *
  intro j s hj
  by_cases hl : j < L1.length
  · rw [List.getElem?_append_left hl] at hj
    rw [List.take_append_of_le_length (by omega)]
    exact h1 j s hj
  · have hl' : L1.length ≤ j := by omega
    rw [List.getElem?_append_right hl'] at hj
    have := h2 (j - L1.length) s hj
    rw [List.take_append, List.take_of_length_le hl', ← List.append_assoc]
    exact this

/-! ## Written grows with the steps -/

theorem namedIn_mono {ss ss' : List Step} {id : List ℕ} {params : List V} {v : V}
    (h : NamedIn ss id params v) (hs : ∀ s ∈ ss, s ∈ ss') : NamedIn ss' id params v :=
  h.imp_right fun ⟨s, hs', h1, h2⟩ => ⟨s, hs s hs', h1, h2⟩

theorem written_mono {ss ss' : List Step} {x : K} (h : Written ss x) (hs : ∀ s ∈ ss, s ∈ ss') :
    Written ss' x := by
  rcases h with h | h | ⟨s, hs', hw⟩ | ⟨s, hs', p, run, k, he, hk, hn, hx⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨s, hs s hs', hw⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s, hs s hs', p, run, k, he, hk, namedIn_mono hn hs, hx⟩))

theorem written_append {ss : List Step} {x : K} (h : Written ss x) (more : List Step) :
    Written (ss ++ more) x :=
  written_mono h fun _ hs => List.mem_append_left _ hs

/-! ## One instance along the weave -/

/-- Splitting `pre ++ [e]`: at `e`, or inside `pre`. -/
theorem split_snoc {pre pre1 pre2 : List Ev} {e e' : Ev} (h : pre ++ [e] = pre1 ++ e' :: pre2) :
    (pre1 = pre ∧ e' = e ∧ pre2 = []) ∨ ∃ L, pre = pre1 ++ e' :: L := by
  rcases List.eq_nil_or_concat pre2 with rfl | ⟨L, b, rfl⟩
  · have := List.append_inj' h (by simp)
    simp only [List.cons.injEq, and_true] at this
    exact Or.inl ⟨this.1.symm, this.2.symm, rfl⟩
  · have h' : pre ++ [e] = (pre1 ++ e' :: L) ++ [b] := by rw [h]; simp
    exact Or.inr ⟨L, (List.append_inj' h' rfl).1⟩

/-- What a subtree gives, from its `Pre` written: its steps moded, its `Post` written. -/
def ComposeClaim (P : Core.Program) {C : Type} (S : HeapSpec C) (c : C) (t : Tree) : Prop :=
  ∀ (id : List ℕ) (A : List Step), (∀ x, S.Pre c t x → Written A x) →
    ModedFrom A (t.steps P id) ∧ ∀ x, S.Post t x → Written (A ++ t.steps P id) x

section Weave

variable {P : Core.Program} {C : Type} {S : HeapSpec C} {pre0 post0 : K → Prop}
  {kidPre : ℕ → Tree → K → Prop} {params : List V} {σ : Val} {kids : List Tree}
  {es : List Ev} {id : List ℕ}

/-- The step of an event after `pre` is moded after `B0`, where whatever is available is written. -/
theorem step_moded (hI : InstOk S pre0 post0 kidPre params σ kids es) {pre rest : List Ev} {e : Ev}
    (hes : es = pre ++ e :: rest) {B0 : List Step}
    (hB0 : ∀ x, Avail S pre0 params σ kids pre x → Written B0 x) :
    Step.Moded B0 ⟨id, σ, params, pre, e⟩ where
  load d p off he hn := hB0 _ (hI.load pre d p off rest (by rw [hes, ← he]) hn)
  bits p off len nbits floor dst he i hi :=
    hB0 _ (hI.bits pre p off len nbits floor dst rest (by rw [hes, ← he]) i hi)
  mulL d a b he hn := hI.mulL pre d a b rest (by rw [hes, ← he]) hn
  mulR d a b he hn := hI.mulR pre d a b rest (by rw [hes, ← he]) hn

/-- **What is available after one more event is written**, by the steps so far and the event's. -/
theorem avail_step (hI : InstOk S pre0 post0 kidPre params σ kids es) {pre rest : List Ev} {e : Ev}
    (hes : es = pre ++ e :: rest) {B0 B1 : List Step}
    (hB0 : ∀ x, Avail S pre0 params σ kids pre x → Written B0 x) (hsub : ∀ s ∈ B0, s ∈ B1)
    (hs0 : (⟨id, σ, params, pre, e⟩ : Step) ∈ B1)
    (hown : ∀ pre1 e' pre2, pre = pre1 ++ e' :: pre2 → (⟨id, σ, params, pre1, e'⟩ : Step) ∈ B0)
    (hkid : ∀ c t', e.call? = some c → kids[(calls pre).length]? = some t' → ∀ x, S.Post t' x → Written B1 x) :
    ∀ x, Avail S pre0 params σ kids (pre ++ [e]) x → Written B1 x := by
  have hold : ∀ x, Avail S pre0 params σ kids pre x → Written B1 x := fun x h => written_mono (hB0 x h) hsub
  -- every event of `pre ++ [e]` has its step in `B1`
  have hstep : ∀ e' ∈ pre ++ [e], ∃ s ∈ B1, s.id = id ∧ s.params = params ∧ s.σ = σ ∧ s.ev = e' := by
    intro e' he'
    rcases List.mem_append.mp he' with h | h
    · obtain ⟨pre1, pre2, rfl⟩ := List.append_of_mem h
      exact ⟨_, hsub _ (hown pre1 e' pre2 rfl), rfl, rfl, rfl, rfl⟩
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨_, hs0, rfl, rfl, rfl, rfl⟩
  intro x hx
  rcases hx with hx | ⟨e', he', hw⟩ | ⟨p, run, i, v, hfa, hv, hn, rfl⟩ | ⟨pre1, e', c, pre2, t', hsp, hc, hk, hpost⟩
  · exact hold x (Or.inl hx)
  · rcases List.mem_append.mp he' with h | h
    · exact hold x (Or.inr (Or.inl ⟨e', h, hw⟩))
    rw [List.mem_singleton] at h
    cases e' with
    | atom a =>
      cases a with
      | load d p off =>
        subst h
        by_cases hnd : NamedBy params pre d
        · refine Or.inr (Or.inr (Or.inl ⟨_, hs0, ?_⟩))
          simp only [Step.Writes]
          exact ⟨hnd, hw⟩
        · have hx : x = cellAt σ p off := hw
          subst hx
          exact hold _ (hI.load pre d p off rest hes hnd)
      | hint hh =>
        subst h
        refine Or.inr (Or.inr (Or.inl ⟨_, hs0, ?_⟩))
        simp only [Step.Writes]
        exact hw
      | _ => simp [Ev.heapW] at hw
    | _ => simp [Ev.heapW] at hw
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    obtain ⟨s, hs, hid, hpar, hσ, hev⟩ := hstep _ hfa
    refine Or.inr (Or.inr (Or.inr ⟨s, hs, p, run, i, hev, hi, ?_, by rw [hσ]⟩))
    rw [hid, hpar]
    rcases hn with hn | ⟨e'', he'', hn⟩
    · exact Or.inl hn
    · obtain ⟨s', hs', hid', -, -, hev'⟩ := hstep e'' he''
      exact Or.inr ⟨s', hs', hid', by rw [hev']; exact hn⟩
  · rcases split_snoc hsp with ⟨rfl, rfl, rfl⟩ | ⟨L, rfl⟩
    · exact hkid c t' hc hk x hpost
    · exact hold x (Or.inr (Or.inr (Or.inr ⟨pre1, e', c, L, t', rfl, hc, hk, hpost⟩)))

theorem calls_snoc_none {pre : List Ev} {e : Ev} (h : e.call? = none) : calls (pre ++ [e]) = calls pre := by
  simp [calls, List.filterMap_append, h]

theorem calls_snoc_some {pre : List Ev} {e : Ev} {c : Call} (h : e.call? = some c) :
    calls (pre ++ [e]) = calls pre ++ [c] := by
  simp [calls, List.filterMap_append, h]

theorem own_snoc {B : List Step} {pre : List Ev} {e : Ev}
    (hown : ∀ pre1 e' pre2, pre = pre1 ++ e' :: pre2 → (⟨id, σ, params, pre1, e'⟩ : Step) ∈ B)
    {B' : List Step} (hsub : ∀ s ∈ B, s ∈ B') (hs0 : (⟨id, σ, params, pre, e⟩ : Step) ∈ B') :
    ∀ pre1 e' pre2, pre ++ [e] = pre1 ++ e' :: pre2 → (⟨id, σ, params, pre1, e'⟩ : Step) ∈ B' := by
  intro pre1 e' pre2 h
  rcases split_snoc h with ⟨rfl, rfl, rfl⟩ | ⟨L, hL⟩
  · exact hs0
  · exact hsub _ (hown pre1 e' L hL)

/-- **One instance's steps along the weave**: from what is available written, its steps (and its
callees') are moded, and what is available after its last event is written. -/
theorem weave_ok (hI : InstOk S pre0 post0 kidPre params σ kids es)
    (hK : ∀ j t', kids[j]? = some t' → ∀ (id : List ℕ) (A : List Step), (∀ x, kidPre j t' x → Written A x) →
      ModedFrom A (t'.steps P id) ∧ ∀ x, S.Post t' x → Written (A ++ t'.steps P id) x) :
    ∀ (rs pre : List Ev) (c : ℕ) (B : List Step), es = pre ++ rs → c = (calls pre).length →
      (∀ x, Avail S pre0 params σ kids pre x → Written B x) →
      (∀ pre1 e pre2, pre = pre1 ++ e :: pre2 → (⟨id, σ, params, pre1, e⟩ : Step) ∈ B) →
      ModedFrom B (weave id σ params rs pre (Tree.stepsKids P id c (kids.drop c))) ∧
      ∀ x, Avail S pre0 params σ kids es x →
        Written (B ++ weave id σ params rs pre (Tree.stepsKids P id c (kids.drop c))) x
  | [], pre, c, B, hes, _, hB, _ => by
    rw [List.append_nil] at hes
    subst hes
    simp only [weave, List.append_nil]
    exact ⟨modedFrom_nil B, hB⟩
  | e :: rs, pre, c, B, hes, hc, hB, hown => by
    have hs0B : ∀ B1 : List Step, (∀ s ∈ B, s ∈ B1) → Step.Moded B1 ⟨id, σ, params, pre, e⟩ :=
      fun B1 hsub => step_moded hI hes fun x h => written_mono (hB x h) hsub
    have hes' : es = (pre ++ [e]) ++ rs := by rw [hes]; simp
    cases hcall : e.call? with
    | none =>
      simp only [weave, hcall]
      have hsub : ∀ s ∈ B, s ∈ B ++ [⟨id, σ, params, pre, e⟩] := fun s hs => List.mem_append_left _ hs
      have hs0 : (⟨id, σ, params, pre, e⟩ : Step) ∈ B ++ [⟨id, σ, params, pre, e⟩] := by simp
      obtain ⟨h1, h2⟩ := weave_ok hI hK rs (pre ++ [e]) c (B ++ [⟨id, σ, params, pre, e⟩]) hes'
        (by rw [calls_snoc_none hcall]; exact hc)
        (avail_step hI hes hB hsub hs0 hown fun c' _ h => by rw [hcall] at h; cases h)
        (own_snoc hown hsub hs0)
      refine ⟨modedFrom_cons (hs0B B fun _ h => h) h1, fun x hx => ?_⟩
      simpa [List.append_assoc] using h2 x hx
    | some cl =>
      have hc' : c + 1 = (calls (pre ++ [e])).length := by rw [calls_snoc_some hcall]; simp [hc]
      simp only [weave, hcall]
      rcases hd : kids.drop c with _ | ⟨t', ks⟩
      · have hd' : kids.drop (c + 1) = [] := by
          rw [List.drop_eq_nil_iff] at hd ⊢; omega
        have hnone : kids[(calls pre).length]? = none := by
          rw [← hc]; rw [List.drop_eq_nil_iff] at hd; exact List.getElem?_eq_none hd
        simp only [Tree.stepsKids, List.headD_nil, List.tail_nil, List.nil_append]
        have hsub : ∀ s ∈ B, s ∈ B ++ [⟨id, σ, params, pre, e⟩] := fun s hs => List.mem_append_left _ hs
        have hs0 : (⟨id, σ, params, pre, e⟩ : Step) ∈ B ++ [⟨id, σ, params, pre, e⟩] := by simp
        have := weave_ok hI hK rs (pre ++ [e]) (c + 1) (B ++ [⟨id, σ, params, pre, e⟩]) hes' hc'
          (avail_step hI hes hB hsub hs0 hown fun _ t'' _ h => by rw [hnone] at h; cases h)
          (own_snoc hown hsub hs0)
        rw [hd', Tree.stepsKids] at this
        obtain ⟨h1, h2⟩ := this
        refine ⟨modedFrom_cons (hs0B B fun _ h => h) h1, fun x hx => ?_⟩
        simpa [List.append_assoc] using h2 x hx
      · have hks : kids.drop (c + 1) = ks := by
          rw [← List.drop_drop, hd]; rfl
        have hkc : kids[(calls pre).length]? = some t' := by
          have h0 := congrArg (·[0]?) hd
          simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
          rw [← hc]; exact h0
        simp only [Tree.stepsKids, List.headD_cons, List.tail_cons]
        set Lk := t'.steps P (id ++ [c])
        obtain ⟨hk1, hk2⟩ := hK _ t' hkc (id ++ [c]) B
          (fun x hx => hB x (hI.call pre e cl rs t' hes hcall hkc x hx))
        have hsubk : ∀ s ∈ B, s ∈ B ++ Lk := fun s hs => List.mem_append_left _ hs
        have hsub : ∀ s ∈ B, s ∈ B ++ Lk ++ [⟨id, σ, params, pre, e⟩] :=
          fun s hs => List.mem_append_left _ (hsubk s hs)
        have hs0 : (⟨id, σ, params, pre, e⟩ : Step) ∈ B ++ Lk ++ [⟨id, σ, params, pre, e⟩] := by simp
        have := weave_ok hI hK rs (pre ++ [e]) (c + 1) (B ++ Lk ++ [⟨id, σ, params, pre, e⟩]) hes' hc'
          (avail_step hI hes hB hsub hs0 hown fun _ t'' _ h x hx => by
            rw [hkc] at h; cases h
            exact written_append (hk2 x hx) _)
          (own_snoc hown hsub hs0)
        rw [hks] at this
        obtain ⟨h1, h2⟩ := this
        refine ⟨modedFrom_append hk1 (modedFrom_cons (hs0B (B ++ Lk) hsubk) h1), fun x hx => ?_⟩
        simpa [List.append_assoc] using h2 x hx

end Weave

/-! ## The tree -/

mutual
theorem composeClaim_of {P : Core.Program} {C : Type} {S : HeapSpec C} :
    ∀ (c : C) (t : Tree), t.AllAt S.kid (NodeOk P S) c → ComposeClaim P S c t
  | c, .node f σ bufs kids, h => by
    simp only [Tree.AllAt, NodeOk] at h
    obtain ⟨⟨fn, hf, hI⟩, hk⟩ := h
    intro id A hA
    have hK := composeClaim_kids (S.kid c (.node f σ bufs kids)) kids 0 hk
    simp only [Tree.steps, hf]
    have := weave_ok (id := id) (P := P) hI (fun j t' hj => by have := hK j t' hj; rw [Nat.zero_add] at this; exact this)
      (pathEvs σ fn.body) [] 0 A (by simp) rfl
      (fun x hx => by
        rcases hx with hx | ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨pre1, _, _, _, _, h, _⟩
        · exact hA x hx
        · cases h
        · cases h
        · simp at h)
      (fun pre1 _ _ h => by simp at h)
    simp only [List.drop_zero] at this
    exact ⟨this.1, fun x hx => this.2 x (hI.post x hx)⟩
  | c, .phantom f σ, h => by
    simp only [Tree.AllAt, NodeOk] at h
    intro id A hA
    simp only [Tree.steps, List.append_nil]
    exact ⟨modedFrom_nil A, fun x hx => hA x (h x hx)⟩

theorem composeClaim_kids {P : Core.Program} {C : Type} {S : HeapSpec C} (k : ℕ → C) :
    ∀ (ks : List Tree) (i : ℕ), Tree.AllKidsAt S.kid (NodeOk P S) k i ks →
      ∀ j t, ks[j]? = some t → ComposeClaim P S (k (i + j)) t
  | [], _, _, _, _, h => by simp at h
  | t' :: ks, i, h, j, t, ht => by
    simp only [Tree.AllKidsAt] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      rw [← ht]
      exact composeClaim_of (k i) t' h.1
    | succ j =>
      simp only [List.getElem?_cons_succ] at ht
      have := composeClaim_kids k ks (i + 1) h.2 j t ht
      rwa [show i + 1 + j = i + (j + 1) by omega] at this
end

/-- **A tree every node of which has its heap facts is moded**, its root (at the context `c0`)
given nothing but `main`'s header. -/
theorem Tree.moded_of_nodeOk {P : Core.Program} {C : Type} {S : HeapSpec C} {c0 : C} {T : Tree}
    (hT : T.AllAt S.kid (NodeOk P S) c0) (hroot : ∀ x, S.Pre c0 T x → Written [] x) : T.Moded P := by
  intro i s hs
  have h := (composeClaim_of c0 T hT [] [] hroot).1
  unfold ModedFrom at h
  simpa using h i s hs

end

end LeanVM.Core.Memory

/-- info: 'LeanVM.Core.Memory.Tree.moded_of_nodeOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Core.Memory.Tree.moded_of_nodeOk
