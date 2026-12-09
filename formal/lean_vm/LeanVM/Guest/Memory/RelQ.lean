/-
  LeanVM.Guest.Memory.RelQ

  `Program.Rel` with a predicate asked of every callee's valuation (`Program.RelQ`): its fixed
  point, its call trees satisfying the predicate at every node, and its lift from `Program.Rel` on a
  set of functions closed under calls where the predicate holds of every valuation.
-/

module

public import LeanVM.Guest.Memory.Tree
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.CoreLemmas

/-!
# Relations whose valuations satisfy a predicate

A call tree read from `Program.Rel` (`Program.Rel.tree`) carries the valuation each call's
derivation chose, and a value the body never stores (a challenge it only keeps) can take any
root of the constraints it meets. `Program.RelQ P rd Q` asks `Q f σ` of the valuation `σ` of
every call of `f` it derives, so its trees satisfy `Q` at every node.

* `Fn.SemQ`, `Program.relNQ`, `Program.RelQ`: `Fn.Sem`, `Program.relN`, `Program.Rel` with `Q`;
* `relQ_le_rel`, `relQ_iff_sem` (the fixed point, by the finitary argument of `rel_iff`),
  `relQ_true` (with no predicate it is `Program.Rel`);
* `rel_relQ`: on a set of functions calling only functions of the set (`callsOnly`, a `Bool`)
  where `Q` holds of every valuation, `Program.Rel` gives `Program.RelQ`;
* `relNQ_tree`, `Program.RelQ.tree`: a derivation is a valid tree satisfying `Tree.Every Q`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-! ## Definitions -/

/-- A function's relation, `q` asked of its valuation. -/
def _root_.LeanVM.Guest.Core.Fn.SemQ (C : CallRel) (rd : Reader) (q : Val → Prop) (f : Fn)
    (args rets : List E) : Prop :=
  ∃ σ : Val, f.params.map σ = args ∧ Stmt.HoldsList C rd σ f.body False (fun rs => rs = rets) ∧ q σ

/-- The call relation of depth `n`, `Q f σ` asked of every call of `f` at the valuation `σ`. -/
def _root_.LeanVM.Guest.Core.Program.relNQ (P : Core.Program) (rd : Reader) (Q : FnId → Val → Prop) :
    ℕ → CallRel
  | 0 => fun _ _ _ => False
  | n + 1 => fun f args rets => ∃ fn, P.find? f = some fn ∧ fn.SemQ (P.relNQ rd Q n) rd (Q f) args rets

/-- **A program's call relation with `Q` at every call**: every finite depth. -/
def _root_.LeanVM.Guest.Core.Program.RelQ (P : Core.Program) (rd : Reader) (Q : FnId → Val → Prop) :
    CallRel :=
  fun f args rets => ∃ n, P.relNQ rd Q n f args rets

/-- The functions a body calls are in `S`. -/
def callsOnly (fn : Fn) (S : List FnId) : Bool := (Stmt.blockCallees fn.body).all S.contains

variable {P : Core.Program} {rd : Reader} {Q : FnId → Val → Prop}

/-! ## Monotonicity and the fixed point -/

theorem fnSemQ_mono {C C' : CallRel} (hC : CallRel.Le C C') {q : Val → Prop} (f : Fn) {args rets : List E}
    (h : f.SemQ C rd q args rets) : f.SemQ C' rd q args rets :=
  let ⟨σ, hp, hb, hq⟩ := h
  ⟨σ, hp, holdsList_mono hC f.body id (fun _ h => h) hb, hq⟩

theorem relNQ_succ : ∀ n, CallRel.Le (P.relNQ rd Q n) (P.relNQ rd Q (n + 1))
  | 0 => fun _ _ _ h => h.elim
  | n + 1 => fun _ _ _ ⟨fn, hf, h⟩ => ⟨fn, hf, fnSemQ_mono (relNQ_succ n) fn h⟩

theorem relNQ_mono {m n : ℕ} (h : m ≤ n) : CallRel.Le (P.relNQ rd Q m) (P.relNQ rd Q n) := by
  induction h with
  | refl => exact fun _ _ _ h => h
  | step _ ih => exact fun f a r h => relNQ_succ _ f a r (ih f a r h)

theorem relNQ_le_relQ (n : ℕ) : CallRel.Le (P.relNQ rd Q n) (P.RelQ rd Q) := fun _ _ _ h => ⟨n, h⟩

theorem relNQ_le_relN : ∀ n, CallRel.Le (P.relNQ rd Q n) (P.relN rd n)
  | 0 => fun _ _ _ h => h.elim
  | n + 1 => fun _ _ _ ⟨fn, hf, σ, hp, hb, _⟩ =>
      ⟨fn, hf, σ, hp, holdsList_mono (relNQ_le_relN n) fn.body id (fun _ h => h) hb⟩

/-- **`Program.RelQ` is below `Program.Rel`.** -/
theorem relQ_le_rel {f : FnId} {args rets : List E} (h : P.RelQ rd Q f args rets) : P.Rel rd f args rets :=
  let ⟨n, hn⟩ := h
  ⟨n, relNQ_le_relN n f args rets hn⟩

/-- A family of continuations, monotone in the call relation and reached at a finite depth of
`Program.relNQ`. -/
structure FinitaryQ (P : Core.Program) (rd : Reader) (Q : FnId → Val → Prop) (F : CallRel → Prop) : Prop where
  mono : ∀ C C', CallRel.Le C C' → F C → F C'
  finite : F (P.RelQ rd Q) → ∃ n, F (P.relNQ rd Q n)

section Finite

variable {σ : Val}

mutual
theorem holds_finiteQ :
    ∀ (s : Stmt) (F : CallRel → Prop) (kret : List E → Prop), FinitaryQ P rd Q F →
      Stmt.Holds (P.RelQ rd Q) rd σ s (F (P.RelQ rd Q)) kret →
        ∃ n, Stmt.Holds (P.relNQ rd Q n) rd σ s (F (P.relNQ rd Q n)) kret
  | .atom _, F, _, hF, h => (hF.finite h.2).imp fun _ hn => ⟨h.1, hn⟩
  | .ite c z n', F, kret, hF, h => by
      by_cases hc : σ c = 0
      · obtain ⟨n, hn⟩ := holdsList_finiteQ z F kret hF (h.2.1 hc)
        exact ⟨n, h.1, fun _ => hn, fun hc' => absurd hc hc'⟩
      · obtain ⟨n, hn⟩ := holdsList_finiteQ n' F kret hF (h.2.2 hc)
        exact ⟨n, h.1, fun hc' => absurd hc' hc, fun _ => hn⟩
  | .match_ x arms, F, kret, hF, h => holdsArms_finiteQ x arms 0 F kret hF h
  | .call f args rets, F, _, hF, h => by
      obtain ⟨n1, h1⟩ := h.1
      obtain ⟨n2, h2⟩ := hF.finite h.2
      exact ⟨max n1 n2, relNQ_mono (le_max_left _ _) _ _ _ h1,
        hF.mono _ _ (relNQ_mono (le_max_right _ _)) h2⟩
  | .callIf c f args, F, _, hF, h => by
      obtain ⟨n2, h2⟩ := hF.finite h.2.2
      by_cases hc : σ c ≠ 0
      · obtain ⟨n1, h1⟩ := h.2.1 hc
        exact ⟨max n1 n2, h.1, fun _ => relNQ_mono (le_max_left _ _) _ _ _ h1,
          hF.mono _ _ (relNQ_mono (le_max_right _ _)) h2⟩
      · exact ⟨n2, h.1, fun hc' => absurd hc' hc, h2⟩
  | .dispatch x fs args rets, F, _, hF, h => by
      obtain ⟨j, hj, hx, n1, h1⟩ := h.1
      obtain ⟨n2, h2⟩ := hF.finite h.2
      exact ⟨max n1 n2, ⟨j, hj, hx, relNQ_mono (le_max_left _ _) _ _ _ h1⟩,
        hF.mono _ _ (relNQ_mono (le_max_right _ _)) h2⟩
  | .ret _, _, _, _, h => ⟨0, h⟩

theorem holdsList_finiteQ :
    ∀ (ss : List Stmt) (F : CallRel → Prop) (kret : List E → Prop), FinitaryQ P rd Q F →
      Stmt.HoldsList (P.RelQ rd Q) rd σ ss (F (P.RelQ rd Q)) kret →
        ∃ n, Stmt.HoldsList (P.relNQ rd Q n) rd σ ss (F (P.relNQ rd Q n)) kret
  | [], _, _, hF, h => hF.finite h
  | s :: ss, F, kret, hF, h =>
      holds_finiteQ s (fun C => Stmt.HoldsList C rd σ ss (F C) kret) kret
        ⟨fun C C' hC h => holdsList_mono hC ss (hF.mono C C' hC) (fun _ h => h) h,
          holdsList_finiteQ ss F kret hF⟩ h

theorem holdsArms_finiteQ (x : V) :
    ∀ (arms : List (List Stmt)) (j : ℕ) (F : CallRel → Prop) (kret : List E → Prop),
      FinitaryQ P rd Q F → Stmt.HoldsArms (P.RelQ rd Q) rd σ x j arms (F (P.RelQ rd Q)) kret →
        ∃ n, Stmt.HoldsArms (P.relNQ rd Q n) rd σ x j arms (F (P.relNQ rd Q n)) kret
  | [], _, _, _, _, h => h.elim
  | a :: as, j, F, kret, hF, h => by
      rcases h with ⟨hx, ha⟩ | ha
      · exact (holdsList_finiteQ a F kret hF ha).imp fun _ hn => Or.inl ⟨hx, hn⟩
      · exact (holdsArms_finiteQ x as (j + 1) F kret hF ha).imp fun _ hn => Or.inr hn
end

end Finite

/-- **`Program.RelQ` is a fixed point**: a call of `f` holds exactly when its body does at a
valuation satisfying `Q f`, its own calls under `Program.RelQ`. -/
theorem relQ_iff_sem {f : FnId} {fn : Fn} (h : P.find? f = some fn) (args rets : List E) :
    P.RelQ rd Q f args rets ↔ ∃ σ : Val, fn.params.map σ = args ∧
      Stmt.HoldsList (P.RelQ rd Q) rd σ fn.body False (fun rs => rs = rets) ∧ Q f σ := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.elim
    | succ n =>
        obtain ⟨fn', hf, hs⟩ := hn
        rw [h, Option.some.injEq] at hf
        subst hf
        exact fnSemQ_mono (relNQ_le_relQ n) fn hs
  · rintro ⟨σ, hp, hb, hq⟩
    obtain ⟨n, hn⟩ := holdsList_finiteQ (σ := σ) fn.body (fun _ => False) (fun rs => rs = rets)
      ⟨fun _ _ _ h => h, fun h => h.elim⟩ hb
    exact ⟨n + 1, fn, h, σ, hp, hn, hq⟩

/-- **With no predicate, `Program.RelQ` is `Program.Rel`.** -/
theorem relQ_true {f : FnId} {args rets : List E} :
    P.RelQ rd (fun _ _ => True) f args rets ↔ P.Rel rd f args rets := by
  refine ⟨relQ_le_rel, fun ⟨n, hn⟩ => ⟨n, ?_⟩⟩
  have key : ∀ n, CallRel.Le (P.relN rd n) (P.relNQ rd (fun _ _ => True) n) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ h => h.elim
    | succ n ih => exact fun _ _ _ ⟨fn, hf, σ, hp, hb⟩ =>
        ⟨fn, hf, σ, hp, holdsList_mono ih fn.body id (fun _ h => h) hb, trivial⟩
  exact key n f args rets hn

/-! ## Sets closed under calls -/

section Closed

variable {σ : Val}

mutual
/-- `holds_mono` for a call relation below another at the functions the statement calls. -/
theorem holds_mono_on {C C' : CallRel} :
    ∀ (s : Stmt), (∀ g ∈ Stmt.callees s, ∀ a r, C g a r → C' g a r) →
      ∀ {next next' : Prop} {kret kret' : List E → Prop}, (next → next') → (∀ r, kret r → kret' r) →
        Stmt.Holds C rd σ s next kret → Stmt.Holds C' rd σ s next' kret'
  | .atom _, _, _, _, _, _, hn, _, h => ⟨h.1, hn h.2⟩
  | .ite _ z n, hC, _, _, _, _, hn, hk, h =>
      ⟨h.1, fun hc => holdsList_mono_on z (fun g hg => hC g (by simp [Stmt.callees, hg])) hn hk (h.2.1 hc),
        fun hc => holdsList_mono_on n (fun g hg => hC g (by simp [Stmt.callees, hg])) hn hk (h.2.2 hc)⟩
  | .match_ x arms, hC, _, _, _, _, hn, hk, h =>
      holdsArms_mono_on x arms 0 (fun g hg => hC g (by simpa [Stmt.callees] using hg)) hn hk h
  | .call f .., hC, _, _, _, _, hn, _, h => ⟨hC f (by simp [Stmt.callees]) _ _ h.1, hn h.2⟩
  | .callIf _ f _, hC, _, _, _, _, hn, _, h =>
      ⟨h.1, fun hc => hC f (by simp [Stmt.callees]) _ _ (h.2.1 hc), hn h.2.2⟩
  | .dispatch _ fs .., hC, _, _, _, _, hn, _, h =>
      ⟨by
        obtain ⟨j, hj, hx, hc⟩ := h.1
        exact ⟨j, hj, hx, hC _ (by simp [Stmt.callees]) _ _ hc⟩, hn h.2⟩
  | .ret _, _, _, _, _, _, _, hk, h => hk _ h

theorem holdsList_mono_on {C C' : CallRel} :
    ∀ (ss : List Stmt), (∀ g ∈ Stmt.blockCallees ss, ∀ a r, C g a r → C' g a r) →
      ∀ {next next' : Prop} {kret kret' : List E → Prop}, (next → next') → (∀ r, kret r → kret' r) →
        Stmt.HoldsList C rd σ ss next kret → Stmt.HoldsList C' rd σ ss next' kret'
  | [], _, _, _, _, _, hn, _, h => hn h
  | s :: ss, hC, _, _, _, _, hn, hk, h =>
      holds_mono_on s (fun g hg => hC g (by simp [Stmt.blockCallees, hg]))
        (holdsList_mono_on ss (fun g hg => hC g (by simp [Stmt.blockCallees, hg])) hn hk) hk h

theorem holdsArms_mono_on {C C' : CallRel} (x : V) :
    ∀ (arms : List (List Stmt)) (j : ℕ), (∀ g ∈ Stmt.armsCallees arms, ∀ a r, C g a r → C' g a r) →
      ∀ {next next' : Prop} {kret kret' : List E → Prop}, (next → next') → (∀ r, kret r → kret' r) →
        Stmt.HoldsArms C rd σ x j arms next kret → Stmt.HoldsArms C' rd σ x j arms next' kret'
  | [], _, _, _, _, _, _, _, _, h => h
  | a :: as, j, hC, _, _, _, _, hn, hk, h =>
      h.imp (fun h => ⟨h.1, holdsList_mono_on a (fun g hg => hC g (by simp [Stmt.armsCallees, hg])) hn hk h.2⟩)
        (holdsArms_mono_on x as (j + 1) (fun g hg => hC g (by simp [Stmt.armsCallees, hg])) hn hk)
end

end Closed

/-- **`Program.Rel` gives `Program.RelQ` on a set closed under calls** where `Q` holds of every
valuation. -/
theorem rel_relQ {S : List FnId} (hS : ∀ g ∈ S, ∀ fn, P.find? g = some fn → callsOnly fn S = true)
    (hQ : ∀ g ∈ S, ∀ σ, Q g σ) {g : FnId} (hg : g ∈ S) {args rets : List E}
    (h : P.Rel rd g args rets) : P.RelQ rd Q g args rets := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  induction n generalizing g args rets with
  | zero => exact hn.elim
  | succ n ih =>
      obtain ⟨fn, hf, σ, hp, hb⟩ := hn
      have hc := List.all_eq_true.mp (hS g hg fn hf)
      exact ⟨fn, hf, σ, hp, holdsList_mono_on fn.body
        (fun g' hg' a r h => ih (List.contains_iff_mem.mp (hc g' hg')) h) id (fun _ h => h) hb, hQ g hg σ⟩

/-! ## Call trees -/

section Tree

/-- `kids_of_events` with `Tree.Every Q` of the callees. -/
theorem kids_of_eventsQ {C : CallRel} {σ : Val}
    (ih : ∀ f args rets, C f args rets →
      ∃ t : Tree, t.name = f ∧ t.Valid P rd args rets ∧ t.BufsOk P ∧ t.Every Q) :
    ∀ es : List Ev, (∀ e ∈ es, e.Ok C rd σ) → (∀ e ∈ es, e.Wf P) →
      ∃ ks, Tree.KidsValid P rd σ (calls es) ks ∧ Tree.BufsOkKids P ks ∧ Tree.EveryKids Q ks
  | [], _, _ => ⟨[], by simp [calls, Tree.KidsValid], trivial, by rw [Tree.EveryKids]; trivial⟩
  | e :: es, ho, hw => by
      obtain ⟨ks, hk, hb, he⟩ := kids_of_eventsQ ih es (fun e he => ho e (List.mem_cons_of_mem _ he))
        (fun e he => hw e (List.mem_cons_of_mem _ he))
      have ho := ho e List.mem_cons_self
      have hw := hw e List.mem_cons_self
      cases e with
      | atom _ => exact ⟨ks, by simpa [calls, List.filterMap_cons, Ev.call?] using hk, hb, he⟩
      | inK _ => exact ⟨ks, by simpa [calls, List.filterMap_cons, Ev.call?] using hk, hb, he⟩
      | call f args rets =>
          obtain ⟨t, hn, hv, htb, hte⟩ := ih f _ _ (ho.2 f args rets rfl)
          refine ⟨t :: ks, ?_, ⟨htb, hb⟩, by rw [Tree.EveryKids]; exact ⟨hte, he⟩⟩
          simp only [calls, List.filterMap_cons, Ev.call?]
          exact ⟨hn, by simpa using hv, by simpa [calls] using hk⟩
      | skip f args =>
          obtain ⟨σ', hph⟩ := phantom_of_takes (ws := args.map σ) (by rw [List.length_map]; exact hw)
          refine ⟨.phantom f σ' :: ks, ?_, ⟨trivial, hb⟩,
            by rw [Tree.EveryKids]; exact ⟨Tree.every_phantom, he⟩⟩
          simp only [calls, List.filterMap_cons, Ev.call?]
          exact ⟨rfl, by simpa using hph, by simpa [calls] using hk⟩

/-- **A derivation of `Program.relNQ` is a valid tree satisfying `Q` at every node**, of a
well-formed program. -/
theorem relNQ_tree (hP : P.Wf) : ∀ (n : ℕ) (f : FnId) (args rets : List E),
    P.relNQ rd Q n f args rets →
      ∃ t : Tree, t.name = f ∧ t.Valid P rd args rets ∧ t.BufsOk P ∧ t.Every Q
  | 0, _, _, _, h => h.elim
  | n + 1, f, args, rets, ⟨fn, hf, σ, hp, hb, hq⟩ => by
      have hwf := hP fn (List.mem_of_find?_eq_some hf)
      have hs := walk_sat (C := P.relNQ rd Q n) fn.body hwf hb
      have ha := walk_wf (σ := σ) fn.body hwf
      cases hwk : walk σ fn.body with
      | fall es =>
          rw [hwk] at hs
          exact hs.2.elim
      | stuck =>
          rw [hwk] at hs
          exact hs.elim
      | ret es vs =>
          rw [hwk] at hs ha
          obtain ⟨ks, hk, hkb, hke⟩ := kids_of_eventsQ (relNQ_tree hP n) es hs.1 ha
          refine ⟨.node f σ (allocs σ es) ks, rfl,
            ⟨fn, hf, hp, es, vs, hwk, hs.2, fun e he => (hs.1 e he).1, hk⟩, ?_,
            Tree.every_node.mpr ⟨hq, hke⟩⟩
          rw [Tree.BufsOk, events_node hf hwk]
          exact ⟨rfl, hkb⟩

/-- **A derivation of `Program.RelQ` is a valid tree satisfying `Q` at every node**, of a
well-formed program: `Program.Rel.tree` with `Tree.Every Q`. -/
theorem _root_.LeanVM.Guest.Core.Program.RelQ.tree (hP : P.Wf) {f : FnId} {args rets : List E}
    (h : P.RelQ rd Q f args rets) :
    ∃ t : Tree, t.name = f ∧ t.Valid P rd args rets ∧ t.BufsOk P ∧ t.Every Q :=
  let ⟨n, hn⟩ := h
  relNQ_tree hP n f args rets hn

end Tree

end
end LeanVM.Guest.Memory
