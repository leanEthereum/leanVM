/-
  LeanVM.Guest.CoreMode.Fam.RefKSpecNamed

  A decorated tree's token values re-chosen by the pass (`Tree.retok`) name their decoration's states: each is the
  word of its creator, whose `KECCAK` occurrence the decoration gives that state.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpec
public import LeanVM.Guest.Memory.Retok

/-!
# The re-tokened tree names its decoration

`Tree.retok P tk W t` gives every token value of `t` the word `W c` of its creator `c`, the rank of the `KECCAK`
atom whose `more` output it is among all the tree's in event order (`Tree.flow`). `Tree.kSpecO P t d c` is the
decoration's state of that occurrence. When `t` is decorated (`Tree.KSpec`), the creator of each token value has the
value's state: a copy's source has its state, a parameter its argument's, a call's return its callee's returned
value's, a token load its address's (`Tree.KSpec`'s clauses, the heap's states following its creators). So each token
value a path names (`NamedSAt`) holds `W c` for a creator `c` the decoration gives its state, and on a table naming
each occurrence's state by `W` of its rank, the re-tokened tree is `Tree.Named` (`Tree.KSpec.named`).

A path names only defined tokens: the typing (`TokTyped`) asks it of every use but a `KECCAK`'s, `KeccakUsesTyped`
of those.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-! ## The tokens a `KECCAK` names -/

/-- **The tokens each `KECCAK` names are defined before it**, those `D` defined before the path, its `more` output
aside, and a linked one's token is a token value. -/
def KUses (tk : V → Bool) : List V → List Ev → Prop
  | _, [] => True
  | D, e :: es => (∀ msgs tok outs imm fl, e = .atom (.keccak msgs tok outs imm fl) →
      (fl.linked = true → tk tok = true) ∧
      ∀ v ∈ msgs ++ tok :: outs, tk v = true → v ∈ D ∨ (fl.more = true ∧ v = outs.getD 2 default)) ∧
    KUses tk (D ++ evDefs tk D e) es

/-- A linked `KECCAK` of a path its `KUses` holds of names a token value. -/
theorem KUses.linked {tk : V → Bool} : ∀ {D : List V} {es : List Ev}, KUses tk D es →
    ∀ {msgs tok outs imm fl}, Ev.atom (.keccak msgs tok outs imm fl) ∈ es → fl.linked = true → tk tok = true
  | _, [], _, _, _, _, _, _, h, _ => (List.not_mem_nil h).elim
  | _, e :: es, h, msgs, tok, outs, imm, fl, he, hl => by
    rcases List.mem_cons.mp he with rfl | he
    · exact (h.1 msgs tok outs imm fl rfl).1 hl
    · exact KUses.linked h.2 he hl

/-- **A program's `KECCAK`s name only defined tokens**, on every path from its token parameters. -/
def KeccakUsesTyped (P : Core.Program) (tk : FnId → V → Bool) : Prop :=
  ∀ fn ∈ P, ∀ σ es vs, walk σ fn.body = .ret es vs → KUses (tk fn.id) (fn.params.filter (tk fn.id)) es

/-- **A node's token values named by their creators**: each token value of its path (a parameter or a value its
events name) holds `W c`, `c < N` a creator whose state in `Sg` is its decoration's. -/
def NamedSAt (P : Core.Program) (tk : FnId → V → Bool) (Sg : ℕ → Option KeccakState) (N : ℕ) (W : ℕ → E)
    (f : FnId) (σ : Val) (sp : V → KeccakState) (_ : List (List E)) : Prop :=
  ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
    ∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → ∃ c < N, σ p = W c ∧ Sg c = some (sp p)

section

variable {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {f : FnId} {σ : Val}

/-! ## Defined values stay defined -/

theorem step_isSome {s : RSt} {e : Ev} {v : V} (h : (s.m v).isSome = true) :
    ((evStep tk f σ s e).1.m v).isSome = true := by
  cases e with
  | atom a =>
    cases a with
    | keccak msgs tok outs imm fl =>
      simp only [evStep, atomStep]
      split
      · exact setV_isSome.mpr (Or.inr h)
      · exact h
    | copy d x =>
      simp only [evStep, atomStep]
      split
      · exact setV_isSome.mpr (Or.inr h)
      · exact h
    | load d p off =>
      simp only [evStep, atomStep]
      split
      · split
        · exact h
        · exact setV_isSome.mpr (Or.inr h)
      · exact h
    | _ => exact h
  | inK _ => exact h
  | call g args rets =>
    simp only [evStep]
    split
    · exact setVs_isSome.mpr (Or.inr h)
    · exact setVs_isSome.mpr (Or.inr h)
  | skip g args =>
    simp only [evStep]
    split
    · exact h
    · exact h

theorem run_isSome : ∀ {es : List Ev} {s : RSt} {v : V}, (s.m v).isSome = true →
    ((evsRun tk f σ s es).1.m v).isSome = true
  | [], s, v, h => by rw [evsRun]; exact h
  | e :: es, s, v, h => by rw [evsRun]; exact run_isSome (step_isSome h)

/-- **A typed event's token uses are defined after it.** -/
theorem step_uses {s : RSt} {D : List V} {e : Ev} (ht : EvTyped P tk tr f D e) (hD : DefsAs (tk f) s.m D)
    (hk : ∀ msgs tok outs imm fl, e = .atom (.keccak msgs tok outs imm fl) →
      (fl.linked = true → tk f tok = true) ∧
      ∀ v ∈ msgs ++ tok :: outs, tk f v = true → v ∈ D ∨ (fl.more = true ∧ v = outs.getD 2 default)) :
    ∀ v ∈ e.uses, tk f v = true → ((evStep tk f σ s e).1.m v).isSome = true := by
  intro v hv htv
  have inD : v ∈ D → ((evStep tk f σ s e).1.m v).isSome = true := fun h => step_isSome ((hD.2 v htv).mpr h)
  cases e with
  | atom a =>
    have plain : (∀ w ∈ atomUses a ++ atomTmps a, tk f w = false) → v ∈ atomUses a → False := fun h hv' => by
      rw [h v (List.mem_append_left _ hv')] at htv; cases htv
    cases a
    case keccak msgs tok outs imm fl =>
      rcases (hk msgs tok outs imm fl rfl).2 v hv htv with h | ⟨hm, rfl⟩
      · exact inD h
      · simp only [evStep, atomStep, hm, htv, and_self, ↓reduceIte]
        exact setV_isSome.mpr (Or.inl rfl)
    case copy d x =>
      have ht' : tk f d = tk f x ∧ (tk f d = true → x ∈ D ∧ d ∉ D) := ht
      simp only [Ev.uses, atomUses, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp only [evStep, atomStep, htv, ↓reduceIte]
        exact setV_isSome.mpr (Or.inl rfl)
      · exact inD (ht'.2 (ht'.1.trans htv)).1
    case load d p off =>
      have hp : tk f p = false := ht
      simp only [Ev.uses, atomUses, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp only [evStep, atomStep, htv, ↓reduceIte]
        cases hm : s.m v with
        | some c => simp [hm]
        | none => exact setV_isSome.mpr (Or.inl rfl)
      · rw [hp] at htv; cases htv
    all_goals exact (plain ht hv).elim
  | inK c =>
    have hc : tk f c = false := ht
    simp only [Ev.uses, List.mem_singleton] at hv
    subst hv; rw [hc] at htv; cases htv
  | call g args rets =>
    rcases List.mem_append.mp hv with h | h
    · exact inD (ht.2.1 v h htv)
    · simp only [evStep]
      split
      · exact setVs_isSome.mpr (Or.inl h)
      · exact setVs_isSome.mpr (Or.inl h)
  | skip g args => exact inD (ht.2 v hv htv)

/-- **A typed path's token uses and its defined values are defined at its end.** -/
theorem run_uses : ∀ {es : List Ev} {s : RSt} {D : List V} {vs : List V}, PathTyped P tk tr f D es vs →
    KUses (tk f) D es → DefsAs (tk f) s.m D →
    (∀ v ∈ D, ((evsRun tk f σ s es).1.m v).isSome = true) ∧
      ∀ e ∈ es, ∀ v ∈ e.uses, tk f v = true → ((evsRun tk f σ s es).1.m v).isSome = true
  | [], s, D, _, _, _, hD => by
    rw [evsRun]
    exact ⟨fun v hv => (hD.2 v (hD.1 v hv)).mpr hv, fun _ h => (List.not_mem_nil h).elim⟩
  | e :: es, s, D, vs, ht, hk, hD => by
    rw [evsRun]
    have ih := run_uses (s := (evStep tk f σ s e).1) ht.2 hk.2 (step_defsAs ht.1 hD)
    refine ⟨fun v hv => ih.1 v (List.mem_append_left _ hv), fun e' he v hv htv => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact run_isSome (step_uses ht.1 hD hk.1 v hv htv)
    · exact ih.2 e' he v hv htv

/-! ## Creators -/

/-- `setVs` gives a value of the list the creator at one of its positions. -/
theorem setVs_some {v : V} : ∀ {m : V → Option ℕ} {vs : List V} {cs : List ℕ}, v ∈ vs → cs.length = vs.length →
    ∃ i : ℕ, vs[i]? = some v ∧ setVs m vs cs v = cs[i]?
  | _, [], _, h, _ => (List.not_mem_nil h).elim
  | m, w :: vs, c :: cs, h, hl => by
    rw [setVs]
    by_cases hv : v ∈ vs
    · obtain ⟨i, h1, h2⟩ := setVs_some (m := setV m w ((c :: cs).headD 0)) (cs := cs) hv (by simpa using hl)
      exact ⟨i + 1, by simpa using h1, by simpa using h2⟩
    · have e : v = w := by
        rcases List.mem_cons.mp h with e | e
        · exact e
        · exact absurd e hv
      subst e
      refine ⟨0, rfl, ?_⟩
      rw [setVs_of_not_mem hv, setV_self]
      rfl
  | _, _ :: _, [], _, hl => by simp at hl

/-- A parameter's creator is the argument's at one of its positions. -/
theorem lookup_zip_some {v : V} {c : ℕ} : ∀ {ps : List V} {cs : List ℕ}, (ps.zip cs).lookup v = some c →
    ∃ i : ℕ, ps[i]? = some v ∧ cs[i]? = some c
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, c' :: cs, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    by_cases e : v = p
    · subst e
      simp only [beq_self_eq_true] at h
      exact ⟨0, rfl, by simpa using h⟩
    · have : (v == p) = false := beq_false_of_ne e
      simp only [this] at h
      obtain ⟨i, h1, h2⟩ := lookup_zip_some h
      exact ⟨i + 1, by simpa using h1, by simpa using h2⟩

end

/-! ## The pass names the decoration -/

section Named

variable (P : Core.Program) (tk : FnId → V → Bool) (tr : FnId → ℕ → Bool) (Sg : ℕ → Option KeccakState) (N : ℕ)
  (Hs : K → KeccakState) (W : ℕ → E)

/-- The creators of a node's token values have their states. -/
def MInv (f : FnId) (sp : V → KeccakState) (m : V → Option ℕ) : Prop :=
  ∀ v c, tk f v = true → m v = some c → c < N ∧ Sg c = some (sp v)

/-- The heap's token cells' creators have their addresses' states. -/
def HInv (H : K → Option ℕ) : Prop := ∀ A c, H A = some c → c < N ∧ Sg c = some (Hs A)

/-- **What the pass gives a decorated subtree**: from arguments' creators with its parameters' states, at the
position `n` of its occurrences in `Sg`, the pass counts them; if it agrees, from a heap whose creators have
their states, the heap after it, its returned values' creators and its tree's token values have their states. -/
def FlowN (t : Tree) : Prop :=
  ∀ (d : KDec) (ins outs : ℕ → KeccakState) (rdm : Reader) (args rets : List E) (pc : List ℕ) (n : ℕ)
    (H : K → Option ℕ), t.KSpec P tk Hs d ins outs → t.Valid P rdm args rets → pc.length = args.length →
    (∀ i (hi : i < (t.kStates P d).length), Sg (n + i) = (t.kStates P d)[i]) → n + (t.kStates P d).length ≤ N →
    (t.flow P tk pc n H).n = n + (t.kStates P d).length ∧ (t.flow P tk pc n H).rc.length = rets.length ∧
    ((t.flow P tk pc n H).ok →
      (∀ i p c, (((P.find? t.name).map Fn.params).getD [])[i]? = some p → tk t.name p = true → pc[i]? = some c →
        c < N ∧ Sg c = some (ins i)) →
      HInv Sg N Hs H → HInv Sg N Hs (t.flow P tk pc n H).H ∧
      (∀ i c, (t.flow P tk pc n H).rc[i]? = some c → tr t.name i = true → c < N ∧ Sg c = some (outs i)) ∧
      ((t.flow P tk pc n H).t.toTree tk W).EveryD (NamedSAt P tk Sg N W) d)

variable {P tk tr Sg N Hs W}

section Node

variable {f : FnId} {σ : Val} {sp : V → KeccakState}

/-- **An atom's step keeps the creators' states**, its `KECCAK` creating its `more` output at `s.n`. -/
theorem atomN {s : RSt} {D : List V} {a : Atom} (ht : AtomTyped (tk f) D a) (hD : DefsAs (tk f) s.m D)
    (hcopy : ∀ x y, a = .copy x y → tk f x = true → sp x = sp y)
    (hload : ∀ x p off, a = .load x p off → tk f x = true → sp x = Hs (ldAddr σ p off))
    (hkc : ∀ msgs tok outs imm fl, a = .keccak msgs tok outs imm fl → fl.more = true →
      s.n < N ∧ Sg s.n = some (sp (outs.getD 2 default)))
    (hok : (atomStep tk f σ s a).ok) (hm : MInv tk Sg N f sp s.m) (hH : HInv Sg N Hs s.H) :
    MInv tk Sg N f sp (atomStep tk f σ s a).m ∧ HInv Sg N Hs (atomStep tk f σ s a).H := by
  cases a
  case keccak msgs tok outs imm fl =>
    refine ⟨fun v c hv hc => ?_, hH⟩
    by_cases h : fl.more = true ∧ tk f (outs.getD 2 default) = true
    · simp only [atomStep, h, and_self, ↓reduceIte] at hc
      by_cases e : v = outs.getD 2 default
      · subst e
        rw [setV_self, Option.some.injEq] at hc
        subst hc
        exact hkc msgs tok outs imm fl rfl h.1
      · rw [setV_ne e] at hc
        exact hm v c hv hc
    · simp only [atomStep, h, ↓reduceIte] at hc
      exact hm v c hv hc
  case copy d x =>
    have ht' : tk f d = tk f x ∧ (tk f d = true → x ∈ D ∧ d ∉ D) := ht
    by_cases hd : tk f d = true
    · simp only [atomStep, hd, ↓reduceIte]
      refine ⟨fun v c hv hc => ?_, hH⟩
      by_cases e : v = d
      · subst e
        rw [setV_self, Option.some.injEq] at hc
        have hx : tk f x = true := ht'.1 ▸ hd
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ((hD.2 x hx).mpr (ht'.2 hd).1)
        rw [crOf, hc', Option.getD_some] at hc
        subst hc
        rw [hcopy v x rfl hd]
        exact hm x c' hx hc'
      · rw [setV_ne e] at hc
        exact hm v c hv hc
    · simp only [atomStep, hd, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, hH⟩
  case load d p off =>
    by_cases hd : tk f d = true
    · cases hmd : s.m d with
      | some c =>
        simp only [atomStep, hd, ↓reduceIte, hmd] at hok ⊢
        refine ⟨hm, fun A c' hA => ?_⟩
        simp only [setK] at hA
        split at hA
        · rename_i e
          subst e
          rw [Option.some.injEq] at hA
          subst hA
          rw [← hload d p off rfl hd]
          exact hm d c hd hmd
        · exact hH A c' hA
      | none =>
        simp only [atomStep, hd, ↓reduceIte, hmd] at hok ⊢
        refine ⟨fun v c hv hc => ?_, hH⟩
        by_cases e : v = d
        · subst e
          rw [setV_self, Option.some.injEq] at hc
          obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hok.2
          rw [hc', Option.getD_some] at hc
          subst hc
          rw [hload v p off rfl hd]
          exact hH _ c' hc'
        · rw [setV_ne e] at hc
          exact hm v c hv hc
    · simp only [atomStep, hd, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, hH⟩
  all_goals exact ⟨hm, hH⟩

theorem atomStep_n_keccak {s : RSt} {msgs : List V} {tok : V} {outs : List V} {imm : ℕ} {fl : KeccakFlags} :
    (atomStep tk f σ s (.keccak msgs tok outs imm fl)).n = s.n + 1 := rfl

theorem atomStep_n {s : RSt} : ∀ {a : Atom}, a.isKeccak = false → (atomStep tk f σ s a).n = s.n
  | .keccak .., h => by simp [Atom.isKeccak] at h
  | .copy d x, _ => by simp only [atomStep]; split <;> rfl
  | .load d p off, _ => by
    simp only [atomStep]
    split
    · split <;> rfl
    · rfl
  | .const .., _ | .add .., _ | .mul .., _ | .assertEq .., _ | .assertNe .., _ | .rangeCheck .., _
  | .assertInK .., _ | .frameAddr .., _ | .hint .., _ | .touch .., _ => rfl

theorem calls_one_atom {a : Atom} : (calls [Ev.atom a]).length = 0 := rfl
theorem calls_one_inK {c : V} : (calls [Ev.inK c]).length = 0 := rfl
theorem calls_one_call {g : FnId} {args rets : List V} : (calls [Ev.call g args rets]).length = 1 := rfl
theorem calls_one_skip {g : FnId} {args : List V} : (calls [Ev.skip g args]).length = 1 := rfl

/-- `evStatesL` of an event and the rest. -/
theorem evStatesL_cons {Dk : ℕ → List (Option KeccakState)} {i0 : ℕ} {e : Ev} {es : List Ev} :
    evStatesL sp Dk i0 (e :: es) = evStates sp Dk i0 e ++ evStatesL sp Dk (i0 + (calls [e]).length) es := rfl

/-- Positions after a prefix. -/
theorem pos_drop {L1 L2 : List (Option KeccakState)} {n : ℕ}
    (h : ∀ i (hi : i < (L1 ++ L2).length), Sg (n + i) = (L1 ++ L2)[i]) :
    ∀ i (hi : i < L2.length), Sg (n + L1.length + i) = L2[i] := fun i hi => by
  rw [Nat.add_assoc, h (L1.length + i) (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem pos_take {L1 L2 : List (Option KeccakState)} {n : ℕ}
    (h : ∀ i (hi : i < (L1 ++ L2).length), Sg (n + i) = (L1 ++ L2)[i]) :
    ∀ i (hi : i < L1.length), Sg (n + i) = L1[i] := fun i hi => by
  rw [h i (by simp; omega), List.getElem_append_left hi]

/-- **A node's pass keeps the creators' states**: over its events from `s`, its callees' passes given by
`FlowN`, it counts their occurrences, and if it agrees, the creators of its values and of the heap's cells have
their states and the callees entered are named. -/
theorem evsN (hTT : TokTyped P tk tr) {rdm : Reader} {esA : List Ev} {Dk : ℕ → List (Option KeccakState)}
    (hcopy : ∀ x y, Ev.atom (.copy x y) ∈ esA → tk f x = true → sp x = sp y)
    (hload : ∀ x p off, Ev.atom (.load x p off) ∈ esA → tk f x = true → sp x = Hs (ldAddr σ p off)) :
    ∀ (es : List Ev) (s : RSt) (D : List V) (ks : List Tree) (ds : List KDec) (i0 : ℕ) (vs : List V),
    (∀ e ∈ es, e ∈ esA) → PathTyped P tk tr f D es vs → DefsAs (tk f) s.m D →
    s.ks = Tree.flowKids P tk ks → Tree.KidsValid P rdm σ (calls es) ks → Tree.KSpecKids P tk Hs sp (calls es) ks ds →
    (∀ j, Dk (i0 + j) = (Tree.kStatesKids P ks ds).getD j []) → (∀ k ∈ ks, FlowN P tk tr Sg N Hs W k) →
    (∀ i (hi : i < (evStatesL sp Dk i0 es).length), Sg (s.n + i) = (evStatesL sp Dk i0 es)[i]) →
    s.n + (evStatesL sp Dk i0 es).length ≤ N →
    (evsRun tk f σ s es).1.n = s.n + (evStatesL sp Dk i0 es).length ∧ (evsRun tk f σ s es).1.ks = [] ∧
    ((evsRun tk f σ s es).1.ok → MInv tk Sg N f sp s.m → HInv Sg N Hs s.H →
      MInv tk Sg N f sp (evsRun tk f σ s es).1.m ∧ HInv Sg N Hs (evsRun tk f σ s es).1.H ∧
      Tree.EveryDKids (NamedSAt P tk Sg N W) ((evsRun tk f σ s es).2.map (CTree.toTree tk W)) ds)
  | [], s, D, ks, ds, i0, vs, _, _, _, hks, hkv, hkk, _, _, _, _ => by
    cases ks with
    | cons k ks => exact hkv.elim
    | nil =>
      cases ds with
      | cons d ds => exact hkk.elim
      | nil =>
        rw [evsRun]
        refine ⟨by simp [evStatesL], by rw [hks, flowKids_nil], fun _ hm hH => ⟨hm, hH, trivial⟩⟩
  | e :: es, s, D, ks, ds, i0, vs, hsub, ht, hD, hks, hkv, hkk, hDk, hfn, hpos, hN => by
    have hmono : ∀ k ∈ s.ks, FlowMono k := fun k h => by
      rw [hks] at h; obtain ⟨t, _, rfl⟩ := mem_flowKids h; exact flow_mono t
    have hsub' : ∀ e' ∈ es, e' ∈ esA := fun e' h => hsub e' (List.mem_cons_of_mem _ h)
    have hD' := step_defsAs (σ := σ) (s := s) ht.1 hD
    rw [evStatesL_cons] at hpos hN ⊢
    rw [evsRun]
    dsimp only
    -- the rest of the path, from the step's state
    have rest : ∀ (ks' : List Tree) (ds' : List KDec), (evStep tk f σ s e).1.ks = Tree.flowKids P tk ks' →
        Tree.KidsValid P rdm σ (calls es) ks' → Tree.KSpecKids P tk Hs sp (calls es) ks' ds' →
        (∀ j, Dk (i0 + (calls [e]).length + j) = (Tree.kStatesKids P ks' ds').getD j []) →
        (∀ k ∈ ks', FlowN P tk tr Sg N Hs W k) →
        (evStep tk f σ s e).1.n = s.n + (evStates sp Dk i0 e).length →
        (evsRun tk f σ (evStep tk f σ s e).1 es).1.n = (evStep tk f σ s e).1.n +
          (evStatesL sp Dk (i0 + (calls [e]).length) es).length ∧ (evsRun tk f σ (evStep tk f σ s e).1 es).1.ks = [] ∧
        ((evsRun tk f σ (evStep tk f σ s e).1 es).1.ok → MInv tk Sg N f sp (evStep tk f σ s e).1.m →
          HInv Sg N Hs (evStep tk f σ s e).1.H →
          MInv tk Sg N f sp (evsRun tk f σ (evStep tk f σ s e).1 es).1.m ∧
            HInv Sg N Hs (evsRun tk f σ (evStep tk f σ s e).1 es).1.H ∧
            Tree.EveryDKids (NamedSAt P tk Sg N W)
              ((evsRun tk f σ (evStep tk f σ s e).1 es).2.map (CTree.toTree tk W)) ds') :=
      fun ks' ds' hks' hkv' hkk' hDk' hfn' hn' =>
        evsN hTT hcopy hload es _ _ ks' ds' _ vs hsub' ht.2 hD' hks' hkv' hkk' hDk' hfn'
          (fun i hi => by rw [hn']; exact pos_drop hpos i hi) (by rw [hn']; simp at hN; omega)
    cases e with
    | atom a =>
      have hks' : (evStep tk f σ s (.atom a)).1.ks = Tree.flowKids P tk ks := by
        simp only [evStep]; rw [atomStep_ks]; exact hks
      have hn' : (evStep tk f σ s (.atom a)).1.n = s.n + (evStates sp Dk i0 (.atom a)).length := by
        cases hka : a.isKeccak
        · simp only [evStep]
          rw [atomStep_n hka]
          cases a <;> simp_all [evStates, Atom.isKeccak]
        · cases a <;> simp_all [Atom.isKeccak, evStep, evStates, atomStep_n_keccak]
      obtain ⟨h1, h2, h3⟩ :=
        rest ks ds hks' hkv hkk (fun j => by rw [calls_one_atom, Nat.add_zero]; exact hDk j) hfn hn'
      refine ⟨by rw [h1, hn']; simp; omega, h2, fun hok hm hH => ?_⟩
      have hm1 := run_mono (step_ks_mono (e := .atom a) (σ := σ) (f := f) hmono) hok
      obtain ⟨hmA, hHA⟩ := atomN ht.1 hD (fun x y e hx => hcopy x y (e ▸ hsub _ List.mem_cons_self) hx)
        (fun x p off e hx => hload x p off (e ▸ hsub _ List.mem_cons_self) hx)
        (fun msgs tok outs imm fl e hmore => by
          subst e
          have h0 := hpos 0 (by simp [evStates])
          simp only [Nat.add_zero, evStates, hmore, ↓reduceIte, List.cons_append, List.getElem_cons_zero] at h0
          exact ⟨by simp [evStates] at hN; omega, h0⟩) hm1.1 hm hH
      obtain ⟨r1, r2, r3⟩ := h3 hok hmA hHA
      exact ⟨r1, r2, by simpa [evStep] using r3⟩
    | inK c =>
      obtain ⟨h1, h2, h3⟩ := rest ks ds hks hkv hkk (fun j => by rw [calls_one_inK, Nat.add_zero]; exact hDk j) hfn
        (by simp [evStep, evStates])
      refine ⟨by rw [h1]; simp [evStep, evStates], h2, fun hok hm hH => ?_⟩
      obtain ⟨r1, r2, r3⟩ := h3 hok hm hH
      exact ⟨r1, r2, by simpa [evStep] using r3⟩
    | call g args rets =>
      rw [calls_call] at hkv hkk
      cases ks with
      | nil => exact hkv.elim
      | cons k ks =>
        cases ds with
        | nil => exact hkk.elim
        | cons dk ds =>
          obtain ⟨hn, hc, hkv'⟩ := hkv
          have hkV : k.Valid P rdm (args.map σ) (rets.map σ) := hc
          have hK : k.KSpec P tk Hs dk (spAt sp args) (spAt sp rets) := hkk.1 rfl
          rw [flowKids_cons] at hks
          have hDk0 : Dk i0 = k.kStates P dk := by simpa [Tree.kStatesKids] using hDk 0
          have e1 : evStep tk f σ s (.call g args rets) =
              (⟨setVs s.m rets (k.flow P tk (args.map (crOf s.m)) s.n s.H).rc,
                (k.flow P tk (args.map (crOf s.m)) s.n s.H).n, (k.flow P tk (args.map (crOf s.m)) s.n s.H).H,
                s.ok ∧ (k.flow P tk (args.map (crOf s.m)) s.n s.H).ok, Tree.flowKids P tk ks⟩,
                [(k.flow P tk (args.map (crOf s.m)) s.n s.H).t]) := by
            simp only [evStep, hks]
          obtain ⟨fng, hfg, hkind⟩ := ht.1.1
          have hname : k.name = g := hn
          have hpos0 : ∀ i (hi : i < (k.kStates P dk).length), Sg (s.n + i) = (k.kStates P dk)[i] := by
            have := pos_take hpos
            simp only [evStates, hDk0] at this
            exact this
          have hFk := hfn k List.mem_cons_self dk (spAt sp args) (spAt sp rets) rdm (args.map σ) (rets.map σ)
            (args.map (crOf s.m)) s.n s.H hK hkV (by simp) hpos0
            (by have := hN; simp only [List.length_append, evStates, hDk0] at this; omega)
          obtain ⟨hFn, hFl, hFo⟩ := hFk
          have hn' : (evStep tk f σ s (.call g args rets)).1.n =
              s.n + (evStates sp Dk i0 (.call g args rets)).length := by
            rw [e1]; simp only [evStates, hDk0]; exact hFn
          have hks' : (evStep tk f σ s (.call g args rets)).1.ks = Tree.flowKids P tk ks := by rw [e1]
          obtain ⟨h1, h2, h3⟩ := rest ks ds hks' hkv' hkk.2
            (fun j => by
              rw [calls_one_call, Nat.add_assoc, Nat.add_comm 1 j]
              simpa [Tree.kStatesKids] using hDk (j + 1))
            (fun k' hk' => hfn k' (List.mem_cons_of_mem _ hk')) hn'
          refine ⟨by rw [h1, hn']; simp; omega, h2, fun hok hm hH => ?_⟩
          have hm1 := run_mono (step_ks_mono (e := .call g args rets) (σ := σ) (f := f) hmono) hok
          rw [e1] at hm1
          obtain ⟨hHo, hrc, hnm⟩ := hFo hm1.1.2 (fun i p c hp htp hc => by
              rw [hname] at hp htp
              rw [hfg] at hp
              simp only [Option.map_some, Option.getD_some] at hp
              have hl : fng.params.length = args.length := by
                simpa using congrArg List.length hkind
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
              have hia : i < args.length := by omega
              have hta : tk f args[i] = true := by
                have := congrArg (·[i]?) hkind
                simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hia,
                  Option.map_some, Option.some.injEq] at this
                rw [← this]; exact htp
              rw [List.getElem?_map, List.getElem?_eq_getElem hia, Option.map_some, Option.some.injEq] at hc
              obtain ⟨c', hc'⟩ :=
                Option.isSome_iff_exists.mp ((hD.2 _ hta).mpr (ht.1.2.1 _ (List.getElem_mem hia) hta))
              rw [crOf, hc', Option.getD_some] at hc
              subst hc
              obtain ⟨hcN, hcS⟩ := hm _ c' hta hc'
              refine ⟨hcN, hcS.trans ?_⟩
              simp [spAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hia]) hH
          have hmA : MInv tk Sg N f sp (evStep tk f σ s (.call g args rets)).1.m := by
            rw [e1]
            intro v c hv hc
            dsimp only at hc
            by_cases hr : v ∈ rets
            · obtain ⟨i, hi, he⟩ := setVs_some (m := s.m)
                (cs := (k.flow P tk (args.map (crOf s.m)) s.n s.H).rc) hr (by rw [hFl, List.length_map])
              rw [he] at hc
              have hil : i < rets.length := (List.getElem?_eq_some_iff.mp hi).1
              have htr : tr k.name i = true := by
                rw [hname]
                have := congrArg (·[i]?) ht.1.2.2.1
                simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_range hil,
                  Option.some.injEq] at this
                rw [← this]; exact hv
              obtain ⟨hcN, hcS⟩ := hrc i c hc htr
              refine ⟨hcN, hcS.trans ?_⟩
              simp [spAt, List.getD_eq_getElem?_getD, List.getElem?_map, hi]
            · rw [setVs_of_not_mem hr] at hc
              exact hm v c hv hc
          have hHA : HInv Sg N Hs (evStep tk f σ s (.call g args rets)).1.H := by rw [e1]; exact hHo
          obtain ⟨r1, r2, r3⟩ := h3 hok hmA hHA
          refine ⟨r1, r2, ?_⟩
          rw [e1] at r3 ⊢
          simp only [List.singleton_append, List.map_cons]
          exact ⟨hnm, r3⟩
    | skip g args =>
      rw [calls_skip] at hkv hkk
      cases ks with
      | nil => exact hkv.elim
      | cons k ks =>
        cases ds with
        | nil => exact hkk.elim
        | cons dk ds =>
          obtain ⟨hn, hc, hkv'⟩ := hkv
          have hc' : (∃ f σ', k = .phantom f σ') ∧ Phantom P k (args.map σ) := hc
          obtain ⟨⟨g', σk, rfl⟩, -⟩ := hc'
          rw [flowKids_cons] at hks
          have e1 : evStep tk f σ s (.skip g args) =
              (⟨s.m, s.n, s.H, s.ok ∧ True, Tree.flowKids P tk ks⟩,
                [.phantom g' σk (crOf (paramCr P g' (args.map (crOf s.m))))]) := by
            simp only [evStep, hks, flow_phantom, phantomFlow]
          have hn' : (evStep tk f σ s (.skip g args)).1.n = s.n + (evStates sp Dk i0 (.skip g args)).length := by
            rw [e1]; simp [evStates]
          have hks' : (evStep tk f σ s (.skip g args)).1.ks = Tree.flowKids P tk ks := by rw [e1]
          obtain ⟨h1, h2, h3⟩ := rest ks ds hks' hkv' hkk.2
            (fun j => by
              rw [calls_one_skip, Nat.add_assoc, Nat.add_comm 1 j]
              simpa [Tree.kStatesKids] using hDk (j + 1))
            (fun k' hk' => hfn k' (List.mem_cons_of_mem _ hk')) hn'
          refine ⟨by rw [h1, hn']; simp [evStates], h2, fun hok hm hH => ?_⟩
          have hmA : MInv tk Sg N f sp (evStep tk f σ s (.skip g args)).1.m := by rw [e1]; exact hm
          have hHA : HInv Sg N Hs (evStep tk f σ s (.skip g args)).1.H := by rw [e1]; exact hH
          obtain ⟨r1, r2, r3⟩ := h3 hok hmA hHA
          refine ⟨r1, r2, ?_⟩
          rw [e1] at r3 ⊢
          simp only [List.singleton_append, List.map_cons, toTree_phantom]
          exact ⟨trivial, r3⟩

end Node

/-- **Every subtree's pass names its decoration.** -/
theorem flowN_all (hTT : TokTyped P tk tr) (hU : KeccakUsesTyped P tk) : ∀ t, FlowN P tk tr Sg N Hs W t := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro d ins outs rdm args rets pc n H hK hv hpc hpos hN
    cases d with
    | node sp fe ds =>
    obtain ⟨-, fn, es, vs, hf, hw, h1, h2, h3, h4, hkk⟩ := hK
    obtain ⟨fn', hf', hp, es', vs', hw', hr, hes, hkv⟩ := hv
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Out.ret.injEq] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    have hfP := List.mem_of_find?_eq_some hf
    have hid := Program.id_of_find? hf
    have hev : ∀ {bs ks'}, (Tree.node f σ bs ks').events P = es := events_node hf hw
    have ht := hTT.path fn hfP σ es vs hw
    have hu := hU fn hfP σ es vs hw
    rw [hid] at ht hu
    have hlp : fn.params.length = pc.length := by rw [hpc, ← hp, List.length_map]
    have hD0 := defsAs_params (tk := tk) hf hlp
    have hkS : (Tree.node f σ bufs kids).kStates P (.node sp fe ds) =
        evStatesL sp (fun i => (Tree.kStatesKids P kids ds).getD i []) 0 es := by
      rw [Tree.kStates, hev]
    have ho : (Tree.node f σ bufs kids).flow P tk pc n H =
        let r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es
        ⟨.node f σ (crOf r.1.m) bufs (r.2 ++ r.1.ks.map fun k => (k [] r.1.n r.1.H).t), r.1.n, r.1.H,
          vs.map (crOf r.1.m), r.1.ok⟩ := by
      rw [flow_node]
      simp only [nodeFlow, hev, retsOf_eq hf hw]
    rw [hkS] at hpos hN ⊢
    rw [ho]
    dsimp only
    obtain ⟨e1, e2, e3⟩ := evsN (Dk := fun i => (Tree.kStatesKids P kids ds).getD i []) hTT h3
      (fun x p off hx htx => h4 x p off hx htx) es ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ _ kids ds 0 vs
      (fun e he => he) ht hD0 rfl hkv hkk (fun j => by simp) ih hpos hN
    refine ⟨e1, by rw [List.length_map, ← hr, List.length_map], fun hok hpar hH => ?_⟩
    have hm0 : MInv tk Sg N f sp (paramCr P f pc) := fun v c hv hc => by
      simp only [paramCr, hf, Option.map_some, Option.getD_some] at hc
      obtain ⟨i, hi, hci⟩ := lookup_zip_some hc
      obtain ⟨hcN, hcS⟩ := hpar i v c (by simpa [Tree.name, hf] using hi) hv hci
      exact ⟨hcN, by rw [h1 i v hi hv]; exact hcS⟩
    obtain ⟨m1, m2, m3⟩ := e3 hok hm0 hH
    set r := evsRun tk f σ ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩ es with hr_def
    obtain ⟨D', hT', hD'⟩ := run_defsAs (σ := σ) (s := ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩) ht hD0
    refine ⟨m2, fun i c hc htr => ?_, ?_⟩
    · rw [List.getElem?_map] at hc
      obtain ⟨v, hvi, rfl⟩ := Option.map_eq_some_iff.mp hc
      have hil : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
      have htv : tk f v = true := by
        have := congrArg (·[i]?) (pathTyped_rets ht)
        simp only [List.getElem?_map, hvi, Option.map_some, List.getElem?_range hil, Option.some.injEq] at this
        rw [this]; exact htr
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((hD'.2 v htv).mpr (hT'.2 v (List.mem_of_getElem? hvi) htv))
      obtain ⟨hcN, hcS⟩ := m1 v c htv hc
      rw [crOf, hc, Option.getD_some]
      exact ⟨hcN, by rw [← h2 i v hvi htv]; exact hcS⟩
    · rw [e2, List.map_nil, List.append_nil, toTree_node]
      refine ⟨fun fn2 es2 vs2 hf2 hw2 p htp hpu => ?_, m3⟩
      rw [hf, Option.some.injEq] at hf2
      subst hf2
      have hw3 : walk (tokVal tk W f σ (crOf r.1.m)) fn.body = walk σ fn.body :=
        walk_congr_conds fn.body fun v hv => tokVal_of_false (by rw [← hid]; exact hTT.conds fn hfP v hv)
      rw [hw3, hw, Out.ret.injEq] at hw2
      obtain ⟨rfl, rfl⟩ := hw2
      have hU' := run_uses (σ := σ) (s := ⟨paramCr P f pc, n, H, True, Tree.flowKids P tk kids⟩) ht hu hD0
      have hs : (r.1.m p).isSome = true := by
        rcases hpu with hpp | ⟨e, he, hpe⟩
        · exact hU'.1 p (List.mem_filter.mpr ⟨hpp, htp⟩)
        · exact hU'.2 e he p hpe htp
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨hcN, hcS⟩ := m1 p c htp hc
      exact ⟨c, hcN, by rw [tokVal_of_true htp, crOf, hc]; rfl, hcS⟩
  · intro _ _ _ _ _ _ _ _ _ _ hv
    exact hv.elim

end Named


section Flow

variable {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {W : ℕ → E}

/-- The callees' states of trees with creators, their passes'. -/
theorem kStatesKids_flows : ∀ {kids : List Tree} {kids' : List CTree},
    (∀ k ∈ kids, ∀ pc n H d, ((k.flow P tk pc n H).t.toTree tk W).kStates P d = k.kStates P d) →
    List.Forall₂ (Tree.Flows P tk) kids kids' →
    ∀ ds : List KDec, Tree.kStatesKids P (kids'.map (CTree.toTree tk W)) ds = Tree.kStatesKids P kids ds
  | _, _, _, .nil, ds => by cases ds <;> simp [Tree.kStatesKids]
  | k :: ks, c :: cs, ih, .cons hk hks, ds => by
    obtain ⟨pc, n, H, rfl⟩ := hk
    cases ds with
    | nil => simp [Tree.kStatesKids]
    | cons d ds =>
      rw [List.map_cons, Tree.kStatesKids, Tree.kStatesKids, ih k List.mem_cons_self pc n H d,
        kStatesKids_flows (fun k' hk' => ih k' (List.mem_cons_of_mem _ hk')) hks ds]

/-- **The pass keeps the decoration's states of the occurrences.** -/
theorem kStates_flow (hTT : TokTyped P tk tr) : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ) (d : KDec),
    ((t.flow P tk pc n H).t.toTree tk W).kStates P d = t.kStates P d := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro pc n H d
    obtain ⟨ci, kids', h, hf⟩ := flows_kids (P := P) (tk := tk) (f := f) (σ := σ) (bufs := bufs) (kids := kids)
      (pc := pc) (n := n) (H := H)
    rw [h, toTree_node]
    cases d with
    | node sp fe ds =>
      rw [Tree.kStates, Tree.kStates, events_tokVal hTT, kStatesKids_flows ih hf ds]
  · intro pc n H d
    rw [flow_phantom_t, toTree_phantom]
    cases d; simp [Tree.kStates]

/-- **The re-tokened tree's states are the tree's.** -/
theorem kStates_retok (hTT : TokTyped P tk tr) (t : Tree) (d : KDec) : (t.retok P tk W).kStates P d = t.kStates P d :=
  kStates_flow hTT t [] 0 _ d

/-- **The pass keeps every node's values off its token values**: the re-chosen tree is the tree's, off them. -/
theorem sameOff_flow : ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ),
    t.SameOff tk ((t.flow P tk pc n H).t.toTree tk W) := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => ?_)
  · intro pc n H
    obtain ⟨ci, kids', h, hf⟩ := flows_kids (P := P) (tk := tk) (f := f) (σ := σ) (bufs := bufs) (kids := kids)
      (pc := pc) (n := n) (H := H)
    rw [h, toTree_node]
    refine ⟨rfl, rfl, fun v hv => tokVal_of_false hv, ?_⟩
    clear h
    induction hf with
    | nil => trivial
    | cons hk _ ihl =>
      obtain ⟨pc', n', H', rfl⟩ := hk
      exact ⟨ih _ List.mem_cons_self pc' n' H', ihl fun k hk => ih k (List.mem_cons_of_mem _ hk)⟩
  · intro pc n H
    rw [flow_phantom_t, toTree_phantom]
    exact ⟨rfl, fun v hv => tokVal_of_false hv⟩

/-- **The re-tokened tree is the tree off its token values.** -/
theorem sameOff_retok (t : Tree) : t.SameOff tk (t.retok P tk W) := sameOff_flow t [] 0 _

/-- **A typed program's branches read no token value.** -/
theorem walkOff_of_typed (hTT : TokTyped P tk tr) : WalkOff P tk := fun f fn σ σ' hf hσ => by
  have hid := Program.id_of_find? hf
  exact walk_congr_conds fn.body fun v hv =>
    hσ v (by rw [← hid]; exact hTT.conds fn (List.mem_of_find?_eq_some hf) v hv)

end Flow

section Final

variable {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {Hs : K → KeccakState}

/-- **The re-tokened tree's token values are their creators' words**, each creator below the tree's occurrences
holding the value's state in the decoration. -/
theorem Tree.KSpec.namedS (hTT : TokTyped P tk tr) (hU : KeccakUsesTyped P tk) {t : Tree} {d : KDec}
    (hK : t.KSpec P tk Hs d (fun _ => zeroState) (fun _ => zeroState)) {rdm : Reader} (hv : t.Valid P rdm [] [])
    (hok : (t.retokOut P tk).ok) (W : ℕ → E) :
    (t.retok P tk W).EveryD (NamedSAt P tk (t.kSpecO P d) (t.kStates P d).length W) d := by
  have h := flowN_all (Sg := t.kSpecO P d) (N := (t.kStates P d).length) (Hs := Hs) (W := W) hTT hU t d _ _ rdm
    [] [] [] 0 (fun _ => none) hK hv rfl
    (fun i hi => by simp [Tree.kSpecO, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]) (by simp)
  exact (h.2.2 hok (fun i p c _ _ hc => by simp at hc) (fun A c hA => by simp at hA)).2.2

/-- **The re-tokened tree is named**, on a table naming each occurrence's state by `W` of its rank. -/
theorem Tree.KSpec.named (hTT : TokTyped P tk tr) (hU : KeccakUsesTyped P tk) {t : Tree} {d : KDec}
    (hK : t.KSpec P tk Hs d (fun _ => zeroState) (fun _ => zeroState)) {rdm : Reader} (hv : t.Valid P rdm [] [])
    (hok : (t.retokOut P tk).ok) {W : ℕ → E} {rd : Reader}
    (hW : ∀ c < (t.kStates P d).length, ∀ X, t.kSpecO P d c = some X → rd.TokenOf (W c) X) :
    (t.retok P tk W).Named P tk rd d :=
  Tree.EveryD.mono (fun _ _ _ _ h fn es vs hf hw p htp hpu => by
    obtain ⟨c, hc, he, hs⟩ := h fn es vs hf hw p htp hpu
    rw [he]
    exact hW c hc _ hs) (hK.namedS hTT hU hv hok W)

end Final

end

end LeanVM.Guest.Memory
