/-
  LeanVM.Guest.CoreMode.Fam.RefKSpec

  A tree decorated by spec states (`Tree.KSpec`), its token values re-chosen and named on a table by their states:
  every node's `KECCAK`s exact on that table.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpecDefs

/-!
# From the decoration to exactness

`t.KSpec P tk H d ins outs` (`RefKSpecDefs.lean`) is what B1 proves of its tree `t`. The reference re-chooses the
words of `t`'s token values: a tree `t'` of the same shape whose valuations agree with `t`'s off the token values
(`Tree.SameOff`). When no branch reads a token value (`WalkOff`), `t'` takes `t`'s paths, and when each token value
of a path of `t'` names its decoration's state on the table of `rd` (`Tree.Named`), each node of `t'` is
`KeccakExactAtF` on `rd` with its decoration's entries (`Tree.KSpec.exactF`): `KNode` applied at the re-chosen
valuation. `KeccakChainExactFn` of every function follows (`Tree.KSpec.chainExact`).

A decoration of `t` is one of its re-choice of temporaries (`Tree.KSpec.retemp`). `Tree.kStates` and `Tree.kEnts` list
the decoration's state of each `KECCAK` occurrence's `more` output and the entry each free one takes, in DFS event
order.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

mutual
/-- **Two trees of one shape, their valuations agreeing off the token values `tk`**: the same functions, buffers
and callees, each node's valuation in `t'` equal to its valuation in `t` at each value outside `tk` of its
function. -/
def Tree.SameOff (tk : FnId → V → Bool) : Tree → Tree → Prop
  | .node f σ b ks, .node f' σ' b' ks' =>
    f' = f ∧ b' = b ∧ (∀ v, tk f v = false → σ' v = σ v) ∧ Tree.SameOffKids tk ks ks'
  | .phantom f σ, .phantom f' σ' => f' = f ∧ ∀ v, tk f v = false → σ' v = σ v
  | _, _ => False

/-- `Tree.SameOff` of the callees, in order. -/
def Tree.SameOffKids (tk : FnId → V → Bool) : List Tree → List Tree → Prop
  | [], [] => True
  | k :: ks, k' :: ks' => k.SameOff tk k' ∧ Tree.SameOffKids tk ks ks'
  | _, _ => False
end

mutual
/-- **A predicate of every node of a decorated tree**, with its decoration's states and entries, each callee
decorated; a phantom is not checked. -/
def Tree.EveryD (Q : FnId → Val → (V → KeccakState) → List (List E) → Prop) : Tree → KDec → Prop
  | .node f σ _ kids, .node sp fe ds => Q f σ sp fe ∧ Tree.EveryDKids Q kids ds
  | .phantom .., _ => True

/-- `Tree.EveryD` of the callees with their decorations, in order. -/
def Tree.EveryDKids (Q : FnId → Val → (V → KeccakState) → List (List E) → Prop) :
    List Tree → List KDec → Prop
  | [], _ => True
  | k :: ks, d :: ds => k.EveryD Q d ∧ Tree.EveryDKids Q ks ds
  | _ :: _, [] => False
end

/-- **No branch of a function reads its token values**: two valuations agreeing off them take one path. -/
def WalkOff (P : Core.Program) (tk : FnId → V → Bool) : Prop :=
  ∀ f fn σ σ', P.find? f = some fn → (∀ v, tk f v = false → σ' v = σ v) →
    walk σ' fn.body = walk σ fn.body

/-- A node's token values named on a table: each token value of its path (a parameter or a value its events name)
names its decoration's state on the table of `rd`. -/
def NamedAt (P : Core.Program) (tk : FnId → V → Bool) (rd : Reader) (f : FnId) (σ : Val) (sp : V → KeccakState)
    (_ : List (List E)) : Prop :=
  ∀ fn es vs, P.find? f = some fn → walk σ fn.body = .ret es vs →
    ∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ p) (sp p)

/-- **A decorated tree's token values named on a table** (`NamedAt` at every node). -/
abbrev Tree.Named (P : Core.Program) (tk : FnId → V → Bool) (rd : Reader) : Tree → KDec → Prop :=
  Tree.EveryD (NamedAt P tk rd)

section Exact

variable {P : Core.Program} {tk : FnId → V → Bool} {H : K → KeccakState} {rdm rd : Reader}

/-- An `EveryD` of a predicate implying another is one of the other. -/
theorem Tree.EveryD.mono {Q Q' : FnId → Val → (V → KeccakState) → List (List E) → Prop}
    (hQ : ∀ f σ sp fe, Q f σ sp fe → Q' f σ sp fe) : ∀ {t : Tree} {d : KDec}, t.EveryD Q d → t.EveryD Q' d
  | .node .., .node .., h => ⟨hQ _ _ _ _ h.1, everyDKids_mono hQ h.2⟩
  | .phantom .., _, _ => trivial
where
  everyDKids_mono (hQ : ∀ f σ sp fe, Q f σ sp fe → Q' f σ sp fe) :
      ∀ {ks : List Tree} {ds : List KDec}, Tree.EveryDKids Q ks ds → Tree.EveryDKids Q' ks ds
    | _ :: _, _ :: _, h => ⟨Tree.EveryD.mono hQ h.1, everyDKids_mono hQ h.2⟩
    | [], _, _ => trivial
    | _ :: _, [], h => h.elim

/-- **Forgetting the decoration**: an `EveryD` of a predicate reading no decoration is an `Every`. -/
theorem Tree.EveryD.every {Q : FnId → Val → Prop} :
    ∀ {t : Tree} {d : KDec}, t.EveryD (fun f σ _ _ => Q f σ) d → t.Every Q
  | .node .., .node .., h => ⟨h.1, everyDKids_every h.2⟩
  | .phantom .., _, _ => trivial
where
  everyDKids_every : ∀ {ks : List Tree} {ds : List KDec},
      Tree.EveryDKids (fun f σ _ _ => Q f σ) ks ds → Tree.EveryKids Q ks
    | _ :: _, _ :: _, h => ⟨Tree.EveryD.every h.1, everyDKids_every h.2⟩
    | [], _, _ => trivial
    | _ :: _, [], h => h.elim

mutual
/-- **A decorated tree's re-choice is exact**: `t` decorated by `d` (`Tree.KSpec`), `t'` of its shape agreeing with it
off the token values and valid on a reader `rdm` of the memory, each token value of `t'`'s paths naming its state
on the table of `rd`: each node of `t'` is `KeccakExactAtF` on `rd` with its decoration's entries. -/
theorem Tree.KSpec.exactF (hW : WalkOff P tk) : ∀ (t t' : Tree) (d : KDec) {ins outs : ℕ → KeccakState}
    {args rets : List E}, t.KSpec P tk H d ins outs → t.SameOff tk t' → t'.Valid P rdm args rets →
    t'.Named P tk rd d → t'.EveryD (fun f σ _ fe => KeccakExactAtF P rd f σ fe) d
  | .node f σ b ks, .node f' σ' b' ks', .node sp fe ds, _, _, _, _, hK, hs, hv, hN => by
    obtain ⟨hf1, hb1, hoff, hsk⟩ := hs
    subst f' b'
    obtain ⟨hnode, fn, es, vs, hf, hw, -, -, -, -, hkids⟩ := hK
    obtain ⟨fn', hf', -, es', vs', hw', -, hes, hkv⟩ := hv
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    have hw2 : walk σ' fn.body = .ret es vs := by rw [hW f fn σ σ' hf hoff, hw]
    rw [hw2, Out.ret.injEq] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    exact ⟨hnode σ' (fun v hv _ => hoff v hv) rdm rd fn es vs hf hw2 hes (hN.1 fn es vs hf hw2),
      Tree.KSpec.exactFKids hW (calls es) ks ks' ds hkids hsk hkv hN.2⟩
  | .node .., .phantom .., _, _, _, _, _, _, hs, _, _ => hs.elim
  | .phantom .., .node .., _, _, _, _, _, _, hs, _, _ => hs.elim
  | .phantom .., .phantom .., _, _, _, _, _, _, _, hv, _ => hv.elim

/-- `Tree.KSpec.exactF` of the callees. -/
theorem Tree.KSpec.exactFKids (hW : WalkOff P tk) {sp : V → KeccakState} {σ' : Val} :
    ∀ (cs : List Call) (ks ks' : List Tree) (ds : List KDec), Tree.KSpecKids P tk H sp cs ks ds →
      Tree.SameOffKids tk ks ks' → Tree.KidsValid P rdm σ' cs ks' → Tree.EveryDKids (NamedAt P tk rd) ks' ds →
      Tree.EveryDKids (fun f σ _ fe => KeccakExactAtF P rd f σ fe) ks' ds
  | [], [], [], _, _, _, _, _ => trivial
  | c :: cs, k :: ks, k' :: ks', d :: ds, hK, hs, hv, hN => by
    refine ⟨?_, Tree.KSpec.exactFKids hW cs ks ks' ds hK.2 hs.2 hv.2.2 hN.2⟩
    obtain ⟨-, hkv, -⟩ := hv
    cases hc : c.taken
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hkv
      obtain ⟨⟨g, σg, rfl⟩, -⟩ := hkv
      trivial
    · simp only [hc, ↓reduceIte] at hkv
      exact Tree.KSpec.exactF hW k k' d (hK.1 hc) hs.1 hkv hN.1
  | [], [], _ :: _, _, _, hs, _, _ => hs.elim
  | [], _ :: _, _, _, hK, _, _, _ => hK.elim
  | _ :: _, [], _, _, hK, _, _, _ => hK.elim
  | _ :: _, _ :: _, [], _, _, hs, _, _ => hs.elim
  | _ :: _, _ :: _, _ :: _, [], hK, _, _, _ => hK.elim
end

/-- **Every node of the re-choice exact**, on the table of `rd`. -/
theorem Tree.KSpec.every (hW : WalkOff P tk) {t t' : Tree} {d : KDec} {ins outs : ℕ → KeccakState}
    {args rets : List E} (hK : t.KSpec P tk H d ins outs) (hs : t.SameOff tk t') (hv : t'.Valid P rdm args rets)
    (hN : t'.Named P tk rd d) : t'.Every (KeccakExactAt P rd) :=
  Tree.EveryD.every ((Tree.KSpec.exactF hW t t' d hK hs hv hN).mono fun _ _ _ _ h => h.1)

/-- **The obligations of every function on the re-choice**, on the table of `rd`. -/
theorem Tree.KSpec.chainExact {tk : FnId → V → Bool} (hW : WalkOff coreProgram tk) {t t' : Tree} {d : KDec}
    {ins outs : ℕ → KeccakState} {args rets : List E} (hK : t.KSpec coreProgram tk H d ins outs)
    (hs : t.SameOff tk t') (hv : t'.Valid coreProgram rdm args rets) (hN : t'.Named coreProgram tk rd d) (f : FnId) :
    KeccakChainExactFn rd t' f :=
  Tree.Every.mono (Q' := fun g σ => g = f → KeccakExactAt coreProgram rd g σ) (fun _ _ h _ => h)
    (hK.every hW hs hv hN)

end Exact

/-! ## The re-choice of temporaries -/

section Retemp

variable {P : Core.Program} {tk : FnId → V → Bool} {H : K → KeccakState} {fs : FnId → ℕ}
  {ν : ℕ → FnId → Val → V → E}

mutual
/-- **A decorated tree's re-choice of temporaries is decorated** with the same states: `KNode` allows any
temporaries, and the paths, the pointers of token loads and the callees are kept. -/
theorem Tree.KSpec.retemp (hF : P.Fresh) : ∀ (t : Tree) (pos : ℕ × ℕ) {d : KDec} {ins outs : ℕ → KeccakState},
    t.KSpec P tk H d ins outs → (t.retemp P fs ν pos).KSpec P tk H d ins outs
  | .node f σ bufs kids, pos, .node sp fe ds, ins, outs, ⟨hn, fn, es, vs, hf, hw, h1, h2, h3, h4, hk⟩ => by
    rw [retemp_node]
    have hu : ∀ e ∈ es, ∀ v ∈ e.uses, retempVal P ν pos.1 f σ v = σ v := fun e he v hv => by
      have := walk_within (σ := σ) fn.body
      rw [hw] at this
      exact retempVal_uses hF hf (this.1 e he v hv)
    refine ⟨fun σ' hσ => hn σ' fun v ht hm => (hσ v ht hm).trans (by simp only [retempVal, hm, ↓reduceIte]),
      fn, es, vs, hf, by rw [walk_retemp hF hf]; exact hw, h1, h2, h3, fun x p off hx ht => ?_,
      Tree.KSpecKids.retemp hF (calls es) _ kids ds (by rw [length_kidPos, List.length_map]) hk⟩
    rw [hu _ hx p (by simp [Ev.uses, atomUses])]
    exact h4 x p off hx ht
  | .phantom .., pos, _, _, _, _ => by rw [retemp_phantom]; trivial

/-- `Tree.KSpec.retemp` of the callees at their positions. -/
theorem Tree.KSpecKids.retemp (hF : P.Fresh) {sp : V → KeccakState} :
    ∀ (cs : List Call) (ps : List (ℕ × ℕ)) (ks : List Tree) (ds : List KDec), ps.length = ks.length →
      Tree.KSpecKids P tk H sp cs ks ds → Tree.KSpecKids P tk H sp cs (Tree.retempKids P fs ν ps ks) ds
  | [], _, [], [], _, h => by rw [retempKids_nil]; exact h
  | c :: cs, p :: ps, k :: ks, d :: ds, hl, h => by
    rw [retempKids_cons]
    exact ⟨fun hc => Tree.KSpec.retemp hF k p (h.1 hc),
      Tree.KSpecKids.retemp hF cs ps ks ds (by simpa using hl) h.2⟩
  | [], _, [], _ :: _, _, h => h.elim
  | [], _, _ :: _, _, _, h => h.elim
  | _ :: _, _, [], _, _, h => h.elim
  | _ :: _, _, _ :: _, [], _, h => h.elim
  | _ :: _, [], _ :: _, _ :: _, hl, _ => by simp at hl
end

end Retemp

/-! ## The states of the `KECCAK` occurrences -/

section States

variable (P : Core.Program)

/-- The states one event contributes, in the decoration `sp`, its callees' lists `Dk` by call index `n`: a `KECCAK`
atom's state of its `more` output (none without one), an entered call its callee's. -/
def evStates (sp : V → KeccakState) (Dk : ℕ → List (Option KeccakState)) (n : ℕ) : Ev → List (Option KeccakState)
  | .atom (.keccak _ _ outs _ flags) => [if flags.more then some (sp (outs.getD 2 default)) else none]
  | .call .. => Dk n
  | _ => []

/-- `evStates` of events in order, the call index advancing at each frame set up. -/
def evStatesL (sp : V → KeccakState) (Dk : ℕ → List (Option KeccakState)) : ℕ → List Ev → List (Option KeccakState)
  | _, [] => []
  | n, e :: es => evStates sp Dk n e ++ evStatesL sp Dk (n + (calls [e]).length) es

mutual
/-- **The decoration's state of each `KECCAK` occurrence** of a decorated tree, in DFS event order (a taken call's
subtree at its call event, a phantom none): the state of its `more` output, none without one. -/
noncomputable def Tree.kStates : Tree → KDec → List (Option KeccakState)
  | t@(.node _ _ _ kids), .node sp _ ds =>
    evStatesL sp (fun i => (Tree.kStatesKids kids ds).getD i []) 0 (t.events P)
  | .phantom .., _ => []

/-- `Tree.kStates` of each callee with its decoration. -/
noncomputable def Tree.kStatesKids : List Tree → List KDec → List (List (Option KeccakState))
  | k :: ks, d :: ds => k.kStates d :: Tree.kStatesKids ks ds
  | _, _ => []
end

/-- **The spec table of a decorated tree**: occurrence `j`'s state (`Tree.kStates`), none for one without a `more`
output or past the last. -/
noncomputable def Tree.kSpecO (t : Tree) (d : KDec) (j : ℕ) : Option KeccakState := (t.kStates P d).getD j none

/-- The entries one event's free `KECCAK`s take, its node's entries `fe` from the `i`-th, its callees' lists `Dk` by
call index `n`: a free `KECCAK`'s entry, none for another, an entered call its callee's. -/
def evEnts (fe : List (List E)) (Dk : ℕ → List (Option (List E))) (n i : ℕ) : Ev → List (Option (List E))
  | .atom (.keccak _ _ _ _ flags) => [if flags.free then some (fe.getD i []) else none]
  | .call .. => Dk n
  | _ => []

/-- `evEnts` of events in order, the call index advancing at each frame set up, the entry at each free `KECCAK`. -/
def evEntsL (fe : List (List E)) (Dk : ℕ → List (Option (List E))) : ℕ → ℕ → List Ev → List (Option (List E))
  | _, _, [] => []
  | n, i, e :: es => evEnts fe Dk n i e ++ evEntsL fe Dk (n + (calls [e]).length) (i + (freeAtoms [e]).length) es

mutual
/-- **The decoration's entry of each `KECCAK` occurrence** of a decorated tree, in DFS event order: a free one's, in
its node's event order, none for another. -/
noncomputable def Tree.kEnts : Tree → KDec → List (Option (List E))
  | t@(.node _ _ _ kids), .node _ fe ds => evEntsL fe (fun i => (Tree.kEntsKids kids ds).getD i []) 0 0 (t.events P)
  | .phantom .., _ => []

/-- `Tree.kEnts` of each callee with its decoration. -/
noncomputable def Tree.kEntsKids : List Tree → List KDec → List (List (Option (List E)))
  | k :: ks, d :: ds => k.kEnts d :: Tree.kEntsKids ks ds
  | _, _ => []
end

end States

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **A `KECCAK` exact with the hinted value `v` outputs the sponge** of its message words, of the one state its
token names (`prev0`, the state `refPrev` gives on the reference) and of `v` (`kOutput`); its output words are the
output's, a stream write's cell `0` has a zero low limb and under `more` its token names it. -/
theorem kOutput_of_exactV {rd : Reader} {σ : Val} {v : Vector UInt8 18} {msgs : List V} {tok : V} {outs : List V}
    {imm : ℕ} {flags : KeccakFlags} (h : KeccakExactV rd σ v (.keccak msgs tok outs imm flags))
    {prev0 : KeccakState}
    (hprev : ∀ X, (if flags.linked then rd.TokenOf (σ tok) X else X = zeroState) → X = prev0) :
    ∃ O, LeanVM.Prover.Exec.kOutput (cellsOf flags (msgs.map σ)) (K.ofBits imm) flags prev0 v = some O ∧
      (match flags.sw with
        | some c => (cellsOf flags (msgs.map σ) 0).limb 0 = 0 ∧
          streamWindow c ((outs.map σ).getD 0 0) ((outs.map σ).getD 1 0) = outputValue O
        | none => (flags.w0 = true → (outs.map σ).getD 0 0 = firstOutputCell O) ∧
          (flags.w1 = true → (outs.map σ).getD 1 0 = secondOutputCell flags.trunc O)) ∧
      (flags.more = true → rd.TokenOf ((outs.map σ).getD 2 0) O) := by
  obtain ⟨prev, input, hp, hi, hw⟩ := h
  obtain rfl := hprev prev hp
  exact ⟨keccakF1600 input, by simp [LeanVM.Prover.Exec.kOutput, hi], hw⟩

end

end LeanVM.Guest.EndExec
