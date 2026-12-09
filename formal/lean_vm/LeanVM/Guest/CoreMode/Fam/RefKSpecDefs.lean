/-
  LeanVM.Guest.CoreMode.Fam.RefKSpecDefs

  What a function with `KECCAK` atoms provides for the reference's chain table: a spec decoration of the call tree
  (`KDec`, `Tree.KSpec`), each node's `KECCAK`s exact from it at every re-choice of its token values (`KNode`), the
  free `KECCAK`s with their hinted values (`KeccakExactV`, `KeccakExactAtF`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKeccak

/-!
# The spec decoration of a call tree

The reference re-chooses the words of the token values of B1's tree: each holds the token word of the `KECCAK` that
created it. A node's `KECCAK`s are then exact on the reference's table when each token value names, on that table,
the state the node's proof assigns it. This file states what B1 provides for that.

* `KDec`: per node, `sp v` the spec state of each token value `v` and `fe` the entries its free `KECCAK`s take, in
  event order; its callees' decorations in call order.
* `KNode P tk f σ sp fe`: at every valuation `σ'` equal to `σ` off the token values `tk f` and the temporaries
  (`Program.temps`), whose path holds on a reader of the memory, on every reader whose table names each token value
  of the path by `sp`, the node's `KECCAK`s are exact, its free ones with the hinted values of `fe`
  (`KeccakExactAtF`). `KNode.of_data` builds it from a node lemma generic in `σ` and a predicate on the data values
  that a re-choice of tokens and temporaries keeps.
* `Tree.KSpec P tk t d ins outs`: every node of `t` is `KNode` with its decoration; its token parameter at position
  `i` has the state `ins i`, its returned token at position `i` the state `outs i`, a copy of a token the state of
  its source, and each callee entered has its caller's states of the arguments and returned values.
* `KeccakExactV rd σ v a`: `KeccakExact` with the hinted value `v`; `KeccakExactAtF`: a node's `KECCAK`s exact,
  its free ones (`Atom.isFree`) with the hinted values of the entries `fe` in event order (`entryValue`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-! ## Free `KECCAK`s -/

/-- A `KECCAK` atom taking a hinted value. -/
def _root_.LeanVM.Guest.Core.Atom.isFree : Atom → Bool
  | .keccak _ _ _ _ flags => flags.free
  | _ => false

/-- The atoms of events taking a hinted value, in order. -/
def freeAtoms (es : List Ev) : List Atom :=
  es.filterMap fun e => match e with
    | .atom a => if a.isFree then some a else none
    | _ => none

/-- The hinted value a free `KECCAK` takes from the entry `e` of its stream (`Prover.Exec.hintedValue`): `e`'s
first `18` bytes, `4` for an encoding's counter. -/
def entryValue : Atom → List E → Option (Vector UInt8 18)
  | .keccak _ _ _ _ flags, e =>
    LeanVM.Prover.Exec.hintedValue (e.getD 0 0) (e.getD 1 0) (if flags.enc then 4 else 18)
  | _, _ => none

/-- **A `KECCAK` atom exact with the hinted value `v`**: `KeccakExact` with its value given. `True` for other
atoms. -/
def KeccakExactV (rd : Reader) (σ : Val) (v : Vector UInt8 18) : Atom → Prop
  | .keccak msgs tok outs imm flags =>
    ∃ (prev : KeccakState) (input : KeccakState),
      (if flags.linked then rd.TokenOf (σ tok) prev else prev = zeroState) ∧
      keccakInput flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) prev v.toList = some input ∧
      let O := keccakF1600 input
      (match flags.sw with
        | some c => (cellsOf flags (msgs.map σ) 0).limb 0 = 0 ∧
          streamWindow c ((outs.map σ).getD 0 0) ((outs.map σ).getD 1 0) = outputValue O
        | none => (flags.w0 = true → (outs.map σ).getD 0 0 = firstOutputCell O) ∧
          (flags.w1 = true → (outs.map σ).getD 1 0 = secondOutputCell flags.trunc O)) ∧
      (flags.more = true → rd.TokenOf ((outs.map σ).getD 2 0) O)
  | _ => True

/-- **A node's `KECCAK`s exact, its free ones with the entries `fe`**: each `KECCAK` of its path exact, and its
free ones, in event order, exact with the hinted values of `fe`'s entries in order. -/
def KeccakExactAtF (P : Core.Program) (rd : Reader) (f : FnId) (σ : Val) (fe : List (List E)) : Prop :=
  KeccakExactAt P rd f σ ∧
    List.Forall₂ (fun a e => ∃ v, entryValue a e = some v ∧ KeccakExactV rd σ v a)
      (freeAtoms ((Memory.Tree.node f σ [] []).events P)) fe

variable {rd : Reader} {σ : Val}

/-- A `KECCAK` exact with a hinted value is exact. -/
theorem KeccakExactV.exact {v : Vector UInt8 18} : ∀ {a : Atom}, KeccakExactV rd σ v a → KeccakExact rd σ a
  | .keccak .., ⟨prev, input, h⟩ => ⟨prev, v, input, h⟩
  | .const .., _ | .add .., _ | .mul .., _ | .copy .., _ | .load .., _ | .assertEq .., _ | .assertNe .., _
  | .rangeCheck .., _ | .assertInK .., _ | .frameAddr .., _ | .hint _, _ | .touch .., _ => trivial

/-- An exact `KECCAK` is exact with some hinted value. -/
theorem KeccakExact.exists_v : ∀ {a : Atom}, KeccakExact rd σ a → ∃ v, KeccakExactV rd σ v a
  | .keccak .., ⟨prev, v, input, h⟩ => ⟨v, prev, input, h⟩
  | .const .., _ | .add .., _ | .mul .., _ | .copy .., _ | .load .., _ | .assertEq .., _ | .assertNe .., _
  | .rangeCheck .., _ | .assertInK .., _ | .frameAddr .., _ | .hint _, _ | .touch .., _ => ⟨default, trivial⟩

/-- **A node without free `KECCAK`s on its path takes no entries.** -/
theorem keccakExactAtF_nil {P : Core.Program} {f : FnId}
    (hn : freeAtoms ((Memory.Tree.node f σ [] []).events P) = []) (h : KeccakExactAt P rd f σ) :
    KeccakExactAtF P rd f σ [] :=
  ⟨h, by rw [hn]; exact List.Forall₂.nil⟩

/-! ## The decoration -/

/-- **A spec decoration of a call tree**: per node, the spec state of each token value (`sp`) and the entries its
free `KECCAK`s take, in event order (`fe`); its callees' decorations in call order. -/
inductive KDec where
  | node (sp : V → KeccakState) (fe : List (List E)) (kids : List KDec)

/-- A decoration with no states and no entries, for a callee without tokens (a phantom's, say). -/
def KDec.none : KDec := .node (fun _ => zeroState) [] []

mutual
/-- The decoration of a tree without tokens: no states and no entries at each node. -/
def KDec.of : Tree → KDec
  | .node _ _ _ kids => .node (fun _ => zeroState) [] (KDec.ofKids kids)
  | .phantom .. => KDec.none

/-- `KDec.of` of each callee. -/
def KDec.ofKids : List Tree → List KDec
  | [] => []
  | k :: ks => KDec.of k :: KDec.ofKids ks
end

/-- **A node's `KECCAK`s exact from its decoration**: at every valuation `σ'` equal to `σ` off the token values
`tk f` and the temporaries whose path holds on a reader `rdm` of the memory, on every reader `rd` whose table names
each token value of the path (a parameter or a value its events name) by its state `sp`, the node's `KECCAK`s are
exact, the free ones with the entries `fe`. -/
def KNode (P : Core.Program) (tk : FnId → V → Bool) (f : FnId) (σ : Val) (sp : V → KeccakState)
    (fe : List (List E)) : Prop :=
  ∀ σ' : Val, (∀ v, tk f v = false → v ∉ P.temps f → σ' v = σ v) →
    ∀ (rdm rd : Reader) (fn : Fn) (es : List Ev) (vs : List V),
    P.find? f = some fn → walk σ' fn.body = .ret es vs → (∀ e ∈ es, e.Holds rdm σ') →
    (∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ' p) (sp p)) →
    KeccakExactAtF P rd f σ' fe

/-- The states a caller passes a callee: its states of the call's values, `zeroState` past them. -/
def spAt (sp : V → KeccakState) (vs : List V) (i : ℕ) : KeccakState := (vs.map sp).getD i zeroState


end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

mutual
/-- **A call tree decorated by spec states**: each node `KNode` with its decoration; its token parameter at position
`i` of state `ins i`, its returned token at position `i` of state `outs i`, a copy of a token of its source's state,
a token a load stores or reads at an address of the state `H` gives it; each callee entered decorated with its
caller's states of the call's arguments and returned values. -/
def Tree.KSpec (P : Core.Program) (tk : FnId → V → Bool) (H : K → KeccakState) :
    Tree → KDec → (ℕ → KeccakState) → (ℕ → KeccakState) → Prop
  | .node f σ _ kids, .node sp fe ds, ins, outs => KNode P tk f σ sp fe ∧
      ∃ fn es vs, P.find? f = some fn ∧ walk σ fn.body = .ret es vs ∧
        (∀ i p, fn.params[i]? = some p → tk f p = true → sp p = ins i) ∧
        (∀ i p, vs[i]? = some p → tk f p = true → sp p = outs i) ∧
        (∀ x y, Ev.atom (.copy x y) ∈ es → tk f x = true → sp x = sp y) ∧
        (∀ x p off, Ev.atom (.load x p off) ∈ es → tk f x = true →
          sp x = H ((σ p).limb 0 * addressOfIndex off)) ∧
        Tree.KSpecKids P tk H sp (calls es) kids ds
  | .phantom .., _, _, _ => True

/-- `Tree.KSpec` of each callee entered, with its caller's states `sp` of the call's values. -/
def Tree.KSpecKids (P : Core.Program) (tk : FnId → V → Bool) (H : K → KeccakState) (sp : V → KeccakState) :
    List Call → List Tree → List KDec → Prop
  | [], [], [] => True
  | c :: cs, k :: ks, d :: ds =>
    (c.taken = true → k.KSpec P tk H d (spAt sp c.args) (spAt sp c.rets)) ∧ Tree.KSpecKids P tk H sp cs ks ds
  | _, _, _ => False
end

section

variable {P : Core.Program} {tk : FnId → V → Bool} {H : K → KeccakState} {rdm : Reader}

mutual
/-- **A valid tree without tokens is decorated**, by `KDec.of`: each node of a function without token values whose
`KECCAK`s are exact without states (`KNode` with no states and no entries; `KNode.of_free` for a function without
`KECCAK` atoms). -/
theorem Tree.KSpec.of_none : ∀ (t : Tree) {args rets : List E} {ins outs : ℕ → KeccakState},
    t.Valid P rdm args rets →
    t.Every (fun f σ => (∀ v, tk f v = false) ∧ KNode P tk f σ (fun _ => zeroState) []) →
    t.KSpec P tk H (KDec.of t) ins outs
  | .node f σ b ks, _, _, _, _, ⟨fn, hf, _, es, vs, hw, _, _, hkv⟩, ⟨⟨htv, hn⟩, hk⟩ => by
    rw [KDec.of]
    refine ⟨hn, fn, es, vs, hf, hw, ?_, ?_, ?_, ?_, Tree.KSpec.of_noneKids (calls es) ks hkv hk⟩ <;>
      simp [htv]
  | .phantom .., _, _, _, _, hv, _ => hv.elim

/-- `Tree.KSpec.of_none` of the callees. -/
theorem Tree.KSpec.of_noneKids {σ : Val} : ∀ (cs : List Call) (ks : List Tree),
    Tree.KidsValid P rdm σ cs ks →
    Tree.EveryKids (fun f σ => (∀ v, tk f v = false) ∧ KNode P tk f σ (fun _ => zeroState) []) ks →
    Tree.KSpecKids P tk H (fun _ => zeroState) cs ks (KDec.ofKids ks)
  | [], [], _, _ => by rw [KDec.ofKids]; trivial
  | c :: cs, k :: ks, ⟨_, hkv, hv⟩, ⟨hk, hks⟩ => by
    rw [KDec.ofKids]
    refine ⟨fun hc => ?_, Tree.KSpec.of_noneKids cs ks hv hks⟩
    simp only [hc, ↓reduceIte] at hkv
    exact Tree.KSpec.of_none k hkv hk
  | [], _ :: _, hv, _ => hv.elim
  | _ :: _, [], hv, _ => hv.elim
end

end

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

variable {σ : Val}

/-! ## Building `KNode` -/

variable {P : Core.Program} {tk : FnId → V → Bool} {f : FnId} {sp : V → KeccakState} {fe : List (List E)}

/-- **`KNode` from a node lemma and a predicate on data values**: `D` holds of `σ` and of every valuation equal to
it off the token values `tk f` and the temporaries when it holds of `σ`; the node lemma, generic in the valuation,
gives the node's `KECCAK`s exact from `D`, the path and the token values' states. -/
theorem KNode.of_data (D : Val → Prop) (hD : D σ)
    (hc : ∀ σ', (∀ v, tk f v = false → v ∉ P.temps f → σ' v = σ v) → D σ → D σ')
    (hn : ∀ σ' (rdm rd : Reader) (fn : Fn) (es : List Ev) (vs : List V), P.find? f = some fn →
      walk σ' fn.body = .ret es vs → (∀ e ∈ es, e.Holds rdm σ') → D σ' →
      (∀ p, tk f p = true → (p ∈ fn.params ∨ ∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ' p) (sp p)) →
      KeccakExactAtF P rd f σ' fe) :
    KNode P tk f σ sp fe :=
  fun σ' hσ rdm rd fn es vs hf hw hes ht => hn σ' rdm rd fn es vs hf hw hes (hc σ' hσ hD) ht

/-- A function without `KECCAK` atoms has no free one on its path. -/
theorem freeAtoms_nil_of_free (hf : f ∉ keccakFns) (σ : Val) :
    freeAtoms ((Memory.Tree.node f σ [] []).events coreProgram) = [] := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hfind : coreProgram.find? f with
  | none => rfl
  | some fn =>
    have hn : fn.id = f := by simpa using List.find?_some hfind
    have hk : fn.hasKeccak = false := by
      cases h : fn.hasKeccak
      · rfl
      · exact absurd (hn ▸ hasKeccak_of_mem (List.mem_of_find?_eq_some hfind) h) hf
    simp only
    cases hw : walk σ fn.body with
    | ret es vs =>
      simp only [freeAtoms, List.filterMap_eq_nil_iff]
      intro e he
      cases e with
      | atom a =>
        have h := walk_noKeccak hk hw a he
        cases a <;> simp_all [Atom.isFree, Atom.isKeccak]
      | _ => rfl
    | fall _ => simp [freeAtoms]
    | stuck => simp [freeAtoms]

/-- **`KNode` of a function without `KECCAK` atoms**, on any decoration without entries. -/
theorem KNode.of_free (hf : f ∉ keccakFns) : KNode coreProgram tk f σ sp [] := by
  intro σ' _ rdm rd fn es vs _ _ _ _
  exact keccakExactAtF_nil (freeAtoms_nil_of_free hf σ') (keccakExactAt_free hf rd σ')

end

end LeanVM.Guest.EndExec
