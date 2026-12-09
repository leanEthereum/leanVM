/-
  LeanVM.Guest.CoreMode.Fam.RefKSpecOcc

  A decorated tree's `KECCAK` occurrences (`B2C.treeOccs`) along its decoration's states (`Tree.kStates`) and entries
  (`Tree.kEnts`): one for one, each a `KECCAK` atom of a node with its decoration's data.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKSpec
public import LeanVM.Guest.B2C.B2

/-!
# Occurrences and the decoration

`B2C.treeOccs` lists a tree's `KECCAK` atom occurrences in DFS event order, as `Tree.kStates` and `Tree.kEnts` list
the decoration's state and entry of each. On a valid tree they correspond one for one (`kStates_occs`,
`kEnts_occs`): occurrence `j` has a state exactly when it has a `more` output, it is a `KECCAK` atom of the path of
a node whose decoration's data satisfy what the tree's do (`OccIn`), and a free one takes, exact with its value,
the entry `kEnts` gives it, when each node is `KeccakExactAtF` with its entries.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B2C

@[expose] public section

/-- The `KECCAK` atom of an occurrence. -/
def _root_.LeanVM.Guest.B2C.KOcc.atom (o : KOcc) : Atom := .keccak o.msgs o.tok o.outs o.imm o.flags

/-- **An occurrence in a node satisfying `Q`**: a `KECCAK` atom of the path of a node of its function and valuation
whose decoration's data satisfy `Q`. -/
def OccIn (Q : FnId → Val → (V → KeccakState) → List (List E) → Prop) (o : KOcc) : Prop :=
  ∃ sp fe, Q o.j o.σ sp fe ∧ Ev.atom o.atom ∈ (Memory.Tree.node o.j o.σ [] []).events coreProgram

/-- **A free occurrence exact with its entry's value**, `e?` its entry. -/
def OccEnt (rd : Reader) (e? : Option (List E)) (o : KOcc) : Prop :=
  o.flags.free = true → ∃ e, e? = some e ∧ ∃ v, entryValue o.atom e = some v ∧ KeccakExactV rd o.σ v o.atom

section Events

variable {sp : V → KeccakState} {j fp : ℕ} {σ : Val}

/-- The states of events and their occurrences correspond, their callees' doing so. -/
theorem evStatesL_occs {R : Option KeccakState → KOcc → Prop} {Dk1 : ℕ → List (Option KeccakState)}
    {Dk2 : ℕ → List KOcc} (hk : ∀ i, List.Forall₂ R (Dk1 i) (Dk2 i)) :
    ∀ (es : List Ev) (n : ℕ), (∀ msgs tok outs imm fl, Ev.atom (.keccak msgs tok outs imm fl) ∈ es →
      R (if fl.more then some (sp (outs.getD 2 default)) else none) ⟨j, fp, σ, msgs, tok, outs, imm, fl⟩) →
    List.Forall₂ R (evStatesL sp Dk1 n es) (evOccs j fp σ Dk2 n es)
  | [], _, _ => .nil
  | e :: es, n, ha => by
    rw [evStatesL, evOccs]
    refine List.rel_append ?_ (evStatesL_occs hk es _ fun msgs tok outs imm fl h =>
      ha msgs tok outs imm fl (List.mem_cons_of_mem _ h))
    cases e with
    | atom a =>
      cases a
      case keccak msgs tok outs imm fl => exact .cons (ha msgs tok outs imm fl List.mem_cons_self) .nil
      all_goals exact .nil
    | inK _ => exact .nil
    | call g args rets => exact hk n
    | skip g args => exact .nil

theorem drop_cons_getD {α : Type} {d : α} : ∀ {l : List α} {i : ℕ} {a : α} {rest : List α}, l.drop i = a :: rest →
    l.getD i d = a ∧ l.drop (i + 1) = rest
  | [], _, _, _, h => by simp at h
  | b :: l, 0, a, rest, h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | b :: l, i + 1, a, rest, h => by
    simp only [List.drop_succ_cons] at h
    obtain ⟨h1, h2⟩ := drop_cons_getD h
    exact ⟨by simpa using h1, by simpa using h2⟩

theorem freeAtoms_cons {e : Ev} {es : List Ev} : freeAtoms (e :: es) = freeAtoms [e] ++ freeAtoms es := by
  simp only [freeAtoms, List.filterMap_cons, List.filterMap_nil]
  split <;> simp

/-- The entries of events and their occurrences correspond, their callees' doing so, the free `KECCAK`s from the
`i`-th exact with the entries from the `i`-th. -/
theorem evEntsL_occs {rd : Reader} {fe : List (List E)} {Dk1 : ℕ → List (Option (List E))} {Dk2 : ℕ → List KOcc}
    (hk : ∀ i, List.Forall₂ (OccEnt rd) (Dk1 i) (Dk2 i)) :
    ∀ (es : List Ev) (n i : ℕ),
    List.Forall₂ (fun a e => ∃ v, entryValue a e = some v ∧ KeccakExactV rd σ v a) (freeAtoms es) (fe.drop i) →
    List.Forall₂ (OccEnt rd) (evEntsL fe Dk1 n i es) (evOccs j fp σ Dk2 n es)
  | [], _, _, _ => .nil
  | e :: es, n, i, hF => by
    rw [evEntsL, evOccs]
    rw [freeAtoms_cons] at hF
    cases e with
    | atom a =>
      cases a
      case keccak msgs tok outs imm fl =>
        cases hfr : fl.free
        · have h0 : freeAtoms [Ev.atom (.keccak msgs tok outs imm fl)] = [] := by
            simp [freeAtoms, Atom.isFree, hfr]
          rw [h0, List.nil_append] at hF
          refine List.rel_append (.cons (fun h => by rw [hfr] at h; cases h) .nil) ?_
          rw [h0, List.length_nil, Nat.add_zero]
          exact evEntsL_occs hk es _ i hF
        · have h0 : freeAtoms [Ev.atom (.keccak msgs tok outs imm fl)] = [.keccak msgs tok outs imm fl] := by
            simp [freeAtoms, Atom.isFree, hfr]
          rw [h0, List.singleton_append] at hF
          obtain ⟨e0, rest, hF0, hrest, hdrop⟩ := List.forall₂_cons_left_iff.mp hF
          obtain ⟨hg, hd⟩ := drop_cons_getD (d := []) hdrop
          refine List.rel_append (.cons (fun _ => ⟨e0, by simp only [hfr, ↓reduceIte, hg], hF0⟩) .nil) ?_
          rw [← hd] at hrest
          rw [h0, List.length_singleton]
          exact evEntsL_occs hk es _ (i + 1) hrest
      all_goals
        refine List.rel_append .nil ?_
        exact evEntsL_occs hk es _ _ (by simpa [freeAtoms, Atom.isFree] using hF)
    | inK _ =>
      refine List.rel_append .nil ?_
      exact evEntsL_occs hk es _ _ (by simpa [freeAtoms] using hF)
    | call g args rets =>
      refine List.rel_append (hk n) ?_
      exact evEntsL_occs hk es _ _ (by simpa [freeAtoms] using hF)
    | skip g args =>
      refine List.rel_append .nil ?_
      exact evEntsL_occs hk es _ _ (by simpa [freeAtoms] using hF)

end Events

section Trees

variable {rdm : Reader}

theorem kidsOccs_nil_getD {ps : List (ℕ × ℕ)} {i : ℕ} : (kidsOccs ps []).getD i [] = [] := by
  cases ps <;> simp [kidsOccs]

mutual
/-- **A valid decorated tree's states and occurrences correspond**: one for one, a state exactly at a `more`
output, each occurrence in a node whose decoration's data satisfy `Q`. -/
theorem kStates_occs (Q : FnId → Val → (V → KeccakState) → List (List E) → Prop) :
    ∀ (t : Memory.Tree) (p : ℕ × ℕ) (d : KDec) {args rets : List E}, t.Valid coreProgram rdm args rets →
      t.EveryD Q d →
      List.Forall₂ (fun x o => x.isSome = o.flags.more ∧ OccIn Q o) (t.kStates coreProgram d) (treeOccs p t)
  | .node f σ bufs kids, p, .node sp fe ds, args, rets, hv, hQ => by
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
    have hev : ∀ {bs ks'}, (Memory.Tree.node f σ bs ks').events coreProgram = es := events_node hf hw
    rw [Tree.kStates, treeOccs, hev]
    refine evStatesL_occs (fun i => kStatesKids_occs Q (calls es) kids _ ds
      (by rw [length_kidPos, List.length_map]) hkv hQ.2 i) es 0 fun msgs tok outs imm fl ha =>
        ⟨by cases fl.more <;> simp, sp, fe, hQ.1, by rw [hev]; exact ha⟩
  | .phantom .., _, _, _, _, hv, _ => hv.elim

/-- `kStates_occs` of the callees, by call index. -/
theorem kStatesKids_occs (Q : FnId → Val → (V → KeccakState) → List (List E) → Prop) {σ : Val} :
    ∀ (cs : List Call) (ks : List Memory.Tree) (ps : List (ℕ × ℕ)) (ds : List KDec), ps.length = ks.length →
      Tree.KidsValid coreProgram rdm σ cs ks → Tree.EveryDKids Q ks ds → ∀ i,
      List.Forall₂ (fun x o => x.isSome = o.flags.more ∧ OccIn Q o)
        ((Tree.kStatesKids coreProgram ks ds).getD i []) ((kidsOccs ps ks).getD i [])
  | _, [], ps, ds, _, _, _, i => by
    rw [kidsOccs_nil_getD]
    cases ds <;> simp [Tree.kStatesKids]
  | c :: cs, k :: ks, q :: ps, d :: ds, hl, ⟨_, hc, hkv⟩, ⟨hk, hks⟩, i => by
    cases i with
    | zero =>
      simp only [Tree.kStatesKids, kidsOccs, List.getD_cons_zero]
      cases ht : c.taken
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
        obtain ⟨⟨g, σ', rfl⟩, -⟩ := hc
        simp [Tree.kStates, treeOccs]
      · simp only [ht, ↓reduceIte] at hc
        exact kStates_occs Q k q d hc hk
    | succ i =>
      simp only [Tree.kStatesKids, kidsOccs, List.getD_cons_succ]
      exact kStatesKids_occs Q cs ks ps ds (by simpa using hl) hkv hks i
  | [], _ :: _, _, _, _, hkv, _, _ => hkv.elim
  | _ :: _, _ :: _, [], _, hl, _, _, _ => by simp at hl
  | _ :: _, _ :: _, _ :: _, [], _, _, hks, _ => hks.elim
end

mutual
/-- **A valid decorated tree's entries and occurrences correspond**, each node `KeccakExactAtF` on `rd` with its
entries: each free occurrence exact with the value of the entry `kEnts` gives it. -/
theorem kEnts_occs (rd : Reader) :
    ∀ (t : Memory.Tree) (p : ℕ × ℕ) (d : KDec) {args rets : List E}, t.Valid coreProgram rdm args rets →
      t.EveryD (fun f σ _ fe => KeccakExactAtF coreProgram rd f σ fe) d →
      List.Forall₂ (OccEnt rd) (t.kEnts coreProgram d) (treeOccs p t)
  | .node f σ bufs kids, p, .node sp fe ds, args, rets, hv, hQ => by
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
    have hev : ∀ {bs ks'}, (Memory.Tree.node f σ bs ks').events coreProgram = es := events_node hf hw
    rw [Tree.kEnts, treeOccs, hev]
    have hF := hQ.1.2
    rw [hev] at hF
    exact evEntsL_occs (fun i => kEntsKids_occs rd (calls es) kids _ ds
      (by rw [length_kidPos, List.length_map]) hkv hQ.2 i) es 0 0 (by rw [List.drop_zero]; exact hF)
  | .phantom .., _, _, _, _, hv, _ => hv.elim

/-- `kEnts_occs` of the callees, by call index. -/
theorem kEntsKids_occs (rd : Reader) {σ : Val} :
    ∀ (cs : List Call) (ks : List Memory.Tree) (ps : List (ℕ × ℕ)) (ds : List KDec), ps.length = ks.length →
      Tree.KidsValid coreProgram rdm σ cs ks →
      Tree.EveryDKids (fun f σ _ fe => KeccakExactAtF coreProgram rd f σ fe) ks ds → ∀ i,
      List.Forall₂ (OccEnt rd) ((Tree.kEntsKids coreProgram ks ds).getD i []) ((kidsOccs ps ks).getD i [])
  | _, [], ps, ds, _, _, _, i => by
    rw [kidsOccs_nil_getD]
    cases ds <;> simp [Tree.kEntsKids]
  | c :: cs, k :: ks, q :: ps, d :: ds, hl, ⟨_, hc, hkv⟩, ⟨hk, hks⟩, i => by
    cases i with
    | zero =>
      simp only [Tree.kEntsKids, kidsOccs, List.getD_cons_zero]
      cases ht : c.taken
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
        obtain ⟨⟨g, σ', rfl⟩, -⟩ := hc
        simp [Tree.kEnts, treeOccs]
      · simp only [ht, ↓reduceIte] at hc
        exact kEnts_occs rd k q d hc hk
    | succ i =>
      simp only [Tree.kEntsKids, kidsOccs, List.getD_cons_succ]
      exact kEntsKids_occs rd cs ks ps ds (by simpa using hl) hkv hks i
  | [], _ :: _, _, _, _, hkv, _, _ => hkv.elim
  | _ :: _, _ :: _, [], _, hl, _, _, _ => by simp at hl
  | _ :: _, _ :: _, _ :: _, [], _, _, hks, _ => hks.elim
end

end Trees

end

end LeanVM.Guest.EndExec
