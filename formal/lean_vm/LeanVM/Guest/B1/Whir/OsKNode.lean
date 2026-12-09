/-
  LeanVM.Guest.B1.Whir.OsKNode

  `open_stacked`'s node at every re-choice of its token values and temporaries (`KNode`), and its decoration's
  clauses local to the node.
-/

module

public import LeanVM.Guest.B1.Whir.OsKeccak
public import LeanVM.Guest.CoreMode.Fam.RefKSpecDefs
public import LeanVM.Guest.CoreMode.Fam.RefRank
import LeanVM.Guest.B1.Whir.DataAll
import LeanVM.Guest.B1.Whir.RateFree
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.B1.Common.PathKeccak

/-!
# `open_stacked`, `KNode`

Every `KECCAK` on a path of `open_stacked`'s template is a site's (`os_site_of_path`), so it names its site's token
and its token output; a decoration `sp` naming the run's sponges (`OsSp`: the parameter token `1` and each token from
outside its sponge's state, each site's own token its permutation) names every site's token its state
(`sp_of_chain`). A re-choice keeps the sites' message and output cells when no `KECCAK` of the body reads a token
value as data (`osAtomOk`; no temporary is named on a path: `not_mem_temps_of_path`), so `site_keccakExact` applies
at every re-choice: `open_stacked_knode`.

`open_stacked_kspec_local`: the decoration's clauses local to the node (`Tree.KSpec`), when its token parameter is `1`
alone, it returns no token value and no copy or load writes one (`OsKinds`): the parameter has `ins 1 = A0`, the
other clauses are empty.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.EndExec

@[expose] public section

/-! ## The decoration -/

/-- **`open_stacked`'s decoration**: its token parameter (`1`) has the state `A0`, each site's own token (`out + 2`)
its sponge's permutation, each token from outside (`OsSite.ext`) its sponge's state. -/
def OsSp (sp : V → KeccakState) (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) : Prop :=
  sp (.n 1) = A0 ∧
    ∀ x ∈ osSites c A0 D, sp (.n (x.out + 2)) = x.s.perm ∧ (x.ext = true → sp (.n x.tok) = x.s.state)

/-- **Every site's token has its sponge's state** under the decoration: from outside by the decoration, else the
token the site before wrote. -/
theorem sp_of_chain {sp : V → KeccakState} : ∀ (p : Option OsSite) (l : List OsSite), OsChain p l →
    (∀ y, p = some y → sp (.n (y.out + 2)) = y.s.perm) →
    (∀ x ∈ l, sp (.n (x.out + 2)) = x.s.perm ∧ (x.ext = true → sp (.n x.tok) = x.s.state)) →
    ∀ x ∈ l, sp (.n x.tok) = x.s.state
  | _, [], _, _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | p, x :: xs, ⟨hx, hc⟩, hp, hl => by
    have hx' : sp (.n x.tok) = x.s.state := by
      cases he : x.ext
      · obtain ⟨y, rfl, ht, hs⟩ := hx he
        rw [ht, hs]
        exact hp y rfl
      · exact (hl x List.mem_cons_self).2 he
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx'
    · exact sp_of_chain (some x) xs hc (fun y hy ↦ by cases hy; exact (hl x List.mem_cons_self).1)
        (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)) z hz

/-! ## A path's `KECCAK`s -/

/-- The site's `KECCAK` atom. -/
def OsSite.atom (x : OsSite) : Atom := .keccak (x.ins.map V.n) (.n x.tok) (osRun x.out 3) 0 fsFlags

/-- The site's data cells: its output's two cells and its message cells. -/
def OsSite.cells (x : OsSite) : List ℕ := x.out :: (x.out + 1) :: x.ins

theorem OsSite.cell_mem_uses (x : OsSite) {j : ℕ} (hj : j ∈ x.cells) : V.n j ∈ (Ev.atom x.atom).uses := by
  simp only [OsSite.cells, List.mem_cons] at hj
  simp only [Ev.uses, atomUses, OsSite.atom, osRun, List.mem_append, List.mem_map, List.mem_cons, List.mem_range]
  rcases hj with rfl | rfl | hj
  · exact Or.inr (Or.inr ⟨0, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, by omega, rfl⟩)
  · exact Or.inl ⟨j, hj, rfl⟩

theorem OsSite.tok_mem_uses (x : OsSite) : V.n x.tok ∈ (Ev.atom x.atom).uses := by
  simp [Ev.uses, atomUses, OsSite.atom]

theorem OsSite.out_mem_uses (x : OsSite) : V.n (x.out + 2) ∈ (Ev.atom x.atom).uses := by
  simp only [Ev.uses, atomUses, OsSite.atom, osRun, List.mem_append, List.mem_map, List.mem_cons, List.mem_range]
  exact Or.inr (Or.inr ⟨2, by omega, rfl⟩)

/-- **A `KECCAK` on a returning path of the template is a site's.** -/
theorem os_site_of_path {c : OsCfg} (A0 : KeccakState) (D : ℕ → OsLvSp) {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (osBody c) = .ret es vs) {a : Atom} (ha : Ev.atom a ∈ es) (hk : a.isKeccak = true) :
    ∃ x ∈ osSites c A0 D, a = x.atom := by
  have hK := osBody_kIn c A0 D
  have hm := hK.2 a (walk_kTop _ hK.1 a (by rw [hw]; exact ha) hk) hk
  obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
  exact ⟨x, hx, (Stmt.atom.inj he).symm⟩

/-- **A value an event of a returning path names is no temporary** of the guest's function. -/
theorem not_mem_temps_of_path {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) {e : Ev} (he : e ∈ es) {v : V} (hv : v ∈ e.uses) :
    v ∉ coreProgram.temps f := by
  have hu : v ∈ Stmt.usesList fn.body := by
    have h := walk_within (σ := σ) fn.body
    rw [hw] at h
    exact h.1 e he v hv
  have hF := coreProgram_fresh fn (List.mem_of_find?_eq_some hf)
  simp only [Program.temps, hf]
  exact fun ht ↦ (hF.2 v ht).1 hu

/-! ## The node -/

/-- An atom of `open_stacked`'s body against its token values `tkf`: a `KECCAK`'s message values and two output
cells, a copy's and a load's destination, none a token value. -/
def osAtomOk (tkf : V → Bool) : Atom → Bool
  | .keccak msgs _ outs _ _ => (msgs ++ outs.take 2).all fun v ↦ !tkf v
  | .copy d _ => !tkf d
  | .load d _ _ => !tkf d
  | _ => true


/-- **`open_stacked__L{m}` is `KNode`** on a decoration naming the sponges of its sites at the rate `ri`'s levels
(`OsSp`), its sites' words their sponges' (`PermD`), when its `KECCAK`s create and continue token values
(`KeccakKinds`) and its atoms' data values are no token values (`osAtomOk`). -/
theorem open_stacked_knode {tk : FnId → V → Bool} (hKK : KeccakKinds coreProgram tk) {m ri : ℕ}
    (hm : m < ligNSizes) {A0 : KeccakState} {D : ℕ → OsLvSp}
    (hk : ∀ fn, coreProgram.find? (openStackedName m) = some fn →
      Stmt.atomsAll (osAtomOk (tk (openStackedName m))) fn.body = true)
    {σ : Val} {sp : V → KeccakState} (hd : ∀ x ∈ osSites (osCfgR m ri) A0 D, PermD σ x)
    (hsp : OsSp sp (osCfgR m ri) A0 D) : KNode coreProgram tk (openStackedName m) σ sp [] := by
  intro σ' hσ _ rd fn es vs hf hw _ hn
  obtain ⟨fn', hf', -, hbody⟩ := osData_all m hm
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hw' : walk σ' (osBody (osCfgR m ri)) = .ret es vs := by rw [← osBody_rate m ri, ← hbody]; exact hw
  have hid : fn.id = openStackedName m := by simpa using List.find?_some hf
  have hfm := List.mem_of_find?_eq_some hf
  have hst := sp_of_chain none _ (osSites_chain _ A0 D) (fun _ h ↦ by cases h) hsp.2
  have hall := walk_atomsAll (σ := σ') (hk fn hf)
  rw [hw] at hall
  have hex : ∀ a, Ev.atom a ∈ es → a.isKeccak = true → KeccakExact rd σ' a := fun a ha hka ↦ by
    obtain ⟨x, hx, rfl⟩ := os_site_of_path A0 D hw' ha hka
    have hkd : ∀ j ∈ x.cells, tk (openStackedName m) (.n j) = false := by
      have e : (osRun x.out 3).take 2 = [.n x.out, .n (x.out + 1)] := rfl
      have hx0 := hall _ ha
      simp only [OsSite.atom, osAtomOk, e, List.all_eq_true] at hx0
      intro j hj
      simp only [OsSite.cells, List.mem_cons] at hj
      have hm : V.n j ∈ x.ins.map V.n ++ [.n x.out, .n (x.out + 1)] := by
        rcases hj with rfl | rfl | hj
        · simp
        · simp
        · exact List.mem_append_left _ (List.mem_map_of_mem hj)
      simpa using hx0 _ hm
    have hkp : ∀ j ∈ x.cells, σ' (.n j) = σ (.n j) := fun j hj ↦
      hσ _ (hkd j hj) (not_mem_temps_of_path hf hw ha (x.cell_mem_uses hj))
    obtain ⟨hm1, hc1, hd1⟩ := hd x hx
    have hd' : PermD σ' x := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← hm1]
        exact List.map_congr_left fun j hj ↦ hkp j (by simp [OsSite.cells, hj])
      · rw [hkp _ (by simp [OsSite.cells]), hc1]
      · rw [hkp _ (by simp [OsSite.cells]), hd1]
    obtain ⟨hmore, hlink⟩ := hKK fn hfm σ' es vs hw _ _ _ _ _ ha
    rw [hid] at hmore hlink
    have e2 : (osRun x.out 3).getD 2 default = .n (x.out + 2) := rfl
    rw [e2] at hmore
    have h1 := hn _ (hlink (by decide)) (Or.inr ⟨_, ha, x.tok_mem_uses⟩)
    have h2 := hn _ (hmore (by decide)) (Or.inr ⟨_, ha, x.out_mem_uses⟩)
    rw [hst x hx] at h1
    rw [(hsp.2 x hx).1] at h2
    exact site_keccakExact (osSites_pend _ A0 D x hx) hd' h1 h2
  have hfree : freeAtoms es = [] := by
    simp only [freeAtoms, List.filterMap_eq_nil_iff]
    intro e he
    cases e with
    | atom a =>
      cases hka : a.isKeccak
      · cases a <;> simp [Atom.isFree, Atom.isKeccak] at hka ⊢
      · obtain ⟨x, -, rfl⟩ := os_site_of_path A0 D hw' he hka
        have h0 : fsFlags.free = false := by decide
        simp [OsSite.atom, Atom.isFree, h0]
    | _ => rfl
  refine ⟨keccakExactAt_of_find hf hw hex, ?_⟩
  rw [Memory.events_node hf hw, hfree]
  exact .nil

/-! ## The decoration's clauses local to the node -/

/-- **`open_stacked__L{m}`'s static token facts**: its token parameter is `1` alone, it returns no token value, no
`KECCAK` of its body reads one as data or writes one to a value output, no copy or load writes one (`osAtomOk`). -/
def OsKinds (tk : FnId → V → Bool) (tr : FnId → ℕ → Bool) (m : ℕ) : Prop :=
  (∀ i < 9, tk (openStackedName m) (.n i) = true → i = 1) ∧ (∀ i, tr (openStackedName m) i = false) ∧
    ∀ fn, coreProgram.find? (openStackedName m) = some fn →
      Stmt.atomsAll (osAtomOk (tk (openStackedName m))) fn.body = true

/-- A typed path's returned values have the function's return kinds. -/
theorem pathTyped_rets {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {f : FnId} :
    ∀ {D : List V} {es : List Ev} {vs : List V}, PathTyped P tk tr f D es vs →
      vs.map (tk f) = (List.range vs.length).map (tr f)
  | _, [], _, h => h.1
  | _, _ :: _, _, h => pathTyped_rets h.2

/-- **`open_stacked`'s clauses of `Tree.KSpec` local to its node**: its token parameter has the state `ins 1 = A0`,
and no returned value, copy or load is a token. -/
theorem open_stacked_kspec_local {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool}
    (hTT : TokTyped coreProgram tk tr) {m : ℕ} (hm : m < ligNSizes) (hK : OsKinds tk tr m) {c : OsCfg}
    {A0 : KeccakState} {D : ℕ → OsLvSp} {sp : V → KeccakState} (hsp : OsSp sp c A0 D) {H : K → KeccakState}
    {ins outs : ℕ → KeccakState} (hins : ins 1 = A0) {σ : Val} {fn : Fn} {es : List Ev} {vs : List V}
    (hf : coreProgram.find? (openStackedName m) = some fn) (hw : walk σ fn.body = .ret es vs) :
    (∀ i p, fn.params[i]? = some p → tk (openStackedName m) p = true → sp p = ins i) ∧
      (∀ i p, vs[i]? = some p → tk (openStackedName m) p = true → sp p = outs i) ∧
      (∀ x y, Ev.atom (.copy x y) ∈ es → tk (openStackedName m) x = true → sp x = sp y) ∧
      (∀ x p off, Ev.atom (.load x p off) ∈ es → tk (openStackedName m) x = true →
        sp x = H ((σ p).limb 0 * addressOfIndex off)) := by
  obtain ⟨hpar, hret, hcl⟩ := hK
  obtain ⟨fn', hf', hps, -⟩ := osData_all m hm
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hid : fn.id = openStackedName m := by simpa using List.find?_some hf
  have hall := walk_atomsAll (σ := σ) (hcl fn hf)
  rw [hw] at hall
  refine ⟨fun i p hp ht ↦ ?_, fun i p hp ht ↦ ?_, fun x y hx ht ↦ ?_, fun x p off hx ht ↦ ?_⟩
  · rw [hps] at hp
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hp
    simp only [osParams, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hl he
    subst he
    obtain rfl := hpar i hl ht
    rw [hsp.1, hins]
  · have hr := pathTyped_rets (hTT.path fn (List.mem_of_find?_eq_some hf) σ es vs hw)
    rw [hid] at hr
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    have := congrArg (·[i]?) hr
    simp [hl, hret] at this
    simp [this] at ht
  · have := hall _ hx
    simp [osAtomOk, ht] at this
  · have := hall _ hx
    simp [osAtomOk, ht] at this

end
end LeanVM.Guest.B1.Whir
