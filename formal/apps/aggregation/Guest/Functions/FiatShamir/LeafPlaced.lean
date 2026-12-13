/-
  Guest.Functions.FiatShamir.LeafPlaced

  Leaf callees, placed and bounded (`CompleteRelB`), from their `Rel`-level meaning and the kernel's
  check of their bodies (`LeafSpecOk`).
-/

module

public import Guest.CompletenessBounds.LiftB
import Guest.Functions.Bits.GrindPlaced
public import Guest.Lift.RegD
public import Guest.Memory.Size
public import Guest.Functions.Main.KidsT
public import Guest.Functions.FiatShamir.Templates
import Guest.Memory.GuestWf
public import Guest.Memory.Retemp
import LeanDa.Statement.LeanDa
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# Leaf callees, placed and bounded

`completeRelB_of_leaf`: a leaf whose relation
is its meaning `M`, on a precondition `Pre` implying `M` and fixing every word the leaf loads (one
word per load, across the memories `Pre` holds on), is `CompleteRelB … Pre B` for any bound `B` of
its trees: the fixed words lie in the caller's (`forced_load_region`), so the regions lift
(`completeRelRegDB_of_iff`) applies.

`completeAtDTBR_of_leafNode`: from a valuation running the body on each memory, the tree is that
valuation's node, so a caller keeps its facts; `completeRelB_of_leafT` for one valuation on every
memory.

`completeAtDTB_of_runLeaf`: a straight body (`straightBody`: atoms, then a return) with no
`HeapBuf` and frame runs (`frameAddr`), its relation holding on each memory holding the caller's
words and the runs it returns, each valuation of it naming its runs at their frame cells and
loading the caller's words, is complete, placed, within its frame: the tree is the relation's.
`relAtInT_of_runLeafAt`, `relAtInT_of_runLeafOkAt`: the same at one frame pointer, its size `fs f`, its own
layout empty, so a caller knows where the returned run lies before it fixes the leaf's arguments.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A leaf callee, placed and bounded**: its relation its meaning `M`, on a precondition implying
`M` and fixing each word the leaf loads. -/
theorem completeRelB_of_leaf {f : FnId} {spec : List (ℕ × ℕ)}
    {M Pre : Reader → List E → List E → Prop} (hok : LeafSpecOk f spec)
    (hiff : ∀ rd args rets, coreProgram.Rel rd f args rets ↔ M rd args rets)
    (hM : ∀ rd args rets, Pre rd args rets → M rd args rets)
    (hpin : ∀ args rets, ∀ q ∈ spec, ∀ t < q.2, ∃ w, ∀ rd, Pre rd args rets →
      LoadHolds rd (args.getD q.1 0) t w)
    (κ : ℕ) {B : ℕ} (hT : TotalLe coreProgram fs f fun _ => B) :
    CompleteRelB fs cert κ f Pre B := by
  intro args rets Lin hpre
  by_cases hex : ∃ rd, LowDef κ rd ∧ MemL rd Lin
  · obtain ⟨rd0, h0, hL0⟩ := hex
    have hreg : RegPtrs spec args (RegionL Lin) := fun q hq t ht => by
      obtain ⟨w, hw⟩ := hpin args rets q hq t ht
      exact forced_load_region h0 hL0 fun rd hl hL => hw rd (hpre rd hl hL)
    exact (completeRelRegDB_of_iff hok hiff κ hT args rets Lin hreg
      fun rd hl hL => hM _ _ _ (hpre rd hl hL)).toCompleteAtB
  · intro fp
    exact ⟨0, [], rets, [], ⟨rfl, rfl⟩, by simp [Within], disj_nil, Nat.zero_le _,
      fun rd hl hL => absurd ⟨rd, hl, by simpa using hL⟩ hex⟩

/-- A valuation running a leaf's body to `rets` gives its node: valid, no `HeapBuf`. -/
theorem leaf_node {f : FnId} {fn : Fn} {lok : Atom → Bool} (hf : coreProgram.find? f = some fn)
    (hleaf : Lift.Stmt.leafOkList lok fn.body = true) {rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    {args rets : List E} (hp : fn.params.map σ = args) (hw : walk σ fn.body = .ret es vs)
    (hr : vs.map σ = rets) (hes : ∀ e ∈ es, e.Holds rd σ) :
    (Tree.node f σ [] []).Valid coreProgram rd args rets ∧ (Tree.node f σ [] []).BufsOk coreProgram := by
  have hall := Lift.walk_leafOk (σ := σ) fn.body hleaf
  rw [hw] at hall
  have hpure : ∀ e ∈ es, e.pure [f] := by
    have := walk_pure (σ := σ) fn.body (Lift.pureIn_of_leafOk hf hleaf f (List.mem_singleton_self f) fn hf)
    rwa [hw] at this
  refine ⟨⟨fn, hf, hp, es, vs, hw, hr, hes, ?_⟩, ?_⟩
  · rw [Lift.calls_nil_of_leafOk hall]; exact trivial
  · rw [Tree.BufsOk, Memory.events_node hf hw, allocs_pure hpure]; exact ⟨rfl, trivial⟩

/-- **A leaf callee by its node**: on each memory, a valuation running the body to `rets`, loading
the caller's words, satisfying `Q`; the tree is its node. -/
theorem completeAtDTBR_of_leafNode {f : FnId} {fn : Fn} {lok : Atom → Bool}
    (hf : coreProgram.find? f = some fn) (hleaf : Lift.Stmt.leafOkList lok fn.body = true) (κ : ℕ) {B : ℕ}
    (hT : TotalLe coreProgram fs f fun _ => B) {Lin : Layout} {args rets : List E} {Q : Reader → Val → Prop}
    (h : ∀ rd, LowDef κ rd → MemL rd Lin → ∃ σ es vs, fn.params.map σ = args ∧
      walk σ fn.body = .ret es vs ∧ vs.map σ = rets ∧ (∀ e ∈ es, e.Holds rd σ) ∧
      (∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧ RegionL Lin i) ∧ Q rd σ) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets) (fun rd t => ∃ σ, t = .node f σ [] [] ∧ Q rd σ) B := by
  intro fp
  by_cases hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 Lin
  swap
  · exact ⟨0, [], rets, [], Nat.zero_le _, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd hl hL => absurd ⟨rd, hl, by simpa using hL⟩ hex⟩
  obtain ⟨rd0, hl0, hL0⟩ := hex
  obtain ⟨σ0, es0, vs0, hp0, hw0, hr0, hes0, -, -⟩ := h rd0 hl0 hL0
  obtain ⟨hv0, hb0⟩ := leaf_node hf hleaf hp0 hw0 hr0 hes0
  refine ⟨fs f, [], rets, [], hT rd0 _ args rets rfl hv0 hb0, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
    fun rd hl hL => ?_⟩
  obtain ⟨σ, es, vs, hp, hw, hr, hes, hld, hQ⟩ := h rd hl (by simpa using hL)
  obtain ⟨hv, hb⟩ := leaf_node hf hleaf hp hw hr hes
  refine ⟨.node f σ [] [], ⟨rfl, hv, hb,
    placed_of_pure (Lift.pureIn_of_leafOk hf hleaf) _ hv hb (List.mem_singleton_self f) _, rfl,
    loadsIn_of_loadsR _ _ _ ?_, fun i hi => ?_⟩, σ, rfl, hQ⟩
  · rw [Tree.LoadsR, Memory.events_node hf hw]; exact ⟨hld, trivial⟩
  · obtain ⟨q, hq, _⟩ := hi; simp at hq

/-- **A leaf callee by the node of a given valuation**: `σ` runs the body to `rets` on every memory
holding the caller's words, so the tree is `σ`'s node and the caller keeps `Q σ`. -/
theorem completeRelB_of_leafT {f : FnId} {fn : Fn} {lok : Atom → Bool}
    (hf : coreProgram.find? f = some fn) (hleaf : Lift.Stmt.leafOkList lok fn.body = true) (κ : ℕ) {B : ℕ}
    (hT : TotalLe coreProgram fs f fun _ => B) {Lin : Layout} {args rets : List E} {Q : Val → Prop}
    {σ : Val} {es : List Ev} {vs : List V} (hp : fn.params.map σ = args) (hw : walk σ fn.body = .ret es vs)
    (hr : vs.map σ = rets) (hes : ∀ rd, LowDef κ rd → MemL rd Lin → ∀ e ∈ es, e.Holds rd σ) (hQ : Q σ) :
    CompleteAtDTB fs cert κ f Lin args (Returns rets) (fun t => t = .node f σ [] [] ∧ Q σ) B := by
  refine (completeAtDTBR_of_leafNode (Q := fun _ σ' => σ' = σ) hf hleaf κ hT fun rd hl hL =>
    ⟨σ, es, vs, hp, hw, hr, hes rd hl hL, fun A hA => ?_, rfl⟩).toDTB fun _ t ⟨_, ht, e⟩ => ⟨e ▸ ht, hQ⟩
  obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
  cases e with
  | atom a =>
    cases a with
    | load d p off =>
      simp only [Ev.loadAddr?, Option.some.injEq] at hea
      subst hea
      exact forced_load_region hl hL fun rd' hl' hL' =>
        (hes rd' hl' hL' _ he : LoadHolds rd' (σ p) off (σ d))
    | _ => simp [Ev.loadAddr?] at hea
  | _ => simp [Ev.loadAddr?] at hea

/-! ## Straight leaves with frame runs -/

/-- A body of atoms ending in a return: its atoms and returned values. -/
def straightBody : List Stmt → Option (List Atom × List V)
  | [.ret vs] => some ([], vs)
  | .atom a :: ss => (straightBody ss).map fun p => (a :: p.1, p.2)
  | _ => none

/-- No `HeapBuf` hint. -/
def Atom.noAlloc : Atom → Bool
  | .hint (.alloc _ _) | .hint (.allocDyn _ _) => false
  | _ => true

theorem walk_straightBody (σ : Val) : ∀ {ss : List Stmt} {as : List Atom} {vs : List V},
    straightBody ss = some (as, vs) → walk σ ss = .ret (as.map Ev.atom) vs
  | [], _, _, h => by simp [straightBody] at h
  | [.ret _], _, _, h => by
    simp only [straightBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .ret _ :: _ :: _, _, _, h => by simp [straightBody] at h
  | .atom a :: ss, as, vs, h => by
    simp only [straightBody, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨as', vs', h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [walk, walk_straightBody σ h']
    rfl
  | .ite .. :: _, _, _, h | .match_ .. :: _, _, _, h | .call .. :: _, _, _, h
  | .callIf .. :: _, _, _, h | .dispatch .. :: _, _, _, h => by simp [straightBody] at h

theorem blockAtoms_straight : ∀ {ss : List Stmt} {as : List Atom} {vs : List V},
    straightBody ss = some (as, vs) → Lift.blockAtoms ss = as
  | [], _, _, h => by simp [straightBody] at h
  | [.ret _], _, _, h => by
    simp only [straightBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .ret _ :: _ :: _, _, _, h => by simp [straightBody] at h
  | .atom a :: ss, as, vs, h => by
    simp only [straightBody, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨as', vs', h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Lift.blockAtoms, Lift.stmtAtoms, blockAtoms_straight h', List.singleton_append]
  | .ite .. :: _, _, _, h | .match_ .. :: _, _, _, h | .call .. :: _, _, _, h
  | .callIf .. :: _, _, _, h | .dispatch .. :: _, _, _, h => by simp [straightBody] at h

theorem calls_atoms (as : List Atom) : calls (as.map Ev.atom) = [] := by
  rw [calls, List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
  rfl

theorem allocs_atoms {as : List Atom} (h : as.all Atom.noAlloc = true) (σ : Val) :
    allocs σ (as.map Ev.atom) = [] := by
  rw [allocs, List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  have := List.all_eq_true.mp h a ha
  cases a with
  | hint x => cases x <;> simp_all [Atom.noAlloc, Ev.alloc?]
  | _ => rfl

theorem allocDsts_atoms {as : List Atom} (h : as.all Atom.noAlloc = true) :
    allocDsts (as.map Ev.atom) = [] := by
  rw [allocDsts, List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  have := List.all_eq_true.mp h a ha
  cases a with
  | hint x => cases x <;> simp_all [Atom.noAlloc, Ev.allocDst?]
  | _ => rfl

/-- **A straight leaf with frame runs, at the frame pointer `fp`**: `completeAtDTB_of_runLeaf` at one frame
pointer, its size `fs f`, its own layout empty: the returned runs `Lout` covered by the body's runs at their frame
cells, the relation holding on each memory holding `Lout` and `Lin`, each valuation naming its runs at their cells
and loading the caller's words. -/
theorem relAtInT_of_runLeafAt {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {as : List Atom} {vs : List V} (hs : straightBody fn.body = some (as, vs))
    (hna : as.all Atom.noAlloc = true) (κ : ℕ) {Lin : Layout} {args rets : List E} {Lout : Layout} (fp : ℕ)
    (hrun : ∀ i, RegionL Lout i → ∃ q ∈ runs (as.map Ev.atom), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2)
    (hm : ∀ rd, LowDef κ rd → MemL rd (Lout ++ Lin) → coreProgram.Rel rd f args rets ∧
      ∀ σ : Val, fn.params.map σ = args → vs.map σ = rets → (∀ a ∈ as, a.Holds rd σ) →
        (∀ q ∈ addrs (as.map Ev.atom), σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        ∀ A ∈ loadAddrs σ (as.map Ev.atom), ∃ i, A = addressOfIndex i ∧ RegionL Lin i)
    (rd : Reader) (hl : LowDef κ rd) (hL : MemL rd (Lout ++ Lin)) :
    RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL Lout) fp (fs f) f args rets (fun _ => True) := by
  obtain ⟨hrel, hσ⟩ := hm rd hl hL
  obtain ⟨t, hn, hv, -⟩ := Program.Rel.tree coreProgram_wf hrel
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs kids =>
    obtain ⟨fn', hf', hp, es, vs', hwk, hr, hes, -⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [walk_straightBody σ hs, LeanVM.Guest.Memory.Out.ret.injEq] at hwk
    obtain ⟨rfl, rfl⟩ := hwk
    obtain ⟨haddr, hld⟩ := hσ σ hp hr fun a ha => hes (.atom a) (List.mem_map_of_mem ha)
    obtain ⟨t, ht, -⟩ := relAtInWT_of_walk (R := RegionL Lin) (D := RegionL Lout) (Dk := fun _ => False)
      (N := 0) coreProgram_wf hf (Or.inr (calls_atoms as)) hp (walk_straightBody σ hs) hr hes
      (by rw [allocDsts_atoms hna, allocs_atoms hna]; rfl) haddr []
      (by rw [calls_atoms]; exact ⟨rfl, fun _ h => h⟩)
      (fun A hA => (hld A hA).imp fun i hi => ⟨hi.1, Or.inr (Or.inl hi.2)⟩)
      (fun i hi => Or.inl (Or.inr (hrun i hi)))
    rw [allocs_atoms hna, List.sum_nil, Nat.add_zero, Nat.add_zero] at ht
    exact ⟨t, ht, trivial⟩

/-- **A straight leaf with frame runs, complete, placed, within its frame**: a body of atoms and a
return, no `HeapBuf`; at each frame pointer, results `rets` and returned runs `Lout` within the frame,
covered by the body's runs at their frame cells, such that on each memory holding `Lout` and the
caller's words `Lin` the relation holds and each of its valuations names its runs at their cells
(`haddr`) and loads the caller's words. -/
theorem completeAtDTB_of_runLeaf {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {as : List Atom} {vs : List V} (hs : straightBody fn.body = some (as, vs))
    (hna : as.all Atom.noAlloc = true) (κ : ℕ) {B : ℕ} (hB : fs f ≤ B) {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop}
    (h : ∀ fp, ∃ rets Lout, Out rets Lout ∧ Within Lout fp (fs f) ∧ DisjL Lout ∧
      (∀ i, RegionL Lout i → ∃ q ∈ runs (as.map Ev.atom), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lout ++ Lin) → coreProgram.Rel rd f args rets ∧
        ∀ σ : Val, fn.params.map σ = args → vs.map σ = rets → (∀ a ∈ as, a.Holds rd σ) →
          (∀ q ∈ addrs (as.map Ev.atom), σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
          ∀ A ∈ loadAddrs σ (as.map Ev.atom), ∃ i, A = addressOfIndex i ∧ RegionL Lin i) :
    CompleteAtDTB fs cert κ f Lin args Out (fun _ => True) B := by
  intro fp
  obtain ⟨rets, Lout, ho, hw, hd, hrun, hm⟩ := h fp
  refine ⟨fs f, [], rets, Lout, hB, ho, by rwa [List.append_nil], by rwa [List.append_nil],
    fun rd hl hL => ?_⟩
  rw [List.append_nil] at hL
  exact relAtInT_of_runLeafAt hf hs hna κ fp hrun hm rd hl hL

/-- **A straight leaf returning its one frame run**: found, a body of atoms and a return without
a `HeapBuf`, loading only through the parameters `spec` names (`specLoad`), its one `frameAddr`
`.n P` of the run of `m` values from `.n R`, `.n P` copied to `.n D`, returned at `j`. -/
def RunLeafOk (f : FnId) (spec : List (ℕ × ℕ)) (P R D j m : ℕ) : Prop :=
  ∃ fn as vs, coreProgram.find? f = some fn ∧ straightBody fn.body = some (as, vs) ∧
    as.all Atom.noAlloc = true ∧ as.all (specLoad spec) = true ∧ (∀ q ∈ spec, fn.params[q.1]? = some (.n q.1)) ∧
    addrs (as.map Ev.atom) = [(.n P, .n R)] ∧ runs (as.map Ev.atom) = [(.n R, m)] ∧
    Atom.copy (.n D) (.n P) ∈ as ∧ vs[j]? = some (.n D)

/-- `RunLeafOk`'s body facts, decided. -/
def runLeafB (fn : Fn) (spec : List (ℕ × ℕ)) (P R D j m : ℕ) : Bool :=
  match straightBody fn.body with
  | some (as, vs) => as.all Atom.noAlloc && as.all (specLoad spec) &&
      spec.all (fun q => decide (fn.params[q.1]? = some (.n q.1))) &&
      decide (addrs (as.map Ev.atom) = [(.n P, .n R)]) && decide (runs (as.map Ev.atom) = [(.n R, m)]) &&
      decide (Atom.copy (.n D) (.n P) ∈ as) && decide (vs[j]? = some (.n D))
  | none => false

theorem runLeafOk_of {f : FnId} {fn : Fn} {spec : List (ℕ × ℕ)} {P R D j m : ℕ}
    (hf : coreProgram.find? f = some fn) (h : runLeafB fn spec P R D j m = true) :
    RunLeafOk f spec P R D j m := by
  unfold runLeafB at h
  split at h
  · rename_i as vs hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact ⟨fn, as, vs, hf, hs, List.all_eq_true.mpr h1, List.all_eq_true.mpr h2, h3, h4, h5, h6, h7⟩
  · cases h

/-- **A straight leaf returning its one frame run, at the frame pointer `fp`** (`completeAtDTB_of_runLeafOk` at one
frame pointer): the run at `fp + cert f (.n R)` within the frame, its size `fs f`, its own layout empty, the run's
pointer returned at `j`. -/
theorem relAtInT_of_runLeafOkAt {f : FnId} {spec : List (ℕ × ℕ)} {P R D j m : ℕ}
    (hok : RunLeafOk f spec P R D j m) (κ : ℕ) {Lin : Layout} {args rets cells : List E}
    (hreg : RegPtrs spec args (RegionL Lin)) (hfit : Lift.RunsFit fs cert) (fp : ℕ) (hl : cells.length = m)
    (hj : rets[j]? = some (ofK (addressOfIndex (fp + cert f (.n R)))))
    (hrel : ∀ rd, LowDef κ rd → MemL rd ((fp + cert f (.n R), cells) :: Lin) → coreProgram.Rel rd f args rets) :
    Within [(fp + cert f (.n R), cells)] fp (fs f) ∧
      ∀ rd, LowDef κ rd → MemL rd ([(fp + cert f (.n R), cells)] ++ Lin) →
        RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL [(fp + cert f (.n R), cells)]) fp (fs f) f args rets
          (fun _ => True) := by
  obtain ⟨fn, as, vs, hf, hs, hna, hsl, hpar, had, hru, hcp, hvj⟩ := hok
  have hfit : cert f (.n R) + m ≤ fs f := by
    have hm : (V.n R, m) ∈ runs (as.map Ev.atom) := by rw [hru]; exact List.mem_singleton_self _
    obtain ⟨e, he, hre⟩ := List.mem_filterMap.mp hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    cases a with
    | frameAddr p run =>
      cases run with
      | nil => simp [Ev.run?] at hre
      | cons r rs =>
        simp only [Ev.run?, Option.some.injEq, Prod.mk.injEq] at hre
        obtain ⟨rfl, rfl⟩ := hre
        exact hfit f fn hf p _ rs (by rw [blockAtoms_straight hs]; exact ha)
    | _ => simp [Ev.run?] at hre
  refine ⟨fun q hq => ?_, relAtInT_of_runLeafAt hf hs hna κ fp (fun i hi => ?_) fun rd hl' hm => ⟨hrel rd hl' hm,
    fun σ hp hr has => ⟨fun q hq => ?_, fun A hA => ?_⟩⟩⟩
  · rw [List.mem_singleton] at hq
    subst hq
    dsimp only
    omega
  · obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.mem_singleton] at hq
    subst hq
    rw [hru]
    exact ⟨_, List.mem_singleton_self _, h1, by dsimp only at h2 ⊢; omega⟩
  · rw [had, List.mem_singleton] at hq
    subst hq
    have hc : σ (.n D) = σ (.n P) := has _ hcp
    have hrj : rets[j]? = some (σ (.n D)) := by rw [← hr, List.getElem?_map, hvj]; rfl
    rw [hj, Option.some.injEq] at hrj
    show σ (.n P) = _
    rw [← hc, ← hrj]
  · have hall : ∀ e ∈ as.map Ev.atom, Lift.EvLeafOk (specLoad spec) e := fun e he => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact List.all_eq_true.mp hsl a ha
    obtain ⟨q, hq, off, hoff, rfl⟩ := loads_spec hall A hA
    have hσ : σ (.n q.1) = args.getD q.1 0 := by
      have h2 : (fn.params.map σ)[q.1]? = args[q.1]? := by rw [hp]
      rw [List.getElem?_map, hpar q hq] at h2
      simp only [Option.map_some] at h2
      rw [List.getD_eq_getElem?_getD, ← h2]
      rfl
    rw [hσ]
    exact hreg q hq off hoff

/-- **A straight leaf returning its one frame run, complete, placed, within its frame**: its loads
in the caller's words (`RegPtrs`), and at each frame pointer results `rets` with the run's pointer at
`j` and cells `cells` whose memory makes the relation hold. -/
theorem completeAtDTB_of_runLeafOk {f : FnId} {spec : List (ℕ × ℕ)} {P R D j m : ℕ}
    (hok : RunLeafOk f spec P R D j m) (κ : ℕ) {B : ℕ} (hB : fs f ≤ B) {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} (hreg : RegPtrs spec args (RegionL Lin)) (hfit : Lift.RunsFit fs cert)
    (h : ∀ fp, ∃ rets cells, Out rets [(fp + cert f (.n R), cells)] ∧ cells.length = m ∧
      rets[j]? = some (ofK (addressOfIndex (fp + cert f (.n R)))) ∧
      ∀ rd, LowDef κ rd → MemL rd ((fp + cert f (.n R), cells) :: Lin) → coreProgram.Rel rd f args rets) :
    CompleteAtDTB fs cert κ f Lin args Out (fun _ => True) B := by
  intro fp
  obtain ⟨rets, cells, ho, hl, hj, hrel⟩ := h fp
  obtain ⟨hw, hr⟩ := relAtInT_of_runLeafOkAt hok κ hreg hfit fp hl hj hrel
  refine ⟨fs f, [], rets, _, hB, ho, by rwa [List.append_nil], ?_, fun rd hl' hL => hr rd hl' (by
    rwa [List.append_nil] at hL)⟩
  rw [List.append_nil]
  exact List.pairwise_singleton _ _

/-! ## Straight leaves with a `HeapBuf` -/

/-- An atom of a straight leaf whose `HeapBuf` pointer is `.n A`, of `sz` words: a load through it
below `sz` into another value, or an atom naming no `.n A`. -/
def bufUse (A sz : ℕ) (a : Atom) : Bool :=
  match a with
  | .load d p off => if p = .n A then decide (d ≠ .n A) && decide (off < sz) else decide (V.n A ∉ [d, p])
  | _ => decide (V.n A ∉ atomUses a ++ atomTmps a)

theorem bufUse_cases {A sz : ℕ} {a : Atom} (h : bufUse A sz a = true) :
    (∃ d off, a = .load d (.n A) off ∧ d ≠ .n A ∧ off < sz) ∨ V.n A ∉ atomUses a ++ atomTmps a := by
  unfold bufUse at h
  split at h
  · rename_i d p off
    split_ifs at h with hp
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact Or.inl ⟨d, off, by rw [hp], h.1, h.2⟩
    · simp only [decide_eq_true_eq] at h
      exact Or.inr (by simpa [atomUses, atomTmps] using h)
  · simp only [decide_eq_true_eq] at h
    exact Or.inr h

/-- The decided facts of a straight leaf after its `HeapBuf` hint (`.n A`, `sz` words): no other
`HeapBuf`, its loads through the parameters `spec` names or through `.n A` (`bufUse`), `.n A` neither
a parameter nor returned, its one `frameAddr` `.n P` of the run of `m` values from `.n R`, `.n P`
copied to `.n D`, returned at `j`. -/
def bufLeafB (fn : Fn) (as : List Atom) (vs : List V) (spec : List (ℕ × ℕ)) (A sz P R D j m : ℕ) : Bool :=
  as.all Atom.noAlloc && as.all (specLoad (spec ++ [(A, sz)])) && as.all (bufUse A sz) &&
    spec.all (fun q => decide (fn.params[q.1]? = some (.n q.1))) && decide (V.n A ∉ fn.params) &&
    decide (V.n A ∉ vs) && decide (addrs (as.map Ev.atom) = [(.n P, .n R)]) &&
    decide (runs (as.map Ev.atom) = [(.n R, m)]) && decide (Atom.copy (.n D) (.n P) ∈ as) &&
    decide (vs[j]? = some (.n D))

/-- **A straight leaf with one `HeapBuf` and one frame run returned, complete, placed, within its
frame and its buffer**: its loads in the caller's words (`RegPtrs`) or its buffer, and at each frame
pointer results `rets` with the run's pointer at `j`, the run's cells `cells` and the buffer's
words `buf`, whose memory makes the relation hold, each of its valuations loading `buf` through the
buffer. -/
theorem completeAtDTB_of_bufLeaf {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {as : List Atom} {vs : List V} {spec : List (ℕ × ℕ)} {A sz P R D j m : ℕ}
    (hs : straightBody fn.body = some (.hint (.alloc (.n A) sz) :: as, vs))
    (hb : bufLeafB fn as vs spec A sz P R D j m = true) (κ : ℕ) {B : ℕ} (hB : fs f + sz ≤ B)
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} (hreg : RegPtrs spec args (RegionL Lin))
    (hfit : Lift.RunsFit fs cert)
    (h : ∀ fp, ∃ rets cells buf, Out rets [(fp + cert f (.n R), cells)] ∧ cells.length = m ∧
      buf.length = sz ∧ rets[j]? = some (ofK (addressOfIndex (fp + cert f (.n R)))) ∧
      ∀ rd, LowDef κ rd → MemL rd ([(fp + cert f (.n R), cells)] ++ [(fp + fs f, buf)] ++ Lin) →
        coreProgram.Rel rd f args rets ∧ ∀ σ : Val, fn.params.map σ = args → (∀ a ∈ as, a.Holds rd σ) →
          ∀ d off, Atom.load d (.n A) off ∈ as → σ d = buf.getD off 0) :
    CompleteAtDTB fs cert κ f Lin args Out (fun _ => True) B := by
  unfold bufLeafB at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hna, hsl⟩, hbu⟩, hpar⟩, hAp⟩, hAv⟩, had⟩, hru⟩, hcp⟩, hvj⟩ := hb
  have hpar' : ∀ q ∈ spec, fn.params[q.1]? = some (.n q.1) := fun q hq =>
    of_decide_eq_true (List.all_eq_true.mp hpar q hq)
  have hfit : cert f (.n R) + m ≤ fs f := by
    have hm : (V.n R, m) ∈ runs (as.map Ev.atom) := by rw [hru]; exact List.mem_singleton_self _
    obtain ⟨e, he, hre⟩ := List.mem_filterMap.mp hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    cases a with
    | frameAddr p run =>
      cases run with
      | nil => simp [Ev.run?] at hre
      | cons r rs =>
        simp only [Ev.run?, Option.some.injEq, Prod.mk.injEq] at hre
        obtain ⟨rfl, rfl⟩ := hre
        exact hfit f fn hf p _ rs (by rw [blockAtoms_straight hs]; exact List.mem_cons_of_mem _ ha)
    | _ => simp [Ev.run?] at hre
  intro fp
  obtain ⟨rets, cells, buf, ho, hl, hbl, hj, hrel⟩ := h fp
  refine ⟨fs f + sz, [(fp + fs f, buf)], rets, [(fp + cert f (.n R), cells)], hB, ho, fun q hq => ?_,
    List.pairwise_pair.mpr (Or.inl (by dsimp only; omega)), fun rd hl' hm => ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only <;> omega
  obtain ⟨hrelr, hσb⟩ := hrel rd hl' hm
  obtain ⟨t, hn, hv, -⟩ := Program.Rel.tree coreProgram_wf hrelr
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs kids =>
    obtain ⟨fn', hf', hp, es, vs', hwk, hr, hes, -⟩ := hv
    simp only [Tree.name] at hn
    subst g
    rw [hf, Option.some.injEq] at hf'
    subst fn'
    rw [walk_straightBody σ hs, LeanVM.Guest.Memory.Out.ret.injEq] at hwk
    obtain ⟨rfl, rfl⟩ := hwk
    have has : ∀ a ∈ as, a.Holds rd σ := fun a ha =>
      hes (.atom a) (List.mem_map_of_mem (List.mem_cons_of_mem _ ha))
    have hbuf := hσb σ hp has
    have hmb : ReadsAt rd (ofK (addressOfIndex (fp + fs f))) buf := hm (fp + fs f, buf) (by simp)
    let σ' : Val := fun v => if v = .n A then ofK (addressOfIndex (fp + fs f)) else σ v
    have e' : ∀ v, v ≠ .n A → σ' v = σ v := fun v hv => by simp [σ', hv]
    have hA' : σ' (.n A) = ofK (addressOfIndex (fp + fs f)) := by simp [σ']
    have hp' : fn.params.map σ' = args := by
      rw [← hp]
      exact List.map_congr_left fun v hv => e' v fun h => hAp (h ▸ hv)
    have hr' : vs.map σ' = rets := by
      rw [← hr]
      exact List.map_congr_left fun v hv => e' v fun h => hAv (h ▸ hv)
    have has' : ∀ a ∈ as, a.Holds rd σ' := by
      intro a ha
      rcases bufUse_cases (List.all_eq_true.mp hbu a ha) with ⟨d, off, rfl, hd, hoff⟩ | hn
      · show LoadHolds rd (σ' (.n A)) off (σ' d)
        rw [hA', e' d hd, hbuf d off ha, List.getD_eq_getElem _ _ (by omega)]
        exact hmb off (by omega)
      · exact (atom_holds_congr a fun v hv => e' v fun h => hn (h ▸ hv)).mpr (has a ha)
    have hes' : ∀ e ∈ (Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom, e.Holds rd σ' := by
      intro e he
      simp only [List.map_cons, List.mem_cons] at he
      rcases he with rfl | he
      · trivial
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        exact has' a ha
    have h0 : List.filterMap (Ev.alloc? σ') (as.map Ev.atom) = [] := allocs_atoms hna σ'
    have h0' : List.filterMap Ev.allocDst? (as.map Ev.atom) = [] := allocDsts_atoms hna
    have hal : allocs σ' ((Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom) = [sz] := by
      simp only [allocs, List.map_cons, List.filterMap_cons, Ev.alloc?, h0]
    have hald : allocDsts ((Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom) = [.n A] := by
      simp only [allocDsts, List.map_cons, List.filterMap_cons, Ev.allocDst?, h0']
    have haddrs : addrs ((Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom) = [(.n P, .n R)] := by
      rw [← had]; rfl
    have hruns : runs ((Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom) = [(.n R, m)] := by
      rw [← hru]; rfl
    have hall : ∀ e ∈ (Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom,
        Lift.EvLeafOk (specLoad (spec ++ [(A, sz)])) e := by
      intro e he
      simp only [List.map_cons, List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        exact List.all_eq_true.mp hsl a ha
    have haddr : ∀ q ∈ addrs ((Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom),
        σ' q.1 = ofK (addressOfIndex (fp + cert f q.2)) := by
      intro q hq
      rw [haddrs, List.mem_singleton] at hq
      subst hq
      have hc : σ' (.n D) = σ' (.n P) := has' _ hcp
      have hrj : rets[j]? = some (σ' (.n D)) := by rw [← hr', List.getElem?_map, hvj]; rfl
      rw [hj, Option.some.injEq] at hrj
      show σ' (.n P) = _
      rw [← hc, ← hrj]
    have hload : ∀ Ad ∈ loadAddrs σ' ((Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom), ∃ i,
        Ad = addressOfIndex i ∧ (ownData cert fp (fp + fs f) f [sz]
          ((Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom) i ∨ RegionL Lin i ∨ False) := by
      intro Ad hAd
      obtain ⟨q, hq, off, hoff, rfl⟩ := loads_spec hall Ad hAd
      rcases List.mem_append.mp hq with hq | hq
      · have hσ : σ' (.n q.1) = args.getD q.1 0 := by
          have h2 : (fn.params.map σ')[q.1]? = args[q.1]? := by rw [hp']
          rw [List.getElem?_map, hpar' q hq] at h2
          simp only [Option.map_some] at h2
          rw [List.getD_eq_getElem?_getD, ← h2]
          rfl
        obtain ⟨i, hi, hR⟩ := hreg q hq off hoff
        exact ⟨i, by rw [hσ]; exact hi, Or.inr (Or.inl hR)⟩
      · rw [List.mem_singleton] at hq
        subst hq
        refine ⟨fp + fs f + off, by show (σ' (.n A)).limb 0 * _ = _; rw [hA']; exact Main.addr_ofK _ _,
          Or.inl (Or.inl ⟨(sz, fp + fs f), by simp [bases], by dsimp only; omega, by dsimp only; omega⟩)⟩
    have hD : ∀ i, RegionL [(fp + cert f (.n R), cells)] i → ownData cert fp (fp + fs f) f [sz]
        ((Atom.hint (.alloc (.n A) sz) :: as).map Ev.atom) i ∨ False := by
      intro i hi
      obtain ⟨q, hq, h1, h2⟩ := hi
      rw [List.mem_singleton] at hq
      subst hq
      refine Or.inl (Or.inr ⟨(.n R, m), by rw [hruns]; exact List.mem_singleton_self _, h1, ?_⟩)
      dsimp only at h2 ⊢
      omega
    rw [← hal] at hload hD
    obtain ⟨t, ht, -⟩ := relAtInWT_of_walk (fs := fs) (cert := cert) (fp := fp) (R := RegionL Lin)
      (D := RegionL [(fp + cert f (.n R), cells)]) (Dk := fun _ => False) (N := 0) coreProgram_wf hf
      (Or.inr (calls_atoms _)) hp' (walk_straightBody σ' hs) hr' hes'
      (by rw [hald, hal]; simp only [bases, List.map_cons, List.map_nil, hA']) haddr []
      (by rw [calls_atoms]; exact ⟨rfl, fun _ h => h⟩) hload hD
    rw [hal, List.sum_singleton, Nat.add_zero] at ht
    exact ⟨t, ht, trivial⟩

/-- **A function's results with a pointer to its own run of `S`'s cells**: the words `pre`, the
pointer to a run `Lout` holds, then the words `post`. -/
def RunOut (S : KeccakState) (pre post : List E) : List E → Main.Layout → Prop := fun rets L =>
  ∃ q, rets = pre ++ ofK (addressOfIndex q) :: post ∧ L = [(q, cellsList S)]

/-- A run of a state's cells is a run of the state. -/
theorem stateAt_of_readsCells {rd : Reader} {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) :
    StateAt rd q S :=
  ⟨(hq 0 (by simp [cellsList])).1, fun k hk w hw => by
    have := (hq k (by simpa [cellsList] using hk)).2
    rw [hw.2] at this
    rw [Option.some.inj this]
    interval_cases k <;> rfl⟩

/-- A run of a state's cells holds its `capOf` at `8..12`. -/
theorem ptrAt_of_readsCells {rd : Reader} {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) :
    PtrAt rd q S := by
  intro j hj
  interval_cases j
  exacts [hq 8 (by simp [cellsList]), hq 9 (by simp [cellsList]), hq 10 (by simp [cellsList]),
    hq 11 (by simp [cellsList]), hq 12 (by simp [cellsList])]

end
end LeanVM.Guest.Functions
