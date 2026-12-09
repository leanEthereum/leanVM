/-
  LeanVM.Guest.B1.Fs.LeafPlaced

  Leaf callees, placed and bounded (`CompleteRelB`), from their `Rel`-level meaning and the kernel's
  check of their bodies (`LeafSpecOk`).
-/

module

public import LeanVM.Guest.Budget.LiftB
import LeanVM.Guest.B1.Bits.GrindPlaced
public import LeanVM.Guest.Lift.RegD
public import LeanVM.Guest.Memory.Size
import Statement.LeanDa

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
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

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

end
end LeanVM.Guest.B1
