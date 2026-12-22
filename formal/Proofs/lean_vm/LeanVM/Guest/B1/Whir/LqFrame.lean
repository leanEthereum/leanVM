/-
  LeanVM.Guest.B1.Whir.LqFrame

  A frame map naming a valuation, and the queries of `level_queries`' specializations.
-/

module

public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.B1.Whir.OqKey
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Place.LqProof

/-!
# A frame map at a valuation, `level_queries`' queries

* `frameMap_at`: where a function's body holds at `σ` on a call's words, its calls of `P.Rel` unfold at a frame map
  naming `σ` for that call;
* `lq_shape`, `lq_queries`: an entry of `lqTable`'s shape and its queries' bounds.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

public section

/-- **A frame map through a valuation**: where `f`'s body holds at `σ` on a call's words, its calls of `P.Rel`,
`P.Rel` unfolds at a frame map naming `σ` for that call. -/
theorem frameMap_at {P : Program} {rd : Reader} {f : FnId} {fn : Fn} (hf : P.find? f = some fn) {σ : Val}
    {args rets : List E} (hp : fn.params.map σ = args)
    (hb : Stmt.HoldsList (P.Rel rd) rd σ fn.body False (fun rs ↦ rs = rets)) :
    ∃ V : FrameMap, UnfoldsVP P rd (P.Rel rd) V ∧ V f args rets = σ := by
  classical
  have hex : ∀ g a r, P.Rel rd g a r → ∃ τ : Val, ∃ fn', P.find? g = some fn' ∧ fn'.params.map τ = a ∧
      Stmt.HoldsList (P.Rel rd) rd τ fn'.body False (fun rs ↦ rs = r) := fun g a r h ↦ by
    obtain ⟨fn', hf', τ, hp', hb'⟩ := (rel_iff P g a r).mp h
    exact ⟨τ, fn', hf', hp', hb'⟩
  let V : FrameMap := fun g a r ↦ if g = f ∧ a = args ∧ r = rets then σ else
    if h : P.Rel rd g a r then (hex g a r h).choose else σ
  have hat : V f args rets = σ := by simp [V]
  have hne : ∀ g a r, ¬(g = f ∧ a = args ∧ r = rets) → ∀ h : P.Rel rd g a r, V g a r = (hex g a r h).choose :=
    fun g a r hn h ↦ by simp only [V, hn, h, ↓reduceIte, ↓reduceDIte]
  refine ⟨V, fun g a r h ↦ ?_, hat⟩
  by_cases he : g = f ∧ a = args ∧ r = rets
  · obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hat]
    exact ⟨fn, hf, hp, hb⟩
  · rw [hne g a r he h]
    obtain ⟨fn', hf', hp', hb'⟩ := (hex g a r h).choose_spec
    exact ⟨fn', hf', hp', hb'⟩

/-- What an entry of `lqTable` fixes of its `opening_queries`: its path depth, the cap's, the tree's and its queries'
bounds. -/
theorem lq_shape : ∀ e ∈ lqTable,
    (oqShapeK (oqKey e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1))).pd + e.2.2.2.2.2.2.1 =
        e.2.2.2.2.2.1 ∧
      2 ≤ e.2.2.2.2.2.2.1 ∧ e.2.2.2.2.2.1 ≤ 64 ∧ e.2.1 ≤ 2 ^ 11 := by
  native_decide

/-- An entry's queries: at least one, at most `2^11`. -/
theorem lq_queries {e : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (he : e ∈ lqTable) :
    1 ≤ e.2.1 ∧ e.2.1 ≤ 2 ^ 11 :=
  ⟨(lqTable_facts e he).2.2.2.2.2.2.2.1, ((lqTable_facts e he).2.2.2.2.2.2.2.2.1).le.trans (by native_decide)⟩

end
end LeanVM.Guest.B1.Whir
