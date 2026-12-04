/-
  Guest.Functions.Tables.VerifyTablesComplete.ABound

  What `verify_tables`' bound (`AWeight`) reads of its calls and its rounds loop.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.Calls
public import Guest.Functions.Tables.FlatLiftT
public import Guest.Memory.LoopPre
public import Guest.Data.NameStrings
import Guest.ValRef
import Guest.Data.ValNames.«verify_tables»
public import Guest.Functions.Tables.VerifyTablesComplete.ARelIn
public import Guest.Functions.Tables.VerifyTablesComplete.Lift

/-!
# `verify_tables`, placed

`VtBases.at B o`: the caller's buffers of `B`, the own buffers from `o`. `forall₂_length_le`: words
fit buffers of their lengths.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

/-- The caller's buffers of `B`, the own buffers from `o`. -/
def VtBases.at (B : VtBases) (o : ℕ) : VtBases := { B with own := o }

theorem forall₂_length_le : ∀ l : List (List E),
    List.Forall₂ (fun c s => c.length ≤ s) l (l.map List.length)
  | [] => .nil
  | _ :: l => .cons le_rfl (forall₂_length_le l)

end
end LeanVM.Guest.Functions.Tables
/-!
# `verify_tables`, placed, within its bound

The callees' words come as hypotheses in G7's forms: every statically bounded callee `g` of
`vtKidS` within a constant `Kf g` (`TotalLe`), `shared_selector_tables` within `Ksh` on a run
length `g^n`, `n < 64` (`TotalLeOn`), `verify_tables_loop0`'s run within `K10` words an iteration
and its one phantom frame (`TotalLeOn … LoopPre`). Call by call (`vtCallBnd`): a call's callee's
constant (`Ksh` for the shared tables), a dispatch's largest arm's, the rounds loop's run `vtRunB` at
the honest round count `n`. Here: a call of the body by its statement (`flatCalls_getElem`), and
the honest values around the rounds loop's call (`vt_loopVals`); `AWeight` proves the bound,
`fs fn_idx% «verify_tables» + Σ sizes + Σ vtBs + ifFrames`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters
open Common.Parameters (gen)

@[expose] public section

/-- A statement other than a call sets up no frame. -/
theorem callSF_eq_none_of_callB {σ : Val} {s : Stmt} (h : callB s = false) : Stmt.callSF σ s = none := by
  cases s <;> first | rfl | simp [callB] at h

/-- A statement that sets up a frame is a call. -/
theorem callB_of_callSF {σ : Val} {s : Stmt} {tup : Option V × FnId × List V × List V}
    (h : Stmt.callSF σ s = some tup) : callB s = true := by
  cases s <;> first | rfl | simp [Stmt.callSF, Main.Stmt.callS] at h

/-- A call sets up a frame. -/
theorem exists_callSF_of_callB {σ : Val} {s : Stmt} (h : callB s = true) :
    ∃ tup, Stmt.callSF σ s = some tup := by
  cases s <;> first | exact ⟨_, rfl⟩ | simp [callB] at h

/-- A call's frame under `σ`, by its statement among the body's calls. -/
theorem flatCalls_getElem {σ : Val} : ∀ (pre : List Stmt) (i : ℕ) (c : Call),
    (flatCalls pre σ)[i]? = some c → ∃ s, (pre.filter callB)[i]? = some s ∧
      ∃ tup, Stmt.callSF σ s = some tup ∧ c = mkCall σ tup
  | [], _, _, h => by simp [flatCalls] at h
  | s :: ss, i, c, h => by
    cases hs : callB s
    · have hn : Stmt.callSF σ s = none := callSF_eq_none_of_callB hs
      have h' : (flatCalls ss σ)[i]? = some c := by
        simpa [flatCalls, List.filterMap_cons, hn] using h
      obtain ⟨s', h1, h2⟩ := flatCalls_getElem ss i c h'
      exact ⟨s', by simpa [List.filter_cons, hs] using h1, h2⟩
    · obtain ⟨tup, ht⟩ := exists_callSF_of_callB (σ := σ) hs
      rcases i with _ | i
      · simp only [flatCalls, List.filterMap_cons, ht, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq] at h
        exact ⟨s, by simp [hs], tup, ht, h.symm⟩
      · have h' : (flatCalls ss σ)[i]? = some c := by
          simpa [flatCalls, List.filterMap_cons, ht] using h
        obtain ⟨s', h1, h2⟩ := flatCalls_getElem ss i c h'
        exact ⟨s', by simpa [List.filter_cons, hs] using h1, h2⟩

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem getElem?_filter_mem {l : List Stmt} {p : Stmt → Bool} {i : ℕ} {s : Stmt}
    (h : (l.filter p)[i]? = some s) : s ∈ l ∧ p s = true := by
  have hm := List.mem_of_getElem? h
  exact ⟨List.mem_of_mem_filter hm, (List.mem_filter.mp hm).2⟩

/-- **The honest values around the rounds loop's call**: the round count `g^n`, the call's
condition `1 + g^n` and its counter's start `1`. -/
theorem vt_loopVals (H : VtHonest) (B B' : VtBases) (rd : Reader) :
    vtσ rd (vtW H B') (H.args B) (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n ∧
      vtσ rd (vtW H B') (H.args B) (.n (val% «verify_tables» "s73#1")) = 1 + gen ^ H.n ∧
      vtσ rd (vtW H B') (H.args B) (.n (val% «verify_tables» "s73#2")) = 1 := by
  have hl : (H.args B).length = 21 := rfl
  have g1 := vt_goodL (rd := rd) (w := vtW H B') hl 2286
    [.atom (.hint (.witness "zc_tau_max" (.stack [.n (val% «verify_tables» "g_zc_n")])))] (by decide +kernel)
  have g2 := vt_goodL (rd := rd) (w := vtW H B') hl 2351
    [.atom (.const (.n (val% «verify_tables» "s73#0")) (word 1 0)), .atom (.add (.n (val% «verify_tables» "s73#1")) (.n (val% «verify_tables» "s73#0")) (.n (val% «verify_tables» "g_zc_n"))),
      .atom (.const (.n (val% «verify_tables» "s73#2")) (word 1 0))] (by decide +kernel)
  generalize vtσ rd (vtW H B') (H.args B) = σ' at g1 g2 ⊢
  simp only [GoodL, GoodS, fixNe, Good, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, and_true] at g1 g2
  obtain ⟨c0, a0, c1⟩ := g2
  have w : σ' (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n := by rw [g1]; exact (vtW_ok H B').w2544
  exact ⟨w, by rw [a0, c0, w, word_one], by rw [c1, word_one]⟩

end
end LeanVM.Guest.Functions.Tables
