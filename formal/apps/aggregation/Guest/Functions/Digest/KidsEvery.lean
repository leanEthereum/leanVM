/-
  Guest.Functions.Digest.KidsEvery

  Callees' predicates strengthened by their validity, and `Every` through them.
-/

module

public import Guest.CompletenessBounds.Bounded
public import Guest.Exact.Every

/-!
# Callees' predicates

`kidsDTBR_monoV`: callees complete by trees of stronger predicates, each tree of a callee's predicate, valid at its
returns on a memory holding its words, satisfying the stronger one. `everyKids_of_kidsT_and`: callees whose
predicates say `Every Q` satisfy it.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions (Kid KidsDTBR LowDef)
open LeanVM.Guest.Functions.Main (MemL memL_append)

@[expose] public section

theorem headD_eq_getD_zero {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by cases l <;> rfl

theorem tail_getD {α : Type} (l : List α) (d : α) (i : ℕ) : l.tail.getD i d = l.getD (i + 1) d := by
  cases l <;> simp

/-- **Callees complete by trees of stronger predicates**: each tree of callee `i`'s predicate, valid at its
returns on a memory holding its words, satisfies the stronger one. -/
theorem kidsDTBR_monoV {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} : ∀ (ks : List Kid)
    (Ts Ts' : Reader → List (Tree → Prop)) (Bs : List ℕ), KidsDTBR fs cert κ ks Ts Bs →
    (∀ i (k : Kid), ks[i]? = some k → k.taken = true → ∀ rd t rets Lout, k.Out rets Lout → LowDef κ rd →
      MemL rd k.Lin → t.name = k.f → t.Valid coreProgram rd k.args rets → ((Ts rd).getD i fun _ => True) t →
      ((Ts' rd).getD i fun _ => True) t) →
    KidsDTBR fs cert κ ks Ts' Bs
  | [], _, _, _, _, _ => trivial
  | k :: ks, Ts, Ts', Bs, ⟨h0, h1⟩, hT => by
    refine ⟨fun ht fp => ?_, kidsDTBR_monoV ks _ _ _ h1 fun i k' hk ht' rd t rets Lout ho hl hm hn hv h => ?_⟩
    · obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h0 ht fp
      refine ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm => ?_⟩
      obtain ⟨t, ht', hTt⟩ := hr rd hl hm
      refine ⟨t, ht', ?_⟩
      have := hT 0 k rfl ht rd t rets Lout ho hl (memL_append.mp hm).2 ht'.1 ht'.2.1
        (by rw [← headD_eq_getD_zero]; exact hTt)
      rwa [← headD_eq_getD_zero] at this
    · have := hT (i + 1) k' (by simpa using hk) ht' rd t rets Lout ho hl hm hn hv (by rwa [← tail_getD])
      rwa [← tail_getD] at this

theorem getD_map_imp {α : Type} {l : List α} {F G : α → Tree → Prop} {t : Tree} (h : ∀ p, F p t → G p t)
    (i : ℕ) : (l.map F).getD i (fun _ => True) t → (l.map G).getD i (fun _ => True) t := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
  cases l[i]? with
  | none => exact id
  | some p => exact h p

/-- The callees' predicates paired: the first of each. -/
theorem kidsT_map_left {α : Type} {A : α → Tree → Prop} {B : Tree → Prop} :
    ∀ {cs : List Call} {pss : List α} {ks : List Tree},
      KidsT cs (pss.map fun p t => A p t ∧ B t) ks → KidsT cs (pss.map A) ks
  | _ :: _, _ :: _, _ :: _, ⟨hT, hTs⟩ => ⟨fun h => (hT h).1, kidsT_map_left hTs⟩
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, [], _ => trivial

/-- **The callees satisfy `Every Q`**, each entered one's predicate saying so. -/
theorem everyKids_of_kidsT_and {α : Type} {A : α → Tree → Prop} {Q : FnId → Val → Prop} {rd : Reader}
    {σ : Val} : ∀ (cs : List Call) (pss : List α) (ks : List Tree), Tree.KidsValid coreProgram rd σ cs ks →
      KidsT cs (pss.map fun p t => A p t ∧ t.Every Q) ks → cs.length ≤ pss.length → Tree.EveryKids Q ks
  | [], _, [], _, _, _ => by rw [Tree.EveryKids]; trivial
  | c :: cs, p :: pss, k :: ks, ⟨_, hc, hks⟩, ⟨hT, hTs⟩, hl => by
    rw [Tree.EveryKids]
    refine ⟨?_, everyKids_of_kidsT_and cs pss ks hks hTs (by simpa using hl)⟩
    by_cases ht : c.taken = true
    · exact (hT ht).2
    · rw [ite_eq_right ht] at hc
      obtain ⟨⟨_, _, rfl⟩, -⟩ := hc
      exact Tree.every_phantom
  | _ :: _, [], _, _, _, hl => absurd hl (by simp)
  | [], _, _ :: _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _ => h.elim

end
end LeanVM.Guest.Functions.Digest
