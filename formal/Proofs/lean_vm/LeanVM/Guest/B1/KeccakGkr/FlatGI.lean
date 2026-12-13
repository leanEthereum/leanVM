/-
  LeanVM.Guest.B1.KeccakGkr.FlatGI

  `completeAt_flatGB`'s obligations on the callees, callee by callee.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.FlatG

/-!
# The callees, one at a time

`atAllG pre ks ps` at `i` is `ks[i]` at the frame pointers so far; the results
the callees return (`OutsOk`, `takenOuts`), the frames matching them (`CallsMatch`), the regions
they read (`RegionsOk`, `Kid.lins`, `outRegion`), callee by callee.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

theorem atAllG_length : ∀ (pre : List ℕ) (ks : List KidG) (ps : List ℕ),
    (atAllG pre ks ps).length = min ks.length ps.length
  | _, [], _ => by simp [atAllG]
  | _, _ :: _, [] => by simp [atAllG]
  | pre, k :: ks, p :: ps => by
    simp [atAllG, atAllG_length (pre ++ [p]) ks ps, Nat.succ_min_succ]

theorem callsMatch_ofI {σ : Val} : ∀ {cs : List Call} {ks : List Kid} {outs : List (List E × Layout)},
    cs.length = ks.length → outs.length = ks.length →
    (∀ i (h : i < ks.length) (hc : i < cs.length) (ho : i < outs.length),
      cs[i].f = ks[i].f ∧ cs[i].taken = ks[i].taken ∧
        (ks[i].taken = true → cs[i].args.map σ = ks[i].args ∧ cs[i].rets.map σ = outs[i].1)) →
    CallsMatch σ cs ks outs
  | [], [], [], _, _, _ => trivial
  | c :: cs, k :: ks, o :: os, hc, ho, h => by
    have h0 := h 0 (by simp) (by simp) (by simp)
    refine ⟨h0.1, h0.2.1, h0.2.2, callsMatch_ofI (by simpa using hc) (by simpa using ho)
      fun i hi hc' ho' ↦ h (i + 1) (by simpa using hi) (by simpa using hc') (by simpa using ho')⟩
  | [], _ :: _, _, hc, _, _ => absurd hc (by simp)
  | _ :: _, [], _, hc, _, _ => absurd hc (by simp)
  | [], [], _ :: _, _, ho, _ => absurd ho (by simp)
  | _ :: _, _ :: _, [], _, ho, _ => absurd ho (by simp)

end
end LeanVM.Guest.B1
