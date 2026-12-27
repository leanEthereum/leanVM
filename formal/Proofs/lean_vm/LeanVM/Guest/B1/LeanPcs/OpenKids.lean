/-
  LeanVM.Guest.B1.LeanPcs.OpenKids

  `lean_pcs_open`'s callees in the form its composition takes: a placed callee as a callee with no
  demand, and the second loop placed.
-/

module

public import LeanVM.Guest.B1.LeanPcs.OpenLoop1
public import LeanVM.Guest.B1.LeanPcs.OpeningProofPlaced
public import LeanVM.Guest.B1.LeanPcs.FinalAt
public import LeanVM.Guest.Memory.NoWitness

/-!
# `lean_pcs_open`'s callees, as its composition takes them

`lean_pcs_open` is composed with `completeAt_flatDemO`, whose callees are complete with a demand
(`CompleteAtDem`) by trees of one predicate.

* `kidDem_of_placed`: a callee placed on the caller's words at every frame pointer is such a
  callee, with no demand and no returned layout, by trees of any predicate its placed trees
  satisfy.
* `openLoop1_placed`: the loop over the glued weights is placed, from `lean_pcs_glued`'s placed lemma
  at every level before the final one: it pops nothing and is exact statically.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- What a callee with no demand hands back: its words and no layout. -/
abbrev KidOut (rets : List E) : ℕ → List E → Layout → Layout → Prop :=
  fun _ r Lo Ld ↦ (r = rets ∧ Lo = []) ∧ Ld = []

/-- **A placed callee as a callee with no demand**: placed on the caller's words `Lin p` at every
frame pointer `p`, it is complete within its shape's words, by trees of any predicate that its
placed trees satisfy. -/
theorem kidDem_of_placed {f : FnId} {Lin : ℕ → Layout} {args rets : List E} {S : Shp}
    {ps : List Pop} {v : ℕ} {T : Reader → Tree → Prop}
    (h : ∀ p, PlacedAt cert f (Lin p) args (Returns rets) S ps)
    (hv : S.eval true wcertOf Deployed.fs = some v)
    (hT : ∀ rd t, t.name = f → PlacedT S ps rd t → T rd t) :
    CompleteAtDem Deployed.fs cert 16 f Lin args (KidOut rets) T v := fun fp ↦ by
  obtain ⟨n, Lown, rets', Lout, hn, ho, hw, hd, hR⟩ := (h fp).at hv fp
  refine ⟨n, Lown, rets', Lout, [], hn, ⟨ho, rfl⟩, hw, hd, fun rd hl hm ↦ ?_⟩
  rw [region_or_nil]
  obtain ⟨t, ht, hTt⟩ := hR rd hl (by simpa using hm)
  exact ⟨t, ht, hT rd t ht.1 hTt⟩

/-- **`lean_pcs_open`'s loop over the glued weights is placed**, from level `0`: from `lean_pcs_glued`'s
placed lemma at every level before the final one on the layout `Lin`, by a tree of the shape
`gluedsShp n (levelCount n - 1) 0` that pops nothing and is exact at every node. -/
theorem openLoop1_placed {n : ℕ} (h32 : n ≤ 32) (hL : 2 ≤ levelCount n) {Lin : Layout}
    {chainE levelsE ptE pt1E accE : ℕ}
    (hkid : ∀ k, k + 1 < levelCount n → PlacedAt cert fn_idx% «lean_pcs_glued» Lin
      (gluedArgs chainE levelsE ptE pt1E accE k) (Returns []) (gluedShp n k) [])
    {v : ℕ} (hv : (gluedsShp n (levelCount n - 1) 0).eval true wcertOf Deployed.fs = some v) :
    PlacedAt cert fn_idx% «lean_pcs_open_loop1» Lin (loop1Args n chainE levelsE ptE pt1E accE 0)
      (Returns []) (gluedsShp n (levelCount n - 1) 0) [] := by
  refine ⟨v, hv, ?_⟩
  have h := completeAt_ofLRDem
    (openLoop1_complete h32 hkid (levelCount n - 1) 0 v (by omega) (by omega) hv) (fun _ hx ↦ hx)
  exact completeAtDTBR_of_fbt (Out := fun _ ↦ Returns []) (CompleteAtDem.toFBT h)
    (fun _ _ _ ho ↦ ho.1) fun rd t rets hn hval hT ↦
      ⟨⟨hT, SameStreams.of_eq (pops_nil_of_noWitness openLoop1_noWit hval hn rd)⟩,
        every_exact_of_ok openLoop1_exactOk hval hn⟩

end
end LeanVM.Guest.B1.LeanPcs
