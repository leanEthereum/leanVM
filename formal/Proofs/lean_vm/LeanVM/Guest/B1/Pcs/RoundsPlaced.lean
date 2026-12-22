/-
  LeanVM.Guest.B1.Pcs.RoundsPlaced

  The placed lemmas of the rounds' functions in the form the opening's assembly composes
  (`PlacedAt`), each a leaf of its caller's shape.
-/

module

public import LeanVM.Guest.B1.Pcs.Placed
public import LeanVM.Guest.B1.Pcs.PowerAt
public import LeanVM.Guest.Budget.PcsLeafWords

/-!
# The rounds' functions, placed as leaves

`pcs_power` is a leaf of `levelShp`. Its tree pops nothing and is exact at every node, and its words
are within the leaf's bound, the words certificate's (`Shp.leaf_total_le`).

* `placedAt_of_leaf`: a leaf's `PlacedAt` from its completeness popping nothing, exact at every
  node, within words at most the leaf's bound;
* `pcs_power_placed`: `pcs_power` at `[x, g^n]`, `n < 2^PCS_Q_BITS`, returns `x^n`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **A leaf's placed lemma** from its completeness by a tree that pops nothing and is exact at
every node, within `B` words, `B` at most the leaf's bound. -/
theorem placedAt_of_leaf {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {es : List (ℕ × ℕ)} {B v : ℕ}
    (hv : (Shp.leaf f es).eval true wcertOf LeanVM.Guest.B2C.fs = some v) (hB : B ≤ v)
    (ha : ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2))
    (h : CompleteAtDTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 f Lin args Out
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) B) :
    PlacedAt f Lin args Out (.leaf f es) [] :=
  ⟨v, hv, CompleteAtDTBR.placedLeaf (ps := [])
    (h.mono hB fun rd t ht ↦ ⟨by rw [ht.1]; exact SameStreams.refl _, ht.2⟩) es ha⟩

/-- **`pcs_power`, placed**: at `n_g = g^n`, `n < 2^PCS_Q_BITS`, it returns `x^n`. -/
theorem pcs_power_placed (x : E) {n : ℕ} (hn : n < 2 ^ pcsQBits) (Lin : Layout) :
    PlacedAt fn_idx% «pcs_power» Lin [x, gen ^ n] (Returns [x ^ n])
      (.leaf fn_idx% «pcs_power» []) [] := by
  obtain ⟨v, hv, -⟩ := power_words_le
  refine placedAt_of_leaf hv le_rfl (fun _ h ↦ absurd h List.not_mem_nil)
    (pcs_power_completeAt 16 x hn Lin fun rd t args rets hn hvd hb ↦ ?_)
  exact Shp.leaf_total_le LeanVM.Guest.B2C.fs_tailKey_le w_checked w_handOk hv hn hvd hb
    fun _ h ↦ absurd h List.not_mem_nil

end
end LeanVM.Guest.B1.Pcs
