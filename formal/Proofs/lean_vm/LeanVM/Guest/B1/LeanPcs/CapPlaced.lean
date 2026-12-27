/-
  LeanVM.Guest.B1.LeanPcs.CapPlaced

  `lean_pcs_cap`, placed: on the honest cap pushes in the caller's buffers, a tree of its shape's leaf
  that pops nothing and is exact at every node.
-/

module

public import LeanVM.Guest.B1.LeanPcs.CapPushes
public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.B1.Fwd.PureIn
public import LeanVM.Guest.B1.Common.NoWitMute
public import LeanVM.Guest.Exact.Free
import LeanVM.Guest.B1.Common.Find

/-!
# `lean_pcs_cap`, placed

`lean_pcs_cap`, its loop and `lean_pcs_cap_node` allocate nothing, pop nothing and pin their computed hints,
so the relation on the honest cap (`lean_pcs_cap_of_pushes`) is placed at every frame pointer by a tree
that reads the caller's words only.

* `lean_pcs_cap_pure`, `lean_pcs_cap_noWit`, `lean_pcs_cap_exactFree`: the three kernel checks of the subtree;
* **`lean_pcs_cap_placed_all`**: `lean_pcs_cap(cap, flags, g^(2^cd))`, on a layout
  whose memories hold the `lean_pcs_caps` entry from the cell `3` of `cap`, the root's flag at the cell
  `1` of `flags` and the `lean_pcs_cap_active` entry from its cell `2`, is complete within the words of
  the leaf `lean_pcs_cap` at `nodes_g = g^(2^cd)`, by a tree of that leaf popping nothing, exact at
  every node.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- `lean_pcs_cap`, its loop and `lean_pcs_cap_node` place nothing and call one another only. -/
theorem lean_pcs_cap_pure : coreProgram.PureIn
    [fn_idx% «lean_pcs_cap», fn_idx% «lean_pcs_cap_loop0», fn_idx% «lean_pcs_cap_node»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- No witness hint below `lean_pcs_cap`. -/
theorem lean_pcs_cap_noWit : NoWitG fn_idx% «lean_pcs_cap» :=
  noWitG_of_callee (j := idx% «lean_pcs_cap_hints__L2») (g := fn_idx% «lean_pcs_cap») (by decide +kernel)

/-- Every computed hint below `lean_pcs_cap` is pinned where it is made. -/
theorem lean_pcs_cap_exactFree : ExactFreeG fn_idx% «lean_pcs_cap» :=
  exactFreeG_of (j := idx% «lean_pcs_cap») (by decide +kernel)

/-- **`lean_pcs_cap`, placed on a memory that holds the honest cap pushes**: for a cap of `cd` levels in
the tree of a walk's openings, on a layout whose memories hold the `lean_pcs_caps` entry from the cell
`3` of the cap, the root's flag and the `lean_pcs_cap_active` entry from the cell `2` of the flags, the
call is complete within the words `v` of the leaf `lean_pcs_cap` at `nodes_g = g^(2^cd)`, by a tree of
that leaf that pops nothing and is exact at every node, on every memory. -/
theorem lean_pcs_cap_placed_all {cd height : ℕ} {root : Digest320} {ops : List Opening}
    (hcd : cd ≤ height) (hw : Walk treeHash root height ops) (hne : ops ≠ []) (capE flagsE : ℕ)
    (Lin : Main.Layout)
    (hmem : ∀ rd, MemL rd Lin → ReadsAt rd (ptr capE * gen ^ 3) (capCellsOf height cd ops) ∧
      LoadHolds rd (ptr flagsE) 1 1 ∧ ReadsAt rd (ptr flagsE * gen ^ 2) (capFlagsOf height cd ops))
    {v : ℕ}
    (hev : (Shp.leaf fn_idx% «lean_pcs_cap» [(2, 2 ^ cd)]).eval true wcertOf LeanVM.Guest.Deployed.fs =
      some v) :
    CompleteAtDTB LeanVM.Guest.Deployed.fs cert 16 fn_idx% «lean_pcs_cap» Lin
      [ptr capE, ptr flagsE, gen ^ 2 ^ cd] (Returns [])
      (fun t ↦ ∀ rd, PlacedT (.leaf fn_idx% «lean_pcs_cap» [(2, 2 ^ cd)]) [] rd t) v := by
  have hargs : ∀ q ∈ [(2, 2 ^ cd)],
      ([ptr capE, ptr flagsE, gen ^ 2 ^ cd] : List E).getD q.1 0 = ofK (addressOfIndex q.2) := by
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact gen_pow_eq_ofK _
  have hrel : ∀ rd, MemL rd Lin →
      coreProgram.Rel rd fn_idx% «lean_pcs_cap» [ptr capE, ptr flagsE, gen ^ 2 ^ cd] [] := fun rd hm ↦
    lean_pcs_cap_of_pushes hcd hw hne (hmem rd hm).2.1 (hmem rd hm).1 (hmem rd hm).2.2
  intro fp
  obtain ⟨n, Lown, rets, Lout, ho, hwi, hd, hn, hr⟩ :=
    completeAt_of_rel_pureBat (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
      lean_pcs_cap_pure List.mem_cons_self hrel 16
      (fun rd t hn hv hb ↦ Shp.leaf_total_le LeanVM.Guest.Deployed.fs_tailKey_le w_checked w_handOk
          hev
        hn hv hb hargs) fp
  refine ⟨n, Lown, rets, Lout, hn, ho, hwi, hd, fun rd hl hm ↦ ?_⟩
  obtain ⟨t, ht⟩ := hr rd hl hm
  exact ⟨t, ht, fun rd' ↦ ⟨⟨⟨ht.1, ArgsAt.of_valid ht.2.1 hargs⟩,
    SameStreams.of_eq (pops_nil_of_noWitness lean_pcs_cap_noWit ht.2.1 ht.1 rd')⟩,
    every_exact_of_free lean_pcs_cap_exactFree ht.2.1 ht.1 rd'⟩⟩

end
end LeanVM.Guest.B1.LeanPcs
