/-
  LeanVM.Guest.B1.Tables.VtKeccakT

  `verify_tables`' callees have no node of it.
-/

module

public import LeanVM.Guest.B1.Tables.KeccakT
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Tables.VtWordsC
public import LeanVM.Guest.B1.Tables.VtKeccakData
public import LeanVM.Guest.B1.Tables.VtKeccak
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.KernelLit

/-!
# Below `verify_tables`

`vtReach`: `verify_tables` and the functions below it (its callees' closure), covered (`vt_cover`); those below it
list only callees below it, none of them `verify_tables` (`vt_avoid`), `verify_tables`' callees among them
(`vt_calleesIn`): no callee's tree has a node of `verify_tables`.

`VtHonest.VtTok H rd σ`: on `rd`'s table, chain `k` of `verify_tables` starts at a token naming `H.vtS k`, each
permutation's token names its output. `vt_keccakTokFn`: the honest node is exact on every table where `VtTok`
holds.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The functions below `verify_tables`, by index. -/
noncomputable def vtBelow : List ℕ := reachIdx 12 [idx% «verify_tables»] 0 []

/-- `verify_tables` and the functions below it. -/
noncomputable def vtReach : List ℕ := idx% «verify_tables» :: vtBelow

theorem vt_cover : coverIn vtReach = true := by decide +kernel

theorem vt_below : subIn vtBelow vtReach = true := by decide +kernel

theorem vt_avoid : avoidIn fn_idx% «verify_tables» vtBelow = true := by decide +kernel

theorem vt_calleesIn : calleesIn idx% «verify_tables» vtBelow = true := by decide +kernel

/-- **`verify_tables`' tokens on a table**: chain `k` starts at a token naming `H.vtS k`, each permutation's token
names its output. -/
def VtHonest.VtTok (H : VtHonest) (rd : Reader) (σ : Val) : Prop := ChainsTok rd σ H.vtS vtChains

theorem find_vtT : coreProgram.find? fn_idx% «verify_tables» = some fn% «verify_tables» :=
  coreProgram_find?_at (j := idx% «verify_tables») rfl

/-- **The honest node of `verify_tables` is exact given its tokens**, its callees having no node of it. -/
theorem vt_keccakTokFn {H : VtHonest} (h : H.Ok) (hs : VtShape H) {rd : Reader} {o : ℕ} {B : VtBases}
    (hB : MemL rd (bufL o H.sizes (H.ownW B))) (hL : MemL rd (H.linL B)) {bufs : List ℕ} {ks : List Memory.Tree}
    {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_tables» (vtσ rd (vtW H (B.at o)) (H.args B)) bufs ks).Valid
      coreProgram rd args rets) :
    KeccakTokFn H.VtTok (Memory.Tree.node fn_idx% «verify_tables» (vtσ rd (vtW H (B.at o)) (H.args B)) bufs ks)
      fn_idx% «verify_tables» := by
  have hd := vt_chainsData h hs hB hL
  have hget : coreProgram[idx% «verify_tables»]? = some fn% «verify_tables» := rfl
  have hcal := calleesIn_sound (L := vtBelow) vt_cover List.mem_cons_self vt_calleesIn
  rw [hget, Option.get!_some] at hcal
  refine keccakTokFn_node (fun rdk htok => ?_) (everyKids_ne_of_avoid vt_cover vt_below vt_avoid find_vtT hcal hv)
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := hv
  rw [find_vtT, Option.some.injEq] at hf
  subst hf
  exact verify_tables_keccakExact hw hes (chainsOut_of hd htok)

end
end LeanVM.Guest.B1.Tables
