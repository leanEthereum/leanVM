/-
  LeanVM.Guest.B1.VerifySub.SubKeccakT

  `verify_sub`'s honest node exact given its tokens.
-/

module

public import LeanVM.Guest.B1.Tables.KeccakT
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.VerifySub.KeccakData
public import LeanVM.Guest.B1.VerifySub.SubKeccak
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.KernelLit

/-!
# `verify_sub`'s `KECCAK`s on its honest node

`vsReach`: `verify_sub` and the functions below it (its callees' closure), covered (`vs_cover`); those below it list
only callees below it, none of them `verify_sub` (`vs_avoid`), `verify_sub`'s callees among them
(`vs_calleesIn`): no callee's tree has a node of `verify_sub`.

`ChildSegs.VsTok S rd σ`: on `rd`'s table, chain `k` of `verify_sub` starts at a token naming `S.vsS k` and each
permutation's token names its output. `ChildSegs.vs_keccakTokFn`: the honest node (`vsσ`, its own buffers held) is
exact on every table where `VsTok` holds, its callees having no node of `verify_sub`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-- The functions below `verify_sub`, by index. -/
noncomputable def vsBelow : List ℕ := reachIdx 12 [idx% «verify_sub»] 0 []

/-- `verify_sub` and the functions below it. -/
noncomputable def vsReach : List ℕ := idx% «verify_sub» :: vsBelow

theorem vs_cover : coverIn vsReach = true := by decide +kernel

theorem vs_below : subIn vsBelow vsReach = true := by decide +kernel

theorem vs_avoid : avoidIn fn_idx% «verify_sub» vsBelow = true := by decide +kernel

theorem vs_calleesIn : calleesIn idx% «verify_sub» vsBelow = true := by decide +kernel

/-- `verify_sub`'s callees but `verify_tables`. -/
noncomputable def vsOtherJ : List ℕ := (Data.calleesJ idx% «verify_sub»).filter (· ≠ idx% «verify_tables»)

/-- The functions below `verify_sub`'s callees but `verify_tables`, those callees included. -/
noncomputable def vsOther : List ℕ := reachIdx 12 vsOtherJ (Count.idxMask vsOtherJ) vsOtherJ

theorem vs_other : subIn vsOther vsReach = true := by decide +kernel

theorem vs_otherAvoid : avoidIn fn_idx% «verify_tables» vsOther = true := by decide +kernel

theorem vs_otherAvoidL0 : avoidIn fn_idx% «verify_tables_loop0» vsOther = true := by decide +kernel

theorem vs_calleesEx : calleesInEx idx% «verify_sub» fn_idx% «verify_tables» vsOther = true := by decide +kernel

/-- **A node of `verify_sub` is `f`'s `KECCAK`s exact given its tokens**, for `f` no function below a callee of
`verify_sub` but `verify_tables` is, when its `verify_tables` callee is. -/
theorem vs_vtTokFn {f : FnId} (hf : avoidIn f vsOther = true) (hne : fn_idx% «verify_sub» ≠ f)
    {Tok : Reader → Val → Prop} {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree}
    {args rets : List E} (hv : (Memory.Tree.node fn_idx% «verify_sub» σ bufs ks).Valid coreProgram rd args rets)
    (hK : ∀ k ∈ ks, k.name = fn_idx% «verify_tables» → (∃ a r, k.Valid coreProgram rd a r) → KeccakTokFn Tok k f) :
    KeccakTokFn Tok (Memory.Tree.node fn_idx% «verify_sub» σ bufs ks) f := by
  have hget : coreProgram[idx% «verify_sub»]? = some fn% «verify_sub» := rfl
  have hcal := calleesInEx_sound (L := vsOther) vs_cover List.mem_cons_self vs_calleesEx
  rw [hget, Option.get!_some] at hcal
  exact keccakTokFn_node_except vs_cover vs_other hf find_vs hne hcal hv hK

variable {bytecode : List K} {iv : Digest256} {c : LeanVM.Node.Child}

/-- **`verify_sub`'s tokens on a table**: chain `k` starts at a token naming `S.vsS k`, each permutation's token
names its output. -/
def ChildSegs.VsTok (S : ChildSegs bytecode iv c) (rd : Reader) (σ : Val) : Prop := ChainsTok rd σ S.vsS vsChains

/-- **The honest node of `verify_sub` is exact given its tokens**, its callees having no node of `verify_sub`. -/
theorem ChildSegs.vs_keccakTokFn (hbl : bytecode.length = 2 ^ 23) (S : ChildSegs bytecode iv c) {b sqE outE : ℕ}
    {outs : List (List E × Main.Layout)} {rd : Reader} (hB : Main.MemL rd (bufL b (vsSizes) S.ownW))
    (h11 : (outs.getD 11 ([], [])).1.getD 1 0 = ptr (S.cK (bases b (vsSizes))) * gen ^ S.xsKk.length)
    {bufs : List ℕ} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_sub» (vsσ rd (vsW S.kw (bases b (vsSizes)) outs)
      (vsArgs iv c sqE outE)) bufs ks).Valid coreProgram rd args rets) :
    KeccakTokFn S.VsTok (Memory.Tree.node fn_idx% «verify_sub» (vsσ rd (vsW S.kw (bases b (vsSizes)) outs)
      (vsArgs iv c sqE outE)) bufs ks) fn_idx% «verify_sub» := by
  obtain ⟨hseed, hdata⟩ := S.vs_chainsData hbl b sqE outE hB h11
  have hget : coreProgram[idx% «verify_sub»]? = some fn% «verify_sub» := rfl
  have hcal := calleesIn_sound (L := vsBelow) vs_cover List.mem_cons_self vs_calleesIn
  rw [hget, Option.get!_some] at hcal
  refine keccakTokFn_node (fun rdk htok => ?_) (everyKids_ne_of_avoid vs_cover vs_below vs_avoid find_vs hcal hv)
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := hv
  rw [find_vs, Option.some.injEq] at hf
  subst hf
  refine verify_sub_keccakExact hw hes ?_ (chainsOut_of hdata htok)
  rw [hseed]
  unfold ChildSegs.VsTok at htok
  rw [vs_chains] at htok
  have h0 := (htok 0 (by simp)).1
  simp only [List.getElem_cons_zero, vsChain0, List.head?_cons, Option.mem_def, Option.some.injEq,
    forall_eq'] at h0
  exact h0

end
end LeanVM.Guest.B1.VerifySub
