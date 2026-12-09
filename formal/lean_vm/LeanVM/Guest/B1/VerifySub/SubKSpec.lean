/-
  LeanVM.Guest.B1.VerifySub.SubKSpec

  `verify_sub`'s honest node decorated: its chains' token values named by the Spec's states.
-/

module

public import LeanVM.Guest.B1.VerifySub.SubKeccakT
public import LeanVM.Guest.B1.VerifySub.FamKinds
public import LeanVM.Guest.B1.Tables.VtKSpec

/-!
# `verify_sub`'s node, decorated

`ChildSegs.vsSp S σ D`: `verify_sub`'s decoration, its three chains' token values from `S.vsS` (`chainsSpOf`), every
other token value (the ones its callees return) from `D`. `ChildSegs.vs_knodeSp`: on the honest valuation the node is
`KNode` on it, its chains starting at the tokens `12`, `279` and `404` of the states `S.vsS 0`, `S.vsS 1`, `S.vsS 2`,
the tokens its callees return outside its chains (`273`, `341`, `383`, `398`) of their states in `D`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

theorem vs_toks_nodup : ((List.range vsChains.length).flatMap fun k => chainToks (vsChains.getD k [])).Nodup := by
  decide +kernel

/-- The chains' first tokens. -/
theorem vs_chainHeads : (vsChains.getD 0 []).head?.map PermSpec.tok = some (.n 12) ∧
    (vsChains.getD 1 []).head?.map PermSpec.tok = some (.n 279) ∧
    (vsChains.getD 2 []).head?.map PermSpec.tok = some (.n 404) := by decide +kernel

/-- The tokens `verify_sub`'s callees return outside its chains. -/
theorem vs_off : ∀ v ∈ [V.n 273, .n 341, .n 383, .n 398],
    v ∉ (List.range vsChains.length).flatMap fun k => chainToks (vsChains.getD k []) := by decide +kernel

variable {bytecode : List K} {iv : Digest256} {c : Child}

/-- **`verify_sub`'s decoration**: its chains' token values from `S.vsS`, the others from `D`. -/
noncomputable def ChildSegs.vsSp (S : ChildSegs bytecode iv c) (σ : Val) (D : V → KeccakState) : V → KeccakState :=
  chainsSpOf σ S.vsS vsChains D

/-- **`verify_sub`'s honest node is `KNode` on its decoration**, its chains starting at their states, the tokens its
callees return outside its chains of their states in `D`. -/
theorem ChildSegs.vs_knodeSp (hbl : bytecode.length = 2 ^ 23) (S : ChildSegs bytecode iv c) {b sqE outE : ℕ}
    {outs : List (List E × Main.Layout)} {rd : Reader} (hB : Main.MemL rd (bufL b (vsSizes) S.ownW))
    (h11 : (outs.getD 11 ([], [])).1.getD 1 0 = ptr (S.cK (bases b (vsSizes))) * gen ^ S.xsKk.length)
    (D : V → KeccakState) :
    KNode coreProgram guestTk fn_idx% «verify_sub» (vsσ rd (vsW S.kw (bases b (vsSizes)) outs)
        (vsArgs iv c sqE outE)) (S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D) [] ∧
      ChainsSp (S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D)
        (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) S.vsS vsChains ∧
      S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D (.n 12) = S.vsS 0 ∧
      S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D (.n 279) = S.vsS 1 ∧
      S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D (.n 404) = S.vsS 2 ∧
      ∀ v ∈ [V.n 273, .n 341, .n 383, .n 398],
        S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D v = D v := by
  obtain ⟨hseed, hd⟩ := S.vs_chainsData hbl b sqE outE hB h11
  have hsp : ChainsSp (S.vsSp (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) D)
      (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) S.vsS vsChains :=
    chainsSp_of D vs_toks_nodup
  have hlen : vsChains.length = 3 := by rw [vs_chains]; rfl
  obtain ⟨e0, e1, e2⟩ := vs_chainHeads
  exact ⟨verify_sub_knode vs_keep_guest vs_tok_guest hseed.symm hd hsp, hsp,
    Tables.chainsSp_head hsp (by omega) e0, Tables.chainsSp_head hsp (by omega) e1,
    Tables.chainsSp_head hsp (by omega) e2, fun v hv => chainsSpOf_off D (vs_off v hv)⟩

end
end LeanVM.Guest.B1.VerifySub
