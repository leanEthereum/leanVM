/-
  LeanVM.Guest.B1.Gkr.GkrKNode

  The bus GKR's nodes at every re-choice of their token values and temporaries (`KNode`).
-/

module

public import LeanVM.Guest.B1.Fs.PermKNode
public import LeanVM.Guest.B1.Gkr.GkrKeccak
public import LeanVM.Guest.B1.Gkr.VbgKeccak
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_bus_gkr»

/-!
# The bus GKR, `KNode`

* `gkr_layer`'s specializations and their loops: `ChainFn.knode` on the families `gkrLayerFam`, `gkrLayerLoopFam`.
* `verify_bus_gkr`: its root chains (`vbgChains`) and, on the arm its depth's parity takes, that arm's
  (`vbgThenChains` when its condition is zero, `vbgElseChains` else): `knode_chains`, the arms' permutations its
  other atoms, exact by `arm_keccakExactSp`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

variable {tk : FnId → V → Bool} {σ : Val} {sp : V → KeccakState}

theorem gkrLayer_not_free : ∀ q ∈ gkrLayerFam, q.f ∉ freeFns := by decide

theorem gkrLayerLoop_not_free : ∀ q ∈ gkrLayerLoopFam, q.f ∉ freeFns := by decide

/-- **A layer of the bus GKR is `KNode`** on a decoration of its chains from `S`, their data words written. -/
theorem gkr_layer_knode {q : ChainFn} (hq : q ∈ gkrLayerFam)
    (hkeep : ∀ v ∈ permKeep q.ext q.cs, tk q.f v = false ∧ v ∉ coreProgram.temps q.f)
    (htok : ∀ p ∈ q.cs.flatten, tk q.f p.tok = true ∧ tk q.f p.t' = true)
    (hext : ∀ rdm, ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hd : ChainsData σ S q.cs)
    (hsp : ChainsSp sp σ S q.cs) : KNode coreProgram tk q.f σ sp [] :=
  ChainFn.knode gkrLayerFam_find gkrLayerFam_ok hq (gkrLayer_not_free q hq) hkeep htok hext hd hsp

/-- **An iteration of a layer's loop is `KNode`** on a decoration of its chains from `S`, their data words
written. -/
theorem gkr_layer_loop0_knode {q : ChainFn} (hq : q ∈ gkrLayerLoopFam)
    (hkeep : ∀ v ∈ permKeep q.ext q.cs, tk q.f v = false ∧ v ∉ coreProgram.temps q.f)
    (htok : ∀ p ∈ q.cs.flatten, tk q.f p.tok = true ∧ tk q.f p.t' = true)
    (hext : ∀ rdm, ∀ a ∈ q.ext, a.Holds rdm σ) {S : ℕ → KeccakState} (hd : ChainsData σ S q.cs)
    (hsp : ChainsSp sp σ S q.cs) : KNode coreProgram tk q.f σ sp [] :=
  ChainFn.knode gkrLayerLoopFam_find gkrLayerLoopFam_ok hq (gkrLayerLoop_not_free q hq) hkeep htok hext hd hsp

theorem vbg_not_free : fn_idx% «verify_bus_gkr» ∉ freeFns := by decide

/-- `verify_bus_gkr`'s branch condition: zero for a radix-four first layer. -/
abbrev vbgCond : V := .n (val% «verify_bus_gkr» "s28#1")

/-- `verify_bus_gkr`'s root chains and its arms'. -/
noncomputable abbrev vbgAll : List (List PermSpec) := vbgChains ++ vbgThenChains ++ vbgElseChains

/-- The values `verify_bus_gkr`'s data facts read: its chains' and its arms', and its branch condition. -/
noncomputable def vbgKeep : List V := permKeep [] vbgAll ++ [vbgCond]

/-- **`verify_bus_gkr` is `KNode`** on a decoration of its root chains from `S` and of its arm's chains from `ST`
or `SE`, as its condition is zero or not, their data words written. -/
theorem verify_bus_gkr_knode
    (hkeep : ∀ v ∈ vbgKeep, tk fn_idx% «verify_bus_gkr» v = false ∧ v ∉ coreProgram.temps fn_idx% «verify_bus_gkr»)
    (htok : ∀ p ∈ vbgAll.flatten,
      tk fn_idx% «verify_bus_gkr» p.tok = true ∧ tk fn_idx% «verify_bus_gkr» p.t' = true)
    {S ST SE : ℕ → KeccakState} (hd : ChainsData σ S vbgChains) (hsp : ChainsSp sp σ S vbgChains)
    (hdT : σ vbgCond = 0 → ChainsData σ ST vbgThenChains) (hspT : σ vbgCond = 0 → ChainsSp sp σ ST vbgThenChains)
    (hdE : σ vbgCond ≠ 0 → ChainsData σ SE vbgElseChains) (hspE : σ vbgCond ≠ 0 → ChainsSp sp σ SE vbgElseChains) :
    KNode coreProgram tk fn_idx% «verify_bus_gkr» σ sp [] := by
  have hk : ∀ v ∈ vbgKeep, ∀ σ' : Val, (∀ v, tk fn_idx% «verify_bus_gkr» v = false →
      v ∉ coreProgram.temps fn_idx% «verify_bus_gkr» → σ' v = σ v) → σ' v = σ v :=
    fun v hv σ' hσ => hσ v (hkeep v hv).1 (hkeep v hv).2
  have hin : ∀ {cs : List (List PermSpec)}, (∀ p ∈ cs.flatten, p ∈ vbgAll.flatten) →
      ∀ p ∈ cs.flatten, ∀ v ∈ p.c :: p.d :: p.msgs, v ∈ vbgKeep := fun hs p hp v hv =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hs p hp, hv⟩))
  have hR : ∀ p ∈ vbgChains.flatten, p ∈ vbgAll.flatten := fun p hp => by
    simp only [List.flatten_append, List.mem_append]; exact Or.inl (Or.inl hp)
  have hT : ∀ p ∈ vbgThenChains.flatten, p ∈ vbgAll.flatten := fun p hp => by
    simp only [List.flatten_append, List.mem_append]; exact Or.inl (Or.inr hp)
  have hE : ∀ p ∈ vbgElseChains.flatten, p ∈ vbgAll.flatten := fun p hp => by
    simp only [List.flatten_append, List.mem_append]; exact Or.inr hp
  refine knode_chains (coreProgram_find?_at (j := idx% «verify_bus_gkr») rfl) vbg_not_free vbgChains_ok
    (fun v hv => hkeep v (List.mem_append_left _ (by
      simp only [permKeep, List.flatten_append, List.flatMap_append, List.mem_append] at hv ⊢
      rcases hv with hv | hv
      · exact Or.inl (Or.inl (Or.inl hv))
      · exact Or.inr hv)))
    (fun p hp => htok p (hR p hp)) ?_ (fun _ _ ha => absurd ha List.not_mem_nil) hd hsp
  intro σ' hσ rdm rd es vs hw hes hn a ha hae
  have hc : σ' vbgCond = σ vbgCond := hk _ (List.mem_append_right _ List.mem_cons_self) σ' hσ
  have hcg : ∀ {cs : List (List PermSpec)}, (∀ p ∈ cs.flatten, p ∈ vbgAll.flatten) →
      ∀ p ∈ cs.flatten, ∀ v ∈ p.c :: p.d :: p.msgs, σ' v = σ v := fun hs p hp v hv => hk v (hin hs p hp v hv) σ' hσ
  have hnm : ∀ {cs : List (List PermSpec)}, (∀ p ∈ cs.flatten, p ∈ vbgAll.flatten) →
      ∀ p ∈ cs.flatten, Ev.atom p.atom ∈ es → rd.TokenOf (σ' p.tok) (sp p.tok) ∧ rd.TokenOf (σ' p.t') (sp p.t') :=
    fun hs p hp he => ⟨hn p.tok (htok p (hs p hp)).1 (Or.inr ⟨_, he, (PermSpec.toks_uses p).1⟩),
      hn p.t' (htok p (hs p hp)).2 (Or.inr ⟨_, he, (PermSpec.toks_uses p).2⟩)⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hp with hp | hp
  · exact arm_keccakExactSp (c := vbgCond) (Q := σ' vbgCond = 0) vbg_ite (fun hq => by simp [walk1, hq])
      (fun hq => by simp [walk1, hq]) vbgThenChains_ok hw hes (fun _ h => absurd h List.not_mem_nil)
      (fun hq => chainsData_of_keep (hcg hT) (hdT (hc ▸ hq)))
      (fun hq => chainsSp_of_keep (fun p hp v hv => hcg hT p hp v (by simp [hv])) (hspT (hc ▸ hq)))
      (hnm hT) p hp hae
  · exact arm_keccakExactSp (c := vbgCond) (Q := σ' vbgCond ≠ 0) vbg_ite
      (fun hq => by simp [walk1, not_not.mp hq]) (fun hq => by simp [walk1, hq]) vbgElseChains_ok hw hes
      (fun _ h => absurd h List.not_mem_nil) (fun hq => chainsData_of_keep (hcg hE) (hdE (hc ▸ hq)))
      (fun hq => chainsSp_of_keep (fun p hp v hv => hcg hE p hp v (by simp [hv])) (hspE (hc ▸ hq)))
      (hnm hE) p hp hae

end
end LeanVM.Guest.B1.Tables
