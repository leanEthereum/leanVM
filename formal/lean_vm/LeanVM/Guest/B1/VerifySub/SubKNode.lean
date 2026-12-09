/-
  LeanVM.Guest.B1.VerifySub.SubKNode

  `verify_sub`'s node at every re-choice of its token values and temporaries (`KNode`).
-/

module

public import LeanVM.Guest.B1.Fs.PermKNode
public import LeanVM.Guest.B1.VerifySub.SubKeccak
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.KernelLit

/-!
# `verify_sub`, `KNode`

`verify_sub` seeds its sponge from its parameters `0` to `3` (`vsSeed`), then permutes in three chains
(`vsChains`). `verify_sub_knode`: on a decoration of the chains from `S` (`ChainsSp`), `S 0` the seed state, the
chains' data words written, the node is `KNode` when the values its data facts read (`vsKeep`) are neither tokens
nor temporaries and the chains' tokens are tokens.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash LeanVM.Guest.B1

@[expose] public section

/-- The values `verify_sub`'s data facts read: the chains' and the seed's parameters. -/
noncomputable def vsKeep : List V := permKeep [] vsChains ++ [.n 0, .n 1, .n 2, .n 3]

theorem vs_not_free : fn_idx% «verify_sub» ∉ freeFns := by decide

theorem vs_len0 : 0 < vsChains.length := by decide +kernel

/-- The first chain starts at the seed's token `12`. -/
theorem vs_head12 : (vsChains.getD 0 []).head?.map PermSpec.tok = some (.n 12) := by decide +kernel

/-- **`verify_sub` is `KNode`** on a decoration of its chains from `S`, `S 0` the seed state, its chains' data
words written. -/
theorem verify_sub_knode {tk : FnId → V → Bool} {σ : Val} {sp : V → KeccakState}
    (hkeep : ∀ v ∈ vsKeep, tk fn_idx% «verify_sub» v = false ∧ v ∉ coreProgram.temps fn_idx% «verify_sub»)
    (htok : ∀ p ∈ vsChains.flatten, tk fn_idx% «verify_sub» p.tok = true ∧ tk fn_idx% «verify_sub» p.t' = true)
    {S : ℕ → KeccakState} (hS0 : S 0 = vsSeed σ) (hd : ChainsData σ S vsChains) (hsp : ChainsSp sp σ S vsChains) :
    KNode coreProgram tk fn_idx% «verify_sub» σ sp [] := by
  have hk : ∀ v ∈ permKeep [] vsChains, tk fn_idx% «verify_sub» v = false ∧
      v ∉ coreProgram.temps fn_idx% «verify_sub» := fun v hv => hkeep v (List.mem_append_left _ hv)
  refine knode_chains find_vs vs_not_free vsChains_ok hk htok ?_ (fun _ _ ha => absurd ha List.not_mem_nil) hd hsp
  intro σ' hσ rdm rd es vs hw hes hn a ha hae
  obtain rfl : a = vsSeedAtom := List.mem_singleton.mp ha
  have hp : ∀ i ∈ [0, 1, 2, 3], σ' (.n i) = σ (.n i) := fun i hi => by
    have hm : V.n i ∈ vsKeep := List.mem_append_right _ (by simpa using hi)
    exact hσ _ (hkeep _ hm).1 (hkeep _ hm).2
  have hseed : vsSeed σ' = vsSeed σ := by
    simp only [vsSeed, hp 0 (by simp), hp 1 (by simp), hp 2 (by simp), hp 3 (by simp)]
  obtain ⟨p0, hph, hpt⟩ := Option.map_eq_some_iff.mp vs_head12
  have e0 : vsChains.getD 0 [] = vsChains[0]'vs_len0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem vs_len0]; rfl
  have hp0 : p0 ∈ vsChains[0]'vs_len0 := by
    rw [← e0]; exact List.mem_of_mem_head? hph
  have h12 : tk fn_idx% «verify_sub» (.n 12) = true := by
    rw [← hpt]; exact (htok p0 (List.mem_flatten.mpr ⟨_, List.getElem_mem vs_len0, hp0⟩)).1
  have hpad : ∀ a ∈ [Atom.const (.n (val% «verify_sub» "s3#0[1]")) (word 0 0),
      .const (.n (val% «verify_sub» "s3#0[2]")) (word 0 0)], a.Holds rdm σ' := fun a ha =>
    hes (.atom a) (Bridge.spine_on_path _ hw a (vs_pad_spine a ha))
  have h0 : sp (.n 12) = S 0 := by
    rw [← hpt]
    exact (hsp 0 vs_len0).1 p0 (by rw [← e0]; exact hph)
  refine vs_seed_keccakExact (hpad _ List.mem_cons_self) (hpad _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  have ht := hn (.n 12) h12 (Or.inr ⟨.atom vsSeedAtom, hae, by decide +kernel⟩)
  rw [h0, hS0, ← hseed] at ht
  exact ht

end
end LeanVM.Guest.B1.VerifySub
