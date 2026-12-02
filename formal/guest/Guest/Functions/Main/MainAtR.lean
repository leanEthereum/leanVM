/-
  Guest.Functions.Main.MainAtR

  `main` placed within its words, its callees' trees satisfying predicates of the memory.
-/

module

public import Guest.Functions.Main.MainAt
public import Guest.CompletenessBounds.BoundedR
import Guest.LitRef
public import Guest.Data.NameStrings

/-!
# `main`, placed, its callees' predicates of the memory

`main_relAtInTBR`: `main` at `fp` within its words (`mainB`), its callees within their bounds (`KidsDTBR`), their trees satisfying `Ts rd` on each memory `rd`.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash Common.KeccakHash
  Common.Parameters
open LeanVM.Guest.Functions (KidsDTBR kidsFromInT_of_kidsDTBR DisjL Within LowDef bufL)

@[expose] public section

/-- **`main` at `fp` within its words, its callees' trees satisfying `Ts rd` on each memory `rd`.** -/
theorem main_relAtInTBR (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (d : MainData)
    (own : List (List E)) (hfit : List.Forall₂ (fun c s => c.length ≤ s) own (mSizes d))
    (hb : MainBounds (2 ^ 23) (d.toIn fs fp))
    (Ts : Reader → List (Tree → Prop)) (Bs : List ℕ)
    (hok : KidsDTBR fs cert 23 (mKids (d.toIn fs fp) (bufL (fp + fs fn_idx% «main») (mSizes d) own ++ etL d fs fp)) Ts Bs)
    (hmm : ∀ rd, Functions.Main.MemL rd (bufL (fp + fs fn_idx% «main») (mSizes d) own) →
      LoadHolds rd 1 0 (digestHalves d.sdg).1 → LoadHolds rd gen 0 (digestHalves d.sdg).2 →
        MainMem rd (d.toIn fs fp)) :
    ∃ (n : ℕ) (L : Functions.Main.Layout), n ≤ mainB fs d (mKids (d.toIn fs fp)
        (bufL (fp + fs fn_idx% «main») (mSizes d) own ++ etL d fs fp)) Bs ∧ Within L fp n ∧ (∀ q ∈ L, fp + fs fn_idx% «main» ≤ q.1) ∧
      DisjL L ∧ (∀ q ∈ bufL (fp + fs fn_idx% «main») (mSizes d) own ++ etL d fs fp, q ∈ L) ∧
      ∀ rd, LowDef 23 rd → Functions.Main.MemL rd L → LoadHolds rd 1 0 (digestHalves d.sdg).1 →
        LoadHolds rd gen 0 (digestHalves d.sdg).2 →
        RelAtInT coreProgram fs cert rd (fun i => i < 2) (fun _ => False) fp n fn_idx% «main» [] []
          (fun t => ∃ σ bufs ks, t = .node fn_idx% «main» σ bufs ks ∧ MVals rd σ (d.toIn fs fp) ∧
            KidsT (mCalls σ (d.toIn fs fp)) ((fun _ => True) :: Ts rd) ks ∧
            calls (mEvs σ) = mCalls σ (d.toIn fs fp) ∧ bufs = mSizes d) := by
  obtain ⟨Nk, Lk, outs, hNk, hoo, hW, hD, -, hKids⟩ :=
    kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) 23 _ Ts Bs hok (etB fs (mK0 d fs fp) + lit% Functions.expTabN)
  obtain ⟨L, h⟩ := main_relAtInT_core fs cert fp d own hfit hb Ts Nk Lk outs hoo hW hD hKids hmm
  exact ⟨_, L, by unfold mainB; omega, h⟩

end
end LeanVM.Guest.Functions.Main
