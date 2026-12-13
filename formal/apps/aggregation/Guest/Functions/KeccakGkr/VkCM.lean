/-
  Guest.Functions.KeccakGkr.VkCM

  `verify_keccak` on its layout: the caller's addresses, the honest valuation, the context its
  sections are proved in.
-/

module

public import Guest.Functions.KeccakGkr.VkCL
public import Guest.Functions.KeccakGkr.VkCSpec
public import Guest.Functions.Exact.VkExact

/-!
# The context

`VkAt`: where the caller keeps its words, and the stream. For a `VkData` `D`: `D.kidsA`, `D.ownA`,
`D.linA`, `D.argsA`: `D.kids`, `D.own`, `vkLin`, `vkArgs` at `A`; `D.kidsAt`: the callees placed;
`D.σA`: the honest valuation (`vkσ` with the oracle `D.w`). `D.Ctx`: the callees placed at `fps`
with the results `outs` and demands `dems` they give, on a memory holding the frame runs, the
buffers, the caller's words and the callees' returned layouts: what `completeAt_flatDemO` gives
the body's facts (`VkCS`, `VkCT`, `VkCU`, `VkCR`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Guest.Functions.Main (MemL RegionL)

@[expose] public noncomputable section

/-- Where `verify_keccak`'s caller keeps its words (`vkLin`), and the stream. -/
structure VkAt where
  fsE : ℕ
  curE : ℕ
  rhoE : ℕ
  wtsE : ℕ
  zvE : ℕ
  slE : ℕ
  tbE : ℕ
  stream : E

namespace VkData

variable (D : VkData) (fs : FnId → ℕ) (cert : FnId → V → ℕ)

def kidsA (A : VkAt) (fp : ℕ) : List KidO :=
  D.kids fs cert A.curE A.rhoE A.wtsE A.zvE A.tbE A.stream fp

def ownA (A : VkAt) (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout) :
    List (List E) :=
  D.own fs A.curE A.rhoE A.wtsE fps outs dems

def linA (A : VkAt) : Main.Layout :=
  vkLin D.τ D.S D.chis D.cs D.es D.xs D.point D.slices A.fsE A.curE A.rhoE A.wtsE A.zvE A.slE A.tbE

def argsA (A : VkAt) : List E :=
  vkArgs D.τ D.outv D.inv A.stream A.fsE A.curE A.rhoE A.wtsE A.zvE A.slE A.tbE

/-- The callees placed. -/
def kidsAt (A : VkAt) (fp : ℕ) (fps : List ℕ) (outs : List (List E × Main.Layout))
    (dems : List Main.Layout) : List Kid :=
  atAllO [] [] [] (D.kidsA fs cert A fp) fps outs dems

/-- **The honest valuation.** -/
def σA (rd : Reader) (A : VkAt) (fp : ℕ) (outs : List (List E × Main.Layout)) : Val :=
  vkσ rd (D.w fs cert fp outs) (D.argsA A)

/-- The buffers placed. -/
def bufA (A : VkAt) (fp : ℕ) (fps : List ℕ) (outs : List (List E × Main.Layout))
    (dems : List Main.Layout) : Main.Layout :=
  bufL (vkB54 fs fp) D.vkSizes (D.ownA fs A fps outs dems)

/-- **The context**: the callees placed at `fps` after `verify_keccak`'s frame and buffers, their
results `outs` and demands `dems` what they give, on a memory holding the frame runs, the buffers,
the caller's words and the callees' returned layouts. -/
structure Ctx (κ : ℕ) (rd : Reader) (A : VkAt) (fp : ℕ) (fps : List ℕ)
    (outs : List (List E × Main.Layout)) (dems : List Main.Layout) : Prop where
  fps_len : fps.length = 15
  outs_len : outs.length = 15
  dems_len : dems.length = 15
  fps_ge : ∀ p ∈ fps, vkB54 fs fp + D.vkSizes.sum ≤ p
  outs_ok : OutsOk (D.kidsAt fs cert A fp fps outs dems) outs
  low : LowDef κ rd
  runs : Main.MemL rd (D.Lret cert fp ++ D.Lfr cert fp)
  bufs : Main.MemL rd (D.bufA fs A fp fps outs dems)
  lin : Main.MemL rd (D.linA A)
  taken : Main.MemL rd (takenOuts (D.kidsAt fs cert A fp fps outs dems) outs)

end VkData

end
end LeanVM.Guest.Functions.VerifySub
