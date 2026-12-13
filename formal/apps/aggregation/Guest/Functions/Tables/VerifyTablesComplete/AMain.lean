/-
  Guest.Functions.Tables.VerifyTablesComplete.AMain

  `verify_tables`' lift obligations for `completeAt_flatDem` on the honest data (`VtObl`), stated.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ABody
public import Guest.Functions.Tables.VerifyTablesComplete.APure
public import Guest.Functions.Tables.VerifyTablesComplete.ATree
public import Guest.Functions.Tables.VtWords
public import Guest.CompletenessBounds.Weighs
public import Guest.Exact.Every

/-!
# The lift obligations

`vtBsW W n`: the callees' bounds in call order (`vtBs`, the rounds loop at `n` rounds).
`VtObl`: what `completeAt_flatDem` needs of `verify_tables` on the honest data `H` at the bases `B`, from the
state `S₀`: its callees' data `D` (`VtKidsIn`); the prefix's callees and `eq_prefix_chain_rev` complete
within their bounds by exact trees; the tail rounds' and the loop's bounds; the own buffers' words `own`
(chosen after the callees' frame pointers: the rounds loop's records name its runs), its returns `rets` and a
valuation property `Q`; `completeAt_flatDem`'s `hσ` on the runs `vtLret`/`vtLfr` (the final state `H.S'`, the
first tail round's `D.S1`, the loop's first `D.S0`); and the node's tree predicate from its valuation's
property: within `vtWeightB Ww` at every opcode, exact at every node.
`vt_obl`: the obligations hold on the honest choices (`AObl`), from `vt_hσ` (`ABody`), `vt_pureOk`,
`vt_epcOk`, `vt_otrB`, `vt_loopB` (`APure`) and `vt_treeOk` (`ATree`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr loopOut)
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

set_option maxRecDepth 100000 in
/-- **`verify_tables`' lift obligations** on the honest data `H` at the bases `B`, from the state `S₀`, the words
facts `W`, the weights facts `Ww`. -/
structure VtObl (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (H : VtHonest) (B : VtBases) (S₀ : KeccakState)
    (W : VtWords fs) {ω : Opcode → FnId → ℕ} (Ww : VtWeights ω) where
  D : VtKidsIn
  hxl : D.xs.length = 3 * D.n
  hnl : D.n < 2 ^ 64 - 1
  hnH : D.n = H.n
  hpure : ∀ fp, KidsDem fs cert κ exT ((flatCalls vtPreA (D.σS fp)).map (pureKidD (D.σS fp) (D.LinP fp)))
    (vtBsW W H.n)
  hepc : ∀ fp, CompleteAtDem fs cert κ fn_idx% «eq_prefix_chain_rev» (fun _ ↦ D.LE fp)
    [ptr (D.peq fp), D.chi, ptr (D.bk fp), ptr (D.z1 fp), gen ^ D.n]
    (fun _ rets L Ld ↦ (rets = [] ∧ L = []) ∧ Ld = []) exT ((vtBsW W H.n).getD 126 0)
  hotrB : fs fn_idx% «opening_tail_round» ≤ (vtBsW W H.n).getD 122 0 ∧
    fs fn_idx% «opening_tail_round» ≤ (vtBsW W H.n).getD 123 0 ∧
    fs fn_idx% «opening_tail_round» ≤ (vtBsW W H.n).getD 124 0
  hloopB : 0 < D.n → D.n * fs fn_idx% «verify_tables_loop0» + fs (tailKey fn_idx% «verify_tables_loop0») ≤
    (vtBsW W H.n).getD 125 0
  own : ℕ → List ℕ → List (List E × Main.Layout) → List Main.Layout → List (List E)
  hown : ∀ fp fps outs dems, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps outs dems) H.sizes
  rets : ℕ → List ℕ → List (List E × Main.Layout) → List Main.Layout → List E
  Q : ℕ → List ℕ → Reader → Val → Prop
  hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout),
    fps.length = (D.kids fs cert fp).length → dems.length = (D.kids fs cert fp).length →
    (∀ p ∈ fps, fp + fs fn_idx% «verify_tables» + H.sizes.sum ≤ p) →
    OutsOk (atAllD [] (D.kids fs cert fp) fps dems) outs →
    (H.vtOut B (rets fp fps outs dems) (vtLret cert H.S' fp) ∧ ([] : Main.Layout) = []) ∧
    ∀ rd, LowDef κ rd → MemL rd (vtLret cert H.S' fp ++ vtLfr cert D.S1 (zcRec D.S0 D.cl0 D.xs 0).1 fp) →
    MemL rd (bufL (fp + fs fn_idx% «verify_tables») H.sizes (own fp fps outs dems)) → MemL rd (H.linLAt B S₀) →
    MemL rd ([] : Main.Layout) → MemL rd (takenOuts (atAllD [] (D.kids fs cert fp) fps dems) outs) →
    MemL rd (Kid.lins (atAllD [] (D.kids fs cert fp) fps dems)) ∧
    RegionsOk (fun i => RegionL (H.linLAt B S₀) i ∨ RegionL ([] : Main.Layout) i ∨
        RegionL (vtLret cert H.S' fp ++ vtLfr cert D.S1 (zcRec D.S0 D.cl0 D.xs 0).1 fp) i ∨
        RegionL (bufL (fp + fs fn_idx% «verify_tables») H.sizes (own fp fps outs dems)) i)
      (fun _ => False) (atAllD [] (D.kids fs cert fp) fps dems) outs ∧
    ∃ σ : Val, ((List.range 18).map V.n).map σ = H.args B ∧ (∀ s ∈ vtPre, DispOk σ s) ∧
      Stmt.HoldsList (fun _ _ _ => True) rd σ (vtPre ⧺ [.ret vtRets]) False
        (fun r => r = rets fp fps outs dems) ∧
      (vtPre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = H.sizes ∧
      ((vtPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases (fp + fs fn_idx% «verify_tables») H.sizes).map (fun b => ofK (addressOfIndex b)) ∧
      (∀ q ∈ vtPre.filterMap Main.Stmt.addrS,
        σ q.1 = ofK (addressOfIndex (fp + cert fn_idx% «verify_tables» q.2))) ∧
      CallsMatch σ (flatCalls vtPre σ) (atAllD [] (D.kids fs cert fp) fps dems) outs ∧
      (∀ q ∈ vtPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (H.linLAt B S₀) i ∨ RegionL ([] : Main.Layout) i ∨
          RegionL (vtLret cert H.S' fp ++ vtLfr cert D.S1 (zcRec D.S0 D.cl0 D.xs 0).1 fp) i ∨
          RegionL (bufL (fp + fs fn_idx% «verify_tables») H.sizes (own fp fps outs dems)) i ∨
          outRegion (atAllD [] (D.kids fs cert fp) fps dems) outs i)) ∧
      Q fp fps rd σ
  htree : ∀ rd t rets, LowDef κ rd → MemL rd (H.linLAt B S₀) → t.Valid coreProgram rd (H.args B) rets →
    (∃ fp fps σ ks, t = .node fn_idx% «verify_tables» σ H.sizes ks ∧ Q fp fps rd σ ∧
      KidsT (flatCalls vtPre σ) ((D.kids fs cert fp).map fun _ => exT rd) ks) →
    ((∀ op, Budget.WeighsLe coreProgram (ω op) (vtWeightB Ww op) t) ∧ VtPops H rd t) ∧
      t.Every (ExactAt coreProgram rd)

set_option maxRecDepth 100000 in
/-- **`verify_tables`' lift obligations hold** on the deployed shapes. -/
theorem vt_obl {κ : ℕ} (hκ : 14 ≤ κ) (hfit : Lift.RunsFit fs cert) {H : VtHonest} (h : H.Ok) (hs : VtShape H)
    (hμ : H.μ < 32) (hn : H.n < 31) (B : VtBases) (W : VtWords fs) {S₀ : KeccakState} (hS₀ : capOf S₀ = capOf H.S)
    {ω : Opcode → FnId → ℕ} (Ww : VtWeights ω) : Nonempty (VtObl fs cert κ H B S₀ W Ww) :=
  ⟨{ D := H.vtD B cert fs κ S₀
     hxl := h.hxR
     hnl := by show H.n < 2 ^ 64 - 1; omega
     hnH := rfl
     hpure := vt_pureOk hκ h hs hμ hn B W S₀ hS₀
     hepc := vt_epcOk hκ h hs hμ hn B W S₀
     hotrB := vt_otrB hfit W H.n
     hloopB := fun h0 ↦ vt_loopB W h0
     own := fun fp fps _ _ ↦ H.ownF B cert fs fp fps
     hown := fun fp fps _ _ ↦ H.ownF_fit B cert fs fp fps
     rets := fun fp _ _ _ ↦ H.retsF B cert fp
     Q := H.vtQ B cert fs S₀
     hσ := vt_hσ hκ hfit h hs hμ hn B hS₀
     htree := vt_treeOk hκ h hs hμ hn B S₀ Ww }⟩

end
end LeanVM.Guest.Functions.Tables
