/-
  LeanVM.Guest.B1.VerifySub.C.OblHon

  `verify_sub`'s body's facts on an honest child, on the oracle `vsWo S.kw`.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.BodyOk
public import LeanVM.Guest.B1.VerifySub.CSig
public import LeanVM.Guest.B1.VerifySub.CLoads
public import LeanVM.Guest.B1.VerifySub.CompleteA
public import LeanVM.Guest.B1.VerifySub.C.SlotsHon
public import LeanVM.Guest.B1.VerifySub.C.ReadsHon
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The body's facts, honestly

`vsBodyOk_hon`: `VsBodyOk` on an honest child with no oracle words, from the own buffers' shape
(`VsOwnShape`), the exponent tables in the caller's words, the facts of the child's run (`VsRunFacts`,
`VsSigFacts`), and, on every frame pointer and callees' results: the permutation runs (`VsChain`) and the batching's
target, the regions of the loads (`VsReadsIn`), what the slots return
(`VsSlotsHon`) and, on the frames' and the slots' values, the slots' frames' match.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- **What the slots return to the body**: `certify_placement`'s stack total, `verify_tables`' state run, cursor and
evaluations' cursor, the deferred claim's words at `args[5]`. -/
structure VsSlotsHon {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (outs : List (List E × Main.Layout)) (rd : Reader) (args : List E) (own : List (List E)) :
    Prop where
  cp0 : (outs.getD 3 ([], [])).1.getD 0 0 = gen ^ Tables.stackTotal S.kappas
  vt0 : (outs.getD 7 ([], [])).1.getD 0 0 = ptr (stAt (outs.getD 7 ([], [])) 0)
  vt1 : (outs.getD 7 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs)
  vt4 : (outs.getD 7 ([], [])).1.getD 4 0 = S.H.rWord
  vt5 : (outs.getD 7 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S bs)
  out : ReadsAt rd (args.getD 5 0) (S.rG.2.1.take 19 ++ own.getD 7 [] ++ [(outs.getD 7 ([], [])).1.getD 3 0])

/-- **`verify_sub`'s body's facts on an honest child.** -/
theorem vsBodyOk_hon {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (H : VsRunFacts S) (F : VsSigFacts S) {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ sqE : ℕ}
    {Q : ℕ → VsKidSlots} {own : ℕ → List (List E)} {Lin : Main.Layout} {args : List E}
    (hl : args.length = 6)
    (hpi : (args.getD 0 0, args.getD 1 0) = digestHalves (Node.statementDigest iv c.statement))
    (hiv : (args.getD 2 0, args.getD 3 0) = digestHalves iv)
    (ha4 : args.getD 4 0 = ptr sqE) (hκ : 14 ≤ κ)
    (hOw : ∀ fp, VsOwnShape S (own fp)) (hol : ∀ fp, (own fp).length = 17)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin)
    (h : ∀ fp (outs : List (List E × Main.Layout)), outs.length = 14 →
      OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs → ∀ rd, LowDef κ rd →
      MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) →
      (VsChain S (vsσAt fs cert args rd fp 0 outs) ∧ vsσAt fs cert args rd fp 0 outs (.n v% "batch_target") =
          S.target) ∧
      VsReadsIn (vsWo 0 (vsBases fs fp) (vsRunsAt cert fp) outs) args (S.hs.map Hints.count)
        (fun i ↦ RegionL Lin i ∨ RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) i ∨
          outRegion (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs i) ∧
      VsSlotsHon S (vsBases fs fp) outs rd args (own fp) ∧
      (VsFrameVals S (vsBases fs fp) sqE (vsRunsAt cert fp) outs (vsσAt fs cert args rd fp 0 outs) →
        VsSlotVals S (vsBases fs fp) sqE (vsσAt fs cert args rd fp 0 outs) →
        ∀ j ∈ [3, 7, 12, 13], FrameOk (vsσAt fs cert args rd fp 0 outs) (vsFrame (vsσAt fs cert args rd fp 0 outs) j)
          (kidAt (vsKidsAt S fs cert sqE Q fp) [] outs j) (outs.getD j ([], [])))) :
    VsBodyOk S fs cert κ sqE Q own Lin args := by
  refine vsBodyOk_of S hl fun fp outs hlen ho rd hlow hB hLin hLo ↦ ?_
  obtain ⟨⟨Ch, htg⟩, hR, Sl, hFr⟩ := h fp outs hlen ho rd hlow hB hLin hLo
  have ek : vsKidsAt S fs cert sqE Q fp = S.kids (vsBases fs fp) sqE (vsRunsAt cert fp) (Q fp) := rfl
  have eσ : vsσAt fs cert args rd fp 0 outs = vsσ rd (vsWo 0 (vsBases fs fp) (vsRunsAt cert fp) outs) args :=
    rfl
  rw [ek] at ho hLo hR hFr ⊢
  rw [eσ] at Ch htg hFr
  obtain ⟨hF, hBuf⟩ := Main.memL_append.mp hB
  have hE : MemL rd (vsExpLin sqE) := fun q hq ↦ hLin q (hexp q hq)
  have hown : ∀ i < 17, ReadsAt rd (ptr ((vsBases fs fp).getD i 0)) ((own fp).getD i []) :=
    fun i hi ↦ hBuf _ (vs_own_memV (hol fp) hi)
  have hfr : ReadsAt rd (ptr (vsRunsAt cert fp).1) (cellsList S.oodSt) ∧
      ReadsAt rd (ptr (vsRunsAt cert fp).2.1) (cellsList S.s3.state) ∧
      ReadsAt rd (ptr (vsRunsAt cert fp).2.2) (cellsList S.s7.perm) :=
    ⟨hF _ List.mem_cons_self, hF _ (List.mem_cons_of_mem _ List.mem_cons_self),
      hF _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  have O := vs_outsV S ho hlen hLo
  let D := vs_secData S H F (vsRunsAt cert fp) hl (vs_argsLimb hpi hiv) ha4 hκ hlow (hOw fp) hown hE hfr O
    Sl.vt5 Sl.out Ch
  have BV := vs_bodyVals S F (vsRunsAt cert fp) D ha4 (hOw fp) (hOw fp).stream.symm rfl rfl rfl rfl hE Sl.cp0
    Sl.vt0 Sl.vt1 Sl.vt4 Sl.vt5 Ch
  refine ⟨0, ?_⟩
  rw [eσ]
  exact ⟨vs_dispOk D, vs_limbExact hl, vs_bodyHolds D, vs_loadsIn D hR, BV,
    hFr ⟨vsOracleVals_of hl 0 (vsBases_length fs fp) _ outs, BV⟩
      (vs_slotVals S D rfl (hOw fp) (hOw fp).stream.symm (congrArg Prod.fst hpi) (congrArg Prod.snd hpi) ha4
        O.2.2.2.2.2.2.1 Ch htg)⟩
end
end LeanVM.Guest.B1.VerifySub
