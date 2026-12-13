/-
  Guest.Functions.VerifySub.Completeness.OblHon

  `verify_sub`'s body's facts on an honest child, on the oracle `vsWo S.kw`.
-/

module

public import Guest.Functions.VerifySub.Completeness.BodyOk
public import Guest.Functions.VerifySub.CSig
public import Guest.Functions.VerifySub.CLoads
public import Guest.Functions.VerifySub.CompleteA
public import Guest.Functions.VerifySub.Completeness.SlotsHon
import Mathlib.Data.List.GetD

/-!
# The body's facts, honestly

`vsBodyOk_hon`: `VsBodyOk` on an honest child with the words `S.kw`, from the own buffers' shape
(`VsOwnShape`), the exponent tables in the caller's words, the facts of the child's run (`VsRunFacts`,
`VsSigFacts`), and, on every frame pointer and callees' results: the permutation runs (`VsChain`), the bus
challenges' first and the batching's target, the regions of the loads (`VsReadsIn`), what the slots return
(`VsSlotsHon`) and, on the frames' and the slots' values, the slots' frames' match.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.KeccakHash
open Common Common.Parameters

@[expose] public section

/-- **What the slots return to the body**: `certify_placement`'s stack total, `verify_tables`' state run, cursor and
evaluations' cursor, the deferred claim's words at `args[5]`. -/
structure VsSlotsHon {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (outs : List (List E × Main.Layout)) (rd : Reader) (args : List E) (own : List (List E)) :
    Prop where
  cp0 : (outs.getD 3 ([], [])).1.getD 0 0 = gen ^ Tables.stackTotal S.kappas
  vt0 : (outs.getD 9 ([], [])).1.getD 0 0 = ptr (stAt (outs.getD 9 ([], [])) 0)
  vt1 : (outs.getD 9 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs)
  vt5 : (outs.getD 9 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S bs)
  out : ReadsAt rd (args.getD 5 0) (S.rG.2.1.take 19 ++ own.getD 11 [] ++ [(outs.getD 9 ([], [])).1.getD 3 0])

/-- An own buffer's words at its base. -/
theorem vs_own_memV {b : ℕ} {own : List (List E)} (hl : own.length = 18) {i : ℕ} (hi : i < 18) :
    ((bases b vsSizes).getD i 0, own.getD i []) ∈ bufL b vsSizes own := by
  have hb : (bases b vsSizes).length = 18 := length_bases
  rw [bufL, List.mem_iff_getElem]
  refine ⟨i, by simp [hb, hl, hi], ?_⟩
  rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- **`verify_sub`'s body's facts on an honest child.** -/
theorem vsBodyOk_hon {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (H : VsRunFacts S) (F : VsSigFacts S) {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ sqE : ℕ}
    {Q : ℕ → VsKidSlots} {own : ℕ → List (List E)} {Lin : Main.Layout} {args : List E}
    (hl : args.length = 6)
    (h0 : args.getD 0 0 = (digestHalves (Node.statementDigest iv c.statement)).1)
    (h1 : args.getD 1 0 = (digestHalves (Node.statementDigest iv c.statement)).2)
    (ha4 : args.getD 4 0 = ptr sqE) (hκ : 14 ≤ κ)
    (hOw : ∀ fp, VsOwnShape S (own fp)) (hol : ∀ fp, (own fp).length = 18)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin)
    (h : ∀ fp (outs : List (List E × Main.Layout)), outs.length = 16 →
      OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs → ∀ rd, LowDef κ rd →
      MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) →
      (VsChain S (vsσAt fs cert args rd fp S.kw outs) ∧ vsσAt fs cert args rd fp S.kw outs (.n 589) = S.wb.2 ∧
        vsσAt fs cert args rd fp S.kw outs (.n 2042) = S.target) ∧
      VsReadsIn (vsWo S.kw (vsBases fs fp) (vsRunsAt cert fp) outs) args (S.hs.map Hints.count)
        (fun i ↦ RegionL Lin i ∨ RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) i ∨
          outRegion (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs i) ∧
      VsSlotsHon S (vsBases fs fp) outs rd args (own fp) ∧
      (VsFrameVals S (vsBases fs fp) sqE (vsRunsAt cert fp) outs (vsσAt fs cert args rd fp S.kw outs) →
        VsSlotVals S (vsBases fs fp) sqE (vsσAt fs cert args rd fp S.kw outs) →
        ∀ j ∈ [3, 9, 14, 15], FrameOk (vsσAt fs cert args rd fp S.kw outs) (vsFrame (vsσAt fs cert args rd fp S.kw outs) j)
          (kidAt (vsKidsAt S fs cert sqE Q fp) [] outs j) (outs.getD j ([], [])))) :
    VsBodyOk S fs cert κ sqE Q own Lin args := by
  refine vsBodyOk_of S hl fun fp outs hlen ho rd hlow hB hLin hLo ↦ ?_
  obtain ⟨⟨Ch, hβ, htg⟩, hR, Sl, hFr⟩ := h fp outs hlen ho rd hlow hB hLin hLo
  have ek : vsKidsAt S fs cert sqE Q fp = S.kids (vsBases fs fp) sqE (vsRunsAt cert fp) (Q fp) := rfl
  have eσ : vsσAt fs cert args rd fp S.kw outs = vsσ rd (vsWo S.kw (vsBases fs fp) (vsRunsAt cert fp) outs) args :=
    rfl
  rw [ek] at ho hLo hR hFr ⊢
  rw [eσ] at Ch hβ htg hFr
  obtain ⟨hF, hBuf⟩ := Main.memL_append.mp hB
  have hE : MemL rd (vsExpLin sqE) := fun q hq ↦ hLin q (hexp q hq)
  have hown : ∀ i < 18, ReadsAt rd (ptr ((vsBases fs fp).getD i 0)) ((own fp).getD i []) :=
    fun i hi ↦ hBuf _ (vs_own_memV (hol fp) hi)
  have hfr : ReadsAt rd (ptr (vsRunsAt cert fp).1) (cellsList S.oodSt) ∧
      ReadsAt rd (ptr (vsRunsAt cert fp).2.1) (cellsList S.s3.state) ∧
      ReadsAt rd (ptr (vsRunsAt cert fp).2.2) (cellsList S.s7.perm) :=
    ⟨hF _ List.mem_cons_self, hF _ (List.mem_cons_of_mem _ List.mem_cons_self),
      hF _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  have O := vs_outsV S ho hlen hLo
  let D := vs_secData S H F (vsRunsAt cert fp) hl ha4 hκ hlow (hOw fp) hown hE hfr O
    Sl.vt5 Sl.out Ch
  have BV := vs_bodyVals S H F (vsRunsAt cert fp) D ha4 (hOw fp) (hOw fp).stream.symm rfl rfl rfl rfl hE Sl.cp0
    Sl.vt0 Sl.vt1 Sl.vt5 Ch
  refine ⟨S.kw, ?_⟩
  rw [eσ]
  exact ⟨vs_dispOk D, vs_grindExact D, vs_bodyHolds D, vs_loadsIn D hR, BV,
    hFr ⟨vsOracleVals_of hl S.kw (vsBases_length fs fp) _ outs, BV⟩
      (vs_slotVals S D rfl (hOw fp) (hOw fp).stream.symm h0 h1 ha4 O.2.2.2.2.2.2 Ch hβ htg)⟩
end
end LeanVM.Guest.Functions.VerifySub
