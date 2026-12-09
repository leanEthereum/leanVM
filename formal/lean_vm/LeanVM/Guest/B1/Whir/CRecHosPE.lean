/-
  LeanVM.Guest.B1.Whir.CRecHosPE

  `verify_sub` complete on an honest child by a node popping its hints and exact at every node, given its four callees
  with computed hints in their subtrees exact (`VsKidsExact`).
-/

module

public import LeanVM.Guest.B1.Whir.CRecHosK
import LeanVM.Guest.B1.Place.ArmPops
import LeanVM.Guest.B1.Place.ArmWithin
import LeanVM.Guest.B1.Place.ArmExactAll
import LeanVM.Guest.B1.Whir.Flatness
import LeanVM.Guest.B1.Place.OsFinal
public import LeanVM.Guest.B1.VerifySub.CompleteBTE
import LeanVM.Guest.B1.Exact.Terminal
public import LeanVM.Guest.B1.Exact.VerifyTables
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.CHonest
public import LeanVM.Guest.B1.Place.ArmLift
import LeanVM.Guest.B1.VerifySub.ChildPopsHon
import LeanVM.Guest.B1.VerifySub.GroupOrderCol
import LeanVM.Guest.B1.VerifySub.CompleteBP
import LeanVM.Guest.B1.VerifySub.CompletePops
import LeanVM.Guest.B1.VerifySub.H.KidsB
import LeanVM.Guest.B1.VerifySub.H.TermCtx
import LeanVM.Guest.B1.Whir.Sound
import LeanVM.Facts.Layout

/-!
# `verify_sub`, popping its hints, every node exact

`vs_hos_ofE` (`Whir/CRecHosK`) gives the `hos` `verify_sub_completeBTPE` takes. `VsKidsExact`: `verify_keccak`
(`VkCompleteAtBKE`), `verify_shift` (`VshKidExact`) and `open_stacked` by trees exact on the memory, and
`verify_tables`' own computed hints exact at its honest valuation (`VtOwnExact`; its callees are `vt_callees_ok`, the
terminal `ChildSegs.term_kidBWE`); `vs_kids_exact_of_vk`: from `verify_keccak`'s and `verify_shift`'s alone.
`verify_sub_completeBTPE`: `verify_sub` complete on an honest child by a node popping `childHints` and exact
(`verify_sub_completeBTGE`, `vs_hon_child_pops`); `verify_sub_completeBTSE`: with its `hos` discharged.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **What `verify_sub`'s exactness still needs**: the certificates' frame runs holding one value a cell
(`RunsInj`, which `opening_queries` takes), `verify_keccak` within `Bvk`, `verify_shift` within `W.Bsh`
and `open_stacked` by trees exact on the memory, `verify_tables`' own computed hints exact at its honest valuation. -/
structure VsKidsExact (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (W : VsWordsOs fs) (Bvk : ℕ) : Prop where
  inj : RunsInj cert
  vk : VkCompleteAtBKE fs cert κ Bvk
  vsh : VshKidExact fs cert κ W
  vt : VtOwnExact
  os : open_stacked_completeAtBPE_Spec

/-- **`VsKidsExact` from `verify_keccak`'s and `verify_shift`'s alone**: `verify_tables`' own hints by
`vtOwnExact`, `open_stacked` by `open_stacked_completeAtBPE`. -/
theorem vs_kids_exact_of_vk {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {W : VsWordsOs fs} {Bvk : ℕ}
    (hinj : RunsInj cert) (hvk : VkCompleteAtBKE fs cert κ Bvk) (hvsh : VshKidExact fs cert κ W) :
    VsKidsExact fs cert κ W Bvk :=
  ⟨hinj, hvk, hvsh, vtOwnExact, open_stacked_completeAtBPE⟩

/-- **`verify_sub` is complete on an honest child within its own bound by a node popping `childHints` and exact at
every node**, given its `open_stacked` callee's trees popping the child's Merkle hints and
its other callees with computed hints exact. -/
theorem verify_sub_completeBTPE {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) (W : VsWordsOs fs) {Bvk κ : ℕ}
    (hκ : 16 ≤ κ) (hK : VsKidsExact fs cert κ W Bvk) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin)
    (hos : ∀ bs pv, CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.honQ bs sqE S.tkH).os pv).Lin
      ((S.honQ bs sqE S.tkH).os pv).args ((S.honQ bs sqE S.tkH).os pv).Out
      (fun rd t => (vsPos bytecode iv c S.layout.stackLanes rd t ∧
        OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd))
      (osBosAt fs W.Bnd S.μs)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ (vsTsAny fs W Bvk S.μs S.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd))
      (vsBoundAt W Bvk S.μs S.rate) := by
  refine CompleteAtDTBR.monoV (verify_sub_completeBTGE hbl W hκ hK.vk hK.vsh S sqE outE Lin hst hexp hout
    (fun _ _ ↦ S.cp_kidBP hbl (by omega) _ _) (fun bs pv => S.vt_kidBWPE hbl (by omega) W hK.vt bs sqE S.tkH pv) hos (fun _ _ h ↦ h.2)
    (fun bs pv => S.term_kidBWE hbl (by omega) W bs sqE S.tkH pv)) le_rfl
    fun rd t rets hv ⟨⟨hT, σ, ks, e, hQn, hKq⟩, hE⟩ ↦ ?_
  subst e
  obtain ⟨b, outs, rfl, hB⟩ := hQn
  obtain ⟨tcp, tvt, tos, ncp, nvt, nos, hmem, himpl⟩ :=
    vs_hon_child_pops S (args := vsArgs iv c sqE outE) rfl b outs hB hst hv
  have hQ : ∀ t ∈ [tcp, tvt, tos],
      VsKidQ (vsPcp S.logMem S.hs) (fun rd t ↦ vsPvt S.logMem S.rowsN S.H.n rd t)
        (fun rd t ↦ vsPos bytecode iv c S.layout.stackLanes rd t ∧
          OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) rd t := by
    intro t ht
    obtain ⟨hm, a, r, hvt'⟩ := hmem t ht
    exact hKq t hm ⟨a, r, hvt'⟩
  refine ⟨⟨hT, ?_⟩, hE⟩
  have hlay : S.layout = Tables.layoutOf bytecode S.logMem S.rowsN := S.hlayout
  have hos' := ((hQ tos (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2.2 nos).1
  have hcp' := (hQ tcp List.mem_cons_self).1 ncp
  have hvt' := (hQ tvt (List.mem_cons_of_mem _ List.mem_cons_self)).2.1 nvt
  have h1 : tcp.pops coreProgram rd = [("col_group_order", Hints.colGroupOrder S.layout)] := by
    rw [hcp', hlay, colGroupOrder_layoutOf hbl S.logMem S.hrowsL]
    rfl
  have h2 : tvt.pops coreProgram rd = [("block_group_order", Hints.blockGroupOrder S.layout),
      ("zc_tau_max", [Hints.count (S.layout.tableLogHeights.foldl max 0)])] := by
    have hn : S.H.n < 2 ^ 64 := by
      have := S.nT_le hbl
      have e : S.H.n = S.nT := rfl
      omega
    rw [hvt', hlay, blockGroupOrder_eq hbl S.logMem S.hrowsL, count_eq_gen (by
      show S.H.n < 2 ^ 64; exact hn)]
    rfl
  -- the node's pops abstracted, so that applying `himpl` does not unfold its walk
  revert himpl hos' h1 h2
  generalize Memory.Tree.pops coreProgram rd (Memory.Tree.node fn_idx% «verify_sub»
    (vsσ rd (vsW S.kw (bases b vsSizes) outs) (vsArgs iv c sqE outE)) vsSizes ks) = P
  intro himpl hos' h1 h2
  exact himpl h1 h2 hos'

/-- **`verify_sub` is complete on an honest child within its own bound by a node popping `childHints` and exact at
every node**, on segments whose query steps are the child's. -/
theorem verify_sub_completeBTSE {bytecode : List K} (hbl : bytecode.length = 2 ^ 23)
    (hrf : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (W : VsWordsOs fs) {Bvk κ : ℕ}
    (hκ : 16 ≤ κ) (hK : VsKidsExact fs cert κ W Bvk) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement)
      c.freshClaim c.proof = true) (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ (vsTsAny fs W Bvk S.μs S.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd))
      (vsBoundAt W Bvk S.μs S.rate) :=
  verify_sub_completeBTPE hbl W hκ hK S sqE outE Lin hst hexp hout
    fun bs pv ↦ vs_hos_ofE hK.os hbl S hS hvd (by omega) hrf hcons hK.inj W bs sqE S.tkH pv

end
end LeanVM.Guest.B1.VerifySub
